{-# LANGUAGE TypeOperators, LambdaCase #-}
-- | A parallel tree fold whose leaves may be unfilled holes (base's MVar). The fold works
-- around a hole, stops at a checkpoint (a tree of cells), and resumes when another thread
-- fills the hole. Then fairness: with an infinite left subtree, the leftmost scheduler never
-- finishes the right subtree; a scheduler alternating leftmost/rightmost does.
-- With arguments `checkpoint FILE` and then `resume FILE N` (two separate runs): an expression
-- with one gap is evaluated until it blocks, its cell checkpoint written to FILE (Show), then
-- read back (Read), the gap filled with N, the run resumed and checked against cata.
module Main (main) where

import Control.Concurrent (forkIO, threadDelay)
import Control.Concurrent.MVar
import Data.Maybe (fromMaybe)
import GHC.Generics
import System.Environment (getArgs)
import Dissect

data Leaf = Val Int | Hole (MVar Int)

-- | binary parallel trees with leaves
type F = K1 () Leaf :+: (Par1 :||: Par1)

leaf :: Leaf -> Mu F
leaf = In . L1 . K1

node :: Mu F -> Mu F -> Mu F
node l r = In (R1 (Par1 l :||: Par1 r))

val :: Int -> Mu F
val = leaf . Val

sumAlg :: F Int -> Int
sumAlg (L1 (K1 (Val n))) = n
sumAlg (L1 (K1 (Hole _))) = error "an unfilled hole reached the algebra"
sumAlg (R1 (Par1 a :||: Par1 b)) = a + b

-- | a pending subtree may start unless it is an unfilled hole; a filled hole becomes its value
ready :: Mu F -> IO (Maybe (Mu F))
ready (In (L1 (K1 (Hole mv)))) = fmap val <$> tryReadMVar mv
ready t = pure (Just t)

leftmost, alternate :: Int -> Int -> Int
leftmost _ _ = 0
alternate i k = if even i then 0 else k - 1

-- | run until finished, blocked (no enabled move: only frozen holes remain), or out of steps
runUntil :: (Int -> Int -> Int) -> Int -> St F Int -> IO (Either (St F Int) Int, Int)
runUntil sched = runM sched ready sumAlg

-- | resume from a checkpoint, polling until the hole is filled
resume :: Int -> St F Int -> IO Int
resume tries ck = do
  (r, n) <- runUntil leftmost 100000 ck
  case r of
    Right v -> do
      putStrLn ("  resumed after " ++ show tries ++ " poll(s), " ++ show n ++ " more steps: " ++ show v)
      pure v
    Left ck' -> threadDelay 20000 >> resume (tries + 1) ck'

rightChild :: St F Int -> String
rightChild (St c) = case toC c of
  R1 (_ :||: Par1 (Done v)) -> "done, " ++ show v
  R1 (_ :||: Par1 (Act s)) -> "active " ++ render show s
  R1 (_ :||: Par1 (Pend _)) -> "pending"
  _ -> "-"

---------------------------------------------------------------------------------------------
-- Δ8 6(e): an expression language with one gap; checkpoint to a file, resume in another run

data ELeaf = Lit Int | Gap deriving (Show, Read)

-- | literals and the gap, @a + b@ (parallel), @a * b@ (left before right)
type E = K1 () ELeaf :+: ((Par1 :||: Par1) :+: (Par1 :*: Par1))

data Expr = ELit Int | EGap | EAdd Expr Expr | EMul Expr Expr deriving (Show, Read)

toMu :: Expr -> Mu E
toMu (ELit n) = In (L1 (K1 (Lit n)))
toMu EGap = In (L1 (K1 Gap))
toMu (EAdd a b) = In (R1 (L1 (Par1 (toMu a) :||: Par1 (toMu b))))
toMu (EMul a b) = In (R1 (R1 (Par1 (toMu a) :*: Par1 (toMu b))))

fromMu :: Mu E -> Expr
fromMu (In (L1 (K1 (Lit n)))) = ELit n
fromMu (In (L1 (K1 Gap))) = EGap
fromMu (In (R1 (L1 (Par1 a :||: Par1 b)))) = EAdd (fromMu a) (fromMu b)
fromMu (In (R1 (R1 (Par1 a :*: Par1 b)))) = EMul (fromMu a) (fromMu b)

evalE :: E Int -> Int
evalE (L1 (K1 (Lit n))) = n
evalE (L1 (K1 Gap)) = error "the gap reached the algebra"
evalE (R1 (L1 (Par1 a :||: Par1 b))) = a + b
evalE (R1 (R1 (Par1 a :*: Par1 b))) = a * b

fillE :: Int -> Expr -> Expr
fillE n EGap = ELit n
fillE n (EAdd a b) = EAdd (fillE n a) (fillE n b)
fillE n (EMul a b) = EMul (fillE n a) (fillE n b)
fillE _ e = e

-- | a checkpoint as plain data: the cell, with values done, checkpoints active, terms pending
newtype Ck = Ck (E (Prog Int Ck Expr)) deriving (Show, Read)

toCk :: St E Int -> Ck
toCk (St c) = Ck (fmap one (toC c))
  where one (Done v) = Done v
        one (Act s) = Act (toCk s)
        one (Pend t) = Pend (fromMu t)

fromCk :: Ck -> St E Int
fromCk (Ck x) = St (fromMaybe (error "the file is not a cell") (fromC (fmap one x)))
  where one (Done v) = Done v
        one (Act s) = Act (fromCk s)
        one (Pend e) = Pend (toMu e)

-- | the gap is frozen until filled
readyGap :: Maybe Int -> Mu E -> IO (Maybe (Mu E))
readyGap fill t = pure $ case (fromMu t, fill) of
  (EGap, Nothing) -> Nothing
  (EGap, Just n) -> Just (toMu (ELit n))
  _ -> Just t

example :: Expr
example = EAdd (EMul (ELit 2) (EAdd EGap (ELit 1))) (EAdd (ELit 3) (EMul (ELit 4) (ELit 5)))

checkpointRun :: FilePath -> IO ()
checkpointRun file = do
  putStrLn ("expression: " ++ show example)
  (r, n) <- runM alternate (readyGap Nothing) evalE 100000 (initial (toMu example))
  case r of
    Right v -> putStrLn ("finished without the gap?! " ++ show v)
    Left ck -> do
      putStrLn ("blocked after " ++ show n ++ " steps: " ++ render show ck)
      writeFile file (show (example, toCk ck))
      putStrLn ("checkpoint written to " ++ file)

resumeRun :: FilePath -> Int -> IO ()
resumeRun file g = do
  (e, ck) <- read <$> readFile file :: IO (Expr, Ck)
  putStrLn ("read checkpoint: " ++ render show (fromCk ck))
  (r, n) <- runM alternate (readyGap (Just g)) evalE 100000 (fromCk ck)
  let expected = cata evalE (toMu (fillE g e))
  case r of
    Right v -> putStrLn ("filled the gap with " ++ show g ++ ", resumed for " ++ show n ++ " steps: " ++ show v
                         ++ "; cata on the filled expression: " ++ show expected
                         ++ (if v == expected then " (agrees)" else " (DISAGREES)"))
    Left ck' -> putStrLn ("still blocked?! " ++ render show ck')

main :: IO ()
main = getArgs >>= \case
  ["checkpoint", file] -> checkpointRun file
  ["resume", file, g] -> resumeRun file (read g)
  _ -> demo

demo :: IO ()
demo = do
  putStrLn "1. A fold around a hole: (1 + ?) + (3 + 4)"
  hole <- newEmptyMVar
  let t = node (node (val 1) (leaf (Hole hole))) (node (val 3) (val 4))
  (r, n) <- runUntil leftmost 100000 (initial t)
  case r of
    Right v -> putStrLn ("  finished without the hole?! " ++ show v)
    Left ck -> do
      putStrLn ("  blocked after " ++ show n ++ " steps; checkpoint (D done, A active, P pending):")
      putStrLn ("    " ++ render show ck)
      _ <- forkIO (threadDelay 100000 >> putMVar hole 2)
      putStrLn "  another thread fills the hole with 2 in 0.1s; polling"
      v <- resume 0 ck
      putStrLn ("  cata on the filled tree: " ++ show (cata sumAlg (node (node (val 1) (val 2)) (node (val 3) (val 4))))
                ++ (if v == 10 then " (agrees)" else " (DISAGREES)"))
  putStrLn ""
  putStrLn "2. Fairness: inf || (5 || 6), where inf = inf || 1 is infinite"
  let inf = node inf (val 1)
      t2 = node inf (node (val 5) (val 6))
  mapM_ (\(name, sched) -> do
          (r2, n2) <- runUntil sched 400 (initial t2)
          case r2 of
            Right v -> putStrLn ("  " ++ name ++ ": finished?! " ++ show v)
            Left ck -> putStrLn ("  " ++ name ++ ", " ++ show n2 ++ " steps: right subtree " ++ rightChild ck))
        [("leftmost scheduler", leftmost), ("alternating scheduler", alternate)]
