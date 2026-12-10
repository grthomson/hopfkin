{-# LANGUAGE TypeOperators #-}
-- | A parallel tree fold whose leaves may be unfilled holes (base's MVar). The fold works
-- around a hole, stops at a checkpoint (a tree of cells), and resumes when another thread
-- fills the hole. Then fairness: with an infinite left subtree, the leftmost scheduler never
-- finishes the right subtree; a scheduler alternating leftmost/rightmost does.
module Main (main) where

import Control.Concurrent (forkIO, threadDelay)
import Control.Concurrent.MVar
import GHC.Generics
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

main :: IO ()
main = do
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
