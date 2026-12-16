{-# LANGUAGE DeriveFunctor, TypeOperators #-}
-- From haskell/: runghc -isrc app/ResumeFold.hs
-- A checkpoint is a recursive value. The continuation receives no input tree.
module Main (main, advance, finish) where

import GHC.Generics (K1(..), Par1(..), R, U1(..), (:+:)(..), (:*:)(..))
import Dissect.Core (Prog(..), (:||:)(..))
import Dissect.Cell (CellF(..))
import Dissect.Fold (Mu(..), cata)
import Dissect.Recursive (Frame(..), State(..), TreeF, leaf, node, stepS)

-- Follow the first enabled transition, up to a budget.
advance :: CellF f => Int -> (f b -> b) -> State f b () -> State f b ()
advance n alg x
  | n <= 0    = x
  | otherwise = case stepS alg () x of
      []    -> x
      y : _ -> advance (n - 1) alg y

-- Switch to the last enabled transition at every step after restoration.
finish :: CellF f => (f b -> b) -> State f b () -> Maybe b
finish _ (Result b) = Just b
finish alg x = case stepS alg () x of
  [] -> Nothing
  ys -> finish alg (last ys)

add :: TreeF Int Integer -> Integer
add (L1 U1) = 0
add (R1 ((Par1 l :||: Par1 r) :*: K1 a)) = l + fromIntegral a + r

-- The caller supplies an algebra morphism. Rebuild the cells with the
-- same statuses, without descending into any pending subtree.
mapSaved :: CellF f => (b -> c) -> State f b r -> Maybe (State f c r)
mapSaved g state = case state of
  Fresh t  -> Just (Fresh t)
  Result b -> Just (Result (g b))
  Busy f   -> Busy <$> frame f
  where
    frame (Run args token) = Just (Run (fmap g args) token)
    frame (Wait slots) = Wait <$> (traverse slot (toC slots) >>= fromC)
    slot (Pend t) = Just (Pend t)
    slot (Done b) = Just (Done (g b))
    slot (Act f)  = Act <$> frame f

-- odd . add = parity . fmap odd
parity :: TreeF Int Bool -> Bool
parity (L1 U1) = False
parity (R1 ((Par1 l :||: Par1 r) :*: K1 a)) = (l /= odd a) /= r

checkpoint :: State (TreeF Int) Integer ()
checkpoint = advance 6 add (Fresh (node (node leaf 17 leaf) 4 (node leaf 6 leaf)))

-- McBride's generalisation for first-order terms. Nothing is the fresh
-- variable. Binary function symbols are fixed, independently of the names.
data Term a = Name a | App Char (Term a) (Term a) deriving (Eq, Functor)
type Syntax a = K1 R a :+: ((Par1 :||: Par1) :*: K1 R Char)

syntax :: Term a -> Mu (Syntax a)
syntax (Name a) = In (L1 (K1 a))
syntax (App f x y) = In (R1 ((Par1 (syntax x) :||: Par1 (syntax y)) :*: K1 f))

abstract :: Eq a => Term a -> Syntax a (Term (Maybe a)) -> Term (Maybe a)
abstract target = build
  where
    wanted = fmap Just target
    mark t | t == wanted = Name Nothing
           | otherwise   = t
    build (L1 (K1 a)) = mark (Name (Just a))
    build (R1 ((Par1 l :||: Par1 r) :*: K1 f)) = mark (App f l r)

-- Apply A_new . E_old in one pass over a completed answer. Every old
-- marker expands to the same term, so share its new abstraction.
retarget :: Eq a => Term a -> Term a -> Term (Maybe a) -> Term (Maybe a)
retarget old new = go
  where
    alg = abstract new
    replacement = cata alg (syntax old)
    go (Name Nothing) = replacement
    go (Name (Just a)) = alg (L1 (K1 a))
    go (App f x y) = alg (R1 ((Par1 (go x) :||: Par1 (go y)) :*: K1 f))

resumeSearch :: IO ()
resumeSearch = do
  let old = App 'f' (Name 'a') (Name 'b')
      new = Name 'a'
      input = syntax (App 'g' old old)
      saved = advance 6 (abstract old) (Fresh input)
      render (Name Nothing) = "*"
      render (Name (Just a)) = [a]
      render (App f x y) = [f] ++ "(" ++ render x ++ "," ++ render y ++ ")"
      report label = maybe (fail "Could not resume abstraction")
                           (putStrLn . (label ++) . render)
  report "Searching for f(a,b) gives " (finish (abstract old) saved)
  report "Switching to a gives "
    (mapSaved (retarget old new) saved >>= finish (abstract new))

main :: IO ()
main = case checkpoint of
  Busy (Wait slots) -> case toC slots of
    R1 ((Par1 (Done 17) :||: Par1 (Pend _)) :*: K1 4) -> do
      putStrLn "After six steps: left result 17, root value 4, right subtree pending."
      case finish add checkpoint of
        Just 27 -> putStrLn "Resumed with reversed scheduling preference: 27."
        _       -> fail "Unexpected result"
      case mapSaved odd checkpoint >>= finish parity of
        Just True -> putStrLn "Switched the saved sum to parity and resumed: odd."
        _         -> fail "Could not resume the parity fold"
      resumeSearch
    _ -> fail "Unexpected child statuses or values"
  _ -> fail "Expected a suspended root"
