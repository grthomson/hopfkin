{-# LANGUAGE TypeOperators #-}
-- From haskell/: runghc -isrc app/ResumeFold.hs
-- A checkpoint is a recursive value. The continuation receives no input tree.
module Main (main, advance, finish) where

import GHC.Generics (K1(..), Par1(..), U1(..), (:+:)(..), (:*:)(..))
import Dissect.Core (Prog(..), (:||:)(..))
import Dissect.Cell (CellF(..))
import Dissect.Retarget
import Dissect.Recursive (Frame(..), State(..), TreeF, leaf, node, stepS, mapSaved)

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

-- odd . add = parity . fmap odd
parity :: TreeF Int Bool -> Bool
parity (L1 U1) = False
parity (R1 ((Par1 l :||: Par1 r) :*: K1 a)) = (l /= odd a) /= r

checkpoint :: State (TreeF Int) Integer ()
checkpoint = advance 6 add (Fresh (node (node leaf 17 leaf) 4 (node leaf 6 leaf)))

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
