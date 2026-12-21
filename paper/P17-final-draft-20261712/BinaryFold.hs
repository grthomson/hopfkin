module Main (main) where
import Data.List (nub, (\\))
import Data.Maybe (listToMaybe)

data Op = Plus | Times deriving (Eq, Show)
data Layer a = Lit Integer | Bin Op a a deriving (Eq, Show)
newtype Tree = T (Layer Tree) deriving (Eq, Show)
data State b = Fresh Tree | Children Op (State b) (State b)
             | Active (Layer b) | Done b deriving (Eq, Show)

eval, parity :: Layer Integer -> Integer
eval (Lit n)         = n
eval (Bin Plus x y)  = x + y
eval (Bin Times x y) = x * y
parity l = eval l `mod` 2

moves :: (Layer b -> b) -> State b -> [State b]
moves alg = steps alg 1

steps :: (Layer b -> b) -> Int -> State b -> [State b]
steps _ 0 m = [m]
steps _ 1 (Fresh (T (Lit n))) = [Active (Lit n)]
steps alg 1 (Active a) = [Done (alg a)]
steps _ 1 (Children op (Done x) (Done y)) = [Active (Bin op x y)]
steps alg k (Fresh (T (Bin op l r))) = split alg k op (Fresh l) (Fresh r)
steps alg k (Children op l r) = split alg k op l r
steps _ _ _ = []

split :: (Layer b -> b) -> Int -> Op -> State b -> State b -> [State b]
split alg k op l r =
  [ Children op x y
  | i <- [k,k-1..0], x <- steps alg i l, y <- steps alg (k-i) r ]

pairs :: Eq b => (Layer b -> b) -> State b -> [State b]
pairs alg m = let paths = concatMap (moves alg) (moves alg m)
              in paths \\ nub paths

exposing :: Eq b => (Layer b -> b) -> State b -> [(State b, State b)]
exposing alg m =
  [ (m', p) | m' <- moves alg m, p <- moves alg m' \\ steps alg 2 m ]

-- Fusion: apply g to every stored result and argument.
convert :: (b -> c) -> State b -> State c
convert _ (Fresh t)           = Fresh t
convert g (Children op l r)   = Children op (convert g l) (convert g r)
convert _ (Active (Lit n))    = Active (Lit n)
convert g (Active (Bin op x y)) = Active (Bin op (g x) (g y))
convert g (Done x)            = Done (g x)

finish :: (Layer b -> b) -> State b -> Maybe b
finish _ (Done x) = Just x
finish alg m      = listToMaybe (moves alg m) >>= finish alg

main :: IO ()
main = do
  let lit n = T (Lit n)
      add x y = T (Bin Plus (lit x) (lit y))
      tree = T (Bin Times (add 2 3) (add 4 5))
  [started] <- pure (steps eval 4 (Fresh tree))
  [ready] <- pure (steps eval 4 started)
  [m,_] <- pure (moves eval ready)
  print (steps eval 2 m)
  print (pairs eval m)
  print (exposing eval m)
  Just value <- pure (finish eval m)
  Just bit <- pure (finish parity (convert (`mod` 2) m))
  print (value, bit)
