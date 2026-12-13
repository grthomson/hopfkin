-- | The state space as a Birkhoff transform, the phases reading of characters, and the counted
-- record as the Fock image of the keyed record (paper §§4–6). Brute force on orders ≤ 5.
module BirkhoffLaws (birkhoffChecks) where

import Control.Monad (replicateM)
import Data.List (permutations, sort)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import Dissect.Hopf (Ord', ordersOf, delta, antipodeRec, empty)
import Dissect.Resumable (Term (..), posInfo)

orders :: [Ord']
orders = concatMap ordersOf [0 .. 5]

-- | ζ^{⋆m}(P) = (ζ^{⋆(m−1)} ⊗ ζ)Δ(P)
zetaPow :: Int -> Ord' -> Rational
zetaPow 0 o = if o == empty then 1 else 0
zetaPow m o = sum [c * zetaPow (m - 1) a | ((a, _), c) <- M.toList (delta o)]

-- | maps E_P → {1..m} with x < y ⇒ f x ≤ f y (weak, Ω) or f x < f y (strict, ω)
countMaps :: Bool -> Ord' -> Int -> Integer
countMaps strict (n, r) m =
  fromIntegral $ length [f | f <- replicateM n [1 .. m], and [ok (f !! i) (f !! j) | (i, j) <- r]]
  where ok a b = if strict then a < b else a <= b

-- | the polynomial through the values at 0..k, evaluated at x (Lagrange)
interp :: [Rational] -> Rational -> Rational
interp ys x = sum [y * product [(x - fromIntegral j) / fromIntegral (i - j) | j <- idx, j /= i] | (i, y) <- zip idx ys]
  where idx = [0 .. length ys - 1] :: [Int]

omegaWeakAt :: Ord' -> Integer -> Rational
omegaWeakAt o@(n, _) x = interp [fromIntegral (countMaps False o m) | m <- [0 .. n]] (fromIntegral x)

-- states: 0 not started, 1 running, 2 terminated
states :: Ord' -> [[Int]]
states (n, r) = [s | s <- replicateM n [0, 1, 2], and [s !! i == 2 | (i, j) <- r, s !! j /= 0]]

-- | the split order P̂ on 2n events: x⁻ = 2x, x⁺ = 2x+1
splitO :: Ord' -> (Int, [(Int, Int)])
splitO (n, r) = (2 * n, [(2 * x, 2 * x + 1) | x <- [0 .. n - 1]]
                       ++ [(2 * i + a, 2 * j + b) | (i, j) <- r, a <- [0, 1], b <- [0, 1]])

downsetsR :: (Int, [(Int, Int)]) -> [[Int]]
downsetsR (n, r) = [d | d <- subs [0 .. n - 1], and [i `elem` d | (i, j) <- r, j `elem` d]]
  where subs [] = [[]]
        subs (x : xs) = let s = subs xs in map (x :) s ++ s

toDown :: [Int] -> [Int]
toDown s = sort ([2 * x | (x, v) <- zip [0 ..] s, v >= 1] ++ [2 * x + 1 | (x, v) <- zip [0 ..] s, v == 2])

birkhoffBij :: Ord' -> Bool
birkhoffBij o = let im = map toDown (states o)
                in S.size (S.fromList im) == length im && S.fromList im == S.fromList (map sort (downsetsR (splitO o)))

le :: [Int] -> [Int] -> Bool
le s t = and (zipWith (<=) s t)

steps :: Ord' -> [Int] -> [[Int]]
steps (_, r) s =
  [ set x 1 | (x, 0) <- zip [0 ..] s, and [s !! i == 2 | (i, j) <- r, j == x] ]
  ++ [ set x 2 | (x, 1) <- zip [0 ..] s ]
  where set x v = [if y == x then v else w | (y, w) <- zip [0 ..] s]

coversAreSteps :: Ord' -> Bool
coversAreSteps o = all ok sts
  where sts = states o
        ok s = let ups = [t | t <- sts, t /= s, le s t]
                   covs = [t | t <- ups, not (any (\u -> u /= t && le u t) ups)]
               in S.fromList covs == S.fromList (steps o s)

-- labelled series-parallel terms with exactly e events (no Nil), labels {0,1}
termsE :: Int -> [Term]
termsE 1 = [Leaf 0, Leaf 1]
termsE e = [c a b | c <- [Seq, Par], i <- [1 .. e - 1], a <- termsE i, b <- termsE (e - i)]
           ++ [Rule r a | r <- [0, 1], a <- termsE (e - 1)]

type Counted = M.Map [Int] Integer

-- | the counted record by its operations: shuffle, concatenation, appending the root
counted :: Term -> Counted
counted Nil = M.singleton [] 1
counted (Leaf k) = M.singleton [k] 1
counted (Seq a b) = M.fromListWith (+) [(u ++ v, x * y) | (u, x) <- M.toList (counted a), (v, y) <- M.toList (counted b)]
counted (Par a b) = M.fromListWith (+) [(w, x * y) | (u, x) <- M.toList (counted a), (v, y) <- M.toList (counted b), w <- shuffles u v]
counted (Rule r a) = M.mapKeysWith (+) (++ [r]) (counted a)

shuffles :: [a] -> [a] -> [[a]]
shuffles [] v = [v]
shuffles u [] = [u]
shuffles (x : u) (y : v) = map (x :) (shuffles u (y : v)) ++ map (y :) (shuffles (x : u) v)

-- | the Fock image of the keyed record: Σ over linear extensions of the label word
fockKeyed :: Term -> Counted
fockKeyed t = M.fromListWith (+) [(map (ls !!) p, 1) | p <- permutations [0 .. n - 1], linear p]
  where (n, ls, r) = posInfo t
        linear p = let pos = M.fromList (zip p [0 :: Int ..]) in and [pos M.! i < pos M.! j | (i, j) <- r]

birkhoffChecks :: [(String, Bool, String)]
birkhoffChecks =
  [ ( "ζ^{⋆n}(P) = Ω_P(n), the weak order polynomial, n ≤ 4, orders ≤ 5"
    , and [zetaPow m o == fromIntegral (countMaps False o m) | o <- orders, m <- [0 .. 4]], "" )
  , ( "reciprocity Ω_P(−n) = (−1)^|P| ω_P(n), n ≤ 4, orders ≤ 5"
    , and [omegaWeakAt o (negate (fromIntegral m)) == (-1) ^ n * fromIntegral (countMaps True o m) | o@(n, _) <- orders, m <- [1 .. 4]], "" )
  , ( "ζ(S(P)) = Ω_P(−1), orders ≤ 5"
    , and [sum (M.elems (antipodeRec o)) == omegaWeakAt o (-1) | o <- orders], "" )
  , ( "St(P) ≅ J(P̂) by s ↦ {x⁻ : s x ≠ ∘} ∪ {x⁺ : s x = ●}, orders ≤ 5"
    , all birkhoffBij orders, show (length orders) ++ " orders" )
  , ( "covers of St(P) (pointwise order) = machine steps, orders ≤ 5"
    , all coversAreSteps orders, "" )
  , ( "counted record = Fock image of the keyed record, labelled SP orders ≤ 5 events, 2 labels"
    , and [counted t == fockKeyed t | e <- [1 .. 5], t <- termsE e]
    , show (sum [length (termsE e) | e <- [1 .. 5]]) ++ " terms" )
  ]
