-- | The space H of finite orders (up to isomorphism) with ∥, the time coproduct Δ (down-set
-- splits), the grouping coproduct δ (connected classes, acyclic quotient), its module part δ_mod,
-- and the antipode (recursive, and by groupings). Orders are canonical (n, relations) pairs.
-- Exact over Rational; brute force, meant for orders with at most 6 events.
module Dissect.Hopf
  ( Ord', Vec, Ten, empty, point, chain, par, parAll, sq, restrictO, ordersOf, components
  , connected, isChainProduct, chainLengths, autCount, downsets, delta, groupings, isModule
  , groupingParts, allModular, showQ
  , deltaG, deltaMod, antipodeRec, antipodeG, vec, vadd, vscale, vpar, tsum, tmap, tflip
  , coint, showO, showV, showT
  ) where

import Data.List (nub, permutations, sort, sortOn, (\\), intercalate)
import qualified Data.Map.Strict as M
import Data.Ratio (denominator, numerator)

type Ord' = (Int, [(Int, Int)])
type Vec = M.Map Ord' Rational
type Ten = M.Map (Ord', Ord') Rational

closeR :: [(Int, Int)] -> [(Int, Int)]
closeR r0 = go (nub r0)
  where go r = let r' = nub (r ++ [(i, k) | (i, j) <- r, (j', k) <- r, j == j'])
               in if length r' == length r then sort r else go r'

canon :: Ord' -> Ord'
canon (n, r) = (n, minimum [sort [(p !! i, p !! j) | (i, j) <- r] | p <- permutations [0 .. n - 1]])

empty, point :: Ord'
empty = (0, [])
point = (1, [])

chain :: Int -> Ord'
chain k = canon (k, [(i, j) | i <- [0 .. k - 1], j <- [i + 1 .. k - 1]])

par, sq :: Ord' -> Ord' -> Ord'
par (n, r) (m, s) = canon (n + m, r ++ [(i + n, j + n) | (i, j) <- s])
sq (n, r) (m, s) = canon (n + m, r ++ [(i + n, j + n) | (i, j) <- s]
                                   ++ [(i, n + j) | i <- [0 .. n - 1], j <- [0 .. m - 1]])

parAll :: [Ord'] -> Ord'
parAll = foldr par empty

restrictO :: Ord' -> [Int] -> Ord'
restrictO (_, r) xs = canon (length xs, [(ix M.! i, ix M.! j) | (i, j) <- r, M.member i ix, M.member j ix])
  where ix = M.fromList (zip (sort xs) [0 ..])

-- | all orders with n events, up to isomorphism (1, 1, 2, 5, 16, 63, 318)
ordersOf :: Int -> [Ord']
ordersOf 0 = [empty]
ordersOf n = nub . sort $
  [ canon (n, r ++ [(d, k) | d <- ds] ++ [(k, u) | u <- us])
  | (_, r) <- ordersOf (n - 1), let k = n - 1, let xs = [0 .. k - 1]
  , ds <- subsetsOf xs, and [i `elem` ds | (i, j) <- r, j `elem` ds]
  , us <- subsetsOf (xs \\ ds), and [j `elem` us | (i, j) <- r, i `elem` us]
  , and [(d, u) `elem` r | d <- ds, u <- us] ]

subsetsOf :: [a] -> [[a]]
subsetsOf [] = [[]]
subsetsOf (x : xs) = let s = subsetsOf xs in map (x :) s ++ s

partitions :: [Int] -> [[[Int]]]
partitions [] = [[]]
partitions (x : xs) = [(x : b) : rest | b <- subsetsOf xs, rest <- partitions (xs \\ b)]

-- | connected components of the comparability graph
components :: Ord' -> [[Int]]
components (n, r) = go [0 .. n - 1]
  where go [] = []
        go (x : xs) = let c = grow [x] in sort c : go (xs \\ c)
        grow c = let c' = nub (c ++ [j | (i, j) <- r, i `elem` c] ++ [i | (i, j) <- r, j `elem` c])
                 in if length c' == length c then c else grow c'

connected :: Ord' -> Bool
connected o@(n, _) = n > 0 && length (components o) == 1

chainLengths :: Ord' -> Maybe [Int]
chainLengths o = mapM len (components o)
  where len c = let p = restrictO o c in if p == chain (fst p) then Just (fst p) else Nothing

isChainProduct :: Ord' -> Bool
isChainProduct = maybe False (const True) . chainLengths

autCount :: Ord' -> Int
autCount (n, r) = length [() | p <- permutations [0 .. n - 1], sort [(p !! i, p !! j) | (i, j) <- r] == r]

downsets :: Ord' -> [[Int]]
downsets (n, r) = [d | d <- subsetsOf [0 .. n - 1], and [i `elem` d | (i, j) <- r, j `elem` d]]

-- | Δ(P) = Σ_{D down-set} P|_D ⊗ P|_{Dᶜ}
delta :: Ord' -> Ten
delta o@(n, _) = M.fromListWith (+) [((restrictO o d, restrictO o ([0 .. n - 1] \\ d)), 1) | d <- downsets o]

isModule :: Ord' -> [Int] -> Bool
isModule (n, r) b = and [ ((x, a) `elem` r) == ((x, a') `elem` r) && ((a, x) `elem` r) == ((a', x) `elem` r)
                        | a <- b, a' <- b, x <- [0 .. n - 1] \\ b ]

-- | the partitions that are groupings (connected classes, acyclic quotient), with the quotient
-- relation on class indices
groupingParts :: Ord' -> [([[Int]], [(Int, Int)])]
groupingParts (n, r) =
  [ (p, q)
  | p <- partitions [0 .. n - 1], all conn p
  , let cl = M.fromList [(x, c) | (c, b) <- zip [0 :: Int ..] p, x <- b]
  , let q = closeR [(cl M.! i, cl M.! j) | (i, j) <- r, cl M.! i /= cl M.! j]
  , all (uncurry (/=)) q ]
  where conn b = length b == 1 || length (components (rawRestrict b)) == 1
        rawRestrict b = let ix = M.fromList (zip b [0 ..])
                        in (length b, [(ix M.! i, ix M.! j) | (i, j) <- r, M.member i ix, M.member j ix])

-- | groupings: (classes, P/∼, P|∼)
groupings :: Ord' -> [([[Int]], Ord', Ord')]
groupings o = [(p, canon (length p, q), parAll (map (restrictO o) p)) | (p, q) <- groupingParts o]

-- | every grouping of P has all its classes modules
allModular :: Ord' -> Bool
allModular o = all (all (isModule o) . fst) (groupingParts o)

deltaG, deltaMod :: Ord' -> Ten
deltaG o = M.fromListWith (+) [((q, b), 1) | (_, q, b) <- groupings o]
deltaMod o = M.fromListWith (+) [((q, b), 1) | (p, q, b) <- groupings o, all (isModule o) p]

-- vectors and tensors
vec :: [(Ord', Rational)] -> Vec
vec = M.filter (/= 0) . M.fromListWith (+)

vadd :: Vec -> Vec -> Vec
vadd a b = M.filter (/= 0) (M.unionWith (+) a b)

vscale :: Rational -> Vec -> Vec
vscale c = M.filter (/= 0) . M.map (c *)

vpar :: Vec -> Vec -> Vec
vpar a b = vec [(par p q, x * y) | (p, x) <- M.toList a, (q, y) <- M.toList b]

tsum :: Ord k => [(k, Rational)] -> M.Map k Rational
tsum = M.filter (/= 0) . M.fromListWith (+)

tmap :: (Ord' -> Ord' -> Ten) -> Ten -> Ten
tmap f t = tsum [(k, c * d) | ((a, b), c) <- M.toList t, (k, d) <- M.toList (f a b)]

tflip :: Ten -> Ten
tflip t = tsum [((b, a), c) | ((a, b), c) <- M.toList t]

-- | the recursive antipode of (H, ∥, Δ): S(∅) = ∅, S(P) = −Σ_{D ≠ E_P} S(P|_D) ∥ P|_{Dᶜ}
antipodeRec :: Ord' -> Vec
antipodeRec o | o == empty = vec [(empty, 1)]
antipodeRec o = vscale (-1) (foldr vadd M.empty
  [ vscale c (vpar (antipodeRec a) (vec [(b, 1)])) | ((a, b), c) <- M.toList (delta o), a /= o ])

-- | the antipode by groupings: S(P) = Σ_∼ (−1)^{|P/∼|} P|_∼
antipodeG :: Ord' -> Vec
antipodeG o = vec [(b, (-1) ^ length p) | (p, _, b) <- groupings o]

-- | both sides of the cointeraction, as triples
coint :: Ord' -> (M.Map (Ord', Ord', Ord') Rational, M.Map (Ord', Ord', Ord') Rational)
coint o = (lhs, rhs)
  where lhs = tsum [((a, b, r), c * d) | ((q, r), c) <- M.toList (deltaG o), ((a, b), d) <- M.toList (delta q)]
        rhs = tsum [((p, r', par q p'), c * d * e)
                   | ((a, b), c) <- M.toList (delta o), ((p, q), d) <- M.toList (deltaG a)
                   , ((r', p'), e) <- M.toList (deltaG b)]

-- printing
showO :: Ord' -> String
showO o
  | o == empty = "∅"
  | Just ls <- chainLengths o = intercalate "∥" (map one (sortOn negate ls))
  | o == canon (3, [(0, 1), (0, 2)]) = "V"
  | o == canon (3, [(0, 2), (1, 2)]) = "Λ"
  | otherwise = show o
  where one 1 = "[x]"
        one k = "C" ++ show k

showV :: Vec -> String
showV v = intercalate " + " [coef c ++ showO p | (p, c) <- M.toList v]

showT :: Ten -> String
showT t = intercalate " + " [coef c ++ showO a ++ "⊗" ++ showO b | ((a, b), c) <- M.toList t]

coef :: Rational -> String
coef 1 = ""
coef (-1) = "-"
coef c = showQ c ++ " "

showQ :: Rational -> String
showQ c | denominator c == 1 = show (numerator c)
        | otherwise = show (numerator c) ++ "/" ++ show (denominator c)
