-- | Δ11 C: straightening modulo forbidden patterns (hunt M1, S2S8 II(B)).
-- A program is a labelled strict order on events 0..n-1. A pattern is a forbidden induced suborder
-- with its straightening rule P = P[r1] + P[r2] - P[r1,r2] (r1, r2 new relations, transitively
-- closed). Each rule adds comparabilities, so straightening terminates, and since the rules span the
-- kernel K_C of the ext pairing with C = Forb(patterns), the normal form is unique.
--   * @[twoTwo]@: normal forms are interval orders; two programs have the same pointer-ST logs iff
--     their normal forms agree (ker = R_{2+2}), so 'stEquiv' is an ST-equivalence checker;
--   * @[twoTwo, threeOne]@: normal forms are semiorders (FIFO-window logs, hunt G2). Note: this is not
--     the kernel of start/finish logs without pointers (Δ11 B1: same dimension, different subspace).
module Dissect.Straighten
  ( Program (..), Pattern (..), NormalForm
  , program, twoTwo, threeOne, straighten, stEquiv, posets, pstWords, matches
  ) where

import Data.List (permutations)
import qualified Data.List as List
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

-- | events 0..n-1 with labels; the strict order as a transitively closed set of pairs
data Program = Program { labels :: [Int], order :: Set.Set (Int, Int) }
  deriving (Eq, Ord, Show)

-- | a forbidden induced suborder on 0..k-1 and the two relations its rule adds
data Pattern = Pattern { patSize :: Int, patOrder :: [(Int, Int)], patAdd :: ((Int, Int), (Int, Int)) }

-- | a linear combination of programs in normal form
type NormalForm = Map.Map Program Integer

-- | a < b, c < d; rule adds a < d and c < b
twoTwo :: Pattern
twoTwo = Pattern 4 [(0, 1), (2, 3)] ((0, 3), (2, 1))

-- | a < b < c, d; rule adds a < d and d < c
threeOne :: Pattern
threeOne = Pattern 4 [(0, 1), (1, 2), (0, 2)] ((0, 3), (3, 2))

closure :: Int -> Set.Set (Int, Int) -> Set.Set (Int, Int)
closure n r0 = List.foldl' step r0 [0 .. n - 1]
  where step r k = Set.union r (Set.fromList
          [(i, j) | (i, k1) <- Set.toList r, k1 == k, (k2, j) <- Set.toList r, k2 == k])

-- | the canonical program with these labels and generating relations
program :: [Int] -> [(Int, Int)] -> Program
program ls rs = minimum [relabel p | p <- permutations [0 .. n - 1]]
  where
    n = length ls
    r = closure n (Set.fromList rs)
    relabel p = Program (map snd (Map.toAscList (Map.fromList [(p !! i, ls !! i) | i <- [0 .. n - 1]])))
                        (Set.map (\(i, j) -> (p !! i, p !! j)) r)

-- | injective maps of the pattern onto an induced suborder
matches :: Pattern -> Program -> [[Int]]
matches (Pattern k po _) (Program ls o) = filter induced (tuples k [])
  where
    n = length ls
    pset = Set.fromList po
    tuples 0 acc = [reverse acc]
    tuples m acc = concat [tuples (m - 1) (x : acc) | x <- [0 .. n - 1], x `notElem` acc]
    induced t = and [ Set.member (t !! i, t !! j) o == Set.member (i, j) pset
                    | i <- [0 .. k - 1], j <- [0 .. k - 1], i /= j ]

addRels :: Program -> [(Int, Int)] -> Program
addRels (Program ls o) rs = program ls (Set.toList o ++ rs)

-- | **straightening**: the normal form modulo the patterns' rules
straighten :: [Pattern] -> Program -> NormalForm
straighten pats p0 = fst (go p0 Map.empty)
  where
    go p memo = case Map.lookup p memo of
      Just nf -> (nf, memo)
      Nothing -> case [ (t, pat) | pat <- pats, t <- take 1 (matches pat p) ] of
        [] -> let nf = Map.singleton p 1 in (nf, Map.insert p nf memo)
        (t, pat) : _ ->
          let ((a1, b1), (a2, b2)) = patAdd pat
              r1 = (t !! a1, t !! b1)
              r2 = (t !! a2, t !! b2)
              (x, m1) = go (addRels p [r1]) memo
              (y, m2) = go (addRels p [r2]) m1
              (z, m3) = go (addRels p [r1, r2]) m2
              nf = Map.filter (/= 0) (Map.unionsWith (+) [x, y, Map.map negate z])
          in (nf, Map.insert p nf m3)

-- | same pointer-ST logs (S2S8 II(B): ker = R_{2+2})
stEquiv :: Program -> Program -> Bool
stEquiv p q = straighten [twoTwo] p == straighten [twoTwo] q

-- | all programs of size n with one label
posets :: Int -> [Program]
posets n = Set.toList (Set.fromList [program (replicate n 0) rs | rs <- subsets pairs])
  where
    pairs = [(i, j) | i <- [0 .. n - 1], j <- [i + 1 .. n - 1]]
    subsets [] = [[]]
    subsets (x : xs) = let s = subsets xs in s ++ map (x :) s

-- | pointer-ST logs with multiplicity: @Left l@ starts an event labelled l, @Right k@ finishes the
-- k-th active event (in start order)
pstWords :: Program -> Map.Map [Either Int Int] Integer
pstWords (Program ls o) = go Set.empty []
  where
    n = length ls
    go done active
      | Set.size done == n = Map.singleton [] 1
      | otherwise = Map.unionsWith (+) (starts ++ finishes)
      where
        starts = [ Map.mapKeysMonotonic (Left (ls !! x) :) (go done (active ++ [x]))
                 | x <- [0 .. n - 1], not (Set.member x done), x `notElem` active
                 , all (\y -> not (Set.member (y, x) o) || Set.member y done) [0 .. n - 1] ]
        finishes = [ Map.mapKeysMonotonic (Right k :) (go (Set.insert x done) (take k active ++ drop (k + 1) active))
                   | (k, x) <- zip [0 ..] active ]
