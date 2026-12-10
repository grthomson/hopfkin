-- | Δ9 C4: the cointeraction (Δ ⊗ id) δ = m^{1,3} (δ ⊗ δ) Δ at the level of sets, checked on
-- small orders. Δ is the checkpoint coproduct (configurations D: T|D ⊗ T|Dᶜ); δ contracts the
-- classes of an admissible partition ∼ (T/∼ ⊗ T|∼, where T|∼ keeps only the order inside classes).
--   LHS: (∼ admissible on T, D' ∈ Config(T/∼)) ↦ ((T/∼)|D', (T/∼)|D'ᶜ, T|∼)
--   RHS: (D ∈ Config T, ∼₁ adm. on T|D, ∼₂ adm. on T|Dᶜ) ↦ (T|D/∼₁, T|Dᶜ/∼₂, T|D|∼₁ · T|Dᶜ|∼₂)
-- The identity holds at set level iff the two multisets of triples (up to isomorphism) agree.
-- Admissibility, three versions:
--   * subterms: classes are the leaf sets of subterm occurrences of an SP term (A7 report);
--   * modules: classes are modules of the order (every outside element relates alike to all);
--   * convex: classes are connected and convex, and the quotient is again an order (CEFM-style).
-- Standalone: ghc -O2 Cointeract.hs (base and containers only).
module Main (main) where

import Data.List (nub, permutations, sort, (\\))
import qualified Data.Map.Strict as Map
import System.IO (BufferMode (..), hSetBuffering, stdout)

type Ord' = (Int, [(Int, Int)]) -- elements 0..n-1, strict order (transitively closed)

closeR :: Int -> [(Int, Int)] -> [(Int, Int)]
closeR n r0 = go (nub r0)
  where go r = let r' = nub (r ++ [(i, k) | (i, j) <- r, (j', k) <- r, j == j']) in
               if length r' == length r then sort r else go r'

canon :: Ord' -> Ord'
canon (n, r) = (n, minimum [sort [(p !! i, p !! j) | (i, j) <- r] | p <- permutations [0 .. n - 1]])

-- | restriction to a subset (renumbered in increasing order)
restrictO :: Ord' -> [Int] -> Ord'
restrictO (_, r) xs = (length xs, [(ix Map.! i, ix Map.! j) | (i, j) <- r, Map.member i ix, Map.member j ix])
  where ix = Map.fromList (zip (sort xs) [0 ..])

configsO :: Ord' -> [[Int]]
configsO (n, r) = [d | d <- subsetsOf [0 .. n - 1], and [i `elem` d | (i, j) <- r, j `elem` d]]

subsetsOf :: [a] -> [[a]]
subsetsOf [] = [[]]
subsetsOf (x : xs) = let s = subsetsOf xs in map (x :) s ++ s

partitions :: [Int] -> [[[Int]]]
partitions [] = [[]]
partitions (x : xs) = [ (x : b) : rest | b <- subsetsOf xs, rest <- partitions (xs \\ b) ]

-- | quotient by a partition (classes numbered by position), if it is an order
quotient :: Ord' -> [[Int]] -> Maybe Ord'
quotient (_, r) cls =
  let k = length cls
      cl = Map.fromList [(x, c) | (c, b) <- zip [0 ..] cls, x <- b]
      q = closeR k [(cl Map.! i, cl Map.! j) | (i, j) <- r, cl Map.! i /= cl Map.! j]
  in if any (\(i, j) -> i == j) q then Nothing else Just (k, q)

-- | T|∼: the order inside classes only
inside :: Ord' -> [[Int]] -> Ord'
inside (n, r) cls = (n, [(i, j) | (i, j) <- r, any (\b -> i `elem` b && j `elem` b) cls])

-- | admissible partitions of an order (modules / convex versions)
admModules, admConvex :: Ord' -> [[[Int]]]
admModules o@(n, r) = [ p | p <- partitions [0 .. n - 1], all isModule p, quotient o p /= Nothing ]
  where isModule b = and [ ((x, a) `elem` r) == ((x, a') `elem` r) && ((a, x) `elem` r) == ((a', x) `elem` r)
                         | a <- b, a' <- b, x <- [0 .. n - 1] \\ b ]
admConvex o@(n, r) = [ p | p <- partitions [0 .. n - 1], all ok p, quotient o p /= Nothing ]
  where
    ok b = convex b && connected b
    convex b = and [ y `elem` b | x <- b, z <- b, y <- [0 .. n - 1], (x, y) `elem` r, (y, z) `elem` r ]
    connected b = let grow s = let s' = nub (s ++ [y | x <- s, y <- b, (x, y) `elem` r || (y, x) `elem` r]) in
                                 if length s' == length s then s else grow s'
                  in null b || length (grow [head b]) == length b

-- | SP terms over leaves, and their subterm-block partitions
data T = L | S T T | P T T deriving (Eq, Show)

termsN :: Int -> [T]
termsN 1 = [L]
termsN n = [c a b | k <- [1 .. n - 1], a <- termsN k, b <- termsN (n - k), c <- [S, P]]

size :: T -> Int
size L = 1
size (S a b) = size a + size b
size (P a b) = size a + size b

orderT :: T -> Ord'
orderT t = let (n, r) = go t 0 in (n, closeR n r)
  where go L _ = (1, [])
        go (S a b) o = bin True a b o
        go (P a b) o = bin False a b o
        bin s a b o = let (n1, r1) = go a o; (n2, r2) = go b (o + n1) in
          (n1 + n2, r1 ++ r2 ++ [(i, j) | s, i <- [o .. o + n1 - 1], j <- [o + n1 .. o + n1 + n2 - 1]])

-- | partitions of the leaves into subterm occurrences
subtermParts :: T -> [[[Int]]]
subtermParts t = go t 0
  where go u o = [[ [o .. o + size u - 1] ]] ++ case u of
          L -> []
          S a b -> two a b o
          P a b -> two a b o
        two a b o = [pa ++ pb | pa <- go a o, pb <- go b (o + size a)]

-- | restriction of a term to a set of leaves (Nothing if empty)
restrictT :: T -> [Int] -> Maybe T
restrictT t keep = fst (go t 0)
  where go L o = (if o `elem` keep then Just L else Nothing, o + 1)
        go (S a b) o = bin S a b o
        go (P a b) o = bin P a b o
        bin c a b o = let (ra, o1) = go a o; (rb, o2) = go b o1 in
          (case (ra, rb) of (Just x, Just y) -> Just (c x y); (x, Nothing) -> x; (Nothing, y) -> y, o2)

type Triple = (Ord', Ord', Ord')

key :: Triple -> Triple
key (a, b, c) = (canon a, canon b, canon c)

-- | disjoint union of two orders
dunion :: Ord' -> Ord' -> Ord'
dunion (n, r) (m, q) = (n + m, r ++ [(i + n, j + n) | (i, j) <- q])

lhs :: (Ord' -> [[[Int]]]) -> Ord' -> [Triple]
lhs adm o = [ key (restrictO q d', restrictO q (complementO q d'), inside o p)
            | p <- adm o, Just q <- [quotient o p], d' <- configsO q ]

rhs :: (Ord' -> [[[Int]]]) -> Ord' -> [Triple]
rhs adm o@(n, _) = [ key (q1, q2, dunion (inside od p1) (inside oc p2))
                   | d <- configsO o, let od = restrictO o d; oc = restrictO o ([0 .. n - 1] \\ d)
                   , p1 <- adm od, Just q1 <- [quotient od p1], p2 <- adm oc, Just q2 <- [quotient oc p2] ]

complementO :: Ord' -> [Int] -> [Int]
complementO (n, _) d = [0 .. n - 1] \\ d

lhsT, rhsT :: T -> [Triple]
lhsT t = let o = orderT t in
  [ key (restrictO q d', restrictO q (complementO q d'), inside o p)
  | p <- subtermParts t, Just q <- [quotient o p], d' <- configsO q ]
rhsT t = let o@(n, _) = orderT t in
  [ key (q1, q2, dunion (inside (orderT' td) p1) (inside (orderT' tc) p2))
  | d <- configsO o
  , let td = restrictT t d; tc = restrictT t ([0 .. n - 1] \\ d)
  , p1 <- partsM td, Just q1 <- [quotM td p1], p2 <- partsM tc, Just q2 <- [quotM tc p2] ]
  where orderT' = maybe (0, []) orderT
        partsM = maybe [[]] subtermParts
        quotM mt p = quotient (orderT' mt) p

report :: String -> [(String, [Triple], [Triple])] -> IO ()
report name cases = do
  let bad = [(c, length l, length r) | (c, l, r) <- cases, sort l /= sort r]
  putStrLn $ name ++ ": " ++ show (length cases) ++ " orders/terms, identity holds on all: " ++ show (null bad)
  mapM_ (\(c, a, b) -> putStrLn ("  first failure: " ++ c ++ "  (#LHS " ++ show a ++ ", #RHS " ++ show b ++ ")")) (take 1 bad)

main :: IO ()
main = do
  hSetBuffering stdout LineBuffering
  let ords n = nub [canon (n, closeR n r) | t <- termsN n, let (_, r) = orderT t]
      allOrds n = nub [canon (n, r) | r <- subsetsOf [(i, j) | i <- [0 .. n - 1], j <- [0 .. n - 1], i /= j]
                                  , closeR n r == sort r, and [(j, i) `notElem` r | (i, j) <- r]]
  report "subterm blocks (SP terms, <= 4 leaves)"
    [(show t, lhsT t, rhsT t) | n <- [1 .. 4], t <- termsN n]
  report "modules (SP orders, <= 4 elements)"
    [(show o, lhs admModules o, rhs admModules o) | n <- [1 .. 4], o <- ords n]
  report "connected convex classes, order quotient (all orders, <= 5 elements)"
    [(show o, lhs admConvex o, rhs admConvex o) | n <- [1 .. 5], o <- allOrds n]
