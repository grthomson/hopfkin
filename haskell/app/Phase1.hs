-- | Phase 1 checks for the forbidden-pattern revision: minimal completions, trace kernels,
-- the coproduct chain rule, generalised resumability, order reversal, state squares and the
-- status polynomial. Brute force over unlabelled orders with at most 6 events.
module Main (main) where

import Control.Monad (replicateM)
import Data.List (nub, sort, permutations, subsequences, (\\))
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import Dissect.Hopf (Ord', ordersOf, restrictO, delta, downsets, sq, par)

type Rel = [(Int, Int)]

closure :: Rel -> Rel
closure r0 = go (nub r0)
  where go r = let r' = nub (r ++ [(i, k) | (i, j) <- r, (j', k) <- r, j == j'])
               in if length r' == length r then sort r else go r'

acyclic :: Rel -> Bool
acyclic = all (uncurry (/=))

canonical :: Int -> Rel -> Ord'
canonical n r = restrictO (n, r) [0 .. n - 1]

-- patterns with fixed vertex names
p11, p21, p22, pN :: Ord'
p11 = (2, [])
p21 = (3, [(0, 1)])
p22 = (4, [(0, 1), (2, 3)])
pN = (4, [(0, 1), (2, 1), (2, 3)])
pn1 :: Int -> Ord'
pn1 n = (n + 1, [(i, j) | i <- [0 .. n - 1], j <- [i + 1 .. n - 1]])

-- | minimal proper extensions of a pattern, as the sets of added pairs
completions :: Ord' -> [Rel]
completions (k, f) = [c | c <- cands, not (any (\d -> d /= c && all (`elem` c) d) cands)]
  where cands = nub [sort (cl \\ f) | i <- [0 .. k - 1], j <- [0 .. k - 1], i /= j
                    , (i, j) `notElem` f, let cl = closure ((i, j) : f), acyclic cl]

incompConnected :: Ord' -> Bool
incompConnected (k, f) = length (go [0] [0]) == k
  where inc i j = i /= j && (i, j) `notElem` f && (j, i) `notElem` f
        go [] seen = seen
        go (x : xs) seen = let nw = [y | y <- [0 .. k - 1], inc x y, y `notElem` seen]
                           in go (xs ++ nw) (seen ++ nw)

copies :: Ord' -> Ord' -> [[Int]]
copies (k, f) (n, r) = [g | g <- inj k [0 .. n - 1], ok g]
  where inj 0 _ = [[]]
        inj m xs = [x : g | x <- xs, g <- inj (m - 1) (xs \\ [x])]
        ok g = and [((i, j) `elem` f) == ((g !! i, g !! j) `elem` r)
                   | i <- [0 .. k - 1], j <- [0 .. k - 1], i /= j]

freeOf :: [Ord'] -> Ord' -> Bool
freeOf fam p = all (\f -> null (copies f p)) fam

-- | inclusion–exclusion over the minimal completions of one copy
resolution :: Ord' -> Ord' -> [Int] -> M.Map Ord' Rational
resolution f (n, r) g = M.filter (/= 0) $ M.fromListWith (+)
  [ (canonical n cl, (-1) ^ length sub)
  | sub <- subsequences (completions f)
  , let cl = closure (r ++ [(g !! i, g !! j) | (i, j) <- concat sub]), acyclic cl ]

extC :: Ord' -> Ord' -> Integer
extC (n, rp) (m, rq)
  | n /= m || length rp > length rq = 0
  | otherwise = go 0 M.empty
  where qs = S.fromList rq
        go x f | x == n = 1
               | otherwise = sum [ go (x + 1) (M.insert x v f) | v <- [0 .. n - 1], v `notElem` M.elems f
                                 , and [S.member (f M.! i, v) qs | (i, j) <- rp, j == x, i < x]
                                 , and [S.member (v, f M.! j) qs | (i, j) <- rp, i == x, j < x] ]

rank :: [M.Map Int Rational] -> Int
rank = go M.empty
  where go piv [] = M.size piv
        go piv (v : vs) = let w = reduce piv v in
          if M.null w then go piv vs
          else let (p, c) = M.findMin w in go (M.insert p (M.map (/ c) w) piv) vs
        reduce piv v = case [(p, c) | (p, c) <- M.toList v, M.member p piv] of
          [] -> v
          ((p, c) : _) -> reduce piv (M.filter (/= 0) (M.unionWith (+) v (M.map (* negate c) (piv M.! p))))

-- states: 0 not started, 1 running, 2 terminated
statesR :: Int -> Rel -> [[Int]]
statesR n r = [s | s <- replicateM n [0, 1, 2], and [s !! j == 0 || s !! i == 2 | (i, j) <- r]]

type Poly = M.Map (Int, Int, Int) Integer
gpoly :: Ord' -> Poly
gpoly (n, r) = M.fromListWith (+) [((c 2 s, c 1 s, c 0 s), 1) | s <- statesR n r]
  where c v = length . filter (== v)
pmul :: Poly -> Poly -> Poly
pmul a b = M.filter (/= 0) $ M.fromListWith (+)
  [((i + i', j + j', k + k'), x * y) | ((i, j, k), x) <- M.toList a, ((i', j', k'), y) <- M.toList b]
padd :: [Poly] -> Poly
padd = M.filter (/= 0) . M.unionsWith (+)
mono :: Int -> Int -> Int -> Integer -> Poly
mono i j k c = M.singleton (i, j, k) c

-- composition P ∘ (Q_e)
compO :: Ord' -> [Ord'] -> Ord'
compO (_, rp) qs = (last offs, inner ++ outer)
  where offs = scanl (+) 0 (map fst qs)
        inner = [(o + i, o + j) | ((_, rq), o) <- zip qs offs, (i, j) <- rq]
        outer = [(offs !! e + i, offs !! e' + j) | (e, e') <- rp
                , i <- [0 .. fst (qs !! e) - 1], j <- [0 .. fst (qs !! e') - 1]]

chainRuleRHS :: Ord' -> [Ord'] -> M.Map (Ord', Ord') Rational
chainRuleRHS p@(k, rp) qs = M.fromListWith (+)
  [ ((restrictO c l, restrictO c rt), 1)
  | s <- statesR k rp
  , ds <- mapM (\e -> if s !! e == 1 then [Just d | d <- downsets (qs !! e), not (null d), length d < fst (qs !! e)]
                      else [Nothing]) [0 .. k - 1]
  , let blk e = [offs !! e + i | i <- [0 .. fst (qs !! e) - 1]]
  , let l = concat [ if s !! e == 2 then blk e else maybe [] (map (offs !! e +)) (ds !! e) | e <- [0 .. k - 1]]
  , let rt = [x | x <- [0 .. fst c - 1], x `notElem` l] ]
  where c = compO p qs
        offs = scanl (+) 0 (map fst qs)

-- keyed terms over arbitrary outer orders
data T = Lf | Nd Ord' [T]
evts :: T -> Int -> ([Int], Rel, Int)
evts Lf k = ([k], [], k + 1)
evts (Nd (_, rp) ts) k0 = (concat kss, concat rss ++ [(x, y) | (e, e') <- rp, x <- kss !! e, y <- kss !! e'], kEnd)
  where (kss, rss, kEnd) = foldl (\(a, b, k) t -> let (x, y, k') = evts t k in (a ++ [x], b ++ [y], k')) ([], [], k0) ts

linexts :: [Int] -> Rel -> S.Set [Int]
linexts ks r = S.fromList [w | w <- permutations ks, ok w]
  where ok w = and [pos x < pos y | (x, y) <- r, x `elem` ks, y `elem` ks]
          where pos z = length (takeWhile (/= z) w)

splDirect :: T -> S.Set (S.Set [Int], S.Set [Int])
splDirect t = S.fromList [ (linexts d r, linexts (ks \\ d) r) | d <- subsequences ks
                         , and [x `elem` d | (x, y) <- r, y `elem` d] ]
  where (ks, r, _) = evts t 0

-- the outer operation on values: words merging one word per block, respecting the outer order
opP :: Rel -> [(Int, S.Set [Int])] -> S.Set [Int]
opP rp vals = S.unions [ linexts (concat ws) (concatMap chainR ws ++ cross ws) | ws <- mapM (S.toList . snd) vals ]
  where chainR w = zip w (drop 1 w)
        cross ws = [(x, y) | ((e, _), w) <- zip vals ws, ((e', _), w') <- zip vals ws, (e, e') `elem` rp, x <- w, y <- w']

splitLaw :: T -> Int -> (S.Set (S.Set [Int], S.Set [Int]), S.Set [Int], Int)
splitLaw Lf k = (S.fromList [(S.singleton [k], S.singleton []), (S.singleton [], S.singleton [k])], S.singleton [k], k + 1)
splitLaw (Nd (n, rp) ts) k0 = (S.fromList res, val, kEnd)
  where (subs, kEnd) = foldl (\(a, k) t -> let (s, v, k') = splitLaw t k in (a ++ [(s, v)], k')) ([], k0) ts
        val = opP rp [(e, snd (subs !! e)) | e <- [0 .. n - 1]]
        one = S.singleton []
        res = [ (opP rp lv, opP rp rv)
              | s <- statesR n rp
              , pcs <- mapM (\e -> if s !! e == 1 then [Just x | x@(d, p) <- S.toList (fst (subs !! e)), d /= one, p /= one]
                                   else [Nothing]) [0 .. n - 1]
              , let lv = [(e, v) | e <- [0 .. n - 1], v <- case (s !! e, pcs !! e) of
                                     (2, _) -> [snd (subs !! e)]; (1, Just (d, _)) -> [d]; _ -> []]
              , let rv = [(e, v) | e <- [0 .. n - 1], v <- case (s !! e, pcs !! e) of
                                     (0, _) -> [snd (subs !! e)]; (1, Just (_, p)) -> [p]; _ -> []] ]

termsUpTo :: Int -> [T]
termsUpTo m = concatMap ts [1 .. m]
  where ts 1 = [Lf]
        ts s = [ Nd p cs | k <- [2 .. min 4 s], p <- ordersOf k, cs <- parts k s ]
        parts 0 0 = [[]]
        parts 0 _ = []
        parts k s = [ t : rest | a <- [1 .. s - k + 1], t <- ts a, rest <- parts (k - 1) (s - a) ]

opO :: Ord' -> Ord'
opO (n, r) = (n, [(j, i) | (i, j) <- r])

report :: String -> Bool -> IO ()
report name ok = putStrLn ((if ok then "OK   " else "FAIL ") ++ name)

main :: IO ()
main = do
  let hs = M.fromList [(n, ordersOf n) | n <- [0 .. 6]]
  -- V1 completions
  putStrLn "== V1 minimal completions"
  mapM_ (\(nm, f) -> putStrLn (nm ++ ": " ++ show (completions f) ++ "  incomp-connected=" ++ show (incompConnected f)))
    ([("1+1", p11), ("2+1", p21), ("2+2", p22), ("N", pN)] ++ [(show n ++ "+1", pn1 n) | n <- [3 .. 5]])
  putStrLn ("V=[x];([y]||[z]) incomp-connected=" ++ show (incompConnected (3, [(0, 1), (0, 2)]))
            ++ ", [x] and [y]||[z] V-free, their ; contains V: "
            ++ show (not (freeOf [(3, [(0, 1), (0, 2)])] (sq (1, []) (2, [])))))
  let fams = [("1+1", [p11]), ("2+1", [p21]), ("2+2", [p22]), ("3+1", [pn1 3]), ("N", [pN]), ("2+2,3+1", [p22, pn1 3])]
      extM = M.fromList [((a, b), fromIntegral (extC a b) :: Rational) | n <- [0 .. 6], a <- hs M.! n, b <- hs M.! n]
  mapM_ (\(nm, fam) -> do
    let free n = filter (freeOf fam) (hs M.! n)
        closedSq = and [freeOf fam (sq a b) | n <- [1 .. 5], m <- [1 .. 6 - n], a <- free n, b <- free m]
        closedRes = and [freeOf fam (restrictO a (delete' x [0 .. n - 1])) | n <- [1 .. 6], a <- free n, x <- [0 .. n - 1]]
        delete' x = filter (/= x)
        row n = do
          let fr = free n
              idx = M.fromList (zip (hs M.! n) [0 :: Int ..])
              res = S.toList . S.fromList $
                    [ v | p <- hs M.! n, not (freeOf fam p), f <- fam, g <- copies f p, let v = resolution f p g ]
              inK = and [ sum [c * extM M.! (o, q) | (o, c) <- M.toList v] == 0 | v <- res, q <- fr ]
              rk = rank [M.mapKeys (idx M.!) v | v <- res]
          return (length fr, inK, rk == length (hs M.! n) - length fr)
    rows <- mapM row [0 .. 6]
    putStrLn ("== " ++ nm ++ ": dims " ++ show [d | (d, _, _) <- rows]
              ++ "  res in K: " ++ show (and [a | (_, a, _) <- rows])
              ++ "  span K: " ++ show (and [b | (_, _, b) <- rows])
              ++ "  closed ; " ++ show closedSq ++ "  closed restr " ++ show closedRes)) fams
  -- V2 coproduct chain rule
  let blocksFor k t = [ qs | sizes <- mapM (const [1 .. t]) [1 .. k], sum sizes <= t, qs <- mapM ordersOf sizes ]
      v2 = [ delta (canonical (fst c) (snd c)) == chainRuleRHS p qs
           | k <- [1 .. 3], p <- ordersOf k, qs <- blocksFor k 6, let c = compO p qs ]
  report ("V2 coproduct chain rule, |P|<=3, blocks total <=6 (" ++ show (length v2) ++ " cases)") (and v2)
  let small = [o | n <- [0 .. 5], o <- hs M.! n]
      tensPar a b = M.fromListWith (+) [((par x z, par y w), c * d) | ((x, y), c) <- M.toList a, ((z, w), d) <- M.toList b]
      tensSq a b = M.fromListWith (+) [((sq x z, sq y w), c * d) | ((x, y), c) <- M.toList a, ((z, w), d) <- M.toList b]
      clean = M.filter (/= 0)
      e0 = (0, []) :: Ord'
      pr = [(a, b) | a <- small, b <- small, fst a + fst b <= 5]
  report "V2 instance: Delta multiplicative for ||" (and [delta (par a b) == clean (tensPar (delta a) (delta b)) | (a, b) <- pr])
  report "V2 instance: Prop 5.4 (infinitesimal law)"
    (and [ delta (sq a b) == clean (M.unionsWith (+) [tensSq (M.singleton (a, e0) 1) (delta b), tensSq (delta a) (M.singleton (e0, b) 1), M.singleton (a, b) (-1)])
         | (a, b) <- pr, fst a > 0, fst b > 0 ])
  report "V2 instance: cocycle" (and [ delta (sq a (1, [])) == clean (M.unionWith (+) (M.singleton (sq a (1, []), e0) 1)
                                         (M.fromListWith (+) [((x, sq y (1, [])), c) | ((x, y), c) <- M.toList (delta a)])) | a <- small, fst a <= 4])
  -- V3 generalised resumability (keyed records)
  let ts = termsUpTo 5
      v3 = [ let (sl, _, _) = splitLaw t 0 in sl == splDirect t | t <- ts ]
      hasN = length [() | t <- ts, usesN t]
      usesN (Nd p cs) = p == canonical 4 (snd pN) || any usesN cs
      usesN Lf = False
  report ("V3 keyed record obeys the general split law (" ++ show (length ts) ++ " terms, " ++ show hasN ++ " using N)") (and v3)
  -- V4 order reversal
  let phi = map (2 -)
      v4 = and [ S.fromList (map phi (statesR n r)) == S.fromList (statesR n (snd (opO o)))
                 && (n == 0 || phi [if null [() | (_, j) <- snd (opO o), j == x] then 1 else 0 | x <- [0 .. n - 1]]
                     == [if null [() | (i, _) <- r, i == x] then 1 else 2 | x <- [0 .. n - 1]])
               | o@(n, r) <- small ]
  report "V4 reversal bijection and division(P^op) |-> last step(P)" v4
  -- V5 state squares
  mapM_ (\(nm, f) -> do
    let [r1, r2] = completions f
        cases = [ ok | n <- [2 .. 6], p@(_, r) <- hs M.! n, g <- copies f p
                , let tr = map (\(i, j) -> (g !! i, g !! j))
                      c1 = closure (r ++ tr r1); c2 = closure (r ++ tr r2); c12 = closure (r ++ tr r1 ++ tr r2)
                      st = S.fromList . statesR n
                      s12 = if acyclic c12 then st c12 else S.empty
                      ok = st r == S.union (st c1) (st c2) && S.intersection (st c1) (st c2) == s12 ]
    report ("V5 state square " ++ nm ++ " (" ++ show (length (filter id cases)) ++ "/" ++ show (length cases) ++ " copies)") (and cases))
    ([("1+1", p11), ("2+1", p21), ("2+2", p22)] ++ [(show n ++ "+1", pn1 n) | n <- [2 .. 4]])
  let res21 = [ resolution p21 p g | n <- [3 .. 6], p <- hs M.! n, g <- copies p21 p ]
      gv v = padd [M.map (* round c) (gpoly o) | (o, c) <- M.toList v]
  report "V5 status polynomial vanishes on 2+1 resolutions (n<=6)" (all (M.null . gv) res21)
  let ex = M.fromList [(par (2, [(0, 1)]) (1, []), 1), ((3, [(0, 2), (1, 2)]), -1), ((3, [(0, 1), (0, 2)]), -1), ((3, [(0, 1), (0, 2), (1, 2)]), -1 * (-1))]
  putStrLn ("     example C2||[x] - Lambda - V + C3 state counts: " ++ show [ (length (statesR (fst o) (snd o)), c) | (o, c) <- M.toList ex ])
  let convFix o = padd [ M.map (* round m) (pmul (mono (fst a) 0 0 1) (padd [ M.map (* round m') (if null (snd c') then mono 0 (fst c') (fst d) 1 else M.empty) | ((c', d), m') <- M.toList (delta b) ]))
                       | ((a, b), m) <- M.toList (delta o) ]
  report "V5 G_P = (zeta_t * eps_delta^r * zeta_u)(P), |St| at t=r=u=1 (n<=5)" (and [convFix o == gpoly o | o <- small])
  report "V5 G_{P||Q} = G_P G_Q" (and [gpoly (par a b) == pmul (gpoly a) (gpoly b) | (a, b) <- pr])
  report "V5 G_{P;Q} = G_P u^|Q| + t^|P| G_Q - t^|P| u^|Q|"
    (and [ gpoly (sq a b) == padd [pmul (gpoly a) (mono 0 0 (fst b) 1), pmul (mono (fst a) 0 0 1) (gpoly b), mono (fst a) 0 (fst b) (-1)] | (a, b) <- pr ])
  -- V6: weak (Féray) vs strict P-partition kernels on posets
  let weakVec (n, r) = M.fromListWith (+) [ (map (\i -> length (filter (== i) f)) [1 .. k], 1 :: Integer)
                                          | k <- [1 .. n], f <- replicateM n [1 .. k], all (`elem` f) [1 .. k]
                                          , and [f !! i <= f !! j | (i, j) <- r] ]
      wk = M.fromList [(o, weakVec o) | n <- [1 .. 6], o <- hs M.! n]
      weakZero v = M.null (M.filter (/= 0) (M.unionsWith (+) [M.map ((* round c) . fromIntegral) (wk M.! o) | (o, c) <- M.toList v, fst o > 0] :: M.Map [Int] Integer))
      res21' = [ resolution p21 p g | n <- [3 .. 6], p <- hs M.! n, g <- copies p21 p ]
      weakRank n = rank [ M.fromList [ (i, fromIntegral c) | (i, c) <- zip [0 :: Int ..] [ M.findWithDefault 0 a (wk M.! o) | a <- comps n ] ] | o <- hs M.! n ]
      comps 0 = [[]]
      comps n = [ a : rest | a <- [1 .. n], rest <- comps (n - a) ]
  report "V6 2+1 resolutions in the weak kernel (n<=6)" (all weakZero res21')
  putStrLn ("     rank of weak map, n=1..6: " ++ show (map weakRank [1 .. 6]) ++ " (2^(n-1) gives equal kernels)")
