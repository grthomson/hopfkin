{-# LANGUAGE RankNTypes, ConstraintKinds, KindSignatures #-}
-- | Δ12 B and C (exact evaluation of dynamic execution). From haskell/:
--   ghc -O2 -isrc -outputdir dist-explore -o dist-explore/dynamic explore/Dynamic.hs
--   dynamic b N | c1 N | c2 N | c4 | c5 ROOT        (c1 also prints C3)
-- B  minimal copies of Build Systems à la Carte's Task, Tasks, Store; a parallel scheduler over
--    cells (static deps from 'dependencies'; dynamic deps found by a restarting scheduler and
--    recorded as order changes); crash with tasks in flight, resume from the replayed log, and
--    check BSalC Definition 3.1 on every completion from every reachable state.
-- C1 crash-and-resume per log format on one-label posets: does the log determine the crashed
--    state up to automorphism? C3 bits per event (log2 #logs / n) and runs per log.
-- C2 migration: for P up to iso and all labelled P′: Cell P′ = Reach P′ (A2), A1, and how often
--    an admissible change still needs a change marker (naive replay of some history fails).
-- C4 straighten [twoTwo] timing. C5 this repo's import graph as a build.
module Main (main) where

import Control.Monad (foldM, forM_)
import Data.Functor.Const (Const (..))
import Data.Functor.Identity (Identity (..))
import Data.Kind (Constraint, Type)
import Data.List (delete, foldl', isSuffixOf, permutations, subsequences)
import qualified Data.Map.Lazy as ML
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import GHC.IO.Encoding (setLocaleEncoding, utf8)
import System.CPUTime (getCPUTime)
import System.Directory (doesDirectoryExist, listDirectory)
import System.Environment (getArgs)
import Text.Printf (printf)
import Dissect.Straighten (Program (..), posets, program, straighten, twoTwo)

data St = Pe | Ac | Do deriving (Eq, Ord, Show)
type Cell = M.Map Int St
type Pre = M.Map Int [Int]          -- strict predecessors of each event
type Rel = S.Set (Int, Int)

preOf :: Int -> Rel -> Pre
preOf n r = M.fromList [(x, [y | (y, x') <- S.toList r, x' == x]) | x <- [0 .. n - 1]]

allPe :: Int -> Cell
allPe n = M.fromList [(x, Pe) | x <- [0 .. n - 1]]

isCell :: Pre -> Cell -> Bool
isCell pre c = and [c M.! y == Do | (x, ys) <- M.toList pre, c M.! x /= Pe, y <- ys]

enabled :: Pre -> Cell -> Int -> Bool
enabled pre c x = c M.! x == Pe && all ((== Do) . (c M.!)) (pre M.! x)

allCells :: Int -> Pre -> [Cell]
allCells n pre = filter (isCell pre) [M.fromList (zip [0 ..] l) | l <- mapM (const [Pe, Ac, Do]) [1 .. n]]

reachFrom :: Pre -> Cell -> S.Set Cell
reachFrom pre c0 = go S.empty [c0]
  where go seen [] = seen
        go seen (c : cs)
          | S.member c seen = go seen cs
          | otherwise = go (S.insert c seen) ([M.insert x Ac c | x <- M.keys c, enabled pre c x]
                                              ++ [M.insert x Do c | (x, Ac) <- M.toList c] ++ cs)

-- | all labelled strict orders on n points
orders :: Int -> [Rel]
orders n = filter ok (map S.fromList (subsequences [(i, j) | i <- [0 .. n - 1], j <- [0 .. n - 1], i /= j]))
  where ok r = let l = S.toList r in and [S.member (i, k) r | (i, j) <- l, (j', k) <- l, j == j']

auts :: Int -> Rel -> [[Int]]
auts n r = [p | p <- permutations [0 .. n - 1], S.map (\(i, j) -> (p !! i, p !! j)) r == r]

canon :: [[Int]] -> Cell -> Cell
canon as c = minimum [M.fromList [(p !! i, v) | (i, v) <- M.toList c] | p <- as]

lcg :: Int -> Int
lcg s = (s * 1103515245 + 12345) `mod` 2147483648

------------------------------------------------------------------------------------------------
-- B. Build systems à la carte (Mokhov, Mitchell, Peyton Jones), minimal copies

newtype Task (c :: (Type -> Type) -> Constraint) k v = Task { run :: forall f. c f => (k -> f v) -> f v }
type Tasks c k v = k -> Maybe (Task c k v)
newtype Store k v = Store (M.Map k v)

getValue :: Ord k => k -> Store k v -> v
getValue k (Store m) = m M.! k

dependencies :: Task Applicative k v -> [k]
dependencies t = getConst (run t (\k -> Const [k]))

compute :: Ord k => Task Monad k v -> Store k v -> v
compute t s = runIdentity (run t (\k -> Identity (getValue k s)))

monadic :: Tasks Applicative k v -> Tasks Monad k v
monadic ts k = fmap (\t -> Task (\fetch -> run t fetch)) (ts k)

-- | BSalC Definition 3.1 with every key a target: inputs keep their values, every other key k
-- satisfies getValue k result == compute (task k) result
correct :: (Ord k, Eq v) => Tasks Monad k v -> [k] -> Store k v -> Store k v -> Bool
correct tasks ks s0 s = and [maybe (getValue k s == getValue k s0) (\t -> getValue k s == compute t s) (tasks k) | k <- ks]

-- keys: events 0..n-1; the input of event x is key -(x+1)
inp :: Int -> Int
inp x = -(x + 1)

mix :: Int -> [Int] -> Int
mix x vs = (x * 7919 + sum (zipWith (*) [3, 5 ..] vs)) `mod` 100003

staticTasks :: Pre -> Tasks Applicative Int Int
staticTasks pre x = (\ys -> Task (\fetch -> mix x <$> traverse fetch (inp x : ys))) <$> M.lookup x pre

-- | dependencies chosen by fetched values (a subset of the static ones, so acyclic)
dynTasks :: Pre -> Tasks Monad Int Int
dynTasks pre x = (\ys -> Task (\fetch -> do
    v0 <- fetch (inp x)
    foldM (\acc y -> if odd (acc + y) then (\v -> mix x [acc, v]) <$> fetch y else pure (acc + 1)) v0 ys)) <$> M.lookup x pre

data Ev = Start Int | Finish Int | Change Int Int deriving (Eq, Ord, Show)
data Policy = Static | Eager | Dynamic deriving (Eq, Show)

-- | scheduler state: cell, known dependencies, results in flight, store, keyed log (reversed)
data BS = BS { cellB :: Cell, depB :: Pre, flight :: M.Map Int Int, storeB :: M.Map Int Int, logB :: [Ev] }

-- | one scheduler step with at most k tasks in flight. Static: start when known deps are done.
-- Eager (control): start when deps are merely started. Dynamic (restarting): run the task; a fetch
-- of an unfinished key aborts it and records the discovered dependency as an order change (the
-- task is pending, so the change is admissible, A2).
bsteps :: Int -> Policy -> Tasks Monad Int Int -> BS -> [BS]
bsteps k pol tasks s =
  [startB x | M.size (flight s) < k, (x, Pe) <- M.toList c, all ok (depB s M.! x)] ++ map finishB (M.keys (flight s))
  where
    c = cellB s
    ok y = if pol == Eager then c M.! y /= Pe else c M.! y == Do
    startB x = case maybe (error "no task") (\t -> run t fetch) (tasks x) of
      Right v -> s { cellB = M.insert x Ac c, flight = M.insert x v (flight s), logB = Start x : logB s }
      Left y -> s { depB = M.adjust (y :) x (depB s), logB = Change y x : logB s }
    fetch y = if pol /= Dynamic || y < 0 || c M.! y == Do then Right (storeB s M.! y) else Left y
    finishB x = s { cellB = M.insert x Do c, storeB = M.insert x (flight s M.! x) (storeB s)
                  , flight = M.delete x (flight s), logB = Finish x : logB s }

replay :: Pre -> Int -> [Ev] -> (Pre, Cell)
replay dep0 n = foldl' f (dep0, allPe n)
  where f (d, c) (Start x) = (d, M.insert x Ac c)
        f (d, c) (Finish x) = (d, M.insert x Do c)
        f (d, c) (Change y x) = (M.adjust (y :) x d, c)

-- | crash: in-flight results are lost; their tasks go back to pending
checkpoint :: BS -> BS
checkpoint s = s { cellB = M.map (\v -> if v == Ac then Pe else v) (cellB s), flight = M.empty }

reachB :: (BS -> [BS]) -> BS -> [BS]
reachB nxt s0 = go S.empty [s0]
  where key s = (cellB s, depB s, flight s, storeB s)
        go _ [] = []
        go seen (s : ss) | S.member (key s) seen = go seen ss
                         | otherwise = s : go (S.insert (key s) seen) (nxt s ++ ss)

partB :: Int -> IO ()
partB nmax = forM_ [1 .. nmax] $ \n -> forM_ [Static, Eager, Dynamic] $ \pol -> do
  let rows = [ checkB n pol (preOf n (order p)) ins
             | p <- posets n, ins <- [[10 + x | x <- [0 .. n - 1]], [11 + 2 * x | x <- [0 .. n - 1]]] ]
      tot f = sum (map f rows)
  printf "n=%d %-7s graphs×inputs %d  reachable states %d  completions %d  Def 3.1 failures %d  invariant failures %d\n"
    n (show pol) (length rows) (tot (\(a, _, _, _) -> a)) (tot (\(_, b, _, _) -> b)) (tot (\(_, _, f, _) -> f)) (tot (\(_, _, _, i) -> i))

checkB :: Int -> Policy -> Pre -> [Int] -> (Int, Int, Int, Int)
checkB n pol preR ins = (length states, length fins, length (filter not fins), length (filter not (map inv states)))
  where
    tasksA = staticTasks preR
    tasks = if pol == Dynamic then dynTasks preR else monadic tasksA
    dep0 | pol == Dynamic = M.map (const []) preR
         | otherwise = M.fromList [(x, filter (>= 0) (maybe [] dependencies (tasksA x))) | x <- [0 .. n - 1]]
    store0 = M.fromList ([(inp x, i) | (x, i) <- zip [0 ..] ins] ++ [(x, 999) | x <- [0 .. n - 1]])
    nxt = bsteps n pol tasks
    states = reachB nxt (BS (allPe n) dep0 M.empty store0 [])
    -- the replayed log gives the order and cell (A4); the state is a cell of its order
    inv s = isCell (depB s) (cellB s) && replay dep0 n (reverse (logB s)) == (depB s, cellB s)
    fins = [ correct tasks (M.keys store0) (Store store0) (Store (storeB f))
           | s <- states, let (d, c) = replay dep0 n (reverse (logB s))
           , f <- reachB nxt (checkpoint s { depB = d, cellB = c }), all (== Do) (M.elems (cellB f)) ]

------------------------------------------------------------------------------------------------
-- C1, C3. Log formats. A format is a labelled transition system on (cell, active in start order).
-- One label: the log records activity types, not keys. Interleaving and step formats are
-- configuration-level (events atomic), so in-flight work is lost and only the done set is resumed.

type MS = (Cell, [Int])

formats :: Int -> Pre -> [(String, MS -> [([Int], MS)])]
formats n pre =
  [ ("interleaving", \(c, _) -> [([0], (M.insert x Do c, [])) | x <- en c])
  , ("step", \(c, _) -> [([length a], (foldr (\x -> M.insert x Do) c a, [])) | a <- drop 1 (subsequences (en c))])
  , ("start/finish", sf (const [0]) (\_ _ -> [1]))
  , ("pointer-ST", sf (const [0]) (\i _ -> [1, i]))
  , ("keyed pointer-ST", sf (\x -> [0, x]) (\_ x -> [1, x])) ]
  where
    en c = [x | x <- [0 .. n - 1], enabled pre c x]
    sf ls lf (c, act) = [(ls x, (M.insert x Ac c, act ++ [x])) | x <- en c]
                        ++ [(lf i x, (M.insert x Do c, delete x act)) | (i, x) <- zip [0 ..] act]

-- | (first log reaching two non-isomorphic states, complete runs, distinct complete logs)
explore :: [[Int]] -> (MS -> [([Int], MS)]) -> Int -> (Maybe ([[Int]], [Cell]), Integer, Int)
explore as tr n = go (M.singleton ([], (allPe n, [])) 1) Nothing 0 0
  where
    go layer wit runs logs
      | M.null layer = (wit, runs, logs)
      | otherwise = go layer' wit' (runs + sum (map snd fin)) (logs + S.size (S.fromList (map fst fin)))
      where
        fin = [(l, m) | ((l, s), m) <- M.toList layer, null (tr s)]
        byLog = M.fromListWith S.union [(l, S.singleton (canon as c)) | ((l, (c, _)), _) <- M.toList layer]
        amb = [(reverse l, S.toList cs) | (l, cs) <- M.toList byLog, S.size cs > 1]
        wit' = maybe (case amb of { w : _ -> Just w; [] -> Nothing }) Just wit
        layer' = M.fromListWith (+) [((a : l, s'), m) | ((l, s), m) <- M.toList layer, (a, s') <- tr s]

partC1 :: Int -> IO ()
partC1 nmax = forM_ [1 .. nmax] $ \n -> do
  let ps = map order (posets n)
      rows = [[explore (auts n r) tr n | (_, tr) <- formats n (preOf n r)] | r <- ps]
  forM_ (zip [0 ..] (map fst (formats 0 M.empty))) $ \(i, nm) -> do
    let col = [(r, row !! i) | (r, row) <- zip ps rows]
        fails = [(r, w) | (r, (Just w, _, _)) <- col]
        bits = [logBase 2 (fromIntegral l) / fromIntegral n | (_, (_, _, l)) <- col] :: [Double]
        rpl = [fromIntegral ru / fromIntegral l | (_, (_, ru, l)) <- col] :: [Double]
        mean xs = sum xs / fromIntegral (length xs)
    printf "n=%d %-16s fails %3d/%-3d bits/event %.3f  runs/log mean %8.2f max %8.1f\n"
      n (nm :: String) (length fails) (length ps) (mean bits) (mean rpl) (maximum rpl)
    case fails of
      (r, (l, cs)) : _ -> printf "      first witness: P=%s log=%s states=%s\n" (show (S.toList r)) (show l) (show (map M.elems cs))
      [] -> pure ()
  let failSet i = [j | (j, row) <- zip [0 :: Int ..] rows, (Just _, _, _) <- [row !! i]]
  printf "  same failing posets for the four unkeyed formats: %s\n" (show (all ((== failSet 0) . failSet) [1, 2, 3]))

------------------------------------------------------------------------------------------------
-- C2. Migration

partC2 :: Int -> IO ()
partC2 n = do
  let os = orders n
      info = [(r, S.fromList (allCells n pre), reachFrom pre (allPe n)) | r <- os, let pre = preOf n r]
  printf "n=%d: %d labelled orders; A2 (Cell P' = Reach P') failures %d\n" n (length os) (length [() | (_, cs, rc) <- info, cs /= rc])
  let rows = concat [pairStats n r info | r <- map order (posets n)]
      tot f = sum (map f rows)
  printf "  pairs (P up to iso, P' labelled) %d; A1 failures %d; pairs safe for all cells %d\n"
    (length rows) (tot (\(_, _, _, a, _) -> a)) (tot (\(_, _, s, _, _) -> s))
  printf "  (P,P',c): %d, admissible %d; admissible but some history to c fails naive replay (needs a marker): %s\n"
    (tot (\(t, _, _, _, _) -> t)) (tot (\(_, a, _, _, _) -> a)) (if n <= 4 then show (tot (\(_, _, _, _, m) -> m)) else "not computed")

pairStats :: Int -> Rel -> [(Rel, S.Set Cell, S.Set Cell)] -> [(Int, Int, Int, Int, Int)]
pairStats n r info = map per info
  where
    cs = allCells n (preOf n r)
    fwd = ML.fromList [(c, reachFrom (preOf n r) c) | c <- cs]
    per (r', cs', _) =
      let adm = filter (`S.member` cs') cs
          safe = length adm == length cs
          bad = filter (not . (`S.member` cs')) cs
          mk = if n <= 4 then length [c | c <- adm, any (\c0 -> S.member c (fwd ML.! c0)) bad] else 0
      in (length cs, length adm, fromEnum safe, fromEnum (safe /= S.isSubsetOf r' r), mk)

------------------------------------------------------------------------------------------------
-- C4. Checker timing

partC4 :: IO ()
partC4 = do
  forM_ [4, 5, 6] $ \n -> timeIt ("all posets n=" ++ show n) (posets n)
  forM_ [6, 7] $ \n -> timeIt ("random sample n=" ++ show n) (sample n 50)
  where
    sample n k = take k [program (replicate n 0) (rels n s) | s <- iterate (lcg . lcg) 7]
    rels n s = [e | (e, b) <- zip [(i, j) | i <- [0 .. n - 1], j <- [i + 1 .. n - 1]] (bits s), b]
    bits s = [(t `div` 65536) `mod` 3 == 0 | t <- tail (iterate lcg s)]
    timeIt :: String -> [Program] -> IO ()
    timeIt nm ps = do
      sum (map (S.size . order) ps) `seq` pure ()
      t0 <- getCPUTime
      let sizes = [M.size (straighten [twoTwo] p) | p <- ps]
      sum sizes `seq` pure ()
      t1 <- getCPUTime
      let secs = fromIntegral (t1 - t0) / 1e12 :: Double
      printf "%-22s posets %4d  total %8.2fs  per poset %8.4fs  max normal-form terms %d\n"
        nm (length ps) secs (secs / fromIntegral (length ps)) (maximum sizes)

------------------------------------------------------------------------------------------------
-- C5. This repo's Lean import graph as a build (4 workers, sampled crashes)

importGraph :: FilePath -> IO (M.Map String [String])
importGraph root = do
  fs <- leanFiles (root ++ "/Hopfkin")
  let mods = ("Hopfkin", root ++ "/Hopfkin.lean")
             : [("Hopfkin." ++ map (\ch -> if ch == '/' then '.' else ch) (take (length rel - 5) rel), f)
               | f <- fs, let rel = drop (length root + 9) f]
      names = S.fromList (map fst mods)
  es <- mapM (\(m, f) -> do
          s <- readFile f
          let is = [w | l <- lines s, "import" : ws <- [words l], w <- ws, S.member w names]
          length s `seq` pure (m, is)) mods
  pure (M.fromList es)
  where
    leanFiles d = do
      xs <- listDirectory d
      concat <$> mapM (\x -> do
        let p = d ++ "/" ++ x
        isD <- doesDirectoryExist p
        if isD then leanFiles p else pure [p | ".lean" `isSuffixOf` x]) xs

-- | event index → strict predecessors (transitive)
closurePre :: M.Map String [String] -> M.Map String Int -> Pre
closurePre g ix = M.fromList [(ix M.! m, map (ix M.!) (S.toList d)) | (m, d) <- M.toList downs]
  where downs = ML.map (\is -> S.unions [S.insert i (downs ML.! i) | i <- is]) g

randomRun :: (BS -> [BS]) -> Int -> Int -> BS -> (BS, Int)
randomRun nxt steps seed s
  | steps == 0 || null os = (s, seed)
  | otherwise = randomRun nxt (steps - 1) seed' (os !! (seed' `mod` length os))
  where os = nxt s
        seed' = lcg seed

partC5 :: FilePath -> IO ()
partC5 root = do
  g <- importGraph root
  let names = M.keys g
      n = length names
      ix = M.fromList (zip names [0 ..])
      pre = closurePre g ix
      k = 4
      store0 m = M.fromList ([(inp x, 10 + x) | x <- [0 .. m - 1]] ++ [(x, 999) | x <- [0 .. m - 1]])
      tasks = monadic (staticTasks pre)
      nxt = bsteps k Static tasks
      lb = fromIntegral (ceiling (logBase 2 (fromIntegral n) :: Double) :: Int) :: Double
      pb = 2 :: Double
      -- migration: among direct imports whose removal changes the order, drop the one whose importer
      -- has the most modules above it (so it is often already built at the crash); add a module on top
      above m = length [() | ds <- M.elems pre, (ix M.! m) `elem` ds]
      (_, mx, my) = maximum [ (above m, m, i) | (m, is) <- M.toList g, i <- is
                            , let g' = M.adjust (delete i) m g, (ix M.! i) `notElem` (closurePre g' ix M.! (ix M.! m)) ]
      top = drop (n - 2) names
      new = "Hopfkin.~New"
      g2 = M.insert new top (M.adjust (delete my) mx g)
      pre2 = closurePre g2 (M.insert new n ix)
      tasks2 = monadic (staticTasks pre2)
      x0 = ix M.! mx
      up2 = x0 : [w | (w, ds) <- M.toList pre2, x0 `elem` ds]
      start = BS (allPe n) pre M.empty (store0 n) []
      rows = [ row s seed' | i <- [1 .. 100 :: Int]
             , let seed = lcg (1000 + i), let t = 1 + seed `mod` (2 * n - 1)
             , let (s, seed') = randomRun nxt t seed start ]
      row s seed =
        let lg = reverse (logB s)
            isF e = case e of { Finish _ -> True; _ -> False }
            nl = length lg
            nf = length (filter isF lg)
            batches = length [() | (a, b) <- zip lg (drop 1 lg ++ [Start 0]), isF a, not (isF b)]
            act = length [() | Ac <- M.elems (cellB s)]
            (fin, _) = randomRun nxt maxBound seed (checkpoint s)
            ok1 = correct tasks (M.keys (store0 n)) (Store (store0 n)) (Store (storeB fin))
            c2 = M.insert n Pe (cellB s)
            adm = isCell pre2 c2
            disc = all (\m -> cellB s M.! (ix M.! m) == Do) top
            inval = cellB s M.! x0 /= Pe
            cRes = foldr (\w -> M.insert w Pe) (M.map (\v -> if v == Ac then Pe else v) c2) up2
            st2 = M.union (storeB s) (store0 (n + 1))
            (fin2, _) = randomRun (bsteps k Static tasks2) maxBound seed (BS cRes pre2 M.empty st2 [])
            ok2 = isCell pre2 cRes && correct tasks2 (M.keys st2) (Store (store0 (n + 1))) (Store (storeB fin2))
            b x = if x then 1 else 0
        in [act, nl, nf, batches, b ok1, b adm, b disc, b inval, b ok2] :: [Int]
      cnt i = sum (map (!! i) rows)
      avg f = sum (map f rows) / fromIntegral (length rows) :: Double
      fl r i = fromIntegral (r !! i) :: Double
  printf "modules %d, dependencies (transitive) %d, workers %d, crashes %d\n" n (sum (map length (M.elems pre))) k (length rows)
  printf "  in flight at crash (re-run under interleaving/step logs; reattachable with start events): mean %.2f\n" (avg (`fl` 0))
  printf "  log bits per crash, mean: keyed/named start-finish %.0f, pointer-ST %.0f, interleaving %.0f, step %.0f\n"
    (avg (\r -> fl r 1 * (1 + lb))) (avg (\r -> (fl r 1 - fl r 2) * (1 + lb) + fl r 2 * (1 + pb)))
    (avg (\r -> fl r 2 * lb)) (avg (\r -> fl r 2 * lb + fl r 3 * 3))
  printf "  resumed build correct (BSalC Def 3.1): %d/%d\n" (cnt 4) (length rows)
  printf "  migration: drop import %s -> %s; add %s importing %s\n" mx my new (show top)
  printf "    admissible at the crashed cell %d/%d; discovery (its imports done) %d; %s started, so rebuilt with its up-set: %d\n"
    (cnt 5) (length rows) (cnt 6) mx (cnt 7)
  printf "    continued build under the new order correct (Def 3.1): %d/%d\n" (cnt 8) (length rows)

------------------------------------------------------------------------------------------------
-- Paper figures F1 (W's states by number running) and F4 (the square on W), as TikZ

figures :: FilePath -> IO ()
figures dir = do
  let chainSt = [(Pe, Pe), (Ac, Pe), (Do, Pe), (Do, Ac), (Do, Do)]
      g v = case v of { Pe -> "\\stN"; Ac -> "\\stR"; Do -> "\\stT" }
      glyph (u, v) = g u ++ g v
      cellAt i j = let ((a, b), (c, d)) = (chainSt !! i, chainSt !! j) in M.fromList (zip [0 ..] [a, b, c, d])
      w = [(0, 1), (2, 3)]
      ok r = isCell (preOf 4 (S.fromList r))
      pt i j = "(" ++ show j ++ "," ++ show (negate i) ++ ")"
      grid style = unlines $
        ["\\begin{tikzpicture}[x=1.15cm,y=1.15cm]"]
        ++ ["\\draw[stepedge] " ++ pt i j ++ " -- " ++ pt (i + 1) j ++ ";" | i <- [0 .. 3], j <- [0 .. 4 :: Int]]
        ++ ["\\draw[stepedge] " ++ pt i j ++ " -- " ++ pt i (j + 1) ++ ";" | i <- [0 .. 4], j <- [0 .. 3 :: Int]]
        ++ ["\\node[st," ++ style (cellAt i j) ++ "] at " ++ pt i j ++ " {};" | i <- [0 .. 4], j <- [0 .. 4]]
        ++ ["\\node[anchor=east] at (-0.4," ++ show (negate i) ++ ") {" ++ glyph (chainSt !! i) ++ "};" | i <- [0 .. 4 :: Int]]
        ++ ["\\node[anchor=south] at (" ++ show j ++ ",0.35) {" ++ glyph (chainSt !! j) ++ "};" | j <- [0 .. 4 :: Int]]
        ++ ["\\node at (-1.45,-2) {$a\\,b$};", "\\node at (2,0.95) {$c\\,d$};", "\\end{tikzpicture}"]
      byRun c = case length [() | Ac <- M.elems c] of { 0 -> "cut"; 1 -> "diss"; _ -> "two" }
      bySide c = case (ok ((0, 3) : w) c, ok ((2, 1) : w) c) of
        (True, True) -> "both"; (True, False) -> "sideA"; (False, True) -> "sideB"; _ -> "neither"
      cells = [cellAt i j | i <- [0 .. 4], j <- [0 .. 4]]
      count f v = length (filter ((== v) . f) cells)
  writeFile (dir ++ "/F1-states.tex") (grid byRun)
  writeFile (dir ++ "/F4-square.tex") (grid bySide)
  printf "states of W %d; F1: cut %d, diss %d, two %d; F4: A only %d, B only %d, both %d, neither %d\n"
    (length (filter (ok w) cells)) (count byRun "cut") (count byRun "diss") (count byRun "two")
    (count bySide "sideA") (count bySide "sideB") (count bySide "both") (count bySide "neither")

main :: IO ()
main = do
  setLocaleEncoding utf8
  args <- getArgs
  case args of
    ["b", n] -> partB (read n)
    ["c1", n] -> partC1 (read n)
    ["c2", n] -> partC2 (read n)
    ["c4"] -> partC4
    ["c5", root] -> partC5 root
    ["figs", dir] -> figures dir
    _ -> putStrLn "usage: dynamic b N | c1 N | c2 N | c4 | c5 ROOT"
