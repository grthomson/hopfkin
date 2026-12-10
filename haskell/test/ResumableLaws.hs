{-# LANGUAGE TypeApplications, LambdaCase #-}
-- | Exhaustive checks for 'Dissect.Resumable' and 'Dissect.Refine' (Δ8 6(c)–(d), Δ8b): every term
-- up to a node count. Passing: pomsets, CK forests (par/rule fragment), keyed logs. Failing, as
-- expected: plain logs, step logs, sums (equal folds with different split images).
module ResumableLaws (resumableChecks) where

import Data.List (delete, isPrefixOf, nub, sort, sortOn, (\\))
import Data.Maybe (isNothing)
import Dissect.Resumable
import Dissect.Refine

type Check = (String, Bool, String)

-- | terms up to @n@ nodes: leaves labelled 0, roots 1
ts :: Int -> [Term]
ts n = terms n [0] [1]

noSeq :: Term -> Bool
noSeq = \t -> case t of
  Seq _ _ -> False
  Par a b -> noSeq a && noSeq b
  Rule _ a -> noSeq a
  _ -> True

passes :: String -> Maybe (Term, Term) -> Bool -> Int -> Check
passes n w ok k = (n ++ ": equal folds have equal split images, and the fold theorem", isNothing w && ok,
                   show k ++ " terms")

fails :: String -> Maybe (Term, Term) -> Check
fails n w = (n ++ ": not resumable (fails, as expected)", not (isNothing w),
             maybe "no witness" (\(a, b) -> "same fold: " ++ show a ++ "  vs  " ++ show b) w)

scheds :: [Int -> Int -> Int]
scheds = [\_ _ -> 0, \_ k -> k - 1, \i k -> i `mod` k, \i _ -> 7 * i + 3]

-- | checkpoint after k steps under each scheduler, then resume: always the fold
resumes :: (Resumable m, Eq m) => (Term -> m) -> [Term] -> Bool
resumes f xs = and [resume (checkpoint s k (load t)) == f t | t <- xs, s <- scheds, k <- [0 .. 12]]

-- | the Δ8b pair: (a;a) ∥ (a;a) ∥ (a;a) and (a;a) ∥ ((a∥a);(a∥a))
stepPair :: [Term]
stepPair = [Par ch (Par ch ch), Par ch (Seq (Par a a) (Par a a))]
  where a = Leaf 0
        ch = Seq a a

-- | refinement: nonempty replacements, both directions inverse, counts equal
refines :: (Int -> Term) -> [Term] -> (Bool, Int)
refines s xs = (and (map ok xs), sum [length (cells (subst s t)) | t <- xs])
  where
    ok t = let cs = cells (subst s t); ps = pairs t in
      all (validPair s t . coarsen s t) cs && all (\c -> refine (coarsen s t c) == c) cs
        && all (\p -> coarsen s t (refine p) == p) ps && length cs == length ps
    pairs t = let (_, labs, _) = posInfo t in
      [(o, bs) | o <- cells t, bs <- sequence [[b | b <- cells (s l), cls b == x] | (l, x) <- zip labs o]]

resumableChecks :: [Check]
resumableChecks =
  [ passes "pomsets, terms ≤ 6 nodes" (factors @Pom (ts 6)) (foldSplit @Pom (ts 4) (ts 4)) (length (ts 6))
  , let fr = filter noSeq (ts 7) in
    passes "CK forests (the demo's fold), par/rule terms ≤ 7 nodes" (factors @Forest fr)
      (foldSplit @Forest (filter noSeq (ts 5)) (filter noSeq (ts 5))) (length fr)
  , let kt = nub (map keyed (ts 6)) in
    passes "keyed interleaving logs, keyed terms ≤ 6 nodes" (factors @KLogs kt)
      (foldSplit @KLogs (nub (map keyed (ts 5))) (nub (map keyed (ts 5)))) (length kt)
  , fails "plain interleaving logs" (factors @Logs (ts 5))
  , fails "step logs, the Δ8b pair (a;a)∥(a;a)∥(a;a) vs (a;a)∥((a∥a);(a∥a)), 6 actions" (factors @StepLogs stepPair)
  , ( "step logs: no witness among terms ≤ 6 nodes (the Δ8b pair has 6 actions, 12 nodes)"
    , isNothing (factors @StepLogs (ts 6)), show (length (ts 6)) ++ " terms" )
  , fails "sums of labels" (factors @Sums (terms 3 [1, 2, 3, 4] []))
  , ( "checkpoint/resume = fold: pomsets, terms ≤ 5 nodes, 4 schedulers, 0..12 steps"
    , resumes (fold @Pom) (ts 5), "" )
  , ( "checkpoint/resume = fold, and read . show = id on checkpoints: CK forests"
    , resumes (fold @Forest) (ts 5)
      && and [read (show c) == c | t <- ts 5, k <- [0 .. 6], let c = checkpoint (\_ _ -> 0) k (load t) :: VT Forest]
    , "" )
  , let (ok, n) = refines (\l -> if l == 0 then Par (Leaf 0) (Leaf 0) else Seq (Leaf 0) (Leaf 0)) (ts 4) in
    ("refine/coarsen inverse, terms ≤ 4 nodes, a ↦ a∥a, root ↦ a;a", ok, show n ++ " cells")
  , let s :: Int -> Term
        s l = if l == 0 then Leaf 0 else Nil
        t = Rule 1 (Leaf 0) in
    ( "empty replacement breaks it (fails, as expected): #Cell(a;∅) vs #pairs", length (cells (subst s t)) == 3
        && length [() | o <- cells t, all (\(l, x) -> any ((== x) . cls) (cells (s l))) (zip [0, 1] o)] == 1
    , "3 vs 1" )
  , ( "machine runs evaluate positions in exactly the linear extensions (Δ8 1(b)), terms ≤ 6 nodes"
    , all runsAreLinExts (ts 6), show (length (ts 6)) ++ " terms" )
  , ( "every move rebuilds one root-to-node path, cost ≤ height + 1 (Δ9 C6), terms ≤ 6 nodes"
    , and [onePath s | t <- ts 6, s <- reachable (load t)], show (sum [length (reachable (load t :: VT U)) | t <- ts 6]) ++ " states" )
  ]

-- | a value-free interpretation, to watch the machine's moves
data U = U deriving (Eq, Show)
instance Resumable U where
  unit = U; leaf _ = U; seqM _ _ = U; parM _ _ = U; rootM _ _ = U; split _ _ _ = True

-- | leaves and roots relabelled by their position (the 'posInfo' order)
byPos :: Term -> Term
byPos t0 = fst (go t0 0)
  where
    go Nil o = (Nil, o)
    go (Leaf _) o = (Leaf o, o + 1)
    go (Seq a b) o = let (a', o1) = go a o; (b', o2) = go b o1 in (Seq a' b', o2)
    go (Par a b) o = let (a', o1) = go a o; (b', o2) = go b o1 in (Par a' b', o2)
    go (Rule _ a) o = let (a', o1) = go a o in (Rule o1 a', o1 + 1)

-- | positions not yet evaluated
pend :: VT U -> [Int]
pend = \case
  V _ -> []; VLeaf k -> [k]; VSeq a b -> pend a ++ pend b; VPar a b -> pend a ++ pend b
  VRule r a -> pend a ++ [r]

-- | the order in which positions are evaluated, over all complete runs (every scheduler)
evalOrders :: VT U -> [[Int]]
evalOrders s = case moves s of
  [] -> [[]]
  ss -> concat [map ((pend s \\ pend s') ++) (evalOrders s') | s' <- ss]

linExts :: Int -> [(Int, Int)] -> [[Int]]
linExts n r = go [0 .. n - 1]
  where go [] = [[]]
        go xs = [x : rest | x <- xs, null [y | (y, z) <- r, z == x, y `elem` xs], rest <- go (delete x xs)]

-- | Δ9 A2 for Δ8 1(b): the value machine's runs evaluate positions exactly in the linear
-- extensions of the position order (the cell machine's interleaving runs)
runsAreLinExts :: Term -> Bool
runsAreLinExts t = let (n, _, r) = posInfo t in
  sort (nub (evalOrders (load (byPos t)))) == sort (linExts n r)

-- | addresses (child indices from the root) of the nodes a move rebuilt
changed :: VT U -> VT U -> [[Int]]
changed s s' | s == s' = []
changed (VSeq a b) (VSeq a' b') = [] : map (0 :) (changed a a') ++ map (1 :) (changed b b')
changed (VPar a b) (VPar a' b') = [] : map (0 :) (changed a a') ++ map (1 :) (changed b b')
changed (VRule _ a) (VRule _ a') = [] : map (0 :) (changed a a')
changed _ _ = [[]]

height :: VT U -> Int
height = \case
  VSeq a b -> 1 + max (height a) (height b); VPar a b -> 1 + max (height a) (height b)
  VRule _ a -> 1 + height a; _ -> 0

reachable :: VT U -> [VT U]
reachable s = s : concatMap reachable (moves s)

-- | Δ9 C6: every move rebuilds one root-to-node path, so it costs at most the height + 1
onePath :: VT U -> Bool
onePath s = and [ and (zipWith isPrefixOf ps (drop 1 ps)) && map length ps == [0 .. length ps - 1]
                    && length ps <= height s + 1
                | s' <- moves s, let ps = sortOn length (changed s s') ]
