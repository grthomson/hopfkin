{-# LANGUAGE TypeOperators, FlexibleContexts, FlexibleInstances, UndecidableInstances,
             ScopedTypeVariables, TypeApplications, AllowAmbiguousTypes #-}
{-# OPTIONS_GHC -Wno-orphans -Wno-x-partial -Wno-simplifiable-class-constraints #-}
-- | Exhaustive checks of the Lean laws at small sizes (LeanCheck enumerations; no random
-- testing). For each family the structural enumeration (built from the family equations
-- alone) is compared with the labellings satisfying the Lean predicate: the map to labellings
-- is injective, its image is exactly the valid labellings, and @from@ inverts @to@ (and
-- rejects everything else). Then the specialisations (`cellConfig`, `cellDiss`, plug), the
-- faces and undo, the machine (A4, frozen holes), the diagonal, and the folds.
module Main (main) where

import Control.Monad (unless)
import Data.Foldable (toList)
import Data.List (findIndex)
import Data.Maybe (isJust, isNothing, fromJust)
import Data.Void (Void)
import qualified Data.Set as Set
import GHC.Generics
import System.Exit (exitFailure)
import System.IO (hSetEncoding, stdout, utf8)
import Test.LeanCheck
import Dissect
import ResumableLaws (resumableChecks)
import StraightenLaws (straightenChecks)
import RecursiveLaws (recursiveChecks)
import EndpointLaws (endpointChecks)
import OrderOracle (refinementChecks)
import HopfLaws (hopfChecks)
import BirkhoffLaws (birkhoffChecks)

---------------------------------------------------------------------------------------------
-- LeanCheck enumerations of labellings and trees

instance Listable x => Listable (Par1 x) where tiers = cons1 Par1
instance Listable (U1 x) where tiers = cons0 U1
instance Listable c => Listable (K1 i c x) where tiers = cons1 K1
instance (Listable (f x), Listable (g x)) => Listable ((f :+: g) x) where
  tiers = cons1 L1 \/ cons1 R1
instance (Listable (f x), Listable (g x)) => Listable ((f :*: g) x) where tiers = cons2 (:*:)
instance (Listable (f x), Listable (g x)) => Listable ((f :||: g) x) where tiers = cons2 (:||:)
instance Listable (f (g x)) => Listable ((f :.: g) x) where tiers = cons1 Comp1
instance (Listable d, Listable a, Listable p) => Listable (Prog d a p) where
  tiers = cons1 Done \/ cons1 Act \/ cons1 Pend
instance Listable (f (Mu f)) => Listable (Mu f) where tiers = cons1 In

---------------------------------------------------------------------------------------------
-- test functors

type ParII = Par1 :||: Par1
type SeqII = Par1 :*: Par1
type T1 = ParII :*: Par1
type T2 = (T1 :||: T1) :*: Par1
type T3 = (T2 :||: T2) :*: Par1
type T1s = SeqII :*: Par1
type T2s = (T1s :*: T1s) :*: Par1
type T3s = (T2s :*: T2s) :*: Par1
type Mix = SeqII :||: Par1
type SumF = K1 () Bool :+: ParII
type MaybeSeq = U1 :+: SeqII
type SumS = K1 () Bool :+: SeqII
type CompF = ParII :.: SeqII
type CompT = T1 :.: ParII
type BadComp = Par1 :.: (U1 :+: Par1)

type Lab f x = f (Prog x x x)
type L f = Lab f ()

u :: [()]
u = [()]

bs :: [Bool]
bs = [False, True]

---------------------------------------------------------------------------------------------
-- reporting

data Result = Result String Bool String

report :: [Result] -> IO ()
report rs = do
  hSetEncoding stdout utf8
  mapM_ (\(Result n ok msg) -> putStrLn ((if ok then "OK    " else "FAIL  ") ++ n ++ "  " ++ msg)) rs
  let bad = [n | Result n False _ <- rs]
  putStrLn (show (length rs - length bad) ++ "/" ++ show (length rs) ++ " checks passed")
  unless (null bad) exitFailure

claim :: String -> Bool -> Result
claim n b = Result n b ""

count :: String -> Int -> Int -> Result
count n expected got = Result n (expected == got) ("expected " ++ show expected ++ ", got " ++ show got)

-- | a family against its predicate, over all labellings @alls@
fam :: Ord l => String -> [l] -> [y] -> (y -> l) -> (l -> Maybe y) -> (l -> Bool) -> Result
fam name alls ys to from pr =
  let labs = map to ys
      inj = Set.size (Set.fromList labs) == length labs
      img = Set.fromList labs == Set.fromList (filter pr alls)
      rt = all (\l -> isJust (from l) == pr l && maybe True ((== l) . to) (from l)) alls
  in Result name (inj && img && rt)
       (show (length ys) ++ "/" ++ show (length alls)
        ++ (if inj then "" else " NOT-INJECTIVE") ++ (if img then "" else " WRONG-IMAGE")
        ++ (if rt then "" else " ROUNDTRIP"))

noAct, oneAct :: Foldable f => f (Prog d a p) -> Bool
noAct = not . any isAct
oneAct l = length (filter isAct (toList l)) == 1

-- | the eight cell/config families of one functor, payloads from @xs@; the labellings are
-- LeanCheck's (complete, finite) enumeration, cross-checked against 'fill'
families :: forall f x. (CellE f, CfgE f, Ord x, Listable x, Ord (Lab f x), Listable (Lab f x))
         => String -> [x] -> [Result]
families n xs =
  [ claim (n ++ " LeanCheck enumeration = fill")
      (length alls == length (fill @f (progs xs xs xs)) && Set.fromList alls == Set.fromList (fill (progs xs xs xs)))
  , f "Cell" (enumC @f xs xs xs) toC fromC isCell
  , f "CellND" (enumND @f xs xs xs) toND fromND (\l -> isCell l && nd l)
  , f "CellNP" (enumNP @f xs xs xs) toNP fromNP (\l -> isCell l && np l)
  , f "CellMid" (enumMid @f xs xs xs) toMid fromMid (\l -> isCell l && nd l && np l)
  , f "Config" (enumF @f xs xs) toF fromF cfg
  , f "ConfigNE" (enumNE @f xs xs) toNE fromNE (\l -> cfg l && any isDone l)
  , f "ConfigND" (enumFND @f xs xs) toFND fromFND (\l -> cfg l && any isPend l)
  , f "ConfigMid" (enumFMid @f xs xs) toFMid fromFMid (\l -> cfg l && any isDone l && any isPend l) ]
  where
    alls = list :: [Lab f x]
    f :: String -> [y] -> (y -> Lab f x) -> (Lab f x -> Maybe y) -> (Lab f x -> Bool) -> Result
    f m = fam (n ++ " " ++ m) alls
    nd l = isNothing (allDone l)
    np l = isNothing (allPend l)
    cfg l = isCell l && noAct l

dis :: forall f x. (DisE f, Ord (Lab f x), Listable (Lab f x)) => String -> [x] -> Result
dis n xs = fam (n ++ " Diss") list (enumD @f xs xs xs) toD fromD (\l -> isCell l && oneAct l)

-- | `cellConfig`, `cellDiss`, and plug = terminate at the focus (Bool payloads)
spec :: forall f. (CellE f, CfgE f, DisE f, Eq (Lab f Bool), Eq (f (Prog Bool Void Bool)))
     => String -> Result
spec n = claim (n ++ " cellConfig, cellDiss, plug = δ¹ at the focus") (c1 && c2 && c3)
  where
    cfgs = enumF @f bs bs
    voidCells = enumC @f bs ([] :: [Void]) bs
    cells = enumC @f bs bs bs
    dss = enumD @f bs bs bs
    c1 = length cfgs == length voidCells && all (\x -> toC (cfgToCel x) == toF x) cfgs
         && all (\c -> toF (celToCfg c) == toC c) voidCells
    c2 = all (\x -> toC (disToCel x) == toD x) dss
         && all (\c -> isJust (celToDis c) == oneAct (toC c) && maybe True ((== toC c) . toD) (celToDis c)) cells
    c3 = and [ toF (plug x d) == toC (fromJust (terminate i d (disToCel x)))
             | x <- dss, let i = fromJust (findIndex isAct (toList (toD x))), d <- bs ]

-- | the moves are the face updates; start/unstart and terminate/undo are inverse
faces :: forall f. (CellE f, Eq (Lab f Bool)) => String -> Result
faces n = Result (n ++ " moves = face updates; unstart.start = id; undo.terminate = id")
            (all ok cells) (show (length cells) ++ " cells")
  where
    cells = enumC @f bs bs bs
    ok c = let l = toC c; m = length (toList l)
           in all (mv c l) (next c) && enabledAgree c m
              && and [maybe True (isCell . toC) (undo i a c) | i <- [0 .. m - 1], a <- bs]
    mv c l (Start i p k) = and (concat
      [ [ toC (k a) == setAt i (Act a) l, fmap toC (unstart i p (k a)) == Just l
        , fmap toC (start i a c) == Just (toC (k a)) ] | a <- bs ])
    mv c l (Finish i a fin upd) = and (concat
      [ [ toC (fin d) == setAt i (Done d) l, fmap toC (terminate i d c) == Just (toC (fin d))
        , fmap toC (undo i a (fin d)) == Just l, toC (upd d) == setAt i (Act d) l
        , fmap toC (unstart i d c) == Just (setAt i (Pend d) l) ] | d <- bs ])
    ix (Start i _ _) = i
    ix (Finish i _ _ _) = i
    enabledAgree c m = [i | i <- [0 .. m - 1], any (\a -> isJust (start i a c) || isJust (terminate i a c)) bs]
                       == map ix (next c)

pendCell :: forall f. CellE f => Cel f () () ()
pendCell = fromJust (fromC (fmap (const (Pend ())) (head (fill @f u))))

-- | A4: from all-pending the machine reaches every cell; with position 0 frozen it reaches
-- exactly the configurations with position 0 pending
machine :: forall f. (CellE f, CfgE f, Ord (L f)) => String -> Int -> [Result]
machine n expected =
  [ claim (n ++ " reachable from all-pending = all cells")
      (reachable [] (pendCell @f) == Set.fromList (map toC (enumC @f u u u)))
  , count (n ++ " configs reachable with a hole at position 0") expected (frozenConfigs [0] (pendCell @f))
  , count (n ++ "   = configs with position 0 pending")
      expected (length [x | x <- enumF @f u u, isPend (head (toList (toF x :: L f)))]) ]

-- | on parallel-free functors the diagonal @Dis f x () x@ is the one-hole contexts
diagonal :: forall f. (DisE f, Ord (f (Maybe Bool))) => String -> Bool -> Result
diagonal n expect =
  Result (n ++ " Dis f x () x = one-hole contexts" ++ if expect then "" else " (fails, as expected)")
         (ok == expect) (show (length ds) ++ " vs " ++ show (length holes))
  where
    ds = map (fmap forget . toD) (enumD @f bs [()] bs)
    forget (Done x) = Just x
    forget (Pend x) = Just x
    forget (Act ()) = Nothing
    holes = [l | l <- fill @f (Nothing : map Just bs), length (filter isNothing (toList l)) == 1]
    ok = Set.size (Set.fromList ds) == length ds && Set.fromList ds == Set.fromList holes

---------------------------------------------------------------------------------------------
-- folds over trees @μ (Int + g)@, LeanCheck's first 500

type Tr g = K1 () Int :+: g

algShow :: Foldable g => Tr g String -> String
algShow (L1 (K1 k)) = show k
algShow (R1 x) = "(" ++ unwords (toList x) ++ ")"

scheds :: [Int -> Int -> Int]
scheds = [\_ _ -> 0, \_ k -> k - 1, \i k -> i `mod` k, \i _ -> 7 * i + 3]

-- | every tree of LeanCheck size at most @k@ (all tiers up to @k@: exhaustive)
upto :: Listable a => Int -> [a]
upto k = concat (take (k + 1) tiers)

foldsAgree :: forall g. (CellF (Tr g), Foldable g, Listable (Tr g (Mu (Tr g)))) => String -> Int -> Result
foldsAgree n k = Result (n ++ ": pcata (4 schedulers) = cata, all trees of size ≤ " ++ show k) ok
                        (show (length ts) ++ " trees")
  where ts :: [Mu (Tr g)]
        ts = upto k
        ok :: Bool
        ok = all (\t -> all (\s -> pcataWith s algShow t == cata algShow t) scheds) ts

-- | parallel-free: pcata's node order = McBride's tcata's
traceAgree :: forall g. (CellF (Tr g), DisF (Tr g), Foldable g, Listable (Tr g (Mu (Tr g))))
           => String -> Int -> Result
traceAgree n k = Result (n ++ ": pcataTrace = tcataTrace, tcata = cata, all trees of size ≤ " ++ show k) ok
                        (show (length ts) ++ " trees")
  where ts :: [Mu (Tr g)]
        ts = upto k
        ok :: Bool
        ok = all (\t -> pcataTrace algShow t == snd (tcataTrace algShow t) && tcata algShow t == cata algShow t) ts

---------------------------------------------------------------------------------------------

main :: IO ()
main = report $ concat
  [ families @Par1 "I" u, [dis @Par1 "I" u]
  , families @ParII "I||I" u, [dis @ParII "I||I" u]
  , families @SeqII "I;I" u, [dis @SeqII "I;I" u]
  , families @T1 "T1=(I||I);I" u, [dis @T1 "T1" u]
  , families @Mix "(I;I)||I" u, [dis @Mix "(I;I)||I" u]
  , families @SumF "K+(I||I)" u, [dis @SumF "K+(I||I)" u]
  , families @MaybeSeq "1+(I;I)" u, [dis @MaybeSeq "1+(I;I)" u]
  , families @CompF "(I||I).(I;I)" u
  , families @CompT "T1.(I||I)" u
  , families @T1 "T1/Bool" bs, [dis @T1 "T1/Bool" bs]
  , families @Mix "(I;I)||I/Bool" bs, [dis @Mix "(I;I)||I/Bool" bs]
  , families @CompF "(I||I).(I;I)/Bool" bs
  , [ let Result _ ok msg = fam "" (list :: [L BadComp]) (enumC @BadComp u u u) toC fromC isCell
      in Result "I.(1+I) Cell: empty inner shape, comp law needs hne (fails, as expected)" (not ok) msg ]
  , [ count "#Cell I" 3 (length (enumC @Par1 u u u)), count "#Cell I||I" 9 (length (enumC @ParII u u u))
    , count "#Cell I;I" 5 (length (enumC @SeqII u u u)), count "#Cell T1" 11 (length (enumC @T1 u u u))
    , count "#Cell (I||I).(I;I)" 25 (length (enumC @CompF u u u))
    , count "#Config I||I" 4 (length (enumF @ParII u u)), count "#Config I;I" 3 (length (enumF @SeqII u u))
    , count "#Config (I||I).(I;I)" 9 (length (enumF @CompF u u))
    , count "#Diss I||I" 4 (length (enumD @ParII u u u)), count "#Diss I;I" 2 (length (enumD @SeqII u u u)) ]
  , [spec @T1 "T1", spec @Mix "(I;I)||I", spec @SumF "K+(I||I)", spec @MaybeSeq "1+(I;I)"]
  , [faces @T1 "T1", faces @Mix "(I;I)||I", faces @CompF "(I||I).(I;I)", faces @SumF "K+(I||I)"]
  , machine @T1 "T1" 2, machine @T2 "T2" 10, machine @T3 "T3" 260
  , machine @T2s "T2s" 1, machine @T3s "T3s" 1, machine @CompF "(I||I).(I;I)" 3
  , [ diagonal @SeqII "I;I" True, diagonal @T1s "(I;I);I" True, diagonal @SumS "K+(I;I)" True
    , diagonal @MaybeSeq "1+(I;I)" True, diagonal @ParII "I||I" False ]
  , [ traceAgree @SeqII "binary seq trees" 32, traceAgree @T1s "ternary seq trees" 32
    , foldsAgree @SeqII "binary seq trees" 32, foldsAgree @ParII "binary par trees" 32
    , foldsAgree @T1 "(I||I);I trees" 32, foldsAgree @CompF "(I||I).(I;I) trees" 32 ]
  , [Result n ok msg | (n, ok, msg) <- resumableChecks]
  , [Result n ok msg | (n, ok, msg) <- straightenChecks]
  , [Result n ok msg | (n, ok, msg) <- recursiveChecks ++ endpointChecks ++ refinementChecks]
  , [Result n ok msg | (n, ok, msg) <- hopfChecks]
  , [Result n ok msg | (n, ok, msg) <- birkhoffChecks]
  ]
