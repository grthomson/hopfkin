{-# LANGUAGE TypeOperators, FlexibleContexts #-}
-- | Δ15 checks for "Dissect.Recursive", exhaustive on small lists and binary trees.
module RecursiveLaws (recursiveChecks) where

import Data.Foldable (toList)
import qualified Data.Set as Set
import GHC.Generics
import Dissect
import Dissect.Recursive

algL :: ListF Int String -> String
algL (L1 U1) = "[]"
algL (R1 (K1 a :*: Par1 s)) = show a ++ ":" ++ s

algT :: TreeF Int String -> String
algT (L1 U1) = "."
algT (R1 ((Par1 l :||: Par1 r) :*: K1 a)) = "(" ++ l ++ show a ++ r ++ ")"

lists :: Int -> [Mu (ListF Int)]
lists 0 = [nil]
lists n = nil : [cons a t | a <- [0, 1], t <- lists (n - 1)]

trees :: Int -> [Mu (TreeF Int)]
trees 0 = [leaf]
trees n = leaf : [node l a r | k <- [0 .. n - 1], l <- trees k, a <- [0, 1], r <- trees (n - 1 - k)
                             , size l + size r == n - 1]
  where size (In (L1 U1)) = 0 :: Int
        size (In (R1 ((Par1 l :||: Par1 r) :*: _))) = 1 + size l + size r

-- | conversions: the reachable states are exactly the cells of the dependency order (onto),
-- and every cell rebuilds to a state with that labelling (mutually inverse)
conversions :: CellF f => (f String -> String) -> Mu f -> Bool
conversions alg v = flats == Set.fromList cells && all back cells
  where
    flats = Set.map (map forget) (reachableR alg v)
    cells = flatCells v
    forget p = case p of Done _ -> Done (); Act _ -> Act (); Pend _ -> Pend ()
    back l = case deserialise v (map lift l) of
      Just s -> toFlat v s == l
      Nothing -> False
    lift :: Prog () () () -> Prog (Maybe ()) () ()
    lift p = case p of Done _ -> Done (Just ()); Act _ -> Act (); Pend _ -> Pend ()

-- | every schedule computes cata
schedules :: CellF f => (f String -> String) -> Mu f -> Bool
schedules alg v = let rs = results alg () (Fresh v) in not (null rs) && all (== cata alg v) rs

-- | pause at every reachable state, serialise it keyed, rebuild, resume: cata
resumeKeyed :: CellF f => (f String -> String) -> Mu f -> Bool
resumeKeyed alg v = all ok (Set.toList (reachableR alg v))
  where ok ks = case deserialise v ks of
          Just s -> serialise v s == ks && all (== cata alg v) (results alg () s)
          Nothing -> False

-- | the states of a run on @v@, as frames
frames :: CellF f => (f String -> String) -> Mu f -> [Frame f String ()]
frames alg v = [f | ks <- Set.toList (reachableR alg v), Just (Busy f) <- [deserialise v ks]]

recursiveChecks :: [(String, Bool, String)]
recursiveChecks =
  [ ( "Δ15 list: reachable states = cells of the run order, conversions inverse"
    , all (conversions algL) ls, show (length ls) ++ " lists" )
  , ( "Δ15 tree (∥): reachable states = cells of the run order, conversions inverse"
    , all (conversions algT) ts, show (length ts) ++ " trees" )
  , ( "Δ15 list: every schedule of pcata gives cata", all (schedules algL) ls, "" )
  , ( "Δ15 tree (∥): every schedule of pcata gives cata", all (schedules algT) ts, "" )
  , ( "Δ15 list: pause, keyed serialise, resume = cata", all (resumeKeyed algL) ls, "" )
  , ( "Δ15 tree (∥): pause, keyed serialise, resume = cata", all (resumeKeyed algT) ts, "" )
  , ( "Δ15 list: one schedule; its results in order = tcata's; every frame a stack"
    , all listStack ls, "" )
  , ( "Δ15 tree (∥): some frame with one running application is not a stack"
    , any (\f -> running f == 1 && not (isPath f)) (concatMap (frames algT) ts), "" )
  ]
  where
    ls = concatMap lists [0 .. 4]
    ts = concatMap trees [0 .. 3]
    listStack v = length (results algL () (Fresh v)) == 1
      && trace v == snd (tcataTrace algL v)
      && all isPath (frames algL v)
    -- the applications in the order they run, along the unique schedule
    trace v = go (Fresh v)
      where go s = apps s ++ case stepS algL () s of
              [s'] -> go s'
              _ -> []
    apps (Busy f) = map algL (runs f)
    apps _ = []
    runs (Run fb _) = [fb]
    runs (Wait c) = concat [runs f | Act f <- toList (toC c)]
