{-# LANGUAGE TypeOperators, FlexibleContexts #-}
module EndpointLaws (endpointChecks) where

import Data.Foldable (toList)
import Data.List (sort)
import qualified Data.List.NonEmpty as NE
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import GHC.Generics (K1(..),Par1(..),U1(..),(:+:)(..),(:*:)(..),R)
import Dissect.Cell (CellF(..))
import Dissect.Core (Prog(..),(:||:)(..))
import Dissect.Fold (Mu(..),cata)
import Dissect.Recursive
import Dissect.Retarget
import OrderOracle

type Key = [Int]
type Endpoint = (Key,Phase)
type Siblings = [(Int,Int)]

-- Reconstruct precedence only from the recursive snapshot. In particular a
-- returned subtree contributes no endpoints, even when its input was large.
work :: CellF f => Siblings -> State f b () -> Order Endpoint
work before = go []
  where
    both k m = let st = (k,Start); fin = (k,Finish)
               in M.insert fin (S.insert st (M.keysSet m)) (M.insert st (M.keysSet m) m)
    group k xs = both k (M.unions [M.map (S.union earlier) m | (j,m) <- cs,
                      let earlier = S.unions [M.keysSet n | (i,n) <- cs, (i,j) `elem` before]])
      where cs = [(i,go (k ++ [i]) s) | (i,s) <- zip [1..] xs]
    go _ (Result _) = M.empty
    go k (Fresh (In x)) = group k (map Fresh (toList x))
    go k (Busy (Run _ _)) = M.singleton (k,Finish) S.empty
    go k (Busy (Wait slots)) = group k (map state (toList (toC slots)))
    state (Pend v) = Fresh v
    state (Done b) = Result b
    state (Act f) = Busy f

-- Independent readback of the cut, using the original occurrence paths.
cut :: CellF f => Mu f -> State f b () -> S.Set Endpoint
cut = go []
  where
    go _ _ (Fresh _) = S.empty
    go k v (Result _) = complete k v
    go k v (Busy (Run _ _)) = S.delete (k,Finish) (complete k v)
    go k (In x) (Busy (Wait slots)) =
      S.unions [go (k ++ [i]) v (state s) |
          (i,(v,s)) <- zip [1..] (zip (toList x) (toList (toC slots)))]
    complete k (In x) = S.unions (S.fromList [(k,Start),(k,Finish)] :
      [complete (k ++ [i]) v | (i,v) <- zip [1..] (toList x)])
    state (Pend v) = Fresh v
    state (Done b) = Result b
    state (Act f) = Busy f

finish :: CellF f => (NE.NonEmpty (State f b ()) -> State f b ()) -> (f b -> b) -> State f b () -> Maybe b
finish _ _ (Result b) = Just b
finish pick alg x = case stepS alg () x of
  [] -> Nothing
  y:ys -> finish pick alg (pick (y NE.:| ys))

oracle :: (CellF f, Ord b) => Siblings -> (f b -> b) -> Mu f -> Bool
oracle before alg v = sort actual == sort ideals && all valid saved
  where
    graph = work before (Fresh v)
    ideals = concatMap M.keys (frontiers graph)
    saved = S.toList (reachableR alg v)
    actual = [cut v x | l <- saved, Just x <- [deserialise v l]]
    valid l = case deserialise v l of
      Nothing -> False
      Just x ->
        let d = cut v x
            next = stepS alg () x
        in work before x == residual graph d && serialise v x == l &&
           sort (map (cut v) next) == sort [S.insert i d | i <- enabled graph d] &&
           all (\y -> serialise v y `elem` saved) next &&
           all (\pick -> finish pick alg x == Just (cata alg v)) [NE.head,NE.last]

migration :: (CellF f, Ord b, Ord c) => (f b -> b) -> (f c -> c) -> (b -> c) -> Mu f -> Bool
migration src dst g v = all valid (S.toList (reachableR src v))
  where
    valid l = case deserialise v l of
      Nothing -> False
      Just x -> case mapSaved g x of
        Nothing -> False
        Just y -> serialise v y == map conv l &&
          traverse (mapSaved g) (stepS src () x) `matches` stepS dst () y &&
          finish NE.last dst y == Just (cata dst v)
    matches Nothing _ = False
    matches (Just xs) ys = sort (map (serialise v) xs) == sort (map (serialise v) ys)
    conv (Done x) = Done (fmap g x)
    conv (Act x) = Act x
    conv (Pend x) = Pend x

type ForkJoin = U1 :+: ((Par1 :||: Par1) :*: Par1)
mixed :: Mu ForkJoin
mixed = let z = In (L1 U1)
            fork a b c = In (R1 ((Par1 a :||: Par1 b) :*: Par1 c))
        in fork (fork z z z) z z

nodesAlg :: Foldable f => f Integer -> Integer
nodesAlg x = 1 + sum x

type Expr = K1 R Integer :+: (Par1 :||: Par1)
lit :: Integer -> Mu Expr
lit = In . L1 . K1
plus :: Mu Expr -> Mu Expr -> Mu Expr
plus l r = In (R1 (Par1 l :||: Par1 r))

add :: Expr Integer -> Integer
add (L1 (K1 a)) = a
add (R1 (Par1 a :||: Par1 b)) = a+b

parity :: Expr Bool -> Bool
parity (L1 (K1 a)) = odd a
parity (R1 (Par1 a :||: Par1 b)) = a /= b

stats :: Expr (Integer,Integer) -> (Integer,Integer)
stats (L1 (K1 a)) = (a,1)
stats (R1 (Par1 (a,m) :||: Par1 (b,n))) = (a+b,m+n)

example :: Mu Expr
example = plus (plus (lit 1) (lit 1)) (plus (lit 1) (lit 1))

-- At the second step one child of the left sibling has returned. That
-- sibling is active despite having no application currently running.
quiet :: Bool
quiet = or [running f == 0 | Busy (Wait c) <- stepS add () (Fresh example) >>= stepS add (),
            R1 (Par1 (Act f) :||: Par1 (Pend _)) <- [toC c]]

nested :: Bool
nested = all check terms && retarget old new (absAt old input) == App 'g' marked marked &&
  all resume (S.toList (reachableR (abstract old) v)) && bothRunning
  where
    new = Name 'a'
    old = App 'f' new (Name 'b')
    input = App 'g' old old
    v = syntax input
    marked = App 'f' (Name Nothing) (Name (Just 'b'))
    terms = [new,Name 'b',old,input,App 'h' input old]
    absAt x = cata (abstract x) . syntax
    check t = and [retarget y x (retarget x y (absAt x t)) == absAt x t &&
                   retarget x y (absAt x t) == absAt y t | (x,y) <- [(old,new),(new,old)]]
    resume l = case deserialise v l >>= mapSaved (retarget old new) of
      Nothing -> False
      Just x -> finish NE.last (abstract new) x == Just (absAt new input)
    -- Both branches hold a completed marker and a running f with arguments.
    wait l r = Wait <$> fromC (R1 ((Par1 l :||: Par1 r) :*: K1 'g'))
    branch a = wait (Done a) (Act (Run (R1 ((Par1 (Name (Just 'a')) :||:
                      Par1 (Name (Just 'b'))) :*: K1 'f')) ()))
    bothRunning = case branch (Name Nothing) >>= (\x -> wait (Act x) (Act x)) of
      Nothing -> False
      Just x -> let duplicate = syntax (App 'g' input input)
                    saved = Busy x
                    key = serialise duplicate saved
                in S.member key (reachableR (abstract old) duplicate) &&
                   case mapSaved (retarget old new) saved of
                     Nothing -> False
                     Just y -> all (== absAt new (App 'g' input input)) (results (abstract new) () y)
                       && finish NE.last (abstract new) y == Just (absAt new (App 'g' input input))
                       && case mapSaved (retarget new old) y of
                            Just z -> serialise duplicate z == key
                            Nothing -> False

endpointChecks :: [(String,Bool,String)]
endpointChecks =
  [("endpoint ideals, steps, residual and restore: chain",oracle [] nodesAlg (cons 2 (cons 2 nil) :: Mu (ListF Int)), "")
  ,("endpoint ideals, steps, residual and restore: repeated branches",oracle [] add example && quiet, "")
  ,("endpoint ideals, steps, residual and restore: mixed",oracle [(1,3),(2,3)] nodesAlg mixed, "")
  ,("saved migration at all cuts, including Run",migration add parity odd example && migration stats add fst example, "")
  ,("reverse projection fails",cata add a == cata add b && cata stats a /= cata stats b,"leaf 2 vs fork(1,1)")
  ,("nested abstraction and inverse on images",nested,"f(a,b) to a and back")]
  where a = lit 2
        b = plus (lit 1) (lit 1)
