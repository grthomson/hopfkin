{-# LANGUAGE TypeFamilies, TypeOperators, EmptyCase, KindSignatures, FlexibleContexts,
             UndecidableInstances #-}
-- | Dissections (Lean `Poset.lean` `Diss`, `SP.lean`): a configuration plus one enabled focus
-- (the active position, payload @a@).
--
-- * ':*:' (seq): @∂(f;g) = ∂f·g(p) + f(d)·∂g@        (McBride's rule)
-- * ':||:' (par): @∂(f∥g) = ∂f·σg + σf·∂g@          (a derivation relative to σ)
--
-- No ':.:' instance: dissections of a composite are not closed without cells (A2c).
module Dissect.Diss (Dis (..), DisF (..), DisE (..)) where

import Data.Kind (Type)
import GHC.Generics
import Dissect.Core
import Dissect.Config
import Dissect.ConfigEnum ()

data family Dis (f :: Type -> Type) d a p

class CfgF f => DisF f where
  toD :: Dis f d a p -> f (Prog d a p)
  fromD :: f (Prog d a p) -> Maybe (Dis f d a p)

class (DisF f, CfgE f) => DisE f where
  enumD :: [d] -> [a] -> [p] -> [Dis f d a p]

data instance Dis V1 d a p
instance DisF V1 where
  toD c = case c of {}
  fromD v = case v of {}
instance DisE V1 where enumD _ _ _ = []

data instance Dis U1 d a p
instance DisF U1 where
  toD c = case c of {}
  fromD _ = Nothing
instance DisE U1 where enumD _ _ _ = []

data instance Dis (K1 i c) d a p
instance DisF (K1 i c) where
  toD c = case c of {}
  fromD _ = Nothing
instance Finite c => DisE (K1 i c) where enumD _ _ _ = []

newtype instance Dis Par1 d a p = DFocus a
instance DisF Par1 where
  toD (DFocus a) = Par1 (Act a)
  fromD (Par1 (Act a)) = Just (DFocus a)
  fromD _ = Nothing
instance DisE Par1 where enumD _ as _ = map DFocus as

data instance Dis (f :+: g) d a p = DL (Dis f d a p) | DR (Dis g d a p)
instance (DisF f, DisF g) => DisF (f :+: g) where
  toD (DL c) = L1 (toD c)
  toD (DR c) = R1 (toD c)
  fromD (L1 l) = DL <$> fromD l
  fromD (R1 r) = DR <$> fromD r
instance (DisE f, DisE g) => DisE (f :+: g) where
  enumD ds as ps = map DL (enumD ds as ps) ++ map DR (enumD ds as ps)

data instance Dis (f :*: g) d a p = DSL (Dis f d a p) (g p) | DSR (f d) (Dis g d a p)
instance (DisF f, DisF g) => DisF (f :*: g) where
  toD (DSL c gp) = toD c :*: fmap Pend gp
  toD (DSR fd c) = fmap Done fd :*: toD c
  fromD (l :*: r) = case allDone l of
    Just fd -> DSR fd <$> fromD r
    Nothing -> DSL <$> fromD l <*> allPend r
instance (DisE f, DisE g) => DisE (f :*: g) where
  enumD ds as ps = [DSL c gp | c <- enumD ds as ps, gp <- fill ps]
    ++ [DSR fd c | fd <- fill ds, c <- enumD ds as ps]

data instance Dis (f :||: g) d a p = DPL (Dis f d a p) (Cfg g d p) | DPR (Cfg f d p) (Dis g d a p)
instance (DisF f, DisF g) => DisF (f :||: g) where
  toD (DPL c y) = toD c :||: toF y
  toD (DPR x c) = toF x :||: toD c
  fromD (l :||: r)
    | any isAct l = DPL <$> fromD l <*> fromF r
    | otherwise = DPR <$> fromF l <*> fromD r
instance (DisE f, DisE g) => DisE (f :||: g) where
  enumD ds as ps = [DPL c y | c <- enumD ds as ps, y <- enumF ds ps]
    ++ [DPR x c | x <- enumF ds ps, c <- enumD ds as ps]
