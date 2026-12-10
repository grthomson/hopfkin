{-# LANGUAGE TypeFamilies, TypeOperators, FlexibleContexts, UndecidableInstances #-}
{-# OPTIONS_GHC -Wno-orphans #-}
-- | Structural enumeration of the cell families: each list is generated from the family
-- equations alone, so comparing it with the valid labellings checks the laws.
module Dissect.CellEnum () where

import GHC.Generics
import Dissect.Core
import Dissect.Cell

instance CellE V1 where
  enumC _ _ _ = []
  enumND _ _ _ = []
  enumNP _ _ _ = []
  enumMid _ _ _ = []

instance CellE U1 where
  enumC _ _ _ = [CU]
  enumND _ _ _ = []
  enumNP _ _ _ = []
  enumMid _ _ _ = []

instance Finite c => CellE (K1 i c) where
  enumC _ _ _ = map CK elems
  enumND _ _ _ = []
  enumNP _ _ _ = []
  enumMid _ _ _ = []

instance CellE Par1 where
  enumC ds as ps = map CP (progs ds as ps)
  enumND _ as ps = map NAct as ++ map NPend ps
  enumNP ds as _ = map PDone ds ++ map PAct as
  enumMid _ as _ = map MAct as

instance (CellE f, CellE g) => CellE (f :+: g) where
  enumC ds as ps = map CL (enumC ds as ps) ++ map CR (enumC ds as ps)
  enumND ds as ps = map NL (enumND ds as ps) ++ map NR (enumND ds as ps)
  enumNP ds as ps = map PL (enumNP ds as ps) ++ map PR (enumNP ds as ps)
  enumMid ds as ps = map ML (enumMid ds as ps) ++ map MR (enumMid ds as ps)

instance (CellE f, CellE g) => CellE (f :*: g) where
  enumC ds as ps = [CSL c gp | c <- enumND ds as ps, gp <- fill ps]
    ++ [CSR fd c | fd <- fill ds, c <- enumC ds as ps]
  enumND ds as ps = [NSL c gp | c <- enumND ds as ps, gp <- fill ps]
    ++ [NSR fd c | fd <- fill ds, c <- enumND ds as ps]
  enumNP ds as ps = [PSL c gp | c <- enumMid ds as ps, gp <- fill ps]
    ++ [PSR fd c | fd <- fill ds, c <- enumC ds as ps]
  enumMid ds as ps = [MSL c gp | c <- enumMid ds as ps, gp <- fill ps]
    ++ [MSR fd c | fd <- fill ds, c <- enumND ds as ps]

instance (CellE f, CellE g) => CellE (f :||: g) where
  enumC ds as ps = [CPar x y | x <- enumC ds as ps, y <- enumC ds as ps]
  enumND ds as ps = [NPL x y | x <- enumND ds as ps, y <- enumC ds as ps]
    ++ [NPR fd y | fd <- fill ds, y <- enumND ds as ps]
  enumNP ds as ps = [PPL x y | x <- enumNP ds as ps, y <- enumC ds as ps]
    ++ [PPR fp y | fp <- fill ps, y <- enumNP ds as ps]
  enumMid ds as ps = [MPM x y | x <- enumMid ds as ps, y <- enumC ds as ps]
    ++ [MPD fd y | fd <- fill ds, y <- enumND ds as ps]
    ++ [MPP fp y | fp <- fill ps, y <- enumNP ds as ps]

instance (CellE f, CellE g) => CellE (f :.: g) where
  enumC ds as ps = map CC (enumC (fill ds) (enumMid ds as ps) (fill ps))
  enumND ds as ps = map NC (enumND (fill ds) (enumMid ds as ps) (fill ps))
  enumNP ds as ps = map PC (enumNP (fill ds) (enumMid ds as ps) (fill ps))
  enumMid ds as ps = map MC (enumMid (fill ds) (enumMid ds as ps) (fill ps))
