{-# LANGUAGE TypeFamilies, TypeOperators, FlexibleContexts, UndecidableInstances #-}
{-# OPTIONS_GHC -Wno-orphans #-}
-- | Structural enumeration of the configuration families.
module Dissect.ConfigEnum () where

import GHC.Generics
import Dissect.Core
import Dissect.Cell
import Dissect.CellEnum ()
import Dissect.Config

instance CfgE V1 where
  enumF _ _ = []
  enumNE _ _ = []
  enumFND _ _ = []
  enumFMid _ _ = []

instance CfgE U1 where
  enumF _ _ = [FU]
  enumNE _ _ = []
  enumFND _ _ = []
  enumFMid _ _ = []

instance Finite c => CfgE (K1 i c) where
  enumF _ _ = map FK elems
  enumNE _ _ = []
  enumFND _ _ = []
  enumFMid _ _ = []

instance CfgE Par1 where
  enumF ds ps = map FDone ds ++ map FPend ps
  enumNE ds _ = map EDone ds
  enumFND _ ps = map GPend ps
  enumFMid _ _ = []

instance (CfgE f, CfgE g) => CfgE (f :+: g) where
  enumF ds ps = map FL (enumF ds ps) ++ map FR (enumF ds ps)
  enumNE ds ps = map EL (enumNE ds ps) ++ map ER (enumNE ds ps)
  enumFND ds ps = map GL (enumFND ds ps) ++ map GR (enumFND ds ps)
  enumFMid ds ps = map HL (enumFMid ds ps) ++ map HR (enumFMid ds ps)

instance (CfgE f, CfgE g) => CfgE (f :*: g) where
  enumF ds ps = [FSL c gp | c <- enumF ds ps, gp <- fill ps] ++ [FSR fd c | fd <- fill ds, c <- enumNE ds ps]
  enumNE ds ps = [ESL c gp | c <- enumNE ds ps, gp <- fill ps] ++ [ESR fd c | fd <- fill ds, c <- enumNE ds ps]
  enumFND ds ps = [GSL c gp | c <- enumF ds ps, gp <- fill ps] ++ [GSR fd c | fd <- fill ds, c <- enumFMid ds ps]
  enumFMid ds ps = [HSL c gp | c <- enumNE ds ps, gp <- fill ps] ++ [HSR fd c | fd <- fill ds, c <- enumFMid ds ps]

instance (CfgE f, CfgE g) => CfgE (f :||: g) where
  enumF ds ps = [FPar x y | x <- enumF ds ps, y <- enumF ds ps]
  enumNE ds ps = [EPL x y | x <- enumNE ds ps, y <- enumF ds ps] ++ [EPR fp y | fp <- fill ps, y <- enumNE ds ps]
  enumFND ds ps = [GPL x y | x <- enumFND ds ps, y <- enumF ds ps] ++ [GPR fd y | fd <- fill ds, y <- enumFND ds ps]
  enumFMid ds ps = [HPM x y | x <- enumFMid ds ps, y <- enumF ds ps]
    ++ [HPD fd y | fd <- fill ds, y <- enumFND ds ps] ++ [HPP fp y | fp <- fill ps, y <- enumNE ds ps]

instance (CellE f, CfgE g) => CfgE (f :.: g) where
  enumF ds ps = map FC (enumC (fill ds) (enumFMid ds ps) (fill ps))
  enumNE ds ps = map EC (enumNP (fill ds) (enumFMid ds ps) (fill ps))
  enumFND ds ps = map GC (enumND (fill ds) (enumFMid ds ps) (fill ps))
  enumFMid ds ps = map HC (enumMid (fill ds) (enumFMid ds ps) (fill ps))
