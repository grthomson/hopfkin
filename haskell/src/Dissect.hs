-- | Parallel dissections: cells, configurations and dissections over generic functors with a
-- parallel product, the cell machine, and the folds (hopfkin P17, Part B).
module Dissect
  ( module Dissect.Core, module Dissect.Cell, module Dissect.Config, module Dissect.Diss
  , module Dissect.Machine, module Dissect.Fold
  ) where

import Dissect.Core
import Dissect.Cell
import Dissect.CellEnum ()
import Dissect.Config
import Dissect.ConfigEnum ()
import Dissect.Diss
import Dissect.Machine
import Dissect.Fold
