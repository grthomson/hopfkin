import Hopfkin.Dissect.CheckpointMaps
import Hopfkin.Dissect.ParallelObservation
import Hopfkin.Dissect.Poset
import Hopfkin.Dissect.Birkhoff
import Hopfkin.Dissect.MiddleLayer
import Hopfkin.Dissect.Comp
import Hopfkin.Dissect.ChainRule
import Hopfkin.Dissect.ChainDeriv
import Hopfkin.Dissect.McBrideRight
import Hopfkin.Dissect.GenStack
import Hopfkin.Dissect.RecursiveStack
import Hopfkin.Dissect.RecursiveResume
import Hopfkin.Dissect.RecursiveMigration
import Hopfkin.Dissect.SP
import Hopfkin.Dissect.CellLaws
import Hopfkin.Dissect.LocalTests
import Hopfkin.Dissect.Detection
import Hopfkin.Dissect.Conflict
import Hopfkin.Dissect.Rigidity
import Hopfkin.Dissect.TypedRight
import Hopfkin.Dissect.ProfileObservation
import Hopfkin.Dissect.RecursiveFuture
import Hopfkin.Dissect.RefinementCounts
import Hopfkin.Dissect.RefinementProfiles
import Hopfkin.Dissect.ExtraStates

/- Focused manuscript target and trust audit. -/
open Hopfkin.Dissect
#print axioms CheckpointMaps.preserves_iff
#print axioms CheckpointMaps.local_iff
#print axioms CheckpointMaps.directed_iff
#print axioms CheckpointMaps.row_iff
#print axioms CheckpointMaps.detect
#print axioms CheckpointMaps.detectDirected
#print axioms CheckpointMaps.crossMerge_top
#print axioms CheckpointMaps.conflict_iff
#print axioms CheckpointMaps.directed_source_iff
#print axioms CheckpointMaps.Examples.collapse_iff
#print axioms CheckpointMaps.Examples.all_defects
#print axioms Middle.descent
#print axioms Middle.kernel_inclusion
#print axioms Middle.moves_iff
#print axioms Middle.least
#print axioms Rigidity.right
#print axioms Rigidity.typed
#print axioms Rigidity.rigid
#print axioms Rigidity.single_test
#print axioms Rigidity.focus_iff
#print axioms Rigidity.ideals_iff
#print axioms Extra.fill_cell
#print axioms Extra.extra
#print axioms Extra.extraTypes
#print axioms Extra.positive
#print axioms OBif.future_lift
#print axioms OBif.resume_saved
#print axioms OBif.result_hom_iff
#print axioms Refinement.gamma_eq
#print axioms Refinement.small
#print axioms Refinement.ordinary
#print axioms Refinement.separated
#print axioms Refinement.paths_eq
#print axioms Refinement.no_recovery
