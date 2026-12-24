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
import Hopfkin.Dissect.ThreePieces
import Hopfkin.Dissect.Remainder
import Hopfkin.Dissect.ExactRuns
import Hopfkin.Dissect.FreeFrame
import Hopfkin.Dissect.QuietSubstitution
import Hopfkin.Dissect.QuietMobius
import Hopfkin.Dissect.Grafting
import Hopfkin.Dissect.MaxDeletion
import Hopfkin.Dissect.Division
import Hopfkin.Dissect.Coaction
import Hopfkin.Dissect.ForkJoinSharp
import Hopfkin.Dissect.Masking

/- Focused manuscript target and trust audit. -/
open Hopfkin.Dissect
#print axioms Graft.graftStates
#print axioms Graft.graftFrames
#print axioms Graft.removeMax_par
#print axioms Graft.removeMax_root
#print axioms three_pieces
#print axioms pieces_unique
#print axioms Middle.remainder_iff
#print axioms Middle.other_remainder
#print axioms OBif.Term.bind_assoc
#print axioms OBif.gdisEquivFree
#print axioms OBif.boolean_bind_test
#print axioms OBif.bindClosed_iff
#print axioms Quiet.inverse
#print axioms OBif.quiet_range
#print axioms OBif.quiet_order
#print axioms OBif.reconstructStates
#print axioms OBif.exact_runs
#print axioms OBif.endpoint_moves
#print axioms OBif.endpoint_unique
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
#print axioms selects_exists
#print axioms toggleSel_toggleSel
#print axioms isCell_toggleSel
#print axioms toggle
#print axioms divide
#print axioms OBif.resumeTwice
#print axioms Free.E_conv
#print axioms Free.linear_independence
#print axioms Free.complete
#print axioms Free.mixtures
#print axioms Free.n_runs
#print axioms Masking.no_masking
