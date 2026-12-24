/-
Main theorems of *Concurrent Dissection in the Bialgebra of Finite Orders*.

This file imports the results and lists them in the order of the paper. Labels in backquotes are those
of the paper source, and the numbers are those of the draft of 24 December 2026. Each comment records where the Lean statement differs from the paper's.
`#check` shows the statement and `#print axioms` its axioms (at most propext, Classical.choice, Quot.sound).
-/
import Hopfkin.Dissect.ThreePieces
import Hopfkin.Dissect.Division
import Hopfkin.Dissect.ExtraStates
import Hopfkin.Dissect.TypedRight
import Hopfkin.Dissect.MovingHole
import Hopfkin.Dissect.Remainder
import Hopfkin.Dissect.ChainRule
import Hopfkin.Dissect.Migration
import Hopfkin.Dissect.GenStack
import Hopfkin.Dissect.QuietSubstitution
import Hopfkin.Dissect.ExactRuns
import Hopfkin.Dissect.QuietMobius
import Hopfkin.Dissect.RecursiveResume
import Hopfkin.Dissect.RecursiveFuture
import Hopfkin.Dissect.ForkJoinSharp
import Hopfkin.Dissect.LadderBasis
import Hopfkin.Dissect.Masking

open Hopfkin.Dissect

/-! ### States of a pause -/

-- Theorem 3.1 (`thm:three`): the reachable labellings are the nested pairs of cuts with an antichain between them.
#check @three_pieces
#print axioms three_pieces

-- Equation 11 (`eq:rightdiv`): division, for any finite order and any selector. The quotient is indexed by the states
-- whose selected position is pending, which is the paper's quotient up to regrouping.
#check @divide
#print axioms divide

-- Proposition 4.1 (`prop:extra`): the states that a linear traversal misses, with positions numbered along the traversal.
#check @Extra.extraTypes
#print axioms Extra.extraTypes

-- Proposition 4.2 (`thm:rigid`): McBride's `right` on the full one-hole type exists only for chains.
#check @Rigidity.rigid
#print axioms Rigidity.rigid

-- Section 4.4, "Undoing the derivative on types": for a hole with composable, reversible moves, the one-hole contexts of the quotient are the
-- original contexts, naturally in the values. The positions of a shape are taken to be the arrows out of it.
#check @Hopfkin.MovingHole.derivativeIntegral
#print axioms Hopfkin.MovingHole.derivativeIntegral
#check @Hopfkin.MovingHole.toHole_natural
#print axioms Hopfkin.MovingHole.toHole_natural

-- Theorem 5.2 (`thm:status-antipode`): the remainder determines the middle weights. Stated for abstract cut
-- structures that enumerate down-sets and up-sets with the induced sizes and antichain tests.
#check @Middle.remainder_iff
#print axioms Middle.remainder_iff

/-! ### Building orders -/

-- Theorem 6.2 (`thm:substitution`): states of a composite with nonempty blocks, with their values.
#check @compPay
#print axioms compPay

-- Proposition 6.3 (`prop:grow`): states after adding a task, without the values. The second summand is given as the states
-- in which the predecessors of the new task are done.
#check @cellGrow
#print axioms cellGrow

/-! ### The resumable fold -/

-- Proposition 7.1 (`prop:genstack`): a state with one running application is a stack of frames.
#check @OBif.genOneEquiv
#print axioms OBif.genOneEquiv

-- Not in the paper: for independent children, quiescent states are terms of the free monad; closure under bind (nonempty type of local data).
#check @OBif.bindClosed_iff
#print axioms OBif.bindClosed_iff

-- Theorem 7.2 (`thm:exact`): the reachable states are the cuts of the order of starts and finishes, and
-- reachability is inclusion.
#check @OBif.exact_runs
#print axioms OBif.exact_runs

-- Section 7.3, "Recovering pauses from quiescent states": the inverse of quiescent reachability indexes the reachable states.
#check @OBif.reconstructStates
#print axioms OBif.reconstructStates

-- Every run resumed from a saved state computes the fold, and conversion by an algebra morphism lifts to the reachable
-- states (the remark on fusion in Section 7.3).
#check @OBif.resume_saved
#print axioms OBif.resume_saved
#check @OBif.future_lift
#print axioms OBif.future_lift

/-! ### Counted runs

An observation is a timetable of labelled slots. That timetables count the runs written as sequences of
starts and finishes is a paper proof. -/

-- Lemma 10.2 (`lem:glue`): observing across a pause.
#check @Free.E_conv
#print axioms Free.E_conv

-- Theorem 10.1 (`thm:forkjoin`): linear independence, (i) and (ii). Of the last claim, only the relation
-- Equation 28 (`eq:nrelation`) and the fact that N is not fork-join are mechanised.
#check @Free.linear_independence
#print axioms Free.linear_independence
#check @Free.complete
#print axioms Free.complete
#check @Free.mixtures
#print axioms Free.mixtures
#check @Free.n_runs
#print axioms Free.n_runs
#check @Free.n_not_forkJoin
#print axioms Free.n_not_forkJoin

-- Proposition 10.4 (`prop:kernel`): a combination of orders has no counted runs iff rewriting it to interval orders by
-- Equation 29 (`eq:square`) gives zero. Stated for unlabelled orders on one finite type.
#check @kernel_iff
#print axioms kernel_iff
#check @straights_exists
#print axioms straights_exists

-- Section 10.4 (`sec:masking`): the algebraic step of a direct argument for logs, which the paper omits. Proposition 10.5 (`prop:cancel`) is a paper proof.
#check @Masking.no_masking
#print axioms Masking.no_masking
