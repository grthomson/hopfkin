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
import Hopfkin.Dissect.CellLaws
import Hopfkin.Dissect.TypingRules
import Hopfkin.Dissect.StepInverse
import Hopfkin.Dissect.HopfDomain
import Hopfkin.Dissect.CausalCounts

open Hopfkin.Dissect

/-! ### States of a pause -/

-- Theorem 3.1 (`thm:three`): the reachable labellings are the nested pairs of cuts with an antichain between them.
#check @three_pieces
#print axioms three_pieces

-- Proposition 3.3 (`prop:typing`): (i) convolution preserves multiplicative assignments, and the law for a grafted order.
-- For the type of states, (i) is `cellParL` on series-parallel shapes and (ii) is `graftStates`, both natural in the values.
-- (iii) is the induction on forests, which is not stated.
#check @Typing.convMultiplicative
#print axioms Typing.convMultiplicative
#check @Typing.convGraft
#print axioms Typing.convGraft
#check @cellParL
#print axioms cellParL
#check @Graft.graftStates
#print axioms Graft.graftStates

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

/-! ### Steps -/

-- Proposition 9.1 (`prop:res-inv`) on states: resuming along any prefix and signed steps are inverse. States are the
-- cuts of the order of a run (Theorem 7.2), and operators are matrices indexed by them. The version on orders is a paper proof.
#check @Quiet.steps_from_prefixes
#print axioms Quiet.steps_from_prefixes

-- Corollary 9.2 (`cor:enabled`) on states.
#check @Quiet.newly_enabled
#print axioms Quiet.newly_enabled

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

-- Proposition 10.5 (`prop:cancel`): stated for a bialgebra map from any commutative bialgebra to a connected graded commutative
-- Hopf algebra. The paper takes the quotient map of `H` by `K`; that the quotient is such a Hopf algebra is not mechanised.
#check @Hopfkin.HopfDomain.independent_work
#print axioms Hopfkin.HopfDomain.independent_work

/-! ### Recursive programs -/

-- Theorem 10.8 (`thm:causal`): `same_counts` is the first claim. `causal_equality` is the test: membership in an ideal
-- generated by linear forms, found after as many steps as there are nonterminals. Causal orders are taken up to each height,
-- and the test is a criterion, not an executable procedure.
#check @Hopfkin.Causal.same_counts
#print axioms Hopfkin.Causal.same_counts
#check @Hopfkin.Causal.causal_equality
#print axioms Hopfkin.Causal.causal_equality
