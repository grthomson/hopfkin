/-
Main theorems of *Concurrent Dissection in the Bialgebra of Finite Orders*.

This file imports the results and lists them in the order of the paper. Labels in backquotes are those
of the paper source, and the numbers are those of the draft of 25 December 2026. Each comment records where the Lean statement differs from the paper's.
`#check` shows the statement and `#print axioms` its axioms (at most propext, Classical.choice, Quot.sound).
-/
import Hopfkin.Dissect.ThreePieces
import Hopfkin.Dissect.Division
import Hopfkin.Dissect.ExtraStates
import Hopfkin.Dissect.TypedRight
import Hopfkin.Dissect.MovingHole
import Hopfkin.Dissect.Remainder
import Hopfkin.Dissect.ChainRule
import Hopfkin.Dissect.ReadyHoles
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
import Hopfkin.Dissect.SavedStates
import Hopfkin.Dissect.PauseSequences
import Hopfkin.Dissect.OrderTheorems
import Hopfkin.Dissect.CausalCounts

open Hopfkin.Dissect

/-! ### The bialgebra -/

-- Section 2.1: the bialgebra of finite orders, on isomorphism classes, with the coproduct over all cuts. The orders carry
-- labels; for the unlabelled ones take the type of labels to be `Unit`. The instance contains the laws of Figure `fig:bialgebra`.
#check @Hopfkin.Orders.instBialgebraRatH
#print axioms Hopfkin.Orders.instBialgebraRatH
#check @Hopfkin.Orders.comul_of
#print axioms Hopfkin.Orders.comul_of

-- Section 2.2: it is connected and graded by the number of events, so it has an antipode.
#check @Hopfkin.Orders.connected
#print axioms Hopfkin.Orders.connected
#check @Hopfkin.Orders.instHopfAlgebraRatH
#print axioms Hopfkin.Orders.instHopfAlgebraRatH

/-! ### States of a pause -/

-- Theorem 3.1 (`thm:three`): the reachable labellings are the nested pairs of cuts with an antichain between them.
-- The antichain condition is stated as the absence of comparable events in progress. The identification of the types with
-- terms of the iterated coproduct, the form with upward paths and the law for parallel products are paper proofs.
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
-- Naturality in the values is a paper proof.
#check @divide
#print axioms divide

-- Proposition 4.1 (`prop:ready`): holes at ready events. `readyGroup` is the regrouping of states by finished set.
-- `readyEquiv` is (i), with a cut given by its labelling, `readyHoles` is (ii) and `readyDeriv` its case k = 1.
-- Naturality and the product rules after the proposition are paper proofs.
#check @readyGroup
#print axioms readyGroup
#check @readyEquiv
#print axioms readyEquiv
#check @readyHoles
#print axioms readyHoles
#check @readyDeriv
#print axioms readyDeriv

-- Proposition 4.2 (`prop:extra`): the states that a linear traversal misses, with positions numbered along the traversal.
#check @Extra.extraTypes
#print axioms Extra.extraTypes

-- Proposition 4.3 (`thm:rigid`): McBride's `right` on the full one-hole type exists only for chains.
#check @Rigidity.rigid
#print axioms Rigidity.rigid

-- Not in the paper, undoing the derivative on types: for a hole with composable, reversible moves, the one-hole contexts of the quotient are the
-- original contexts, naturally in the values. The positions of a shape are taken to be the arrows out of it.
#check @Hopfkin.MovingHole.derivativeIntegral
#print axioms Hopfkin.MovingHole.derivativeIntegral
#check @Hopfkin.MovingHole.toHole_natural
#print axioms Hopfkin.MovingHole.toHole_natural

-- Theorem 5.2 (`thm:status-antipode`): the remainder determines the middle weights. `remainder_iff` is for abstract cut
-- structures that enumerate down-sets and up-sets with the induced sizes and antichain tests. `Orders.remainder` is the case of
-- finite orders. An operator is given by its values on tests of pairs, over any commutative ring, at one value of `a` and
-- all values of `b`; the paper uses indeterminates.
#check @Middle.remainder_iff
#print axioms Middle.remainder_iff
#check @Hopfkin.Orders.remainder
#print axioms Hopfkin.Orders.remainder
-- The dual identity and Equation 18 (`eq:inverse`), for abstract cut structures.
#check @Middle.other_remainder
#print axioms Middle.other_remainder
#check @Middle.OrderCuts.inverse
#print axioms Middle.OrderCuts.inverse

/-! ### Building orders -/

-- Theorem 6.2 (`thm:substitution`): states of a composite with nonempty blocks, with their values.
-- Naturality in the values is a paper proof.
#check @compPay
#print axioms compPay

-- Proposition 6.3 (`prop:grow`): states after adding a task, without the values. The second summand is given as the states
-- in which the predecessors of the new task are done. That every finite order arises in this way is a paper proof.
#check @cellGrow
#print axioms cellGrow

-- Proposition 6.4 (`prop:readysub`): substitution at ready events, for nonempty blocks that may differ.
-- Naturality and the case of one ready event are paper proofs.
#check @readySubst
#print axioms readySubst

/-! ### The resumable fold -/

-- Proposition 7.1 (`prop:genstack`): a state with one running application is a stack of frames.
#check @OBif.genOneEquiv
#print axioms OBif.genOneEquiv

-- Not in the paper: for independent children, quiescent states are terms of the free monad; closure under bind (nonempty type of local data).
#check @OBif.bindClosed_iff
#print axioms OBif.bindClosed_iff

-- Theorem 7.2 (`thm:exact`): the reachable states are the cuts of the order of starts and finishes, and
-- reachability is inclusion. `endpoint_moves` gives the single moves. The residual order of each state and the count of the
-- remaining moves are paper proofs.
#check @OBif.exact_runs
#print axioms OBif.exact_runs
#check @OBif.endpoint_moves
#print axioms OBif.endpoint_moves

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

-- Not in the paper: the pairs of moves in which the first enables the second, from steps, on states.
#check @Quiet.newly_enabled
#print axioms Quiet.newly_enabled

/-! ### Counted runs

An observation is a timetable of labelled slots. That timetables count the runs written as sequences of
starts and finishes is a paper proof. -/

-- Lemma 10.2 (`lem:glue`): observing across a pause.
#check @Free.E_conv
#print axioms Free.E_conv

-- Theorem 10.1 (`thm:forkjoin`): linear independence, (i) and (ii). Of the last claim, only the relation
-- Equation 27 (`eq:nrelation`) and the fact that N is not fork-join are mechanised.
-- Coefficients are integers here and in `kernel_iff`.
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

-- Corollary 10.3 (`cor:resumed`): runs from a pause. `future` counts the ways to run what remains on a timetable whose begun
-- slots were running at the pause. Stated for a cell of any finite fork-join order; that the states of the fold are such cells
-- is Theorem 7.2, and that the order of the fold is fork-join when its shape orders are is a paper proof.
#check @Free.saved_independence
#print axioms Free.saved_independence
#check @Free.saved_states
#print axioms Free.saved_states

-- Theorem 10.4 (`thm:pauses`): `pauses_determine` is (ii) implies (iii), stated as equal numbers of programs in each class of
-- the laws. `runs_eq_hist` is the formula for counted runs as coefficients. `pauses_square` is the isomorphism for N.
-- That one pause does not suffice, the case of arbitrary orders and cancellation are paper proofs.
#check @Free.pauses_determine
#print axioms Free.pauses_determine
#check @Free.pauses_complete
#print axioms Free.pauses_complete
#check @Free.runs_eq_hist
#print axioms Free.runs_eq_hist
#check @Free.pauses_square
#print axioms Free.pauses_square

-- Proposition 10.5 (`prop:kernel`): a combination of orders has no counted runs iff rewriting it to interval orders by
-- Equation 29 (`eq:square`) gives zero. Stated for unlabelled orders on one finite type.
#check @kernel_iff
#print axioms kernel_iff
#check @straights_exists
#print axioms straights_exists

-- Proposition 10.7 (`prop:cancel`): as in the paper, with a direct proof in place of Leray's theorem. `Unseen` is the hypothesis on the ideal `K`. `cancel_unseen` is the same for
-- any connected graded commutative bialgebra. That the counted runs and logs satisfy the hypothesis is a paper proof.
#check @Hopfkin.Orders.independent_work
#print axioms Hopfkin.Orders.independent_work
#check @Hopfkin.HopfDomain.cancel_unseen
#print axioms Hopfkin.HopfDomain.cancel_unseen

/-! ### Recursive programs -/

-- Theorem 10.10 (`thm:causal`): `same_counts` is the first claim. `causal_equality` is the test: membership in an ideal
-- generated by linear forms, found after as many steps as there are nonterminals. Causal orders are taken up to each height,
-- and the test is a criterion, not an executable procedure. Coefficients are rational.
#check @Hopfkin.Causal.same_counts
#print axioms Hopfkin.Causal.same_counts
#check @Hopfkin.Causal.causal_equality
#print axioms Hopfkin.Causal.causal_equality
