# Hopfkin.Dissect

Lean 4 development for the paper *Concurrent Dissection in the Bialgebra of Finite Orders*
(`paper/P17-final-draft-20261712/`). Start with `MainTheorems.lean`, which lists the main theorems with their numbers
and any difference from the paper. `JLAMP.lean` is a wider audit that includes results the paper no longer uses. The project
specifies Lean `v4.29.0-rc1` and mathlib `378b908`.

## Results and declarations

Labels are those of the paper source.

| Result | Lean files and declarations |
|---|---|
| The bialgebra `Hb` (`sec:bialgebra`) | `OrderBialgebra` gives isomorphism classes of finite labelled orders, the `Bialgebra` instance on their span over ℚ, the coproduct on an order (`comul_of`) and the grading by events. `ConnectedHopf` gives the antipode of a connected graded commutative bialgebra, and `OrderTheorems` applies it (`connected`). |
| `thm:three` and the split order `eq:split` | `Poset` gives `configPar` and `configSeq`. `Birkhoff` gives `cellBirkhoff` and `rankLe_iff` for the split order. In `ThreePieces`, `three_pieces` characterises reachable labels for nested cuts. |
| `lem:mark`, `thm:status-antipode` | `MiddleLayer` gives `mark_stable` and `reconstruct` for tests on pairs under abstract cut laws. In `Remainder`, `remainder_iff` assumes enumeration by down-sets and up-sets with the induced sizes and antichain tests. `OrderTheorems` shows that the cuts of finite orders satisfy this (`orderCuts`) and gives `Orders.remainder`. |
| The rules of `tab:rules` | `CellLaws` gives the `F` entries for choice, `∥` and `;` as natural isomorphisms over series-parallel syntax (`cellSumL`, `cellParL`, `cellSeqL`). The `;` entry uses the library's split `(F_P − B^{E_P})·A^{E_Q} + B^{E_P}·F_Q`, not the table's `F_P·A^{E_Q} + B^{E_P}·F⁺_Q`. `Poset` gives the `F¹` entries for `∥` and `;` on shapes (`dissPar`, `dissSeq`). The `F` entry for `∘` is `compPay` in `ChainRule`. The `F⁺` column is not mechanised. |
| Division `eq:rightdiv` and toggling (`sec:division`) | `Division` gives `divide`, `G lt B Z A ≃ ((A ⊕ Z) × DivQuot ν lt B Z A) ⊕ (α → B)`, for any finite order and any selector `ν` (`Selects`). `DivQuot` is indexed by the cells whose selected position is pending, so it is the paper's `Quot_ν` up to regrouping. The involution is `toggleSel_toggleSel`, `isCell_toggleSel` and `toggle`, and `selects_exists` gives a selector for every finite strict order on a nonempty set. |
| Traversal and `thm:rigid` | `TypedRight` gives `right`, `typed` and `rigid` for a finite strict order. The converse uses `single_test` in `Rigidity`. |
| `prop:extra` | `ExtraStates` gives `extra` and `extraTypes` for positions numbered along the linear extension, `fill_cell` for the grouping into fours, and `positive` for the counts, which the paper no longer states. |
| `thm:substitution` | `compCell` in `Comp`, `compPay` in `ChainRule` and `chainDeriv` in `ChainDeriv` cover nonempty blocks. |
| `prop:ready`, `prop:readysub` | `ReadyHoles` gives `readyGroup` (states regrouped by finished set), `readyEquiv` (cuts and antichains), `readyHoles`, `readyDeriv` (one ready event gives the one-hole contexts, for any finite strict order) and `readySubst` for nonempty blocks. Naturality, the product rules and the one-hole case of substitution are paper proofs. |
| Grafting `eq:graft-frame` | `Grafting` gives the natural isomorphisms `graftStates` and `graftFrames`. `MaxDeletion` gives `removeMax_par` and `removeMax_root` for finite labelled orders. |
| `prop:genstack`; quiescent states and the free monad (not in the paper) | `GenStack` gives `genOneEquiv`, `gpathEquiv` and, for chains, `gdisEquivDis`. `FreeFrame` gives `gdisEquivFree` for antichains. In `QuietSubstitution`, `bindClosed_iff` assumes a nonempty type of local data; take the unit type when local data are part of the shape. |
| `thm:exact`, `cor:quiet` | `ExactRuns` gives `exact_runs` and `endpoint_moves`. In `QuietMobius`, `quiet_range` and `quiet_order` identify the quiescent states and their order. `inverse` verifies both matrix products and `reconstructStates` gives the bijection. |
| The fold of `sec:generic` | `RecursiveRun` defines the machine for any ordered bifunctor and proves `run_cata`, `resume_cata`, `progress`, `step_size` and `complete_run` for strict shape orders. |
| Coaction law `eq:coaction`, its indexing only | `Coaction` gives `resumeTwice`: two successive resumptions from the state at a cut correspond to the pairs of nested cuts above it. The linear identity and the counit law are not stated. |
| Resumption and conversion (fusion remark in `sec:residual`) | `RecursiveResume` gives `PS.restore_save` and `resume_saved` for pure folds. In `RecursiveMigration`, `Step.migrate` maps moves under an algebra morphism. `RecursiveFuture` gives `Fits.faithful` for injectivity and `future_lift` for unique lifting of reachable states. |
| `lem:glue` | `E_conv` in `PauseGlue`, with labels and coloured marks. |
| Undoing the derivative on types (`sec:moving`) | `MovingHole` gives `derivativeIntegral` and `toHole_natural` for a groupoid of moves. |
| `prop:grow` | `cellGrow` in `Migration`, without the values. |
| `prop:kernel` | `Ladder` and `LadderBasis` (`straights_exists`, `kernel_iff`), for unlabelled orders on one finite type. |
| `thm:forkjoin` | `free` in `ForkJoinFree` is the induction for marked orders. `ForkJoinLaws` defines programs and proves that isomorphic ones are equal by the laws (`iso_eqv`). `ForkJoinComplete` gives `linear_independence`, `complete` for (i) and `mixtures` for (ii). Observations are timetables of labelled slots; that these count runs written as sequences of starts and finishes is not mechanised. `ForkJoinSharp` gives `eq:nrelation` (`n_relation`, `n_runs`) and `n_not_forkJoin`. That a larger class closed under suborders contains `N` is not mechanised. |
| `cor:resumed` | `SavedStates` gives `saved_independence` and `saved_states` for a cell of any finite fork-join order, from `free` for marked orders. |
| `thm:pauses` | `PauseSequences` gives the types of runs cut at `m` pauses (`Pauses`), `runs_eq_hist` (counted runs are their coefficients), `pauses_determine` (equal numbers of values determine a finite family of fork-join programs), `pauses_complete` for two programs and `pauses_square` for the order `N`. The one-pause example, arbitrary orders and cancellation are paper proofs. |
| `prop:cancel` | `HopfDomain` gives `cancel` (a connected graded commutative Hopf algebra over ℚ has no zero divisors) and `cancel_unseen` for an ideal `K` as in the paper, using `no_masking` in `Masking`. `QuotientBialgebra` shows that the quotient by `K` is a connected graded bialgebra. `OrderTheorems` gives `Orders.independent_work` for finite orders. The applications to counted runs and logs are paper proofs. |
| `thm:causal` | `CausalEquality` gives `ker_subst` (the kernel is generated by linear forms), the iteration `rel`, `rel_card` (it stops after at most as many steps as there are nonterminals) and the test `causal_equality`. `CausalCounts` gives `cls_injective` (different forests are different programs) and `same_counts`. Finitely many labels, rational coefficients, and forests taken up to each height. The test is stated as a criterion; no executable decision procedure is given. |
| `prop:typing` | `TypingRules` gives `convMultiplicative` for (i) and `convGraft`, the law for a grafted order, for any assignments on finite labelled orders. For the type of states these are `cellParL` in `CellLaws` and `graftStates` in `Grafting`. The induction in (iii) is not stated. |
| `prop:res-inv`, `cor:enabled` | `StepInverse` gives `steps_from_prefixes` and `newly_enabled` on states, as matrices indexed by the cuts of one order. The versions on orders are paper proofs. |

## Paper proofs only

Steps that respect pauses (`prop:foldobs`), independent updates, the dual division
`eq:leftdiv`, naturality of division and of substitution, empty blocks, the product law for steps (`sec:batch`),
the limit of step operators (`prop:limit`), `cor:languages`, fusion of successor lists (`sec:residual`), grafting as an integral (`prop:moving`), the diagonal law for one active event,
and `F_N ≅ F_{C₃ ∥ C₁}` (`sec:generic`).

## Companion draft: typed checkpoints for a parallel fold

`Greedy` (not imported by `JLAMP`) gives `rounds_le`, the greedy bound for unit tasks with any
level function increasing along the order, and `rounds_le_height` for finite partial orders.
`FrameMachine` (also not imported by `JLAMP`) defines the frame machine `FStep` over an
ordered bifunctor, with counts and ready lists implicit, and its reading `MS.read` into
`RecursiveRun.PS`. It proves that each step keeps the reading or makes one `Step`
(`fstep_read`), that every `Step` from a reading is made by reading-preserving steps and one
more step (`fstep_complete`), so the readings of machine runs are exactly the runs of `Step`
(`mreach_sound`, `mreach_complete`), that reading inverts rebuilding on reachable states
(`restore_reach`), and that a complete run takes exactly `size x` steps and holds `cata φ v`
(`complete_mrun`, `complete_fresh`).
The draft is `paper/P17-machine-20261223/main.tex`, with the Haskell checks in
`paper/P17-machine-20261223/Scheduler.hs`.
