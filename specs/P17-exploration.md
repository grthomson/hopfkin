# P17 exploration (Δ9 C)

Labels: **mechanised** (Lean, no `sorry`) / **checked** (exact enumeration or `decide` on stated
bounds) / **conjectured** (argued, not mechanised or checked) / **refuted** (counterexample given).
Enumeration scripts are standalone in `haskell/explore/` (`ghc -O2 <file>.hs`, base + containers
only, outside the cabal package). No finding contradicts a headline theorem.

## C1. Universal property of cells — answer: only for interval orders; smallest failure 2+2
- **mechanised** — `Dissect/Precubical.lean`.
  - `PreCub` is a precubical set with named coordinates: each cell has active coordinates, and each active coordinate has a lower face (unstart) and an upper face (terminate). Faces at different coordinates commute.
  - `cellCub`: Cell P with unstart and terminate is one. It is the sub-precubical set of the cube on P's positions cut out by the homomorphism condition of Δ8 4(a).
  - `step_mono` and `run_chain`: a machine run moves coordinates up, so the cells of one execution are pointwise comparable.
  - `two_two` and `two_two_runs`: in 2+2 (a<b, c<d), the maximal cells (c done; a, d active) and (a done; b, c active) are incomparable, so no execution passes through both.
- **checked** (`Tracks.hs`, all 4473 labelled orders with ≤ 5 elements): the maximal cells of Cell P form a chain iff P is an interval order (2+2-free).
- **conjectured (paper proof)**:
  - *Interval P.* Maximal cells are the maximal antichains, each with everything below it done. By the Helly property of intervals, each maximal antichain is the set of intervals through one time point. So all maximal cells lie on the canonical track of an interval representation, and Cell P is the track object of that one execution, as for Fahrenberg et al.'s track object of an interval ipomset.
  - *Non-interval P.* Cell P is not the track object of any single execution. A map Cell P → X is a compatible family of executions:
    - every cell (D, A) of P is a cell of the weak-order extension chain(D) ; A ; chain(pending) ⊇ P;
    - so Cell P is the union of Cell Q over interval extensions Q ⊇ P, one track object per ST-trace class (cf. 7(c)).
- So the `Cell.lean` header's "track object" claim holds as stated only for interval orders. For other orders it is a union of track objects.

## C2. Which status structures compose — answer: the good relations (Catalan many)
- **checked** (`Status.hs`). The search covered:
  - every relation R on 2 and 3 statuses (16 and 512);
  - every total order of the statuses;
  - all pairs of posets with ≤ 3 elements (8 isomorphism classes, 64 pairs; counts are isomorphism-invariant, so this covers the 529 labelled pairs).
- Results:
  - (ii) Disjoint union gives the min–max convolution for **every** R and every order.
  - (i) M_{P;Q} = M_P · R · M_Q holds iff R is **good** for the order: R ⊆ ≤, and R s t, s′ ≤ s, t ≤ t′ ⇒ R s′ t′. Equivalently, R is an up-set of the intervals [s, t] of the status chain, ordered by containment.
  - Per order there are 5 and 14 good R, i.e. Catalan(m+1). Up to renaming statuses there are also 5 and 14.
  - **Refuted** along the way: "R monotone" alone is not enough. The matrix indexing also needs R ⊆ ≤, so that the earliest status of P;Q is P's and the latest is Q's.
- **mechanised** — `Dissect/StatusGood.lean`:
  - `glue_good`: for good R, gluing is allowed iff R(latest of P, earliest of Q), and the glued map's earliest and latest statuses are P's and Q's. Summing over states gives the matrix law, by the collapse argument of `Mx_seq`.
  - `good_of_glue`: the converse, using maps on two-element sets.
  - The summed matrix law for general m is checked only; the cell case is `Mx_seq`, mechanised.
- Named good structures:

  | Structure | R |
  |---|---|
  | configurations / n-stage plans | R = ≤ (all intervals) |
  | strict step schedules | R = < |
  | cells (d < a < p) | R = ≤ minus (a, a) |
  | trivial | R = ∅ (only antichains have states) |

- **"At most one active" is no status structure.** Two incomparable actives are never constrained by any R. It is the grade ≤ 1 truncation of the graded cell matrices, which composes by truncating `Mx_seq`.

## C3. Cost of conservativeness — partial (blocked on the corpus)
- **checked** on the one instance that has both orders, the N example of `Constructs.lean` (`pair (pair a b) (pair c d)`, conflicts a–c, b–c, b–d):

  | program | order | configurations | cells |
  |---|---|---|---|
  | N example | event-level (N: a<c, b<c, b<d) | 8 | 21 |
  | N example | row-level ((a∥b);(c∥d)) | 7 | 17 |

  - Lost checkpoint: {b, d} done, with a still pending.
  - Lost cells (a,b,c,d): A D P D, A D P A, P D P D, P D P A.
- **Blocked.** No corpus pairs each test program's eval log with its row-level SP order. A full table needs two things not in the repo:
  - a fixed list of test programs;
  - the syntax → event map assigning log events to rows. `Refine.lean`'s `rowOrd` handles one two-block split, and its header calls the data map an explicit assumption.

## C4. Cointeraction itself — answer: refuted for module contraction; holds for connected convex classes
- **refuted** (`Cointeract.hs`). The A7 statement (δ contracts subterm position sets, i.e. modules) does not satisfy (Δ ⊗ id) δ = m^{1,3} (δ ⊗ δ) Δ at set level:
  - *Subterm blocks:* the smallest failure is a;(b;c) (#LHS 9, #RHS 10). D = {a, b} gives T|D = a;b, whose whole is a block, but {a, b} is not a subterm of a;(b;c).
  - *All modules of the order:* the smallest failure is (a<b) ∥ c (#LHS 12, #RHS 14). {a, c} is a module of T|D for D = {a, c}, but not of T, since b is above a and not above c.
  - The reason: restriction to a configuration creates modules and subterms that do not exist in T. So module δ is not a cointeracting extraction–contraction, and the per-decomposition bijection of the A7 report (`compConfig` on saturated configurations) does not sum to the identity.
- **checked**: with CEFM/FFM-style admissibility the identity holds at set level on all 87 orders with ≤ 5 elements. Admissible here means classes connected and convex, and the quotient again an order.
- **conjectured (paper proof)** of that bijection:
  - (∼, D′) ↦ (D = preimage of D′, ∼|D, ∼|Dᶜ).
  - Convexity and connectedness restrict to D and Dᶜ and extend back, since D is down-closed.
  - A cycle in T/∼ across D and Dᶜ would put an element of Dᶜ below one of D.
- Not mechanised. This changes the A7 report: the cointeraction needs CEFM/FFM's δ, not module contraction.

## C5. One execution class — mechanised
- `Dissect/Swaps.lean`:
  - `runs_connected`: any two runs (linear extensions) are connected by swaps of adjacent incomparable steps (bubble to the front, by induction).
  - `swap_run`: swaps keep runs.
  - `swap_square`: at every swap, (prefix done, both swapped steps active, rest pending) is a cell. So each swap crosses a filled 2-cell.
- The contrasting example is in the header: a mutex has a square's boundary without its interior, giving two execution classes.

## C6. Cost of moves — checked
- Haskell `onePath` (`test/ResumableLaws.hs`), on all 5442 reachable machine states of the 556 terms with ≤ 6 nodes. Every move rebuilds exactly the nodes on one root-to-node path, so it costs at most height + 1.
- It holds by construction of `moves`, which recurses into one child.

## C7. Not received
The Δ9 message ends at "C7. Completing the polynomial reading. (a)".

## Build and axioms
- Full `lake build` passed, 1400 jobs.
- Axioms:
  - `two_two`: `[propext]`;
  - `glue_good`, `good_of_glue`, `cellCub`, `run_chain`, `two_two_runs`: `[propext, Classical.choice, Quot.sound]`;
  - Swaps as in the dissection spec (Δ9 A3).
