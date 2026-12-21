# P17 — Dissection for sequential and parallel structures (clowns, jokers, holes)

## Context
McBride's dissection ∂F(C,J) is a one-hole context: done positions ("clowns", type C) on one side of the hole, pending positions ("jokers", type J) on the other. It is defined only for left-to-right (sequential) traversal. We add a parallel product `∥`, whose components may progress independently. Here **σF(C,J)** is a progress state: a split with no focus, where the done positions are closed downward. **∂F(C,J)** is a progress state plus one enabled position as the focus.

The rules below were checked exactly in Python: generating functions in (c, j) agree with direct enumeration on all 2,318 types up to size 3. The rules:

| | σ (progress states) | ∂ (dissections) |
|---|---|---|
| K | 1 | 0 |
| I | c + j | 1 |
| p + q | σp + σq | ∂p + ∂q |
| p ; q (sequential) | σp·q(j) + p(c)·σq − p(c)·q(j)  *(Loday–Ronco)* | ∂p·q(j) + p(c)·∂q  *(McBride / Joni–Rota)* |
| p ∥ q (parallel) | σp·σq  *(multiplicative, CK-type)* | ∂p·σq + σp·∂q  *(derivation relative to σ)* |

Further exact facts:
- On parallel-free types the diagonal is the derivative: ∂F(x,x) = F′(x) (714/714 types).
- With ∥ the diagonal is not the derivative (694 types). Minimal counterexample: I ∥ I has ∂ = 2(c + j), while its divided difference is c + j.
- Take a perfect binary tree of depth 3, where each node is (left OP right) ; I, giving 15 steps, and make the first leaf a hole. The number of resumable states with that hole still pending is 1 when OP = ; and 260 when OP = ∥.

## Terminology (use it in all names, comments and the report)
Use "clowns" and "jokers" only when describing McBride's own work. For ours:
- **Progress (a position's state in an execution).** `done`, `active`, `pending`, matching HDA terminology (terminated / active / not started). Counting variables are d, a, p, where this brief writes c, a, j.
- **Position relative to a focus.** `past`, `future`, `concurrent`, as in Lamport's happened-before. On a total order, `concurrent` is empty.
- **Objects.**
  - A down-closed done set is a `Config` (configuration, as in event structures). This brief calls it `Split`.
  - A configuration plus a set of active positions is a `Cell`, as in HDAs. This brief calls it `Curs`.
  - A cell with exactly one active position is a `Dissection`; keep the name for continuity with the literature.
  - The past/future/concurrent split of a focus is a `CausalSplit`. This brief calls it `Diss3`.
- **Holes.** "Hole" means only an unfilled program hole, as in hopfkin. It is never the active position of a cell.

## Attribution (keep it in the report)
- **McBride, POPL 2008, §§3–6.** The sequential rules for `;` (σ and ∂), the diagonal-equals-derivative result for parallel-free types, `plug`, the stack machine, and the chain rule for composition with total order. In the report, label these items "McBride's result, mechanised here".
  - σ for `;` is exactly the input and output type of his `right`.
  - His suggested semantics is total order with trichotomy (left / hole / right).
- **Foissy–Malvenuto–Patras 2016, Thm 19.** The σ laws on posets (disjoint union is Hopf; join is infinitesimal).
- **Yeats–Zalel 2024** *(Δ7)*. The `par` law: the Hopf algebra of posets (disjoint union; downset ⊗ upset), with CK as the sub-Hopf algebra of forests (roots maximal), §2.3; sub-Hopf closure, Thm 14.
- **Ehrenborg–Readdy 1998** *(Δ7)*. The `seq` law: J(p;q) = J(p) ⋆ J(q), and the Leibniz law for ⋆ with the interior coproduct.
- **Ehrenborg 1996** *(Δ7)*. At A2e(iii): μ = ζ∘S (the Möbius function is the zeta function composed with the antipode).
- **New:** everything involving `∥`, spectators, the substitution theorem, composition with partial orders, holes, effects, the fold theorem, and undo.

## Part A — Lean (in hopfkin, new folder `Hopfkin/Dissect/`)
Narrow Mathlib imports only, never `import Mathlib`. Must not import CK or Grossman–Larson code. Commit nothing without saying so.

- **A1. Syntax and semantics.** Define `SP := K | I | sum | seq | par`. Each shape is a finite poset of positions:
  - `seq` puts every left position before every right position;
  - `par` adds no cross order.

  Define `Split t` (down-closed done set) and `Diss t` (down-closed done set plus a minimal pending focus). Each carries clown and joker sizes.
- **What every law must be (applies to A2–A6).** State each law as a natural isomorphism: polymorphic in the done, active and pending types, so that the isomorphism is a program, as McBride's `right` is. Never state it as an equality of counts or as a bijection of finite sets. For cells, the isomorphism must also commute with the two face maps, unstart (active → pending) and terminate (active → done). The Python checks are counts only; they are evidence, not results.
- **A2. The rules as natural isomorphisms:**
  - `Diss (par p q) ≃ Diss p × Split q ⊕ Split p × Diss q`
  - `Split (par p q) ≃ Split p × Split q`
  - `Diss (seq p q) ≃ Diss p × Shape q ⊕ Shape p × Diss q`
  - the Loday–Ronco form for `Split (seq p q)`
- **A2b. Three-sided dissection** (clowns = strictly below the focus, jokers = strictly above it, spectators = incomparable to it). Checked exactly on all 2,318 types. Define `Diss3 t` and prove:
  - the rules: `seq` gives ∂p·q(j) + p(c)·∂q; `par` gives ∂p·q(s) + p(s)·∂q, i.e. the other side is all spectators;
  - the diagonal: at c = j = s, the count of `Diss3` with n positions is n × (number of shapes);
  - the substitution theorem: `Diss t ≃ Σ_{d : Diss3 t} Split(spectators of d)`, so the progress dissection is the three-sided one with each spectator region replaced by its own progress state. This holds for any finite poset, not only series-parallel ones.
- **A2c. Composition** (`comp p q`: substitute a q-structure at every p-position; the order between blocks comes from p's order). Both items were checked exactly in Python.
  - **Positional chain rule** (68/68 compositions): Diss3(comp p q) = Diss3 p, with Q(c), Q(j), Q(s) substituted for its three roles, times Diss3 q. Blocks below the focus are all clowns, blocks above are all jokers, and incomparable blocks are all spectators. This is McBride's §6 rule extended from total to partial orders.
  - **Progress states** (34/34 compositions where q has no empty shape): Split(comp p q) = S3_p(Q(c), Q(j), σq⁺).
    - S3_p refines Split p with a variable a for "started" positions: an antichain of minimal pending positions.
    - σq⁺ is σq minus the all-done and all-pending states.
    - The hypothesis "q has no empty shape" (q(0) = 0, the usual species hypothesis) is necessary: the formula fails on 19 of the 34 cases that violate it.
- **A2d. Division (conjecture, report only).** McBride's leftmost-hole isomorphism p x ≅ (x, ◁p x) + p Zero needs a unique leftmost position. With `∥` there can be several minimal positions. Determine what replaces it: a sum over enabled positions, i.e. a cover rather than an isomorphism, or a choice function (scheduler). State this precisely; don't mechanise it yet.
- **A2e. Cursor states: an antichain of foci (the central abstraction).**
  - **Definition.** `Curs t` = a down-closed done set D together with a set F of enabled positions. F is automatically an antichain: a "step". Write A_t(c, j, a), with a counting foci. A = (id ⊗ π_antichain ⊗ id)∘Δ², i.e. split twice and keep the middle piece only when it is an antichain.
  - **Specialisations.** a = 0 gives Split. The coefficient of a¹ gives Diss.
  - **Laws.** Each was checked exactly in Python.
    - Sum: additive (68/68).
    - `par`: multiplicative (68/68).
    - `seq`: (A_p − P(c))·Q(j) + P(c)·A_q (68/68).
    - Composition, when q has no empty shape: A_{p∘q} = A_p(Q(c), Q(j), A_q − Q(c) − Q(j)) (34/34).
  - **Prior art: credit it.** `Curs t` is the track object □^P of Fahrenberg–Johansen–Struth–Ziemiański (LMCS 2024): cells are maps P → {not started, active, terminated}. Our `par` law is their HDA tensor. The a-derivative identity ∂_a A_P = Σ_e c^{|↓e|−1} j^{|↑e|−1} A_{inc(e)} (paper proof: mark one focus, and the rest is a cursor state of the incomparable region) is the position-graded form of Brešar–Klavžar–Škrekovski's c′(G) = c(∂G) for median graphs. Ours: the datatype reading, the (c, j) grading, the `seq` and composition laws, and the programs.
  - **Prove** the four laws as natural isomorphisms compatible with the face maps. Composition is the reason this object is needed: Split and Diss of a composite are not closed without it.
  - **Then report:**
    - (i) Piponi–Yorgey's n-ary dissection (MPC 2015, §7.4) as Curs of the grid poset structure × n passes, with one focus per pass.
    - (ii) The step relation (which pass moves, and when a pass is blocked by the one ahead), as the candidate for their generalised `right`.
    - (iii) Check by `decide`, on small posets, the classical fact that the Möbius function of the lattice of down-closed sets is (−1)^|F| on steps and 0 otherwise.
- **A3. Diagonal.** For parallel-free `t`, the number of dissections with n positions equals n × (number of shapes with n positions). Prove the counterexample `I ∥ I` by `decide`.
- **A4. Machine.** Define `step` on `Split`: move one enabled pending position to done. Prove:
  - the states reachable from all-pending are exactly `Split t`;
  - with hole positions frozen, the reachable states are exactly the splits whose done set avoids the holes' up-closure;
  - after filling, the machine reaches the completed state.

  Then link to the existing checkpoint theorem (Thm 2/2a) if the statement allows it; otherwise say precisely why not.
- **A5. Effect rows choose the product.** From each component's effect row, build `par` if the two rows are independent and `seq` otherwise. Prove that the resulting `Split` equals the down-closed sets of the true dependence order. That makes the type-derived resumable states exactly the sound ones.
- **A6. Fold theorem** (the initial-algebra statement).
  - **A6a.** Add a rule node: `rule r p` means premises `p`, then one root step tagged `r`. Prove that its progress states are exactly the CK cocycle law for B+:
    - `Split (rule r p) ≃ Split p ⊕ Unit`;
    - in the first case the root is pending and the premises are in any progress state (σp·j); in the second everything is done (p(c)·c).

    This identifies McBride's rule for adding a root with the CK cocycle law.
  - **A6b.** Define a *resumable interpretation*: a target with operations `parM`, `seqM`, `rootM r` and a split map (done, pending). It must satisfy three local laws:
    - the split of `parM` is multiplicative;
    - the split of `seqM` follows Loday–Ronco;
    - the split of `rootM r` follows the cocycle law.

    Prove by induction that the unique fold from the syntax commutes with splitting: the semantic splits of `⟦t⟧` are exactly the images of `Split t`. The restriction of a series-parallel term to a subset of its positions is again a series-parallel term; use that to interpret the done and pending parts. Do **not** attempt a general existence proof for an initial object with both products. Prove the theorem only for this concrete syntax.
  - **A6c.** For hopfkin's actual constructs (let, application, `eff`, `rep`, hole), classify which local law each satisfies, and under which effect-row condition. Write this up as a short report, with `decide` checks on small instances; no full mechanisation yet. The expected pattern is that a construct passes exactly when its premises are combined with `par` only where their effects commute. Report any counterexample to that pattern prominently.
- **Tests:** the I ∥ I counterexample, the 1 vs 260 tree counts, and a few rule instances by `decide`. Exact checks only; no random generation.

## Part B — Haskell prototype (required; do it after A2e)
Write a generic `Dissect` class with instances for K, I, :+:, :*: (sequential) and a new :||: (parallel). Write a generic machine `next :: σ p c j -> [(j, ∂ p c j)]`: there can be several enabled foci, and McBride's single `right` becomes a choice. Demo: a parallel fold over a tree where one leaf is a hole. Show that the machine keeps working elsewhere, then resumes after the hole is filled.

## Order of work
**Stage 1 (A1, A2, A2b, A3, A6a): done and mechanised.**

**Stage 2, in this order:**
0. **Clean-up of Stage 1.**
   - (a) Rename to the Terminology section: `Split` → `Config`, `Diss3` → `CausalSplit`, clown/joker/spectator → done/pending/concurrent, and so on.
   - (b) Use three-component weights (done, active, pending), so the focus is counted as active. This removes the "subtract 1" convention.
   - (c) Naturality. For each Stage 1 equivalence, prove a transport lemma: the canonical bijection on positions (e.g. positions of `par p q` = positions of p ⊕ positions of q) carries each position's status (done/active/pending, or past/future/concurrent) to the same status. That turns each equivalence of finite sets into a natural isomorphism of the polynomial functors, polymorphic in the done/active/pending types.
   - (d) *(Δ1)* Get the parallel-free `Diss ≅ CausalSplit` as a corollary of the natural substitution theorem: the concurrent region is empty and `Config(∅) = Unit`. Relabel past ↦ done and future ↦ pending. No separate proof.
   - (e) *(Δ1)* Restate the diagonal laws as natural isomorphisms with the derivative functor ∂F(X) = Σ (s : Shape) (e : Pos s), (Pos s ∖ {e} → X):
     - `CausalSplit` with past = future = concurrent = X is ≅ ∂F for all SP types;
     - `Diss` with done = pending = X is ≅ ∂F for parallel-free types (McBride §5).

     Keep the count versions as corollaries. Keep the I ∥ I non-isomorphism as a cardinality check.
1. **A2e** (`Cell`, with its four laws as natural isomorphisms compatible with the face maps), then **A2c** (composition), which needs `Cell`.
2. **A4**, on `Cell`. Include the frozen-hole recursion h(d+1) = h(d)·a(d) for the tree T_{d+1} = rule(T_d ∥ T_d), where a(d) = #Config(T_d).
   - Expected: h = 1, 2, 10, 260 for d = 0..3, and a = 2, 5, 26, 677.
   - In sequence, h = 1 at every depth.
3. *(Δ4)* **Confirm** the status of Δ1 (0d, 0e) and of Δ3(ii), the nested-state theorem; do any part not done.
4. *(Δ4)* **Heterogeneous composition.** Generalise `compCell` / `compConfig` so that each outer position e carries its own non-empty block poset Q_e (a lexicographic sum); the homogeneous case is a corollary. Derive the **nested-state theorem**: for T_{d+1} = rule(T_d ∥ T_d) with blocks (T_d, T_d, point), `Cell(T_{d+1})` is naturally isomorphic to an outer cell of rule(I ∥ I) whose positions hold the children's cells (the state type of `pcata`).
5. *(Δ4)* **A5, refined: the bridge to hopfkin.**
   - Map a term (with effect rows) to the dependence order of its effect events, on general finite strict orders (no SP requirement). Two events are ordered when there is a data dependence or their effect rows don't commute.
   - Prove that every evaluation log of the term, in hopfkin's semantics, is a linear extension of that order.
   - Link to Thm 2/2a: the sound checkpoints of `resume_family` are exactly the configurations of that order. If the statement doesn't line up, say precisely where.
   - Where the order is series-parallel, show it is the one built by choosing `par` for commuting rows and `seq` otherwise.
6. *(Δ4)* Run a **full `lake build`** and report the result.

Stop and report after step 6, with each item's status (mechanised / checked / conjectured) and any changed statement.

**Δ5 (carries the parts of Δ2/Δ3 that never arrived), in this order:**
7. **Undo in the machine** (rest of Δ3(i)). Add `unstart` (active → pending) as a step, and causal-consistent undo of a done position, allowed only when it is maximal in the configuration (no done position above it). Prove the reverse moves stay inside `Cell t`, and that forward and reverse moves are mutually inverse face maps.
8. **A5b, short corollaries.**
   - (a) Refinement: if an order R contains every relation of `termOrd`, every configuration of R is a sound checkpoint (configurations of a finer order are configurations of the coarser; then `config_checkpoint`).
   - (b) Rows are sound: the order built from whole effect rows (par if rows commute, seq otherwise) refines the event-level order; so its configurations are sound checkpoints, and `mixed_not_seq` shows it can be strictly conservative.
   - (c) Data plus effects: full order = transitive closure of data dependence (children before parent) and `termOrd`; by (a) its configurations are sound checkpoints. If the syntax → events map (copies from `box`/`rep` tracked by site keys) would take more than a few hundred lines, state it as an explicit assumption and report.
   - (d) Make symmetry of independence a lemma or field of `EffCtx` if that doesn't disturb Core; otherwise keep it as a hypothesis and note it.
9. **A6b, the fold theorem**, as specified, for the concrete SP syntax with rule nodes. Decision point for how central the Hopf algebra is. Time-boxed: if not converging, stop and report exactly which law and which case blocks it. **Stop and report after A6b.**

Afterwards, in this order: **Part B**, **A6c**, **A7**, **A2d** (report only).

**Δ6, in this order:**
10. Run a **full `lake build`** and report.
11. **A6b′ (converse).** If the fold commutes with splitting for every term, the three local laws (with the unit laws) hold on the image of the fold. With `fold_split`: `resumable_iff_laws` — an interpretation is resumable exactly when its laws hold on folded terms.
12. **A6b″ (instances).**
    - (a) Pomsets: target = finite labelled strict orders; `parM` disjoint union, `seqM` series composition, `rootM r x` = x followed by an r event; split = (restriction to a down-closed set, restriction to the rest). Prove the laws; check that the fold of t is t's dependence order.
    - (b) Effect logs (report first): target = sets of effect logs as hopfkin's evaluator produces them; par = shuffle, seq = concatenation, rule appends; split factorises each log at a common set of events. Prove the laws, or report precisely which law fails and why.
    - (c) Connes–Kreimer: in a new folder `Hopfkin/Bridges/` (may import Dissect and the CK code; Core and Hyper still may not), show the par/rule fragment is a CK instance, or that the fold theorem specialises to CK's universal property for B₊. If the existing CK code doesn't fit, state the correspondence precisely and report.
13. **Part B** (Haskell), as specified in Δ5. **Stop and report after Part B**, including the results of steps 10–12.

**Vocabulary (Δ6):** call the local laws "bialgebra / infinitesimal / cocycle laws". Say "Hopf" only where an antipode is involved.

**Δ7 addendum** (the main Δ7 message, with items 1(a) and 3, has not arrived; only this addendum):
- 1(b), CK: in the header of `Bridges/CK.lean`, note that CK is the sub-Hopf algebra of forests (roots maximal) in the Hopf algebra of posets (disjoint union; downset ⊗ upset), citing Yeats–Zalel 2024 §2.3. State `ck_fold_split` as that embedding applied to the fold. No new proof.
- 2, A6c: add a column "closed under splitting": for each construct, are the done and pending parts of any structure it generates again generated by the same constructs (products allowed)? This is the sub-Hopf question of Yeats–Zalel Thm 14 and Foissy's classification. Check `rep` and each hole kind by `decide` on small instances; report failures prominently.
- 4, A2d: relate both candidates to the configuration lattice J(P) (downsets ordered by inclusion). One-hole division = first cover of the unique increasing chain when each cover D ⋖ D∪{e} is labelled by e's planar number. Antichain division = the bottom Boolean interval [∅, min P]. Say which one satisfies a chain rule under composition.
- 5 (report only), lattice view, by `decide` on the test types: Config ≅ elements of J(P), Dissection ≅ covers, Cell ≅ Boolean intervals; J(p∥q) ≅ J(p) × J(q); J(p;q) ≅ J(p) ⋆ J(q) (top of J(p) glued to bottom of J(q)); the `;` law is the Leibniz law for ⋆ with the interior coproduct (Ehrenborg–Readdy 1998).
- Attribution section: add Ehrenborg 1996 (μ = ζ∘S) at A2e(iii), Yeats–Zalel 2024 at the par law, Ehrenborg–Readdy 1998 at the seq law.

## Part B, refined (Δ5; Haskell, required, new folder `haskell/` separate from the Lean build)
- Type families over GHC.Generics (`V1`, `U1`, `K1`, `Par1`, `:+:`, `:*:` for seq, `:.:`), plus a new `:||:` for par.
- `Config f d p`, `Dissection f d a p`, `Cell f d a p`, following the Lean definitions.
- `next :: Cell f d a p -> [...]` listing the enabled moves, plus `plug`, `terminate`, `unstart`.
- `pcata :: (f v -> v) -> μ f -> v` whose state is a tree of cells (as in `nestedT`); must agree with McBride's `tcata` on parallel-free functors.
- Each Lean law as a pair of functions, checked exhaustively at small sizes with SmallCheck or LeanCheck. No random testing.
- Demo: a parallel tree fold whose leaves may be unfilled holes (IVars from monad-par, or MVars): works around a hole, checkpoints as a `Cell`, resumes after the fill. Optionally fairness with an infinite subtree.

## A7 (Δ5; new; report first)
Two coproducts: Δ, the checkpoint split (done ⊗ pending); δ, extraction–contraction (context with holes ⊗ fillers, the transpose of `comp`). State their cointeraction law for the concrete syntax, following Calaque–Ebrahimi-Fard–Manchon (trees) and Foissy (quasi-posets). Check small instances by `decide`; mechanise only if clean. Operational reading: filling and resuming commute at block granularity.

## Report back
For each item, mark it mechanised / checked / conjectured. Report anything in A2 or A5 that needed a changed statement.

## Deltas sent
**Δ8 (consolidated)**. Replaces the main Δ7, Δ7b and the earlier Δ8, Δ8b and Δ8c, so their texts are dropped here. Their results stay under Status / Δ8. Skip anything already applied. Lean: prove as much as is useful. Haskell: small and clean (rules in step 8). Narrow Mathlib imports. "Hopf" only where an antipode is used. Commit nothing beyond step 0 without saying so.
0. Full `lake build`. If it passes, confirm `.claude/` and `haskell/.deps/` are git-ignored, show `git status`, and commit everything so far on a new branch `p17-dissection`. Don't push.
1. Factoring and correctness.
   - (a) `resumable_factors_pom`: for every algebra satisfying the laws, terms with isomorphic dependence orders have equal folds. If extra laws are needed (associativity, units, commutativity of par), name them and prove that version.
   - (b) Scheduler independence: every complete run of the machine from all-pending to all-done, under any choice of enabled position at each step, yields fold. Give its name if it already exists.
   - (c) `Bridges/CK.lean` header: list each restated definition with its source file and commit in ck-process-lab, and say whether forests are planar or commutative. Add a note: Kock 2017's bialgebra of P-trees (operadic trees with open leaves; not connected; its B₊ are not Hochschild cocycles) maps onto CK by taking cores. Our all-par case is that core image, not Kock's bialgebra itself.
2. **A7, over posets.**
   - Report first, in a few lines: the cointeraction of the checkpoint coproduct with extraction–contraction, and whether it is `compConfig` summed over decompositions. Contraction collapses the positions of a subterm, a module of the dependence order, hence convex, so the result is again a poset. Cite Fauvet–Foissy–Manchon 2017 for the general quasi-order version, but don't generalise to quasi-orders.
   - Then mechanise the corollary: if an interpretation is resumable and σ replaces actions by non-empty terms, then Cell(σ t) ≅ the cells of t whose active actions carry proper cells of their replacements, and fold respects this. Give the counterexample for an empty replacement.
   - Add an explicit atomic constructor only if the report shows it adds something beyond the composition law.
   - In-flight corollary: derive from `fold_split` and `compConfig` that any resumable fold respects checkpoints at cells (done, active, pending). No many-object reformulation.
3. **A6d, growth law.** `grow S P` adds one new element above the down-closure D(S) of S ⊆ P, incomparable to everything else (Yeats–Zalel's growth step).
   - (a) Config(grow S P) ≃ Config P ⊕ {D ∈ Config P | D(S) ⊆ D}, naturally. S = ∅ is par with one element; S = all of P is the rule/cocycle law.
   - (b) Every finite order is a growth term (linear extension, S = predecessors).
   - (c) Fold theorem and converse for growth terms: an interpretation with `growM S` commutes with splitting iff it satisfies (a)'s law and the units.
   - (d) Growth steps whose new elements are incomparable commute, so the fold depends only on the order. State the commutation law the interpretation needs.
   - (e) Test on the N order from `pair (pair a b) (pair c d)` with conflicts a–c, b–c, b–d (8 configurations).
   - (f) Show that the SP laws (par, seq, rule) are special cases after translating SP terms to growth terms.
4. **Status classifiers.**
   - (a) Σ₂ = {d,p} with allowed pairs {dd,dp,pp}; Σ = {d,a,p} with allowed pairs {dd,da,dp,ap,pp}. Prove, naturally in the done/active/pending types, that Config P ≃ Hom((P,<), Σ₂) and Cell P ≃ Hom((P,<), Σ).
   - (b) Re-derive the cell laws from these:
     - disjoint union gives the product;
     - ordinal sum glues two maps iff (latest status of the first, earliest of the second) is allowed;
     - lexicographic sum gives the composition law, with non-empty blocks.
   - (c) Matrix form: M_P(s,t) counts the homomorphisms with earliest status s and latest status t, graded by the number of active positions. Prove M_{P;Q} = M_P · R · M_Q (R the allowed-pairs matrix) and M_{P∥Q} = the min–max convolution. Note in the statement that the part with no active positions is Loday–Ronco, the part with one active position is McBride's (Joni–Rota) rule, and Q = a single position gives the B₊ cocycle. (Python: all 529 pairs of posets with ≤ 3 elements.)
   - (d) Comments only: the checkpoint coproduct is the Joni–Rota incidence coalgebra of the configuration lattice.
5. **Ordered containers.**
   - (a) An ordered finitary container has shapes and, for each shape, a finite poset of positions. SP descriptions denote them: + is the sum; ; and ∥ are the product with ordinal sum / disjoint union; ∘ is composition with the lexicographic order; rule nodes and recursion give trees with the tree order.
   - (b) Config and Cell as sub-containers of F(D+P) and F(D+A+P), derived from the general-poset results.
   - (c) Config is functorial for container morphisms with order-preserving position maps. Report what Cell needs (no two comparable positions sent to the same position).
   - (d) Report only: Abbott et al.'s derivative is the same construction without the order condition. Traversable is the linear-order case (Bird et al. 2013). Directed containers (Ahman–Chapman–Uustalu) have a rooted position preorder, so they cannot express par when events are the positions; with cells as positions they can (hunt M5; corrected in Δ11).
   - Out of scope: infinite positions, indexed containers, groupoids.
6. **Smaller Lean items.**
   - (a) `rep` with parallel copies is closed under splitting whenever its body's family is. Report the sequential-copies counterexample as the reason for `rep_unfolds`.
   - (b) A2d antichain division p x ≅ p 0 + Σ_{k≥1} x^k × ◁ₖp x, and its chain rule min(p∘q) = Σ_{e ∈ min p} min q_e for non-empty blocks.
   - (c) Distributed checkpoints: Config P ≃ {(D_S, D_T) ∈ Config(P|S) × Config(P|T) | D_S ∪ D_T down-closed}. It is the whole product iff S and T are pairwise incomparable. The par law is a special case. Cite Chandy–Lamport 1985.
   - (d) Lattice-view correction: J(p;q) is the gluing of J(p) and J(q) (top identified with bottom), not Stanley's star product, which deletes the glue point.
     - Check by decide that gluing(P,Q) = P ∗ C₃ ∗ Q.
     - Check that Ehrenborg–Readdy's Leibniz law gives Δ̄(gluing P Q) = Δ̄P·Q + P⊗Q + P·Δ̄Q, where the P⊗Q term is the glue point, i.e. our seq law.
     - Attribution: Foissy–Malvenuto–Patras Thm 19 primary; Ehrenborg–Readdy via this derivation.
7. **Logs.**
   - (a) Step logs are not resumable (decide).
   - (b) Keyed interleaving logs are resumable.
   - (c) Aceto 1991; cell-machine runs are ST-traces; prove if cheap.

   Stop and report after 7. Mark each item mechanised, checked or conjectured; give any statement changed, the full-build result and the axioms. Do step 8 only after the next message.
8. Haskell (after the next message):
   - (a) Exhaustive pcata/tcata checks to size n.
   - (b) Fresh clone builds with one command, no `cabal update`.
   - (c) Resumable class: passing instances pomsets, the demo's fold and keyed logs; failing instances plain logs and step logs.
   - (d) refine, both directions.
   - (e) Checkpoint-to-file demo.
   - Rules: new library code only in `Resumable.hs` and `Refine.hs`; no new dependencies; Show/Read; no new type-level machinery; short modules.

**Δ9.** A long run: close out Δ8, top up the Haskell, then explore within the bounds below. Record this delta here. Write exploration findings to `specs/P17-exploration.md` as you go, each labelled mechanised / checked / conjectured / refuted. Prefer a counterexample to a vague positive. Same rules as before: narrow Mathlib imports, "Hopf" only where an antipode is used, no commits beyond those named here without saying so. Stop early and report only if a finding contradicts a headline theorem (resumable_iff_laws, the cell laws, composition, the fold and growth theorems).
- **A. Close Δ8.**
  - A1. At the top of the final report, one line per item of the consolidated Δ8 (1(a)–7 and step 8): status, Lean or Haskell names, and any changed statement.
  - A2. Finish any item that is conjectured or partial, or give the counterexample and the corrected statement.
  - A3. Full `lake build`, `#print axioms` on every new theorem, commit on `p17-dissection` (no push).
- **B. Haskell top-up.** If missing, add to the existing Resumable module: keyed interleaving logs as a passing instance; plain interleaving logs and step logs as failing instances, with the law checks showing the failures. The step-log failure is the size-6 pair (a;a)∥(a;a)∥(a;a) vs (a;a)∥((a∥a);(a∥a)). No new modules, no new dependencies. Commit when all checks pass.
- **C. Exploration.** Spend effort in proportion to how much the answer would change the paper.
  - C1. Universal property of cells. Define a minimal precubical set (an HDA without labels) in Lean, with face maps for unstart and terminate. Is Cell P with its face maps the free precubical set generated by P, i.e. do executions of P in a precubical set X correspond to maps Cell P → X? Compare with the track object of Fahrenberg et al. (for interval ipomsets). Decide: holds for all finite posets / only for interval orders / fails (smallest counterexample).
  - C2. Which status structures compose? A status structure is a finite set of statuses with an allowed-pairs relation R; the states of P are the homomorphisms (P,<) → (S,R). Exhaustively over all relations on 2 and 3 statuses, decide for which R (i) sequential composition gives a matrix law M_{P;Q} = M_P·R·M_Q for some order on the statuses, and (ii) parallel composition gives a min–max convolution. Characterise the good R and name the meaningful ones (configurations, cells, at most one active, n-stage plans, strict step schedules). Check on posets with ≤ 3 elements; prove the characterisation if it is clean.
  - C3. Cost of conservativeness. On every eval log of the existing test programs, build the exact event-level dependence order (the growth terms of A6d) and the row-level SP order. Per program, report the numbers of configurations and cells of each, and which checkpoints the row-level order loses. A table for the paper; no new theory.
  - C4. Cointeraction itself. If the A7 report gave a clean statement, mechanise the cointeraction identity at the level of sets (a natural bijection), over SP terms with module contraction. If not, say why in a few lines.
  - C5. One execution class. Prove that any two complete runs of the machine on a finite order are connected by swapping adjacent incomparable steps, each swap crossing a filled 2-cell. As a comment, give the contrasting example outside our model: two effects that commute but can't overlap (a square's boundary without its interior).
  - C6. Cost of moves. Each machine move touches one root-to-leaf path of the cell tree, so its cost is bounded by the nesting depth (Lean, or a checked Haskell property).
  - C7. "Completing the polynomial reading. (a)" — **the message was cut off here; C7 was not received.**

**Δ11.** Promote the core hunt results (research/hunt/RESULTS.md). Main session only; one lean-reviewer run at the end. Commit on `p17-dissection` only when everything builds, and say so before committing. Narrow Mathlib imports.
- **A. Lean.**
  - A1. Move the hunt's G4 square (`isCell_add`, `square_union`, `square_inter`, `square_run`, `run_in_square`) into `Hopfkin/Dissect/Square.lean`; recompile.
  - A2. G5: P is keyed iff the log map Config → trace coalgebra is a coalgebra morphism, against Core's `TraceEq` and Dissect's `keyed_split` / `osum_log`.
  - A3. Hunt II(B) (pointer-ST kernel = 2+2 relations), staged, reporting after each stage: (i) runs ↔ (pointer word, bijection), coefficient = ext(P, I_w); (ii) every 2+2 relation is killed (reuse `straighten22` / `straighten12`); (iii) straightening terminates in interval orders; (iv) images of interval orders are linearly independent (triangularity). Stop at the first stage needing more than about a day's work and report what it needs.
- **B. Exact checks** (posets n ≤ 5; n = 6 if under a minute).
  - B1. Is the kernel of start/finish logs *without* pointers exactly R_{2+2} + R_{3+1} (the semiorder rung)?
  - B2. Bounded workers: for C = interval orders of width ≤ k (k = 1, 2, 3), check that the kernel is a bi-ideal (hunt M1's criteria), give its dimensions, and say which log format or schedule it corresponds to.
- **C. Haskell**, small and clean: one function `straighten :: [Pattern] -> Program -> NormalForm` (forbidden patterns as input). Tests: interval rung [2+2] gives 1, 1, 2, 5, 15, 53 normal forms; semiorder rung [2+2, 3+1] gives Catalan numbers. Use it as the ST-equivalence checker. No other Haskell changes.
- **D. Spec and paper (text only).**
  - This file: a Δ11 Status section; correct "directed containers cannot express ∥" (5(d)) to "…when events are the positions; with cells as positions they can (hunt M5)"; record hunt S1(C) as a limit on ∘.
  - `paper/P17-theorems.md`: rows for the ladder (with B1, B2), II(B) (status per stage), G4, G5, S1(A) (§9 row → proved, cite Fauvet–Foissy–Manchon), S2(C) as an open conjecture. One remark each: M3 (Turi–Plotkin gives the ideal half; checkpoints give the coideal half), M4's negatives, M5 (dataflow comonad on chains; cells as positions in general).
  - Prior art, not read in full: Malvenuto–Reutenauer (arXiv 0905.3508), Foissy (arXiv 1101.5231), Foissy–Malvenuto–Patras (arXiv 1612.00303), Féray (doi 10.46298/dmtcs.6344), Fahrenberg–Johansen–Struth–Ziemiański (doi 10.1017/S0960129521000293).
  - Defer hunt G1's cell growth law to the build-systems delta.
- **E.** Before reporting, run the lean-reviewer on the new Lean files and include its table. One status line per item.

**Δ11b.** Finish the ladder. Main session; commit after a full build, saying so first.
- **1. Lean, II(B) in ext form** (stage (i) skipped for now):
  - (ii′) For every induced 2+2 relation ρ and every interval order Q, ext(ρ, Q) = 0 (reuse `straighten22` / `straighten12`).
  - (iii) Straightening terminates in a combination of interval orders.
  - (iv) The matrix ext(P, Q) over interval orders P, Q is triangular with nonzero diagonal: ext(P, Q) ≠ 0 ⇒ Q has at least P's comparabilities; the diagonal is |Aut Q|.
  - Conclude: the common kernel of ext(·, Q), Q interval, is spanned by the 2+2 relations. Record stage (i) (runs ↔ pointer words, coefficient = ext(P, I_w)) as a paper-proved bridge lemma.
- **2. Checks** (posets n ≤ 5, `research/d11/ladder.py`):
  - a. k-worker generators: is the width ≤ k kernel spanned by the 2+2 relations plus expansion relations for an antichain of k+1 events? Each A_{k+1} is expanded into its width ≤ k refinements, with signs as computed. For k = 1, confirm this is Milner's a∥b = a;b + b;a and its generalisations. State the generators explicitly.
  - b. Start/finish logs without pointers: is their kernel an ideal for ∥? A coideal for the checkpoint coproduct? Give witnesses where it fails.
  - c. Restricted to FIFO runs, do start/finish logs without pointers give exactly the semiorder rung?
- **3. Paper, §10.** Correct the ladder table: start/finish without pointers is off the ladder unless completions are FIFO. Add the worker axis with the B2 table and the generators from 2a.

**Δ13 (exploration).** Faà di Bruno. Exact checks first; Lean only if they pass. No hunt.
- F1 On chains, is hunt S1-1's grouping coproduct δ the (noncommutative) Faà di Bruno bialgebra? Compare coefficients with the Faà di Bruno coproduct up to n = 6 (Figueroa–Gracia-Bondía–Várilly, arXiv math/0508337; Calaque–Ebrahimi-Fard–Manchon).
- F2 Cell formula: for posets ≤ 5 and each admissible grouping ∼, test whether in-flight states of P correspond bijectively to (in-flight state of P/∼) × (a non-trivial in-progress state of each active chunk). Report every failure with its witness, and how it relates to S1(C).
- F3 On chains, is δ's antipode (S1-1(B)) compositional inversion (Lagrange) of the corresponding series? Check to n = 6. [Correction: S1-1(B) is the antipode of the checkpoint coproduct Δ, expressed through δ; it is not δ's antipode. See the Δ13 status.]
- **Text pass (sent after Δ13, before Δ12).** Commit Δ11b and Δ13's script and spec status. Then edit the spec and paper only, no Lean for F1/F3:
  - Worker-axis family. k = 1: Milner's expansion law alone. 2 ≤ k < ∞: 2+2 plus the expansion law of A_{k+1}. k = ∞: 2+2 alone. Status: checked k ≤ 3, n ≤ 5.
  - Limit of the ladder: SF is a bi-ideal but not a shape-class kernel. Open problem: classify compositional observations beyond shape classes. With FIFO completions it equals the semiorder rung.
  - Composition dichotomy row (δ: cointeracts and is FdB on chains; ∘: cell formula exactly for modules, no cointeraction), plus the F3 remark.
  - Correct any text that calls S1-1(B) the antipode of δ.
  - Then start Δ12.
- Report results; no paper text until they have been looked at.

**Δ12.** Dynamic execution: growth, migration, build systems, evaluation. Main session; one lean-reviewer run at the end. Commit on `p17-dissection` only when everything builds, and say so before committing. Narrow Mathlib imports. Keep the Haskell small. Queued after Δ11.
- **0.** Definitions go verbatim into a new "Δ12 Dynamic execution" section below. The paper uses these terms.
- **A. Lean.**
  - A1 Migration for all executions. On the same events, Cell P ⊆ Cell P′ ↔ (<_{P′} ⊆ <_P). With added events, every cell of P (new events pending) is a cell of P′ iff the restriction of P′ to the old events has no extra dependencies and no old event lies above a new event.
  - A2 Migration for one execution: a change is admissible at c iff c is reachable in P′ (from `reach_iff_cell`).
  - A3 Growth is admissible: every discovery is admissible at the state where it happens. Cell(grow S P) ≅ Cell P ⊕ {d,a} × Cell(P∖↓S) (hunt G1; move its proof into Lean, next to `configGrow`).
  - A4 Main theorem: keyed-log resumption is correct for dynamic executions. Replaying the log (machine steps plus change markers) against the code reconstructs the current state and order, and continuing from there is a correct run of the current order. Build on `resumable_iff_laws` and the keyed-log results. Report any hypothesis that has to be added.
  - A5 Compositionality: admissibility can be checked per ∥-component. At a quiescent checkpoint D, migration replaces the residual P|Dᶜ by P′|Dᶜ in the coproduct term.
- **B. Build systems (the original Δ10 aim, Haskell).** Add minimal copies of Build Systems à la Carte's Task, Tasks and Store for static-dependency (Applicative) tasks. Add a parallel scheduler over cells and checkpointing with in-flight tasks. Check BSalC Definition 3.1 (correctness) exhaustively for builds resumed from every reachable state of small task graphs. Dynamic dependencies are discovery steps (A3). Before claiming a gap in BSalC, check the JFP version (doi 10.1017/S0956796820000088) for parallelism and resumption, and say what it covers.
- **C. Exact evaluation (Haskell; sizes ≤ 5, 6 if under a few minutes).**
  - C1 Crash-and-resume per log format (interleaving, step, start/finish, pointer-ST, keyed pointer-ST): failures per format, with the smallest witness.
  - C2 Migration: for all pairs P, P′ and all reachable states of P, check that "admissible at c" predicts exactly when resuming under P′ succeeds.
  - C3 Log cost: bits per event per format, against the number of runs consistent with one log.
  - C4 Checker timing for straighten (interval rung), sizes 4–7; report the growth honestly.
  - C5 Case study: this repo's Lean module import graph (from lake) as a build. Crash at sampled states and resume from each log format. Also apply one migration mid-build (remove a dependency; add a module on top).
- **D. Paper and spec.** `paper/P17-theorems.md` rows for A1–A5, B and C1–C5, with status. A short motivation note in the spec on durable execution:
  - Temporal resumes workflows by replaying event history. Its completion events record the ids of the matching scheduled and started events (nodejs.temporal.io … IActivityTaskCompletedEventAttributes), so its history is a keyed pointer-ST log.
  - Workflow code must be deterministic. Code changes in flight need versioning, with patch markers recorded in history (docs.temporal.io/develop/go/workflows/versioning).
  - A1/A2 give an exact admissibility criterion, and A4 covers discovered work. No claims about timeouts, retries or scale.
  - Note (do not prove): check whether hopfkin Core's revision of filled holes is an instance of an order change, and say so in one sentence either way.
  - **Paper presentation** (added on resend):
    - Open with the three-rule state table: event: p/a/d; P∥Q: pairs; P;Q: a P-state with Q all pending, or P all done with a Q-state.
    - Derive from it: checkpoints (no active), dissections (one active; McBride on chains), B₊ (the ; rule with a single event), and the bialgebra laws (counting; overlaps give the minus signs).
    - State that McBride's left/right becomes done/pending, fixed by the dependency order rather than by syntactic position.
- **E.** Before reporting, run the lean-reviewer on the new Lean files and include its table. One status line per item.

**Δ14.** Close the proof gaps, interleaved with the paper: do these between sections, not instead of them. Report status lines. Commit only after a full build, saying so first.
- **1** (small; after §3 is reviewed):
  - (a) Prove that A4's discovery steps are exactly A3's growth steps (grow S P with ↓S terminated).
  - (b) Bridge `keyed_iff` to `keyed_split` / `osum_log`.
  - (c) Move Δ12 B, C1 and C2 into the test suite (exhaustive at sizes under a minute); report the test count.
- **2** (main; alongside §4–§6): mechanise bridge lemma II(A), runs ↔ (pointer word w, order-preserving bijection P → I_w), so the coefficients of Φ_ST are ext(P, I_w). Combine with `kernel_iff` to state ker Φ_ST = span of the 2+2 relations. Stage it and report after each stage; stop if a stage needs more than a day.
- **3** (optional): M1's ideal/coideal criteria; A4 computed values via `resumable_iff_laws`; Prop 2.5. Otherwise the paper states them as proved on paper.
- **4:** A5's coproduct form goes in the paper as a remark unless it is mechanised.
- Update the ledger and the affected paper sections after each item.

**Δ15 (replaces the earlier Δ15).** Recursion in the standard FP framing: fixpoints of polynomial bifunctors, F-algebras, catamorphisms. Prove it in Lean and implement it in Haskell. Do this before §6. Commit only after a full build and passing tests, saying so first. Keep the Haskell small and clean.
- **Framing** (code, Lean names, paper): a description denotes a bifunctor F(A, R), with element positions A and recursive positions R; the positions carry a dependency order (∥ / ;). The datatype is μ(F(A, –)), the initial algebra. fmap comes from bifunctoriality. cata φ : μF → B is the unique algebra morphism for φ : F(A, B) → B. McBride's tcata dissects F in its recursive argument (clowns are results B, jokers are unprocessed subtrees μF) and keeps a stack of dissections.
- **Lean** (`Hopfkin/Dissect/Recursive*.lean`):
  1. Ordered bifunctors; μ as a W-type; cata with uniqueness (initiality).
  2. The dependency order of a cata run on v: B₊ of the composition of the shape order with the children's orders (Thm 5.15). Its states decompose accordingly.
  3. Machine states as a fixpoint, with the bijection given explicitly.
  4. One-hole corollary: McBride's stack.
  5. Correctness: every complete run computes cata φ, and resuming from any reachable state does too.
  - Run lean-reviewer.
- **Haskell:**
  - Fix, ordered base bifunctors, cata, McBride's tcata.
  - pcata over the frame tree, with conversions to and from flat cells.
  - Exhaustive small tests: conversions; every schedule gives cata; pause, keyed log, resume; on List, one running position agrees with tcata.
- **Paper:**
  - §2: an FP recap (MFP91, Gibbons 2007, AAGM, McBride 2008; verify DOIs).
  - §5.2 "Recursive datatypes and catamorphisms" (≈700 words), with a code figure and the binary-tree example.
  - Update the McBride paragraph: tcata is the one-hole case, extended to a tree of frames; ν (ongoing processes) is open (§11).
  - Writing standard: use the FP framing wherever it applies (§3, and §4's payload rules as natural isomorphisms).
- **Corrections on applying (checked before starting):**
  - (3) The stated fixpoint μY. Σ F⁺(μF, Y, B) omits the case "root application running, all children terminated". The frame type is Fr_{B,R} = μZ. R × F(A,B) ⊔ Σ_s F⁺_s(μF, Z, B), where F⁺ is the payload functor of the shape's recursive positions minus the all-not-started state.
  - Terminated ↦ B forgets the terminated subtrees, so the bijection with machine states is exact at B = μF: Σ_v {in-progress states of v with R at each running node} ≃ Fr_{μF,R}. The full state space is μF ⊔ Fr ⊔ μF. For general B the machine stores Fr_{B,R}, the image under Fr(cata φ).
  - (4) Exactly one running event gives a path of frames only when every shape's recursive positions are totally ordered: then cells are chains, so at most one position per frame is in progress. The result is ≅ List(∂F(B, μF)) × F(A,B) × R. The base F(A,B) × R is the node being applied; McBride's machine applies φ atomically and never shows this state. Under ∥, partly done siblings with no running event can coexist, so the frames form a tree.
  - (2) No block is empty: each subtree contains its root's event. The empty-block lemma is therefore not needed.
- **§5 reorganisation (paper-only, 2026-12-12).** §5 is organised as one space H, two compositions (∥, ;) and three splittings (Δ time / past-future split, δ granularity, Δ_res space). It has a readings table, a dictionary table (with 2-As and duality rows), Thm 2-As, Prop forests (δ on forests = CEFM extraction–contraction), Prop synchronous rounds (morphism to Q[X]), the QSym map, and a "Programs and observations" subsection with Thm duality (ext).
  - Corrections recorded: chains are closed under Δ but not under δ (δ's right factor is a ∥-product of chains), so the table row is "chains and their ∥-products".
  - Series-parallel orders are not the free 2-As algebra because ∥ is commutative. Foissy's free 2-As structure is on plane posets without N; it was compared from memory and not verified.
  - "Δ on all orders" is not claimed as ours; it is compared with Schmitt, MR11 and FFM17.
  - All new results are proved by hand in the text. No bounded checks were run.

**Paper (P17).** A prose paper in LaTeX: `paper/P17/` (elsarticle), outline `paper/P17-outline.md`, notation `paper/P17-notation.md`, ledger `paper/P17-theorems.md`. One section per turn, with paper-reviewer after each. Every delta updates the affected prose sections with proofs, as well as the ledger.

## Status
Legend: **mechanised** (Lean, no `sorry`, standard axioms only) / **checked** (exact `decide` or count on instances) / **conjectured**.

### Stage 1 (names updated by step 0)
- **A1** mechanised — `Dissect/Poset.lean`, `SP.lean`: `Config`, `Diss`, `seqR`/`parR`, positions as finite strict orders.
- **A2** mechanised **as natural isomorphisms** (`Natural.lean`): `configSumL`, `dissSumL`, `configParL`, `dissParL`, `dissSeqL` (McBride's result, mechanised here), `configSeqL` (Loday–Ronco, subtraction form), `configSeqLRN` (additive form). Statement changes: Loday–Ronco needs either the subtraction form (`ConfigNE`: right side has something done) or the additive form with an extra `p(d)·q(p)` summand on the left; `rule r p` is encoded as `p ; root`.
- **A2b** mechanised — `Subst.lean`, `Three.lean`: causal-split rules `causalSeqL`/`causalParL` as natural isomorphisms; diagonal `causal_diag` (a count, by nature); substitution `substL` (any finite strict order) and `substTL` (over SP shapes) as natural isomorphisms. Strictness hypothesis needed (`ord_strict` proves it for all SP).
- **A3** mechanised — see 0d/0e: `dissDeriv` (natural iso to ∂F, parallel-free); count `parFree_diag` as a corollary; I ∥ I non-isomorphism checked by `decide` (4 ≠ 2).
- **A6a** mechanised — `configRuleL` (B₊ cocycle law as a natural isomorphism), `configRule_w`.
- **Tests** checked — I ∥ I (4 dissections vs 2 causal splits; weights by label); rule instances; Loday–Ronco instance; a(1..3) = 5, 26, 677 (677 via the equivalences); hole-pending at depth 2: 10 (∥) vs 1 (;); depth 3 (260) and all depths in sequence (1) proved in A4.

### Stage 2
- **0a** mechanised — renamed to the Terminology section: `Config`, `ConfigT`, `ConfigNE`, `CausalSplitT`, `Conc`/`concR`, `rel` (past/active/future/concurrent); `Diss` kept.
- **0b** mechanised — weights are label counts `wt : (α → L) → L → ℕ` (`Status.lean`); `(done, active, pending)` via `Prog.tri`, focus counted as active, no "subtract 1". Causal weights are `(past, active, future, concurrent)`.
- **0c** mechanised — `Functor.lean`: labelled family `Fam`, its polynomial functor `Ext A V = Σ x, Π i, V (lab x i)` (polymorphic in one type per label), `NatIso` (with `symm`, `trans`, `sumCongr`, `prodCongr`, `sumAssoc`), `LIso` (index iso + position isos preserving labels) and `LIso.toNat`: every label-preserving iso is a natural isomorphism. Every Stage 1 rule is now an `LIso` (transport lemma = its `lab_eq`); weight laws are corollaries (`LIso.wt_eq`). Face-map compatibility belongs to `Cell` (A2e).
- **0d** mechanised — `parFreeL` (`Diagonal.lean`): parallel-free `CausalSplit` (relabelled past ↦ done, future ↦ pending, via `Fam.relabel`) ≅ `Diss`, as `causalSubstL` (empty concurrent region, `Config(∅) ≃ Unit`) composed with the natural substitution `substTL` (`LIso.trans`); `dissDeriv` (parallel-free) and `causalDeriv` (all SP) are natural isos to `derivT t X = Σ s, Σ e, ({i // i ≠ e} → X)`, via the generic `focusIso` (one position labelled `active`; `Vx a X ℓ = (ℓ ≠ a → X)` is `X` off `a` and a point at `a`).
- **0e** mechanised — `causal_diag` and `parFree_diag` kept as count corollaries (the latter now from the index part of `parFreeL`); I ∥ I non-isomorphism kept as `parII_counterexample` (`decide`).
- **A2e** mechanised — `Cell.lean`: `Cell lt` = labellings `α → Prog` with "below a started position everything is done" (active set automatically an enabled antichain: `Cell.below_active`, `Cell.antichain`); face maps `unstart`/`terminate` are single-label updates, and `face_transport` makes every label-preserving iso commute with them. Specialisations: `cellConfig` (no active ≃ `Config`), `cellDiss` (exactly one active ≃ `Diss`). Laws (`CellLaws.lean`) as `LIso`s, hence natural isos, with face compatibility: sum `cellSumL`; `par` `cellParL` (multiplicative); `seq` `cellSeqL` (`(A_p − P(c))·Q(j) + P(c)·A_q`: left not all done, or left all done); faces `cellPar_face`, `cellSeq_face`. Composition: see A2c. Checked: `cell_I` 3, `cell_parII` 9, `cell_seqII` 5.
  - (i) checked — `Grid.lean`: n passes over a length-k list = cells of the product of chains `n × k` with one focus per pass; foci are forced strictly staggered (antichain), the list reads `X_n* h ⋯ h X_0*` (Piponi–Yorgey n-ary dissection); counts `C(k,n)` by `decide` for (n,k) = (1,4), (2,3), (3,2). Larger grids exceed kernel `decide` budget (3⁸ labellings did not finish in 10 min).
  - (ii) checked — `advance` (terminate the focus = a face, then start the next element); `StepLaw`: pass p may move from i to i+1 iff the pass ahead's focus is not at i+1 (blocked otherwise). `decide` for grids 2×3 and 3×2. Candidate generalised `right`: a choice among the unblocked foci.
  - (iii) checked — `Mobius.lean`: `mob E D' = (−1)^|D'∖E|` if `(E, D'∖E)` is a cell, else 0, satisfies `∑_{D≤E≤D'} mob E D' = δ(D,D')` (which determines μ uniquely; uniqueness not mechanised) on the 3-chain, Λ, 2+2, N (not series-parallel), 4-antichain.
- **A2c** mechanised, at the generic poset level — `Comp.lean`: composite order `lexR lp lq` on `Σ i, β i` (block order, then inner order); positional chain rule `rel_lex_same` / `rel_lex_diff` (a position's relation to a focus is its block's relation, or the inner one within the focus block). `compCell (hne)`: `Cell (lexR lp lq) ≃ {f : ∀ i, Cell (lq i) // IsCell lp (cls ∘ f)}` with `compCell_lab` (labels identical, hence natural and face-compatible) — each block is classified done (`Q(c)`), pending (`Q(j)`) or started-not-done (`A_q − Q(c) − Q(j)`), and the classification must be a cell of p: this is `A_{p∘q} = A_p(Q(c), Q(j), A_q − Q(c) − Q(j))`. `compConfig` is the Split case (`S3_p(Q(c), Q(j), σq⁺)`). Statement change: nonempty blocks `hne : ∀ i, Nonempty (β i)` (q(0) = 0) is needed; checked counterexample `comp_needs_nonempty` (3 vs 1). Checked `comp_cells`: (I∥I)∘(I;I) has 25 = 5² cells on both sides. Not yet restated for SP shapes (no `comp` constructor in `SP`).
- **A4** mechanised — `Machine.lean`, on `Cell`, for any finite strict order: `MStep lt H` = start an enabled pending non-hole position, or terminate an active one. `reach_sound` + `reach_complete`: `c'` is reachable from cell `c` iff `c'` is a cell, pointwise ahead, starting no hole. Corollaries: `reach_iff` (from all-pending: cells whose started set avoids the holes' up-closure), `reach_iff_cell` (no holes: exactly the cells), `reach_config` (nothing active: down-closed sets with no hole done; no holes: exactly `Config`), `fill_complete` (after unfreezing, every reachable state reaches all-done). Statement change: the step is on `Cell` (start/finish); the Split-level statement is `reach_config`. `Holes.lean`: `hT_reach` (h(d) counts frozen-reachable configs), `hT_succ` **h(d+1) = h(d)·a(d)** (from the label transport of `configRuleL`, `configParL`), `hT_values` h = 1, 2, 10, 260; `hS_eq_one` (via `configSeqL`) h = 1 at every depth.
  - Link to Thm 2/2a: **not made.** `resume_family` (Core/PerInstanceThm.lean) is about `Tm`, `eval`/`evalG` with fuel and logs, concluding `TraceEq E.indep (lp ++ lr) lf`; the machine's positions are an abstract strict order and nothing maps a term's effects to an `SP` shape or order. The intended correspondence (partial log ↔ a reachable frozen state, resume ↔ `fill_complete`, trace equivalence ↔ choice of linear extension) needs A5's order-from-effect-rows plus a lemma that evaluation logs are linear extensions of it.
- **Axioms**: all of the above `[propext, Classical.choice, Quot.sound]` or fewer.

### Δ4
- **Δ1 confirmed** mechanised (see 0d, 0e): `parFreeL` (parallel-free `CausalSplit` ≅ `Diss`, from `causalSubstL` ∘ `substTL`), `causalDeriv` (all SP) and `dissDeriv` (parallel-free) natural isos to `derivT`, count corollaries `causal_diag`, `parFree_diag`, I ∥ I check `parII_counterexample`.
- **Δ3(ii)**: Δ2/Δ3 never reached this session. Taken as defined by Δ4 (the nested-state theorem) — done below.
- **Heterogeneous composition** mechanised — `compCell` / `compConfig` were already heterogeneous (`β : α → Type`, block order `lq e` per outer position; `lexR` is the lexicographic sum). Homogeneous corollaries `compCellHom`, `compConfigHom` (`Nested.lean`).
- **Nested-state theorem** mechanised — `nested p q a b r hne : Cell(rule r (p ∥ q)) ≃ {f : ∀ o, Cell (blkOrd o) // IsCell outerOrd (cls ∘ f)}` with outer order `rule 0 (I ∥ I)` and blocks `(p, q, point)`; labels carried position by position (`nested_lab`, rfl), via `cellCongr` (cells transport along order isos) and `compCell`. `nestedT d : CellT (T (d+1)) ≃ Σ (child shapes), {outer cell holding the children's cells}` (blocks nonempty by `posT_nonempty`). Checked `cells_T1`: A(T₁) = 11 = A(T₀)² + 2.
- **A5 (refined)** — `DepOrder.lean`, `Bridge.lean`, `DepSP.lean`.
  - mechanised: term → order. `termOrd E Φ m t` = dependence order of the events of the in-place rerun log: `Dep` = transitive closure of "earlier and labels not independent", on `Fin n` (a general finite strict order, `depB_strict`).
  - mechanised: every log trace-equivalent to the reference is a linear extension (`traceEq_linExt`, `log_linExt`; `LinExt` = all events, once, never after a dependent).
  - mechanised: sound checkpoints = configurations, as event sets: `checkpoint_config` (events of any `p` with `p ++ s ~ l` form a `Config`) and `config_checkpoint` (every `Config`, fired first in reference order, is an `IsDownset`).
  - mechanised: link to Thm 2a: `resume_effectful_order`, `resume_family_order` — the resumed log `lp ++ lr` is a linear extension of the rerun's order and the partial run's events are a configuration of it.
  - mechanised: series-parallel case: `depB_par` (every left event commutes with every right one ⇒ order = `parR` of the blocks' orders), `depB_seq` (none commutes ⇒ `seqR`).
  - **Statement changes.** (1) The order is on the *events of the rerun log*, not on syntax: hopfkin's correctness notion (`TraceEq`) is Mazurkiewicz equivalence over label independence only, so **data dependence is not part of the order Thm 2a certifies**; evaluation enforces it operationally (let-box/application residualise), so data-dependent orderings are respected by `eval` but invisible to `TraceEq`. (2) "Exactly": every configuration is a *sound* checkpoint, but `resume_*` speaks only of the one partial run `eval E n t` produces, so eval-reachable checkpoints ⊆ configurations, not equal. (3) Symmetric independence (`hI`) is assumed (stated in `EffCtx`'s doc, not enforced). (4) "par for commuting rows, seq otherwise" is false at row granularity: `mixed_not_seq` — rows {1,2} vs {3} do not commute, the order is `0 ∥ (1 < 2)` (series-parallel) but not `seqR`. True form: par iff all cross pairs commute, seq if all conflict (event granularity).
  - **Full `lake build`**: succeeded (1358 jobs), no errors, no `sorry`; 90 warnings, all in pre-existing Core/Hyper files. Axioms of all Δ4 results: `[propext, Classical.choice, Quot.sound]` or fewer.
  - not done: a syntactic event map (events from `eff` nodes with copies from `box`/`rep`) — not needed for the Thm 2a link, which only sees logs.

### Δ5
- **Undo (step 7)** mechanised — `Undo.lean`: reverse moves `UStep` = `unstart` (active → pending, face δ⁰) and `undo` (done → active, inverse of δ¹ = terminate). `ustep_sound` (reverse moves stay in `Cell`); `ustep_inverse` / `mstep_inverse` (each reverse step is undone by a forward step and vice versa); `startEquiv : EnabledAt x ≃ ActiveAt x` (start/unstart) and `terminateEquiv : ActiveAt x ≃ Undoable x` (terminate/undo) as inverse bijections of cells. **Statement change:** undo needs *no started position above* (not only no done one): `undo_needs_started` (checked, `I ; I` with `(done, active)`).
- **A5b (step 8)** — `Refine.lean`.
  - (a) mechanised: `Config.coarsen`, `refine_checkpoint` (any `R ⊇ depB` ⇒ its configurations are sound checkpoints).
  - (b) mechanised: `rowOrd` (par if the rows commute, else seq, over block orders `RL`, `RR`); `depB_le_seq`; `rowOrd_refines` (refines the event order whenever the block orders refine the blocks' orders, so nesting covers any SP grouping of rows); `rowOrd_checkpoint`. Strictly conservative: `rows_conservative` (event set `{1, 2}` of `mixed_not_seq` is a configuration of the event order, not of the row order).
  - (c) mechanised **under an explicit assumption**: `FullDep` / `fullB` = transitive closure of `data ∨ Dep`; `full_checkpoint` (its configurations are sound checkpoints, any `data`); `fullB_strict` (strict if `data i j → i < j`, i.e. values are computed before use in the log). The syntax → events map (events from `eff` nodes, copies from `box`/`rep` by site keys) is **not built**: it needs an instrumented `eval`/`evalG` with per-event site keys and its agreement with the existing evaluator — estimated well over a few hundred lines — so `data` is a parameter.
  - (d) kept as a hypothesis `hI`: a field on `EffCtx` would need a symmetry proof at every `EffCtx` construction in Core (EffCtx is used in ~45 Core/Hyper files).
- **A6b (step 9)** mechanised — `Fold.lean`: concrete terms `SPTerm` (nil, leaf, seq, par, rule); `restrict t s D` (a shape restricted to a set of positions is again a term); `ResAlg` (target with `unit`, `leaf`, `seqM`, `parM`, `rootM r`, split relation); `ResAlg.Laws` (par multiplicative, seq Loday–Ronco, root B₊ cocycle, plus unit/leaf splits and unit laws); `SPTerm.fold`, `fold_unique`; **`fold_split`**: `split ⟦t⟧ (d, p) ↔ ∃ D : Config t, d = ⟦t|D⟧ ∧ p = ⟦t|Dᶜ⟧`, by induction over `SP` (sum is resolved by the shape). Instance `sizeAlg_laws` (ℕ, split = `d + p = n`). **Statement changes:** splitting is a relation, not a function; the empty restriction must denote the unit, so the laws include `seqM unit y = y`, `seqM x unit = x`, `parM unit unit = unit` (`fold_false`); the laws are required on all of `M` (only used on fold values). Not shown: that the CK Hopf algebra is an instance (Dissect may not import CK).
- Axioms of all Δ5 results: `[propext, Classical.choice, Quot.sound]` or fewer (`fold_unique`: none). Built: `lake build` of `Undo`, `Refine`, `Fold` (788 jobs, no errors); no full build this round.

### Δ6
- **Step 10, full `lake build`**: succeeded (1361 jobs), no errors, no Dissect warnings. (Run before the Δ6 edits below.)
- **Fold restructured** (`Fold.lean`): laws now stated on a predicate `P` of values (`UnitLaws`, `SplitUnit`, `SplitLeaf`, `BialgLaw`, `InfLaw`, `CocycleLaw`, bundled as `Laws A P`), with `P = Img A` (folded values) in the theorems. Each constructor's syntactic splits `Spl` decompose exactly as its law (`spl_K`, `spl_I`, `spl_par`, `spl_seq`, `spl_rule`); `fold_split (hA : Laws A (Img A))`.
- **A6b′ (step 11)** mechanised — `FoldConverse.lean`: `Resumable A`; `laws_of_resumable` (resumable + unit laws on folded values ⇒ split laws on folded values); **`resumable_iff_laws (hU : UnitLaws A (Img A)) : Resumable A ↔ Laws A (Img A)`**. Also `fold_split_noSeq` (par/rule fragment: only unit/leaf/bialgebra/cocycle laws needed). **Statement change:** the unit laws are not implied by resumability — `flag_counterexample` (`FoldInst.lean`): size + "contains a `seq` node" is resumable, but `seqM unit leaf ≠ leaf` and the infinitesimal law fails on folded values. So the iff takes the unit laws as hypothesis.
- **A6b″(a) pomsets** mechanised — `Pomset.lean`, `PomLaws.lean`: `Pom` (finite labelled strict order, labels `Option ℕ`), `PomIso`, `PomQ` = quotient by isomorphism; `par` disjoint union, `seq` series, `root r x = x ; (r-event)`, split = (restriction to a configuration, restriction to the rest). `pom_laws`: all laws hold on all of `PomQ` (cocycle derived from the infinitesimal law at `x ; atom`). `fold_pom`: the fold of a shape **is** its dependence order `depPom t s = (Pos t s, ord t s, posLab)`; `fold_restrict_pom`: the fold of `t|D` is the restriction of the dependence order to `D`; `pom_fold_split`. Statement change: equality is up to isomorphism (quotient), as pomsets are.
- **A6b″(b) effect logs** — mechanised *negative*: `LogsFail.lean`. Sets of logs (`par` shuffle, `seq` concatenation, root appends, leaf fires `0`): for **every** split relation the laws fail on folded values (`logs_not_resumable`). Reason (checked by `decide`): `a ∥ (a ; b)` and `a ; (a ∥ b)` have the same logs `{aab, aba}` (`logs_equal`) but `({a}, {ab})` is a split of the first only (`spl₁`, `not_spl₂`). Sets of label sequences forget autoconcurrency (which of two equal labels is concurrent with `b`); by `fold_split` the laws would force equal split sets. The pomset target (a) is the repair. Not checked: whether logs suffice when all event labels are distinct.
- **A6b″(c) CK** mechanised against a restatement — `Bridges/CK.lean`. hopfkin has no CK module; the only Lean CK code is the Std-only spike `ck-process-lab/lean-spike-2026-09-12/Cocycle.lean` (separate project, not a lake dependency), so its definitions (planar decorated forests, `append`, `graft` = B₊, admissible-cut `delta`) are restated verbatim up to naming, not imported. `ck_laws_unit/leaf/bialg/cocycle` (bialgebra law = `mem_delta_append`, cocycle law = `grafting_cocycle`); **`ck_fold_split`**: on the par/rule fragment, the admissible cuts of `⟦t⟧` are exactly `(⟦t|D⟧, ⟦t|Dᶜ⟧)` for `D ∈ Config t`; **`ck_card`**: with multiplicity, #cuts = #configurations. With `fold_unique`, `⟦·⟧` is the unique map sending `par` to the forest product and `rule r` to `B₊^{r}` (CK's universal property for B₊), and it carries configurations to cuts. Caveats: planar forests (the order of `par` arguments is kept); leaves are `B₊^{none}(1)`; `seq` is outside the fragment (no forest operation; it needs the infinitesimal law, i.e. a Loday–Ronco-type target). No antipode involved.
- Axioms of all Δ6 results: `[propext, Classical.choice, Quot.sound]` or fewer. Built: targeted `lake build` (947 jobs, no errors, no warnings).
- **Part B (step 13)** checked — `haskell/` (cabal package `dissect`, separate from the Lake build; deps base, containers, leancheck; GHC 9.10.3, cabal 3.16.1.0 via GHCup). Built offline: no Hackage index (it would cost about 1 GB). leancheck-1.0.2 is unpacked into the git-ignored `haskell/.deps/`.
  - Types: data families over GHC.Generics plus `:||:`, one equation per Lean law. `Cel`, `CelND`, `CelNP`, `CelMid` (`Cell.hs`); `Cfg`, `CfgNE`, `CfgND`, `CfgMid` (`Config.hs`); `Dis` (`Diss.hs`). The `:.:` cases are `compCell` / `compConfig`, with an outer cell over block classes. `Dis` has no `:.:` case (A2c). Each family has `to*` (to labellings `f (Prog d a p)`), `from*` (validating) and a structural `enum*`.
  - Machine (`Machine.hs`): `next` (the enabled moves), `start`, `terminate` (δ¹), `unstart` (δ⁰), `undo`, `plug`, the law pairs `cfgToCel`/`celToCfg` and `disToCel`/`celToDis`, `reachable` (holes frozen).
  - Folds (`Fold.hs`): `pcata` (state `St f v` = a tree of cells, as in `nestedT`; scheduler parameter); `stepsM`/`runM` (monadic readiness hook; returns a value or a checkpoint); McBride's `tcata` on `Dis` with a unit focus.
  - Checks (`test/Laws.hs`, 165/165 pass; LeanCheck enumerations, no random testing). For 9 functors (incl. two composites) × 8 families, plus `Dis` for 7: enumeration injective, image = the labellings satisfying the Lean predicate, `from ∘ to = id`, invalid labellings rejected. Unit payloads, and Bool payloads on three functors (up to 1296 labellings).
  - Also checked:
    - counts `cell_I` 3, I∥I 9, I;I 5, T₁ 11, (I∥I)∘(I;I) 25; Config 4, 3, 9; Diss 4, 2.
    - `cellConfig`, `cellDiss`, `plug = δ¹ at the focus`.
    - every move is the face update; unstart∘start = id; undo∘terminate = id (A2e, Undo).
    - A4: from all-pending, reachable = all cells (T₁–T₃, seq trees, composite); hole at position 0: h = 2, 10, 260 (par trees) and 1 (seq trees), equal to the configurations with position 0 pending.
    - diagonal `Dis f x () x` ≅ one-hole contexts on four parallel-free functors; it fails on I∥I (8 vs 4).
    - folds, on LeanCheck's first 500 trees per functor: `pcataTrace = tcataTrace` and `tcata = cata` on parallel-free functors; `pcata = cata` under 4 schedulers on seq, par, (I∥I);I and composite trees.
    - expected failure: the comp law with an empty inner shape (`I∘(1+I)`, 5 vs 4: `hne`).
  - Demo (`app/Demo.hs`, MVar holes), run once:
    - `(1 + ?) + (3 + 4)` blocks after 9 steps at checkpoint `[A[D:1 P] D:7]`;
    - another thread fills the hole; the run resumes from the checkpoint to 10 (= `cata`).
    - Fairness: `inf ∥ (5 ∥ 6)` after 400 steps: the right subtree is still pending under the leftmost scheduler and done (11) under an alternating one.
  - Not done: the exactness of `CelNP`/`CelMid`/`CfgND`/`CfgMid` under `:.:` with empty inner shapes (the Lean `hne`) is not enforced by types, only shown to fail.

### Δ7 (addendum only; the main Δ7 message, items 1(a) and 3, has not arrived)
- **1(b) CK** done, no new proof:
  - The header of `Bridges/CK.lean` now places CK as the sub-Hopf algebra of forests (roots maximal) in the Hopf algebra of posets (Yeats–Zalel 2024 §2.3). There, the pruned part of a cut is a downset and the trunk an upset.
  - The `ck_fold_split` doc now reads it as `pom_fold_split` through the forest ↪ poset embedding.
  - Not mechanised: the embedding map (forests → `PomQ`) and its compatibility with the coproducts. The two theorems are proved separately from the same fold theorem.
  - Caveat: these forests are planar; the poset image forgets the planar order.
- **A6c, with the Δ7 closure column** checked — `Constructs.lean`, by `decide` on small instances. Orders are at row granularity (`rowOrd`: ∥ where rows commute, ; otherwise). Holes are frozen positions with row `E.bound u`.

  | construct | order | local law | closed under splitting |
  |---|---|---|---|
  | `pair`, `app`, `beta` | ∥ / ; | bialgebra / infinitesimal | yes, series-parallel = N-free (`pair_closed`) |
  | `eff k t` | k ∥ t / k ; t | bialgebra / infinitesimal with an atom (1 + #t, `law_counts`) | yes, forests with roots minimal (`eff_closed`) |
  | `rule` (CK) | t ; root | cocycle (A6a) | yes, forests with roots maximal (`rule_closed`) |
  | `rep k t`, par copies | t^{∥k} | bialgebra, k-fold (3² = 9) | yes, as products (`repPar_closed`, necessary invariant only) |
  | `rep k t`, seq copies | t^{;k} | infinitesimal, k-fold (k(#t−1)+1 = 7) | **NO** (`rep_not_closed`) |
  | `letbox x (box w) u` | u[x ↦ w] (composition) | composition law (`compCell`/`compConfig`, needs `hne`), not one of the three | with ∥ occurrences, as products; with ; occurrences, as `rep` (**NO**) |
  | `hole u ∅` (source) | frozen position | split unit (always pending) | yes (`hole_closed`) |
  | `hole u i`, `fam u i` under seq copies | frozen positions | — | **NO** (`instHoles_not_closed`) |
  | `opn`, `app` with computed callee | not static until resolved | none before resolution | n/a |

  - **Failure 1 — `rep` with sequential copies is not closed under splitting** (nor are `letbox` with sequential occurrences, or instance and family holes under them).
    - The done part of `{a₁, b₁, a₂}` in `(a∥b);(a∥b)` is `(a∥b);a`.
    - That is connected, of size 3, and not a chain. A connected member of the class generated by atoms, products and uniform sequential copies has size k·|X| with k ≥ 2, so prime size forces a chain (paper argument, `primeChain`). So the class is not a sub-bialgebra.
    - With frozen holes at the second positions, the pending part `h₁;(a₂∥h₂)` fails the same way.
    - Repairs:
      - adding `pair`'s sequential composition restores closure: the parts are series-parallel (`repSeq_sp_closed`);
      - hopfkin already does this operationally: `rep` evaluates as the tuple (nested `pair`) of its copies, so no `rep` residual ever exists (`rep_unfolds`, `rfl`-level);
      - at event granularity the same split is harmless: `rep 2 (pair a b)` logs `a b a b` with order `a₁ < a₂` only (`rep_event_level`, via real `eval`). The failure is one of row granularity.
  - **Failure 2 — counterexample to the expected pattern, at event granularity.**
    - `pair (pair a b) (pair c d)`, with conflicts a–c, b–c and b–d only, logs `[1,2,3,4]` (real `eval`). Its dependence order is `N` (not series-parallel).
    - It has 8 configurations: neither the par count 4·4 nor the seq count 4+4−1 of its premises (`pair_mixed_N`).
    - So with partially commuting rows, the exact split set of `pair` satisfies none of the three local laws. The pattern ("par only where effects commute") holds only for the coarsened row order, which is sound but conservative (`rows_conservative`).
  - Not checked: the closure question for `opn` and computed `app` (no static order); a sufficient recogniser for the `rep` class (`primeChain` is necessary only, so `repPar_closed` is evidence, not membership).
- **A2d** (report only; checked parts in `Lattice.lean`). In J(P):
  - The **one-hole division** (a choice function / scheduler) is the first cover `∅ ⋖ {e₀}` of the unique increasing maximal chain when each cover is labelled by its position's planar number. This is an EL-labelling when the planar numbering is a linear extension, as syntax traversal is; iterating it gives that linear extension.
  - The **antichain division** is the bottom Boolean interval `[∅, min P]`, i.e. the cell with every minimal position active. It is canonical: no numbering, invariant under automorphisms such as the swap of I ∥ I.
  - A sum over enabled positions (the atoms of J(P), the covers from ∅) is a cover, not an isomorphism.
  - **Chain rule under composition:** the antichain division satisfies one intrinsically.
    - `min (p∘q) = Σ_{e ∈ min p} min q_e`, so `[∅, min(p∘q)] ≅ ∏_{e ∈ min p} [∅, min q_e]`. This is the bottom case of `compCell`.
    - Checked on `(I∥I)∘(I;I)`; it fails with an empty block below (`min_comp`). So it needs `hne`, like `compCell`.
  - The one-hole division satisfies McBride's chain rule `◁(p∘q) ≅ ◁p(q) × ◁q` only relative to the lexicographic numbering of the composite. That numbering is a scheduler choice, not a property of J (paper argument). It also needs `hne`.
- **5, lattice view** (report only) checked — `Lattice.lean`:
  - Configurations are the elements of J(P); `#Diss = #covers` and `#Cell = #Boolean intervals` on I∥I, I;I, T₁, N, (I∥I);(I∥I) (`lattice_*`).
  - J(p∥q) ≅ J(p) × J(q) is `configPar` (mechanised earlier).
  - J(p;q) ≅ J(p) ⋆ J(q) — `seq_glue`, checked on (I∥I);(I∥I):
    - every configuration lies in the J(p) part or the J(q) part;
    - exactly one, the glue point, lies in both;
    - J(p)-part ≤ J(q)-part;
    - sizes 7 = 4 + 4 − 1.
    So the interior (excluding ∅ and the top) is int J(p) + {glue} + int J(q), 5 = 2 + 1 + 2.
  - The seq law as Ehrenborg–Readdy's Leibniz rule for ⋆ with the interior coproduct is stated, not checked as a coproduct identity: only the gluing and the counts are checked.
- **Attribution** updated: Ehrenborg 1996 (A2e(iii)), Yeats–Zalel 2024 (par law; CK as sub-Hopf), Ehrenborg–Readdy 1998 (seq law). The theorem statements cited (Yeats–Zalel Thm 14, Foissy's classification) were taken as given in Δ7, not checked against the papers.
- Built: targeted `lake build` of `Constructs`, `Lattice`, `Bridges.CK` (948 jobs, no errors, no warnings). Axioms `[propext, Classical.choice, Quot.sound]` or fewer for all Δ7 results (`ck_fold_split`: `[propext, Quot.sound]`). No full build this round.

### Δ8 (with Δ8b and Δ8c)
- **0** done. Full `lake build` passed. `.claude/` and `haskell/.deps/` are git-ignored. Committed on branch `p17-dissection` as 66415dc; not pushed. Nothing after that is committed.
- **1(a)** mechanised — `Factor.lean`, `FactorLemmas.lean`. **Statement changed:**
  - The split laws alone do not suffice. `ck_not_factor` (`Bridges/CK.lean`, decide): `ckAlg` satisfies every split law on the par/rule fragment. Yet `a ∥ (a;0)` and `(a;0) ∥ a` have isomorphic orders (`ckIso`) and different planar folds.
  - Proved version: `resumable_factors_pom` holds for every algebra satisfying `OrderLaws`, i.e. `seqM` associative with unit, `parM` associative, commutative and unital, and `rootM r x = x ; ⟦r⟧`. These laws suffice without the split laws.
  - `resumable_factors_pom'`: the fold factors through `den pomAlg`. `size_orderLaws` shows the laws are satisfiable.
- **1(b)** mechanised — `Sched.lean`. No such theorem existed before; the Haskell `pcata = cata` check was the only evidence.
  - Value machine `VT`: a run may evaluate an enabled leaf, complete a node whose children are values, or step inside a child. `seq` may step on the right only once its left is a value.
  - `run_fold`: every run from `ofTerm u` that reaches a value reaches `u.fold A`, under any choices. `progress`, `step_size` and `complete_run`: every maximal run is finite and complete.
  - No laws are needed: scheduler independence is free, and the laws are needed for checkpoints. Not mechanised: the correspondence between `VT` steps and `MStep` on cells.
- **1(c)** done (`Bridges/CK.lean` header). The source is `ck-process-lab/lean-spike-2026-09-12/Cocycle.lean` from an unpacked archive, so **no git commit exists**; SHA-256 `9315db7a…2bae`. Line numbers are listed per definition. Forests are **planar**.
- **Δ8b(a)** mechanised (decide) — `StepLogs.lean`, `steps_not_resumable`.
  - `steps_equal`: (a;a)∥(a;a)∥(a;a) and (a;a)∥((a∥a);(a∥a)) have the same step logs.
  - The witness split, one bottom `a` of `(a∥a);(a∥a)` done, occurs only in the second term (`stepSpl₂`, `not_stepSpl₁`).
  - Python's 10 vs 15 counts are not rechecked; only the one witness is.
- **Δ8b(b)** mechanised — `KeyedLogs.lean`.
  - Keyed logs are linear extensions (strict total "before" relations).
  - `lin_determines`: x is before y in every log iff `lt x y`. It uses Szpilrajn twice, via Mathlib's `extend_partialOrder` and an ordinal sum with `↓y` first. `lin_injective` follows.
  - `lin_restrict` and `lin_restrict_compl`: restricting the logs to a configuration, or to its complement, gives exactly the logs of the done part, or of the pending part.
  - `keyed_split` and `keyed_split_sp`: the split relation read off the logs is exactly configuration, done logs and pending logs.
  - **Statement changed:** the keyed fold is positional, not a `ResAlg`, and is defined as the set of linear extensions. That the shuffle/concatenation recursion computes it is standard and not mechanised.
- **Δ8b(c)** conjectured (cited, not mechanised). Aceto 1991: ST-traces determine SP pomsets. Cell-machine runs (start/finish steps) are ST-traces by construction, so labelled runs would determine the dependence order without keys. Stated in the `KeyedLogs.lean` header.
- **2, A7 report** (Δ8c: over posets).
  - δ contracts subterm position sets. These are modules, hence convex, of the dependence order, so T/S is a poset. Fauvet–Foissy–Manchon 2017 treat the general quasi-order version; we do not generalise to it.
  - The cointeraction is `(Δ ⊗ id) δ = m^{1,3} (δ ⊗ δ) Δ`: CEFM 2011 for trees; Foissy and FFM 2017 for quasi-posets, cited as given.
  - Per decomposition it is the bijection (S, D′ ∈ Config(T/S)) ↔ (D ∈ Config T a union of whole blocks, S∩D, S∖D). That is `compConfig` **restricted to outer cells with no active position**, summed over decompositions.
  - So it is not `compConfig` in full. Blocks straddled by the checkpoint (active outer positions) have no counterpart in the identity. They form the strictly finer in-flight refinement below.
  - The per-decomposition bijection is argued, not mechanised as a coproduct identity.
  - **Atomic constructor** (Δ8c): it adds nothing beyond the composition law, so it is not added. A subterm checkpointed only as a whole is the contraction T/S, i.e. composition with a one-point block. Its checkpoint is the outer component `cls` of `compCell`/`cellSub`, whose labels are done, active or pending.
- **2, corollary** mechanised — `Replace.lean`.
  - `sub R t s` replaces each action by a shaped term: a leaf by `R none`, and `rule r p` by `sub p ; R (some r)`.
  - `posSub` and `posSub_ord`: the positions form blocks, and the order is the lexicographic sum.
  - `cellSub` and `cellSub'` (nonempty replacements): Cell(σ t) ≃ Σ c : Cell t, {g // ∀ i, cls (g i) = c i}. So active actions carry exactly the proper cells. Labels are carried by `cellSub_lab`.
  - `fold_sub`: ⟦σ t⟧ is the fold of `t` in `subAlg A R`, for every interpretation. Axiom-free.
  - Counterexample `sub_needs_nonempty` (decide): `a ; ∅` has 3 cells, but only 1 pair, since `cls ∅ = done` forces the root done.
- **Δ8c in-flight checkpoints** mechanised — `inflight_split`, a corollary of `fold_split` and `compConfig` via `configSub`. For a resumable `A`, the splits of ⟦σ t⟧ are exactly the folds of (done, pending) at the in-flight checkpoints of `t`: a cell of `t` with a block configuration of the matching class at each position.
- **3, A6d growth** — `Growth.lean`, `GrowthTerms.lean`.
  - (a) mechanised: `configGrow`, Config(grow S P) ≃ Config P ⊕ {D | D(S) ⊆ D}. It is natural: labels in `configGrow_symm_inl/inr`, `rfl`.
  - (b) mechanised:
    - `growth_complete`: a naturally labelled strict order on `Fin n` is `gOrd n (predecessors)`.
    - `growth_term`: every finite strict order is one, up to relabelling along a linear extension. Ranks come from a Szpilrajn log.
  - (c) partly mechanised. **Statement changed:** growth interpretations must be positional, because `growM S` takes a subset of its argument's positions.
    - Mechanised: (a) is the split law of growth terms. `downC_compl` shows the pending part of a split is again a growth step, with S ∩ pending. On the done side, D(S) ⊆ D.
    - Not mechanised: the "iff" for abstract positional interpretations, which needs a positional `ResAlg` absent from the codebase.
  - (d) mechanised:
    - `grow_swap`: incomparable steps (the second's S not containing the first new element) commute up to swapping the two new elements.
    - The law an interpretation needs is `growM S₂ ∘ growM S₁ = growM S₁ ∘ growM S₂` up to that reindexing.
    - Not mechanised: that linear extensions are connected by adjacent swaps of incomparable elements (standard). So "the fold depends only on the order" rests on that fact.
  - (e) checked (decide): `n_growth`. N is the growth term ∅, ∅, {a,b}, {b}, and Config N = 8 = 5 + 3.
  - (f) mechanised:
    - `grow_empty`: S = ∅ is ∥ with a point.
    - `grow_all` and `configGrow_all`: S = all is the rule order and the cocycle law.
    - `seq_grow` and `par_grow`: p ; grow S q and p ∥ grow S q are single growth steps of p;q and p∥q, with S extended by all of p, or by none of it.
- **4** mechanised — `RepPar.lean`.
  - `parClosure_closed`: the ∥-closure of a split-closed pomset family is split-closed, via `pom_bialg` and the unit split.
  - `repPar_split`: `rep` with parallel copies splits into that closure.
  - **Statement sharpened:** the parts are ∥-products of possibly different parts of the body, not uniform copies.
  - Sequential copies: `rep_not_closed` (decide, Δ7) is why `rep` must unfold to a tuple before evaluation (`rep_unfolds`).
- **5, A2d** mechanised — `Division.lean`.
  - `division`: p X ≃ p 0 ⊕ Σ_{k≥1} X^k × ◁ₖp X. ◁ₖp is the shapes with k minimal positions, which are the cell `actMin`, with an X at each pending position.
  - `cellMin`: in a cell with nothing done, active positions are minimal.
  - `divisionMin` is the canonical form. `division` enumerates the minima by a chosen `Fin k`, so it is natural in X but not canonical in k.
  - Chain rule: `minB_lex` and `minLex`, min(p∘q) ≃ Σ_{e ∈ min p} min q_e, for nonempty blocks and an irreflexive outer order. Without nonemptiness it fails (`Lattice.min_comp`, checked).
- **6(a)** checked: the `pcata`/`tcata` checks are exhaustive over all LeanCheck tiers to size n = 32 for every functor. Trees covered:
  - binary seq: 2033;
  - ternary seq (`traceAgree`): 1167;
  - binary par: 2033;
  - (I∥I);I: 1167;
  - (I∥I).(I;I): 525.
- **6(b)** checked: leancheck-1.0.2 is vendored in `haskell/vendor/` with its BSD3 `LICENSE`, and `cabal.project` sets `active-repositories: :none`. One command, documented in `haskell/README.md`: `cabal test --offline --test-show-details=direct`. A copy without `.deps`, `dist-newstyle` or a package index built and passed it (176/176, about 2 min).
- **6(c)** checked — `src/Dissect/Resumable.hs`.
  - It has an SP `Term`, the class (`unit`, `leaf`, `seqM`, `parM`, `rootM`, `split`), the law checks `factors` (equal folds ⇒ equal split images) and `foldSplit` (the fold theorem against a candidate pool), and generic checkpoints (`VT`, `moves`, `checkpoint`, `resume`).
  - Passing instances: pomsets, by brute-force canonical forms, on terms ≤ 6 nodes; CK forests (the demo's fold) on par/rule terms ≤ 7 nodes; **keyed interleaving logs** (Δ8b) on keyed terms ≤ 6 nodes.
  - Failing, as expected:
    - plain interleavings, witness `b ∥ (a;b)` vs `(a ∥ b);b`;
    - **step logs**, on the Δ8b pair; there is no witness among terms ≤ 6 nodes;
    - sums of labels, witness `2` vs `1;1`. So the demo checkpoints cells, not values.
  - Checkpoint then resume equals the fold for 4 schedulers and 0–12 steps, and `read . show = id` on checkpoints.
  - Small change outside the new modules: `Read` added to `Prog` and `:||:` in `Core.hs`, for the demo's file checkpoint.
- **6(d)** checked — `src/Dissect/Refine.hs`. `subst`, with `coarsen`/`refine` as the two directions of item 2's isomorphism. On all terms ≤ 4 nodes with a ↦ a∥a and root ↦ a;a, they are mutually inverse and the counts agree (856 cells). The empty replacement gives 3 vs 1.
- **6(e)** checked — `app/Demo.hs`. Run `demo checkpoint FILE`, then `demo resume FILE N`.
  - The first run evaluates `(2*(?+1)) + (3+4*5)` under the alternating scheduler until it blocks, at `[A[D:2 A[P D:1]] D:23]`, and writes the expression and the `Ck` cell checkpoint to FILE (Show).
  - The second run reads it (Read), fills the gap with 6, resumes, and returns 37, which agrees with `cata`.
- Built: full `lake build` passed (1387 jobs, no errors, no warnings from the new files). Haskell: `cabal test --offline` 176/176.
- Lean axioms: `[propext, Classical.choice, Quot.sound]` or fewer for every result above. `fold_sub` and `ck_not_factor` use none; `run_fold`: `[propext]`; `configGrow`: `[propext, Quot.sound]`.

### Δ8 (consolidated): new items
Items already reported above are not repeated.
- **1(c) Kock note** done (`Bridges/CK.lean` header). Kock 2017: P-trees map onto CK by taking cores. Our all-par fragment lands in the core image, i.e. CK itself, where `graft` is a cocycle. It is not Kock's bialgebra of P-trees.
- **4(a)** mechanised — `Classifier.lean`.
  - `configHom`: Config P ≃ Hom((P,<), Σ₂). `cellHom`: Cell P ≃ Hom((P,<), Σ).
  - Naturality in the done/active/pending types: payload versions `LConfig`/`lconfigEquiv` and `LCell`/`lcellEquiv`, with `lcell_natural` (`rfl`).
- **4(b)** mechanised — `Classifier.lean`.
  - `hom_par`: disjoint union gives the product, for any allowed-pairs relation.
  - `glue_iff` and `hom_seq`: the ordinal sum glues two maps iff (latest status of the first, earliest status of the second) is allowed.
  - `hom_lex`: the lexicographic sum gives the composition law, with nonempty blocks.
- **4(c)** mechanised — `StatusMatrix.lean`.
  - `Mx_seq`: M_{P;Q} = M_P · R · M_Q. `Mx_par`: M_{P∥Q} is the min–max convolution.
  - **Statement made precise:**
    - It holds in any commutative semiring, with weight `x ^ #active`. Take `x = 1` for the ungraded count, or a formal variable for the graded one.
    - Statuses are coded d, a, p = 0, 1, 2.
    - P and Q must be nonempty, since "earliest" and "latest" are undefined on ∅.
  - Grade 0 (Loday–Ronco), grade 1 (McBride / Joni–Rota) and the B₊ case (Q a single position) are stated in the header as readings.
  - The Python check of all 529 pairs is cited, not rechecked.
- **4(d)** comment only (`StatusMatrix.lean` header): the checkpoint coproduct is the Joni–Rota incidence coalgebra of J(P).
- **5(a)** mechanised — `Containers.lean`.
  - `OCont`: shapes, positions, an order, and finiteness.
  - Constructions: `sum`, `seq`, `par`, `rule` (root above premises), and `comp` (lexicographic order; noncomputable via `Classical.decEq`).
  - SP descriptions denote them: `ofSP_K`, `ofSP_I`, `ofSP_seq`, `ofSP_par` and `ofSP_rule` all hold by `rfl`.
  - **Statement changed:**
    - `+` is not `rfl` as a whole, because the two pattern matches on shapes differ. It is stated shapewise (`ofSP_sum_sh`, `ofSP_sum_inl`, `ofSP_sum_inr`).
    - The Lean SP syntax has no recursion operator, so recursion is not denoted.
    - `∘` on SP terms is `Replace.sub`, which is lexicographic by `posSub_ord`. No theorem in `Containers.lean` links it to `comp`.
- **5(b)** mechanised — `configSub` and `cellSub`. The elements of F(D+P) and F(D+A+P) whose status part is a homomorphism are exactly (shape, configuration or cell, payload of the matching kind). Derived from `downClosed_iff_hom` and `isCell_iff_hom`.
- **5(c)** mechanised.
  - `Mor`: shapes go forward, positions go back, and the position maps are weakly order-preserving (x < y ⇒ pos x < pos y or pos x = pos y).
  - `configMap` is functorial: `configMap_id` and `configMap_comp` hold by `rfl`. `configMap_ext` shows it is the restriction of the action on F(Bool).
  - Cell needs no two comparable positions sent to the same position (`cellMap`).
  - `cell_needs_strict`: collapsing I;I onto I pulls the active cell back to (a, a) on a < b, which is not a cell.
- **5(d)** report only, in the `Containers.lean` header:
  - Abbott et al.'s derivative is the same construction without the order condition.
  - Traversable is the linear-order case (Bird et al. 2013).
  - Directed containers (Ahman–Chapman–Uustalu) have a rooted position preorder, so they cannot express ∥ when events are the positions; with cells as positions they can (hunt M5; corrected in Δ11).
- **6(c)** mechanised — `Distributed.lean`.
  - A placement is modelled as positions `S ⊕ T` with any order.
  - `configSplit`: Config P ≃ {(D_S, D_T) ∈ Config(P|S) × Config(P|T) | D_S ∪ D_T down-closed}.
  - `all_consistent_iff`: this is the whole product iff no element of S is comparable to an element of T.
  - `configPar'`: the par law as the special case. Chandy–Lamport 1985 is cited in the header.
- **6(d)** checked (decide) — `GlueCheck.lean`. The general fact J(p;q) = gluing is the already-mechanised `configSeq`/`configSeqLRT`.
  - Encoding: bounded posets are coded on `0..n-1`. J of an order is computed as its down-closed bitmasks in increasing order.
  - The checks run on the test types I, I;I and I∥I, all 9 ordered pairs:
    - `J_seq_glue`: J(p;q) = gluing(J p, J q);
    - `star_drops_glue`: the star product has one element fewer;
    - `glue_eq_star`: gluing(P,Q) = P∗C₃∗Q;
    - `leibniz`: Δ̄(gluing P Q) = Δ̄P·Q + P⊗Q + P·Δ̄Q, with P⊗Q at the glue point;
    - `lats_sizes`: non-vacuity, with sizes 2, 3, 4 and 7.
  - Attribution: Foissy–Malvenuto–Patras Thm 19 primary; Ehrenborg–Readdy via this derivation.
  - The test orders are coded as Nat relations. No theorem links them to `ord`.
- **8** already done under the earlier Δ8 (see 6(a)–(e) above). Not redone.
- Built: full `lake build` passed, 1397 jobs. There are no errors and no warnings from the new files.
- Lean axioms:
  - `[propext, Classical.choice, Quot.sound]` or fewer for everything.
  - `configMap`, `configMap_comp` and `cellMap` use none.
  - `configSplit`: `[Quot.sound]`.
  - `all_consistent_iff`, `configSub`, `cellSub`, `lcellEquiv` and the `GlueCheck` checks: `[propext]`.
  - `configHom`, `cellHom`, `hom_par` and `configPar'`: `[propext, Quot.sound]`.
  - `Mx_seq`, `Mx_par`, `hom_seq` and `hom_lex`: all three.
- Nothing committed since 66415dc; not pushed.

### Δ9 A (closing Δ8)
- **A2, 1(b)** link to the cell machine now checked (Haskell `runsAreLinExts`, all 556 terms ≤ 6 nodes): the value machine's runs evaluate positions in exactly the linear extensions of the position order, i.e. the cell machine's interleaving runs. Lean result unchanged (`run_fold`, `complete_run`).
- **A2, 3(c)** corrected statement. The abstract "iff" is ill-posed: the split law of `growM S` must say which positions of its argument are pending in a split, and an M-valued interpretation does not carry positions. Correct form: the split law of growth terms at the level of configurations, `configGrow` with `downC_compl` (mechanised). No positional interpretation class is defined.
- **A2, 3(d)** now mechanised (`Swaps.lean`):
  - `runs_connected`: any two runs (linear extensions) are connected by swaps of adjacent incomparable steps.
  - `swap_run`: swaps keep runs.
  - `grow_swap` is the commutation law the interpretation needs.
  - As in 3(c), the composite "the fold depends only on the order" is not stated for abstract interpretations, for the same reason.
- **A2, 5(a)** corrected statement. ∘ on SP terms is `Replace.sub`; its position order is the lexicographic sum by `posSub`/`posSub_ord` (mechanised), and that sum is the order of `OCont.comp`. No single theorem identifies `ofSP (sub R t s)` with `comp`. Recursion is outside the Lean SP syntax, so the denotation covers the non-recursive fragment.
- **A2, 7(c)** now checked (bounded) — `haskell/explore/Aceto.hs`, standalone, `ghc -O2`.
  - An ST-trace (a cell-machine run) determines its observed interval order. ST(P) = ST(P′) iff P and P′ have the same interval extensions up to isomorphism.
  - The script enumerates all SP pomsets and all interval orders. Its counts match the known sequences: SP posets 1, 2, 5, 15, 48, 167; interval orders (Fishburn) 1, 2, 5, 15, 53, 217.
  - ST-traces separate every SP pomset with ≤ 6 events and one label (the autoconcurrent case), and with ≤ 5 events and two labels.
  - Step logs (weak-order extensions) merge exactly one pair in that range: the Δ8b pair at 6 events.
  - Aceto's theorem in general remains cited, not mechanised.
- **A2, 2 (A7)**: see Δ9 C4 in `specs/P17-exploration.md`.
- **A3**: full `lake build` passed (1398 jobs). Axioms: `bubble` none; `runs_connected`, `swaps_of_perm`, `swap_run`, `swap_square` `[propext, Quot.sound]`. Other new theorems as in "Δ8 (consolidated): new items".
- **B** already present (`KLogs` passes; `Logs`, `StepLogs` fail; the step-log check uses the 6-action pair). Labels clarified. `cabal test --offline`: 178/178.

### Δ9 C (exploration)
Findings are in `specs/P17-exploration.md`. In brief:
- **C1:** Cell P is a precubical set (mechanised). It is the track object of one execution iff P is an interval order (checked ≤ 5); the smallest failure is 2+2 (mechanised).
- **C2:** the good status relations are the up-sets of the interval-containment order, Catalan(m+1) per order. Checked on all R with 2 and 3 statuses; the pointwise characterisation is mechanised.
- **C3:** only the N instance has both orders (8 vs 7 configurations, 21 vs 17 cells). The full table is blocked on the corpus and the syntax → event map.
- **C4:** the cointeraction with module/subterm contraction is **refuted**, with smallest failures a;(b;c) and (a<b)∥c. It holds for connected convex classes (checked, ≤ 5 elements). This corrects the A7 report.
- **C5:** mechanised (`Swaps.lean`).
- **C6:** checked (`onePath`).
- **C7:** not received.

### Δ11 (promote the hunt results)
- **A1** mechanised — `Square.lean` (hunt G4): `isCell_add`, `square_union`, `square_inter`, `square_run`, `run_in_square`.
- **A2** mechanised — `KeyedTrace.lean`, `KeyedTraceIff.lean` (hunt G5).
  - `keyed_iff`: checkpoints map onto the trace factorisations, one-to-one, iff the order is keyed. Keyed means incomparable events have distinct labels and the order is generated by its dependent-or-equal-label pairs.
  - `log_factor`: for an I-consistent order, each checkpoint gives a term of the trace coproduct (well-definedness).
  - Together: for I-consistent orders, the log map Config → trace coalgebra is a coalgebra morphism iff keyed. `keyed_iff` assumes a strict order, symmetric I, and that a run exists.
  - `Keyed` does not imply I-consistency (lean-reviewer). Counterexample: labels 0 and 1 incomparable, with I ≡ false. So the morphism statement is "morphism ⟺ IConsistent ∧ Keyed".
  - Not done: a bridging theorem to `keyed_split` / `osum_log`. G5's "keyed" allows repeated, sequenced labels; KeyedLogs needs all keys distinct.
  - Logs are lists here; `keyed_split` (KeyedLogs) uses orders and needs all keys distinct. G5 allows repeated, sequenced labels.
- **A3** II(B): stopped at stage (i), which needs more than a day. It needs four things: run lists for the Cell machine, the pointer-word encoder, the interval order I_w on start positions, and a counted bijection (runs with word w) ↔ (order-preserving bijections P → I_w) over Fintype, about 300–500 lines. Stage (ii) needs Φ from (i). `straighten22` / `straighten12` stay in `research/hunt/lines/S2`.
- **B1** checked n ≤ 5 (`research/d11/ladder.py`): **no**.
  - ker SF has the dimension of R_{2+2}+R_{3+1} (0, 0, 0, 2, 21 for n = 1..5), but it is a different subspace: the intersection has dimension 1 (n = 4) and 12 (n = 5). R_{2+2} ⊆ ker SF does hold.
  - So SF logs are not "count schedules of shape C" for any class C, and the semiorder rung belongs to FIFO-window logs (hunt G2), not to SF.
  - n = 6 skipped (over a minute).
- **B2** checked n ≤ 5. C_k = interval orders of width ≤ k is hereditary and ;-closed, so K_{C_k} is a bi-ideal; the ∥-ideal and Δ-coideal properties were also checked directly.
  - Kernel dimensions for n = 1..5: k = 1: 0, 1, 4, 15, 62; k = 2: 0, 0, 1, 7, 42; k = 3: 0, 0, 0, 2, 18.
  - Log format: K_{C_k} = ker(pointer-ST logs of runs with at most k events active at once), checked for each k and n. So width ≤ k is the k-worker schedule, and k = 1 gives interleavings (R_{1+1}).
- **C** done — `haskell/src/Dissect/Straighten.hs`: `straighten :: [Pattern] -> Program -> NormalForm` and `stEquiv`.
  - Tests (`test/StraightenLaws.hs`): normal forms per rung are [2+2] → 1, 1, 2, 5, 15, 53 and [2+2, 3+1] → 1, 1, 2, 5, 14, 42.
  - Straightening preserves pointer-ST logs on all posets ≤ 5, and `stEquiv` decides pointer-ST equality on all pairs ≤ 4. 182/182 tests pass.
- **D** this section; 5(d) corrected (both places).
  - **Limit on ∘ (hunt S1(C), proved, set-level):** no family of acyclic groupings that cointeracts with Δ, has a single grouping on •, and lets in the one-block grouping of the 2-chain can avoid non-cell class-status maps. So lexicographic (module) inlining ∘, whose in-flight states are cells (`compCell`), never cointeracts. Module groupings fail on 69 of 88 posets ≤ 5. This extends Δ9 C4.
  - Hunt G1's cell growth law is deferred to Δ12 A3.

### Δ11b (finish the ladder)
- **1** mechanised — `Ladder.lean`, `LadderBasis.lean`. Orders are strict partial orders on a finite type; ext counts self-bijections.
  - (ii′) `ext_rel22` (and `ext_rel12` for the step rung). Moved from the hunt scratch `straighten22` / `straighten12`, now with transitive closure (`addLtT`).
  - (iii) `straight_exists`, `straight_ext`: termination is by induction on the number of comparabilities.
  - (iv) `comps_le_of_ext`, `iso_of_ext`, `extE_self` (diagonal = |Aut Q|), `extE_self_pos`.
  - Conclusion `kernel_iff`: a combination is killed by every ext(·, K), K interval, iff its straightening has all isomorphism-class sums zero. So on isomorphism classes, the common kernel is spanned by the 2+2 relations.
  - Stage (i) is recorded as a paper-proved bridge lemma (paper §10, II(A)).
- **2a** checked n ≤ 5: yes. K_{C_k} is spanned by the 2+2 relations plus the embedded expansion relations of A_{k+1}, for k = 1, 2, 3.
  - k = 1: Milner's P = P[x<y] + P[y<x] alone spans (2+2 follows).
  - k = 2: A₃ = 6·(C₂+1) − 3·V − 3·Λ.
  - k = 3: A₄ = 12·(C₂+1+1) − 12·(V+1) − 12·(Λ+1) + 4·V₃ + 4·Λ₃ + 6·K₂,₂.
  - For k = 2, 3 neither family spans alone.
- **2b** checked n ≤ 5: ker SF (no pointers) is both a ∥-ideal and a Δ-coideal; no witnesses of failure. Reasons: the logs of P∥Q are shuffles, and a cut at a balanced point is a checkpoint. So it is a bi-ideal that is not K_C for any class C.
- **2c** checked n ≤ 5: yes. Start/finish logs with FIFO completions have kernel exactly R_{2+2}+R_{3+1} (dims 2, 21).
- **3** done: paper §10 now has the corrected ladder table (SF off the ladder unless FIFO), the II(B) ext-form row, and the worker axis with its generators.

### Δ13 (Faà di Bruno; exploration, `research/d13/fdb.py`)
- **F1** checked n ≤ 6: yes. On chains, δ(C_n) = Σ_k C_k ⊗ Σ_{n₁+…+n_k=n} C_{n₁}∥…∥C_{n_k} is exactly the Faà di Bruno coproduct, the dual of series composition (f∘g)_n with C_n ↔ the n-th coefficient.
  - Because ∥ is commutative, this is the commutative FdB, i.e. the abelianisation of the noncommutative one.
  - C_1 is group-like, so this is the FdB bialgebra of series without constant term. Setting C_1 = 1 gives the FdB Hopf algebra.
- **F2** checked |P| ≤ 5, 1041 pairs (P, ∼): the cell formula fails on 737 of them.
  - It holds exactly when every class is a module (1041/1041 agreement).
  - Every failing pair already fails at a checkpoint, where the class-status map is not a cell of P/∼. This is the S1(C) phenomenon.
  - Smallest witness: the fork a<b, a<c with classes {a,b}, {c}. #Cell = 11, but the formula gives 7.
  - So the grouping coproduct δ (which cointeracts) and the cell formula (modules, ∘) are complementary, as S1(C) predicts.
- **F3** checked n ≤ 6.
  - (a) S1-1(B)'s formula is the antipode of the checkpoint coproduct Δ, not of δ. On chains it is multiplicative inversion: Σ S(C_n) xⁿ = 1/(1 + Σ C_n xⁿ).
  - (b) δ's own antipode (after C_1 = 1) is compositional (Lagrange) inversion of x + Σ_{n≥2} C_n xⁿ: S(C_3) = 2C_2² − C_3 and S(C_4) = −5C_2³ + 5C_2C_3 − C_4.
- Committed `031a3ed`. No Lean for F1/F3 (as instructed).

### Text pass (before Δ12) — done, spec and paper only
- Paper §10 now states the worker-axis family: k = 1 Milner alone; 2 ≤ k < ∞ 2+2 plus the A_{k+1} expansion; k = ∞ 2+2 alone. Checked k ≤ 3, n ≤ 5; k = ∞ mechanised in ext form.
- Paper §10 has a "Limit of the ladder" paragraph: SF is a bi-ideal but not K_C; with FIFO completions it is the semiorder rung; open problem: classify compositional observations beyond shape classes.
- Paper §9 has a new composition-dichotomy row (δ vs ∘) with its statuses, and the remark on chain antipodes (F3).
- Corrected: the paper §9 S1(A) row now says the formula is the antipode of Δ (not of δ). The Δ13 F3 request carries a correction note. `research/hunt/RESULTS.md` 1.6(B) is untracked hunt material and was left as is.

### Δ12 (dynamic execution) — not committed
Lean files: `Migration.lean` (A1–A3, A5) and `DynExec.lean` (A4). Both are registered in `Hopfkin.lean`; `lake build Hopfkin.Dissect.DynExec` passes. Axioms: standard only.
- **A1** mechanised: `cell_subset_iff` (same events) and `cell_subset_add_iff` (added events pending). Hypotheses: the old order is strict and the new one irreflexive.
- **A2** mechanised: `admissible_iff_reach` (from `reach_iff_cell`).
- **A3** mechanised in the form Cell(grow S P) ≃ Cell P ⊕ {d,a} × {cells of P with ↓S done} (`cellGrow`, `grow_admissible`, `discovery_enabled`).
  - The identification of the last factor with Cell(P∖↓S) is not stated in Lean.
  - The file is `Migration.lean`, not next to `configGrow`.
  - `grow_admissible` holds at every cell and does not need the discovery condition.
- **A4** mechanised with deviations (`dyn_resume`, `exec_replay`, `exec_inv`).
  - Replaying the log reconstructs order, undiscovered set and state, by construction since entries name keys. The state is reachable by a plain run of the current order. Continuations stay cells, and the run can complete.
  - Added hypotheses: the initial order and every order named by the code are strict; all keys, including undiscovered work, form one finite type, with discovery modelled as a pre-allocated key leaving the hole set.
  - Not done:
    - It does not use `resumable_iff_laws` and says nothing about computed values. Computed values are covered by B (checked).
    - No lemma identifies a `growR` discovery with a change step.
- **A5**: `admissible_par` and `admissible_checkpoint` are mechanised.
  - `migrate_term` only restates its hypotheses: D is down-closed in P′, and P′ = P on D is an extra hypothesis.
  - The coproduct-term statement (the split becomes P|D ⊗ P′|Dᶜ via `keyed_split`) is **not mechanised**.
- **B** checked n ≤ 5, all posets, two input stores each (`haskell/explore/Dynamic.hs`).
  - Minimal BSalC `Task`/`Tasks`/`Store`, with static dependencies read off by `dependencies`.
  - Parallel scheduler over cells. A crash loses the tasks in flight; resume replays the log and re-runs them.
  - Definition 3.1 (correctness) holds on every completion from every reachable state, with no invariant failures (state a cell of its order; replay = state). n = 5: static 5562 states, dynamic 79852 states / 140526 completions.
  - Control: a scheduler that starts tasks when their dependencies have merely started gives 185386 Def 3.1 failures at n = 5.
  - Dynamic dependencies (Monad tasks): a restarting scheduler aborts a task that fetches an unfinished key and records k < x as an order change. x is pending, so the change is admissible (A2).
  - BSalC's dynamic dependencies are order changes below a pending task, not growth on top. Growth (A3) is new work on top.
  - JFP version: the PDF was fetched but not read, so no gap in BSalC is claimed.
- **C1** checked n ≤ 5, one label. A log format fails on P if one log reaches two states not related by an automorphism.
  - Failures by n (n = 3, 4, 5): 1/5, 8/16, 47/63, the same posets for interleaving, step, start/finish and pointer-ST traces. Keyed logs: 0.
  - Smallest witness, for every unkeyed format: • ∥ (•<•), first letter (start or terminate the isolated event vs the chain's bottom).
  - Conjectured: the four unkeyed formats fail on the same posets in general.
- **C2** checked: n ≤ 4 all pairs; n = 5 with P up to iso and P′ all 4231 labelled orders.
  - Cell P′ = Reach P′ for every order, which is A2.
  - A1 has no failures (266553 pairs at n = 5).
  - Admissible triples (P,P′,c): 2800377 of 11766411 at n = 5.
  - Need for markers (n = 4): of 31735 admissible (P, P′, c), 14231 have a history to c that fails naive replay under P′. A change marker is needed even though the state is admissible.
- **C3** checked n ≤ 5, as mean log₂(#complete logs)/n:

  | format | bits/event |
  |---|---|
  | interleaving | 0 |
  | step | 0.540 |
  | start/finish | 0.702 |
  | pointer-ST | 1.144 |
  | keyed | 1.573 |

  - Runs per log (mean / max): interleaving 14.2 / 120; start/finish 85.9 / 2700; pointer-ST 7.4 / 120; keyed 1 / 1.
- **C4** timing of `straighten [twoTwo]`:

  | posets | per poset | max normal-form terms |
  |---|---|---|
  | n = 4, all | ≈ 0 s | 2 |
  | n = 5, all | 0.0005 s | 5 |
  | n = 6, all | 0.011 s | 7 |
  | n = 7, 50 random | 0.34 s | 16 |

  - Growth is about ×20–30 per element, dominated by canonicalisation over n! relabellings. It is not polynomial as implemented.
- **C5** this repo's import graph: 129 modules, 1132 transitive dependencies, 4 workers, 100 sampled crashes.
  - In flight at a crash: mean 2.89 tasks. Interleaving and step logs must re-run them; logs with start events can reattach.
  - Log bits per crash:

    | format | bits |
    |---|---|
    | keyed start/finish | 1163 |
    | pointer-ST | 784 |
    | interleaving | 505 |
    | step | 645 |

  - Resumed builds are correct (Def 3.1) 100/100.
  - Migration (drop `Hopfkin.Core.Eval` → `Hopfkin.Core.Syntax`; add a module on top importing two leaves):
    - admissible 100/100;
    - a discovery (its imports done) 5/100;
    - in 89/100 the changed module had started, so its up-set was rebuilt;
    - continued builds are correct 100/100.
- **D** done: paper §0 (three-rule presentation), §11 rows, the motivation note and the Core note (above, in the Δ12 section).
- **E** lean-reviewer run once.
  - A1, A2 and A3 are sound.
  - Gaps it reported, now recorded in the file headers and above: `migrate_term` only restates its hypotheses; A4 does not connect to `resumable_iff_laws`; A4's discovery is not A3's `growR`; A3 is not in the Cell(P∖↓S) form.
  - It found the DynExec header overclaimed ("indistinguishable"). Fixed.

### 2026-12-17 Tier 1/2 pass (paper copy `paper/P17-final-draft-20261712/`) — not committed
- `McBrideRight.lean` mechanises McBride's `right` on our dissections (`enabled_unique`, `exists_enabled`, `plugD`, `right_spec`, `not_trichotomous_of_two_enabled`). It is registered in `Hopfkin.lean`. `lake env lean` on the file is clean.
- The paper has a new Thm `thm:seq-spec` (§5, after the chain rule). Part (3) is backed by the Lean above. Parts (1) and (2) are proved on paper.
- Other text added:
  - intro framing and a "What is not new" paragraph;
  - polynomial-functor and statuses-vs-sorts text (§5);
  - the Möbius remark after `thm:status-antipode`;
  - Kock P-trees (§3.3);
  - the hierarchy forests ⊂ SP ⊂ all, the two-variable start/finish batch, ∫_L X, ULF/culf, Gessel/Breuer–Klivans with order-polynomial reciprocity, and the FdB example q_1(h_n) = x^{n−1} (§7);
  - related work.
- 13 new bib keys. Metadata recalled, not rechecked: GambinoKock13, Rota64, GKT18, JNW96, Malcolm90, MFP91, Gessel84, BreuerKlivans16 pages.

### 2026-12-18 General stack + review groups A/B — not committed
- `GenStack.lean` covers any shape orders. It proves:
  - `genOneEquiv`: frames with exactly one running call ≃ `GPath`;
  - `gpathEquiv`: `GPath` ≃ `List GDis × F(A,B) × R`;
  - `gdisEquivDis`: on chains, `GDis` ≃ `Dis`.
  The file is registered, and `lake env lean` on it is clean. The paper states this as `prop:genstack` (§6). Its free-monad / zipper reading for antichains is on paper only.
- `thm:seq-spec` was rewritten:
  - per-part hypotheses;
  - empty inner blocks;
  - composition summed over shapes;
  - typed `right`;
  - corrected proof step.
- Faà di Bruno h_n example moved to `cut-material.tex` (h_1 inconsistency), along with the Cranch–Doherty–Struth claim.
- Wording and attribution changes:
  - `thm:mark` ✓→✓*, credited as the cofree-bicomodule fact;
  - `thm:lifting` assumption stated in the text;
  - the ∂₂ non-canonicity remark;
  - Grothendieck phrasing made precise;
  - attributions for kernel condition / adjacent transpositions / Cartier–Foata / Chandy–Lamport–Mattern / ST.
- New bib keys: CartierFoata69, Viennot86, Mattern89, and GKTrestriction (year unverified).
- Second pass: 8 more bib keys (VTL82, Ehrenborg96, Pratt86, HMSW09, vGP09, Morihata09, MillerReif85, Stoyle05; from memory) and related-work sentences. Other changes:
  - abstract terms and assumptions;
  - artefact paragraph in the appendix;
  - `prop:modular` → remark ("P^π = P"; join events left open);
  - Foissy footnote cut;
  - assorted minor review items (6, 11, 13, 14, 16, 18, 21, 23, 24; Prop 6.1, Cor 7.9, Prop 7.13).
- Third pass:
  - `cor:tau` (functoriality τ_{P∘Q} ≅ τ_P∘τ_Q, plus the one-hole form as ∂_e F_P), promoted in the abstract and intro. Functoriality is MECHANIZED by the existing `compTau` and `chainRule`.
  - `ChainDeriv.lean`: `chainDeriv`, `chainDeriv_marked`, `chainDeriv_chain`.
  - M2: q_k read as schedule counts with at most k events per round, in a paragraph after `cor:least-detect` and in the abstract and intro.
- Round-2 review saved (`review-jlamp-2026-12-18-round2.md`); its four wording fixes are applied.
- New `prop:remainder` (§5, "Division and the remainder theorem"), PROVED on paper, not in Lean:
  - two expansions of f_P;
  - f_P ≡ b^n mod (z+a) and ≡ a^n mod (z+b);
  - divided difference = ⟨n⟩ for every P;
  - categorified remainders, choice-free iff P is a chain;
  - `right` = one remainder composed with the inverse of the other;
  - division needs only a least position.
- New `prop:antipode-division`, PROVED on paper:
  - f_P = χ_b⋆p_z⋆χ_a along Δ^(3), with F_P as its categorification;
  - remainder = antipode identity χ⋆(χ∘S) = ε;
  - the remainder isos are the sign-reversing involutions (toggle a ready call / a maximal call);
  - `right` = composite of the two involutions on chains;
  - twisted derivation (∥ Leibniz, ; twisted by χ_b, χ_a via `prop:seq`);
  - op is anti-coalgebra and swaps the two remainders.

  Intro M1 sentence ("unifying source") and an abstract sentence added.
- Terminology and title, after checking that "continuation" is non-standard in PL (where it means the rest of a computation as a function or context):
  - title is now "Concurrent Dissection and Resumable Parallel Folds";
  - "continuation" → run / future / "preserves futures" throughout;
  - intro defines "future" and notes that the saved frames are continuations in the PL sense (Danvy–Nielsen);
  - "future" is no longer used for the right tensor factor, which is now called "residual work".
- Intro: contributions given as an itemized list.
- Related work: cube-complex paragraph added (CAT(0) / posets with inconsistent pairs / median graphs; `thm:local` as a directed link criterion; the non-median case). Positioning only, not a theorem.
- Read-through edits:
  - s05 gets an orienting opening;
  - s03: the H_r remark is moved next to `thm:coprod-chain`, and the Haskell figure is moved next to `cor:tau`;
  - s09: the "maximal run" definition and the Lean-scope note are moved out from between theorem and proof;
  - [z^k] notation removed.
- New bib entries, all "% verify": DanvyNielsen01, HaglundWise08, BarthelemyConstantin93, Johansen16. Build clean, 45 pp.
- Simplifying pass (same day). The full version is archived as `main-full-2026-12-18.pdf`, with sources in `archive-full-2026-12-18/`.
  - Size: 15.8k → 11.9k words, 45 → 37 pp, build clean.
  - Abstract: about 430 → 200 words.
  - Intro: contributions list and "What is not new" replaced by a bialgebra-first overview.
  - Moved to `cut-material.tex`:
    - the regrouping section (s11, `prop:modular`);
    - `prop:history-tests`;
    - the divided-difference node-preservation paragraph.
  - Folded into prose or footnotes:
    - `prop:hierarchy`;
    - `prop:cocycle` (now a sentence);
    - `prop:stack` (merged into `prop:genstack`);
    - `cor:reciprocity` (a footnote);
    - `prop:replace`;
    - the accumulator example;
    - the s/f batch table.
  - Related work and conclusion rewritten more compactly.
  - Every core theorem is kept.
- Round-3 review (`review-jlamp-2026-12-18-round3.md`): an improvement; keep as one paper; shrink §7. Revisions made in response:
  - Intro: "What we recover from McBride" dictionary (derivative/holes, dissection, `right`, stack, division and remainder, abstraction), and a "The bialgebra" paragraph with the Kock contrast and a one-sentence list of classical ingredients.
  - Division section: explicit McBride bridge (clowns = results, jokers = inputs; the specialisation Z = B = ∅ of the remainder iso); (2) and (3) labelled as counting identities.
  - New observation, PROVED on paper (elementary): the character group under ⋆ is noncommutative, and the two remainder theorems are right and left division. Witness: P = ([x]∥[y]);[w], where the coefficient of a²b is 1 in χ_a⋆χ_b(P) and 2 in χ_b⋆χ_a(P).
  - `thm:local` restated as commuting with T_1, T_2 (the one- and two-hole operators on states). This is the bialgebra's role in the local criterion.
  - Residual readout U noted as multiplicative for independent children.
  - §7 compressed: `thm:history` is now a short proposition, the obs-alg subsection is merged, and the reachability and counterexample paragraphs are trimmed.
  - Fixed: the composition order of `right` in the remark after `prop:antipode-division`.
  - Build clean, 37 pp, about 12.2k words.
- Fresh-reviewer revisions (same day):
  - `prop:antipode-division` (3) and (4) are recalibrated. The antipode gives counting identities. The typed isomorphisms are the sign-reversing involutions of the antipode proof. On chains with Z = ∅, right = ρ∘λ⁻¹. The choices of ready call r and maximal call c are unique iff P is a chain.
  - `thm:resume-fold` is now a proposition (label kept). The (2)⇔(3) part of `cor:fusion` is marked classical.
  - New `fig:pcata`: the Haskell frame type and step function, from `Dissect/Recursive.hs`.
  - The preservation intro frames conflict as the extension: it is basic to concurrency, appears once history is kept, and durable-execution engines keep such a history (`TemporalHistory`, % verify).
  - New `prop:freezip`, PROVED on paper: on antichains the frames are a zipper into the free monad F*(B). The proofs of `prop:genstack` and `thm:exact` are written out.
  - Build clean, 39 pp, about 12.9k words.
- §7 compression (same day). All theorems and proofs are kept; §7 goes from 2775 to 2468 words, and the paper is 38 pp at 12.56k words. Asides go to cut-material: the shared counter, the commuting-square diagrams, and the remark on degree-two tests. The fold-specific coaction is merged into the general one, and the proof of the linear-extension connectivity is replaced by a citation.
  - New paragraph after `thm:local`: the step-function law, PROVED from `thm:exact` and `thm:local`. A conversion between folds preserves futures iff `map F (step m)` is a permutation of `step' (F m)`. Set equality gives only a bisimulation. With conflict, the same law is also needed for T₂.
  - New sentence after `thm:history`, giving its durable-execution reading: a summary invariant under collapsing histories to states can't certify conversions in the presence of conflict.
- Round 5 (Sonnet, light, partial read): minor revision, and it found no errors in the proofs it checked. Fixes made in response:
  - genstack: the running positions form an antichain.
  - freezip: the restriction on the zipper's focus and path is stated.
  - After `thm:exact`: each destination is listed once.
  - The fig:pcata caption glosses the helpers.
  - The step law now cites open maps (JNW96).
  - A sentence links T₁ to the derivative ∂_Z in genstack.
  - An event log is a history in the paper's sense.
  - Abstract: the scheduler wording is reworded.
  - `prop:remainder`: naturality holds for a fixed choice r.
  - ∂⋄∂ = M_{p₁⋆p₁}, set against ∂₂.
  - "Coarsest linear summaries" in the abstract, intro and §7.
  - §7 says which results use the antipode and which use only ∂₁ and ∂₂.
  - Build clean, 38 pp, 12.79k words.
- Round 6 (my review of the version with `thm:rigid` and `thm:refinement`): minor revision. Edits made for relevance and coherence:
  - The abstract arc is restored (bialgebra, rigidity, machine, stack and zipper, conflict, detection, migration). It no longer ends on the negative result.
  - `thm:refinement` is demoted to a short proposition with a practical framing; its proof is moved to Appendix B.
  - The intro no longer mentions refinement, and ω is deferred to §7.
  - Rigidity: D(A,B) is renamed F¹(A,B). The vague path-selection sentences are cut. "Interpolates between secant and tangent" is softened.
  - The executable-constructors note is moved from the end of §6 to the appendix.
  - The related-work sentence is trimmed.
  - Rebuilt with BibTeX, so the [?] citations are gone. 41 pp, because Appendix B starts on a new page.
- Round 7 (fresh Opus, full paper, major revision; the user rejects its view of the bialgebra's role). Fixes made:
  - Notation clashes:
    - ready set M(D) → Rdy(D), maximal set X(I) → Top(I), choices r/c → ν/ν′;
    - machine states p/d/r/w → fresh/done/run/wait;
    - fold order D(v) → Dep(v), e(P) → lin(P);
    - payload maps q_c → η_c, abstraction A_s/E_s → abs_s/sub_s, producer p_y → src_y.
  - Notation table `tab:notation` at the end of §2.
  - Race paragraph at the start of §7, with one sentence in the intro. A race of two folds (Haskell `race`, speculation, parallel or) has root finishes in conflict, so its configurations form a prime event structure and a checkpoint order with conflict. The single-move test separates the outcomes; the two-hole test is for merging incompatible branches into a square. This is a modelling remark, not a theorem. New bib entry Marlow13 (% verify).
  - Build clean, 42 pp.
- Round 8 (fresh Opus, full paper): major. No errors found in the proofs it spot-checked (status-antipode, remainder(2), rigid, local, detect, fusion, App. B). Errata fixed:
  - p defined in the proof of antipode-division(2);
  - the history-projection proof names both composites;
  - Dep(v) is series–parallel iff every shape order occurring in v is;
  - a one-line proof that H_z is a transported coproduct.
  - Scope sentence in the intro: semantics paper, interleavings closed under exchange, no performance claims, no effects, cancellation or interruption.
- Race result (`prop:conflict-test`, §7 after the step law). MECHANIZED in `Hopfkin/Dissect/Conflict.lean`, added to the `JLAMP.lean` audit, axioms standard. Given the single-move bijection, a *cross merge* (covers a, b of s in conflict, with F(t_a)=F(t_b) for t_a ⋗ a, t_b ⋗ b) fails the two-hole test (`crossMerge_top`; needs a distributive target). If the target's squares are determined by their bottom and middle points (true for event-structure configurations), preservation ⇔ no cross merge (`conflict_iff`). A conflict-free source needs only single moves, even when the target has conflict (`directed_source_iff`); this extends the conflict-free clause of `thm:local`.
  - Race example (PROVED on paper): two calls racing for the same value, and a store that forgets the winner once the continuation starts. It passes the single-move test on the future of s, and is the fig:lift projection up to the first continuation move. Its degree-two defect is ω⊗t.
  - The abstract, the intro, the §7 race paragraph and the appendix were updated. Build clean, 43 pp.
- Round 9 (fresh Opus, detailed): major. No theorem errors. Saved as `review-jlamp-2026-12-19-round9-fresh-opus.md`. Acted on:
  - The "exactly" claim for T₂ is restricted to races. A counterexample after prop:conflict-test shows hypothesis (2) is needed: two squares sharing their lower three points, no cross merge, T₂ fails.
  - **Strengthened `thm:local`:** the conflict-free clause now needs only M conflict-free, because ↑F(s) is directed by chain lifting. Lean: `Bij.directed`, and `directed_source_iff` without UniqueTops or Directed N.
  - The race is stated as non-cancelling, with the continuation copied per winner. The target of the speculative example is J(P′), constructed explicitly.
  - A_n is defined in §2. Leftover r/w/r_f names were fixed.
  - Not acted on: a contributions list, moving material to appendices, notation renames, downgrading "theorems", a §7.4 scenario, the artefact.
- 2026-12-20: `prop:extra` and eq. `positive` are now MECHANIZED in `Hopfkin/Dissect/ExtraStates.lean`, added to the `JLAMP.lean` audit, axioms standard.
  - Positions are numbered along the linear extension, so the chain is `<` on `Fin n` (`LinExt lt`).
  - `extra` is a `NatIso` F_P ≅ F_C ⊔ (A⊔Z)×(Z⊔B)×W_ℓ, built from the label-preserving `extraL`.
  - `fill_cell` is the grouping into fours.
  - `positive` gives the card identity f_P = f_C + (a+z)(z+b)·w.
  - The paper's appendix table was updated.

## Δ12 Dynamic execution

- **Reachable state:** a state of the Cell machine reachable from the all-pending state. Theorem (existing): reachable states = cells (`reach_iff_cell`); reachable quiescent states = configurations (`reach_config`). The paper calls this "the reachability theorem".
- **Keys:** each event carries a key (site key / activity id) that identifies it across executions and across code versions.
- **Order change:** replacing the dependency order P by P′ on keyed events while an execution is in some state c (a cell of P).
- **Admissible at c:** the change P → P′ is admissible at c if c, transported along keys, is a cell of P′ (done set closed downward in P′; every active event has all its P′-predecessors done). Equivalently: c is reachable in P′.
- **Migration:** an admissible order change caused by new code (versioning). Safe for all executions: admissible at every cell of P.
- **Growth step:** P′ = grow S P (`Growth.lean`), adding one event above ↓S. **Discovery:** a growth step taken at a state where ↓S is done (the new work depends only on finished results).
- **Dynamic execution:** a path through cells in which each step is either a machine step (start or terminate an event) or an admissible order change. Its log is the keyed pointer-ST log of its machine steps plus a record of each order change (a marker naming the change).

**Motivation (durable execution).**
- Temporal resumes a workflow by replaying its event history. Each completion event records the ids of the matching scheduled and started events (`IActivityTaskCompletedEventAttributes`), so the history is a keyed pointer-ST log.
- Workflow code must be deterministic. Changing code while workflows are in flight needs versioning, and the patch markers are recorded in the history. These are our change markers.
- A1/A2 give an exact criterion for when such a change is admissible, and A4 covers work discovered during the run.
- C2 measures how often a marker is needed: an admissible change whose history would not replay under the new code alone.
- We claim nothing about timeouts, retries or scale.

**Note (Core).** Core has no revision of a filled hole. `plug` fills each hole once with hole-free fillers, and fills of disjoint holes commute (`PlugDiamond.diamond`). So filling a hole adds work (a growth step, A3) and is not an order change.
