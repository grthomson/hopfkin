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
**Δ8** (replaces the main Δ7, which never arrived, and Δ7b; Lean: prove as much as is useful; Haskell: small and clean, rules in step 6):
0. Full `lake build`. If it passes, confirm `.claude/` and `haskell/.deps/` are git-ignored, show `git status`, and commit everything so far on a new branch `p17-dissection`. Don't push.
1. Lean, from the old Δ7:
   - (a) `resumable_factors_pom`: for every algebra satisfying the laws, terms with isomorphic dependence orders have equal folds. If extra laws are needed (associativity, units, commutativity of par), name them and prove that version.
   - (b) Scheduler independence: every complete run of the machine from all-pending to all-done, under any choice of enabled position at each step, yields fold. Give its name if it already exists.
   - (c) In `Bridges/CK.lean`, list each restated definition with its source file and commit in ck-process-lab, and say whether forests are planar or commutative.
2. **A7.** Report first, in a few lines: the cointeraction of the checkpoint coproduct with extraction–contraction, and whether it is `compConfig` summed over decompositions. Then mechanise the corollary: if an interpretation is resumable and σ replaces actions by non-empty terms, then Cell(σ t) ≅ the cells of t whose active actions carry proper cells of their replacements, and fold respects this. Give the counterexample for an empty replacement.
3. **A6d, growth law** (answers A6c's N-shaped counterexample). Yeats–Zalel's growth step: `grow S P` adds one new element above the down-closure D(S) of S ⊆ P, incomparable to everything else.
   - (a) Config(grow S P) ≃ Config P ⊕ {D ∈ Config P | D(S) ⊆ D}, as a natural isomorphism (new element pending, or done). S = ∅ is par with one element; S = all of P is the rule/cocycle law.
   - (b) Every finite order is a growth term (add elements along a linear extension, S = predecessors).
   - (c) Fold theorem and converse for growth terms: an interpretation with `growM S` commutes with splitting iff it satisfies (a)'s law and the units.
   - (d) Order independence: growth steps whose new elements are incomparable commute, so the fold depends only on the order, not on the linear extension used. State the commutation law the interpretation needs.
   - (e) Test: the N order from `pair (pair a b) (pair c d)` with conflicts a–c, b–c, b–d (8 configurations).
   - (f) Show the SP laws (par, seq, rule) are special cases after translating SP terms to growth terms.
4. **A6c follow-up:** prove that `rep` with parallel copies is closed under splitting whenever its body's family is (the earlier check was only a necessary condition). In the report, state the sequential-copies counterexample as the reason `rep` must unfold to a tuple before evaluation (`rep_unfolds`).
5. **A2d:** mechanise the antichain division p x ≅ p 0 + Σ_{k≥1} x^k × ◁ₖp x, where ◁ₖp is the cells with nothing done and active set exactly the k minimal positions, and its chain rule min(p∘q) = Σ_{e ∈ min p} min q_e for non-empty blocks.
6. Haskell, in this order:
   - (a) Make the pcata/tcata and pcata = cata checks exhaustive up to a size n (all of LeanCheck's tiers to n, not the first 500); report n per functor.
   - (b) Make a fresh clone build with one documented command and no `cabal update`: vendor leancheck-1.0.2 with its licence, or pin it as a source-repository-package.
   - (c) Resumable class: parM, seqM, rootM, split; laws as exhaustive checks; generic checkpoint and resume. Instances: pomsets and the demo's fold. Interleaving logs as a non-instance whose law check fails.
   - (d) refine, with both directions of item 2's isomorphism as functions, checked by size.
   - (e) Demo: a small expression language with one hole; evaluate in parallel until it blocks; write the Cell checkpoint to a file; in a separate run, read it, fill the hole and resume; check the result against cata.
   - Rules: new library code only in `src/Dissect/Resumable.hs` and `src/Dissect/Refine.hs`; no new dependencies; serialise with Show/Read; no new type-level machinery beyond the existing families; keep each new module short.

   Stop and report after 6, marking each item mechanised, checked or conjectured, and any statement you had to change. Vocabulary as before: "Hopf" only where an antipode is used.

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
