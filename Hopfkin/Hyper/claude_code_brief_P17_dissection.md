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
1. **A2e** (`Cell`, with its four laws as natural isomorphisms compatible with the face maps), then **A2c** (composition), which needs `Cell`.
2. **A4**, on `Cell`. Include the frozen-hole recursion h(d+1) = h(d)·a(d) for the tree T_{d+1} = rule(T_d ∥ T_d), where a(d) = #Config(T_d).
   - Expected: h = 1, 2, 10, 260 for d = 0..3, and a = 2, 5, 26, 677.
   - In sequence, h = 1 at every depth.
3. **A5.**
4. **A6b.**
5. **A6c.**
6. **A2d** (report only).
7. **Part B.**

Stop and report after step 2.

## Report back
For each item, mark it mechanised / checked / conjectured. Report anything in A2 or A5 that needed a changed statement.
