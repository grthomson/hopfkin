# S7 — Holes: fill-and-resume as a coaction. Derivations

Outcome: **no card.** Every statement below that is true is either a set-level bijection, so the
C-shadow control kills it, or an instance of a known general theorem (Larson–Sweedler / Radford), so
C-prior kills it. Failed conjectures are listed in `refuted.md`. Script: `holes.py` (Python 3.13,
exact, no random testing). It runs on all 63 unlabelled posets with ≤ 5 elements, on all 1724 hole
markings of them, and on the named controls.

## 0. Definitions

- **𝓗**: the ℚ-span of isomorphism classes of finite posets. Product ∥ is disjoint union. Coproduct
  Δ(P) = Σ_{D ∈ J(P)} P|D ⊗ P|Dᶜ. This is the checkpoint coproduct, connected graded and
  commutative. S is its antipode. CK forests form a sub-Hopf algebra (Yeats–Zalel §2.3, as in
  P17-theorems).
- **Live program**: a marked poset (P, H) with H ⊆ P. Holes are positions that are frozen: never
  started, as in the A4 machine `MStep lt H`. **𝓜** is the ℚ-span of isomorphism classes of marked
  posets. 𝓗 acts on 𝓜 by ∥: x·(P,H) = (x ∥ P, H).
- **Live checkpoints**: live(P,H) = {D ∈ J(P) : D ∩ H = ∅}. Equivalently, D ⊆ L := P ∖ ↑H. This is
  `reach_config` with holes (mechanised): the frozen-reachable configurations. L is the unique
  maximal one, Hazel's "evaluate around holes".
- **Live coaction** ρ: 𝓜 → 𝓗 ⊗ 𝓜, ρ(P,H) = Σ_{D ∈ live(P,H)} P|D ⊗ (P∖D, H).
- **Hazel result** ev(P,H) = P|L ⊗ (↑H, H). The residual (↑H, H) is *fully blocked*: every
  minimal element is a hole. These are Hazel's indeterminate final forms.
- **Fill** (fixed holes): for fillers Q_h (nonempty posets), (P,H)[Q] is the lexicographic sum:
  each h is replaced by a block Q_h, and blocks are ordered as in P. This is `compConfig`/`cellSub`.
- **Punch holes** (sum over all hole placements): a *region family* on T is a set R of disjoint
  nonempty subsets such that the quotient T/R is again an order. Each region becomes one class and
  every other element is a singleton; the order is the transitive closure of the induced relation,
  and it must be acyclic. Acyclicity forces every region to be convex. The marked quotient
  (T/R, holes = region classes) is the *skeleton*, and the *filler* is T|R := ∥_{r∈R} T|r. Then
  δ_m(T) = Σ_R (T/R, holes) ⊗ T|R : 𝓗 → 𝓜 ⊗ 𝓗.
  Variants: `any` (only acyclicity), `conn` (regions also connected, the CEFM/FFM/C4 condition),
  `module` (regions are modules of T, i.e. syntactic subterm blocks for SP terms, the A7 report).

## 1. The live coaction is a coassociative comodule algebra (proved; checked)

ρ is counital: the D = ∅ term is 1 ⊗ (P,H). It is coassociative:
(Δ⊗id)ρ = (id⊗ρ)ρ. Both sides sum over pairs D₁ ⊆ D₂ with D₂ live. A downset of P|D₂ is a downset
of P. A live downset of the residual (P∖D₁, H), united with D₁, is a live downset of P.
ρ is multiplicative for the action: ρ(x·m) = Δ(x)·ρ(m). Live downsets of x ∥ P are D_x ⊔ D with
D_x ∈ J(x) and D live in P. This is the par law `configPar` with a hole-free factor.
So 𝓜 is a left 𝓗-Hopf module. Equivalently, 𝓜 is the Hopf algebra of marked posets, π: 𝓜 → 𝓗 kills
any marked poset with a hole, and ρ = (π⊗id)Δ_𝓜. This works because π(P|D, H∩D) ≠ 0 iff D ∩ H = ∅.

Check (1): coassociativity on all 1724 marked posets ≤ 5. Result: True.

## 2. Fill-and-resume with fixed holes is `compConfig` (already mechanised; nothing new)

With fixed holes, Hazel's theorem has these parts:
- every live checkpoint of (P,H) lifts to a checkpoint of P[Q] in which each hole block is all
  pending (`compConfig`, outer class `pending`);
- the frozen machine reaches exactly the live checkpoints (`reach_iff`);
- after the fill, every reachable state completes (`fill_complete`);
- any resumable fold splits ⟦P[Q]⟧ at in-flight checkpoints (`inflight_split`, `fold_sub`).

So fixed-hole fill-and-resume is already in P17 at the level of sets. As a coproduct identity it reads

  Δ(P[Q]) = Σ_{c ∈ Cell(P), active(c) ⊆ H, H∩done(c) ⊆ fillable}
            P|_{done∪active}[Q on done holes, Q_h|E_h on active h] ⊗ P|_{active∪pending}[Q_h∖E_h, Q],

with E_h ranging over the proper nonempty downsets of Q_h (that is, Δ̄Q_h) at active holes. This is
the cell form of `compConfig`. It is not "Fill is a comodule map" (refuted, R1). Filling creates the
in-flight terms (active hole blocks) and the hole-done terms. Neither has a counterpart in
ρ(P,H). This is the same gap the A7 report found for the cointeraction ("blocks straddled by the
checkpoint have no counterpart").

## 3. Punching holes is a comodule morphism (proved; checked; killed by C-shadow)

**Claim 3.** For the `any` and `conn` region notions,

  (ρ ⊗ id) ∘ δ_m = (id ⊗ δ_m) ∘ Δ : 𝓗 → 𝓗 ⊗ 𝓜 ⊗ 𝓗.

So δ_m is a morphism of left 𝓗-comodules, from (𝓗, Δ) to (𝓜⊗𝓗, ρ⊗id). Operational reading:
"choose holes and fillers, then evaluate around the holes" = "evaluate a prefix, then choose holes
and fillers in the residual".

**Proof (paper).** The map (R, D′ ∈ live(T/R)) ↦ (D := ∪D′, R) is a bijection between the
following two index sets:
- LHS: region families R on T, with D′ a live downset of T/R;
- RHS: downsets D ∈ J(T), with R a region family on U := T∖D.

It preserves the triples. Steps:
1. A live D′ contains only singleton classes. So D ⊆ T ∖ ∪R, and D is a downset of T. If y < x ∈ D,
   then [y] ≤ [x], so [y] ∈ D′.
2. (T/R)|D′ ≅ T|D. A closure path between two classes of D′ through a region class [r] would give
   [r] < [y] ∈ D′, so [r] ∈ D′, which is impossible.
3. (T/R)∖D′ = U/R with the same marks. U is an up-set, so a closure path that starts in a class
   inside U stays in U.
4. Converse. Take D ∈ J(T) and R on T|U with U/R acyclic.
   - A cycle in T/R through a D-singleton would have to return from U down into D, and it cannot.
     So T/R is acyclic.
   - The image of D is a live downset.
5. Admissibility is stable under passing between T and U:
   - `any`: steps 3 and 4.
   - `conn`: connectedness of T|r depends only on r.
   - `module`: not stable. U = T∖D can have modules that are not modules of T.

All steps are paper-proved here. No Lean lemma. The checks are in §6.

**Check (3).** Results on all posets ≤ 5:
- `any`: True.
- `conn`: True.
- `module`: False. First failure: (a<b) ∥ c, #LHS 25, #RHS 26. Take D = {a}. The residual b ∥ c
  has the module {b,c}, which is not a module of T. The RHS term (a, single hole, b∥c) has no LHS
  partner.

**Why no card.**
- C-shadow: the proof is a bijection of index sets. The same statement holds verbatim at set level
  (species), with no linearity, coassociativity or antipode, so the bialgebra is ornament.
- C-prior: it is the "live" (marked) restriction of the CEFM/FFM cointeraction. The proof is
  CEFM's, specialised.

The PL remark is still worth keeping. Hazel's holes are syntactic subterms, which are modules of
the dependence order. The sum over hole placements stops being a coaction for them, because
evaluating a prefix creates new subterms in the residual: in (a;b);c, once a is done, b;c is a
subterm. This does not affect Hazel's theorem, which is about fixed holes (§2).

## 4. Sharpening of P17-exploration C4: connectedness is not needed (checked; paper proof)

C4 states that the set-level cointeraction (Δ⊗id)δ = m^{1,3}(δ⊗δ)Δ holds for connected convex
classes. The marked check (4), on all posets ≤ 5, gives:
- `any`: True;
- `conn`: True;
- `module`: False, at (a<b) ∥ c with 58 vs 62.

So connectedness is not needed for the identity. Acyclicity of the quotient, which already forces
convexity, is enough.

**Proof (paper).** (R, D′ ∈ J(T/R)) ↦ (D = preimage of D′, R₁ = regions in D, R₂ = regions in
Dᶜ):
- D is a union of classes, so every region lies on one side.
- Restriction commutes with the quotient on each side, by steps 2–3 of §3: paths cannot leave an
  up-set, and cannot enter a downset from outside it.
- Acyclicity glues back, by step 4.
- The fillers multiply: T|R = T|D|R₁ ∥ T|Dᶜ|R₂.

Connectedness *is* needed elsewhere. With `any`, δ is not multiplicative: δ(•∥•) contains (one
hole) ⊗ (•∥•) from the disconnected region {x, y}, and δ(•)·δ(•) has no such term. So the
bialgebra (𝓗, δ) needs `conn`, and the identity does not.

Status: checked ≤ 5 (marked, which implies the unmarked version: forget the marks on both sides);
paper proof here. Not mechanised. Not a card: set-level, so C-shadow kills it, and it is a remark
on FFM (C-prior).

## 5. Hopf-module decomposition of live programs (proved; checked; killed by C-prior)

The antipode is used here, so "Hopf" is appropriate.

- E(m) := S(m₍₋₁₎)·m₍₀₎. For a basis element,
  E(P,H) = Σ_{D ∈ live(P,H)} S(P|D) ∥ (P∖D, H).
- Ψ(m) := m₍₋₁₎ ⊗ E(m₍₀₎).
- B := marked posets in which every connected component contains a hole.

**Statements.**
- (a) ρ(E m) = 1 ⊗ E m, so E projects onto the coinvariants 𝓜^{co}.
- (b) m = m₍₋₁₎·E(m₍₀₎), and Ψ: 𝓜 ≅ 𝓗 ⊗ 𝓜^{co} is an isomorphism of Hopf modules.
- (c) {E(b) : b ∈ B} is a basis of 𝓜^{co}. E(b) = b + (terms with a hole-free component), and
  E(b) = 0 iff b has a hole-free component.
- (d) Ψ(b) = ev(b) iff no element of L lies below an element of ↑H.

**Proofs.**
- (a), (b): the fundamental theorem of Hopf modules (Larson–Sweedler 1969). Here 𝓗 is connected
  graded, so S exists.
- (c), leading term: for D ≠ ∅, every term of S(P|D)∥(P∖D,H) has the nonempty hole-free factor on D
  as a union of components. So E(b) is triangular over B, and the E(b) are independent.
- (c), spanning: E(x·m) = ε(x)E(m), and 𝓜 = 𝓗·span(B), since 𝓜 is free over the polynomial
  algebra 𝓗. So span{E(b)} = E(𝓜) = 𝓜^{co}.
- (d), ⇐: if L ∥ ↑H, then b = P|L · (↑H, H) and Ψ(x·u) = x ⊗ u for a coinvariant u.
- (d), ⇒: suppose l < u with l ∈ L and u ∈ ↑H. Take D = L∖↑l, a live downset. Every component of
  P∖D = (↑l∩L) ∪ ↑H meets H, so E(P∖D) ≠ 0 by (c). The term sits at |D| < |L|, and terms of the
  same size have nonnegative counts on independent E(b′), so it cannot cancel.

**Checks (2a–2e), all marked posets ≤ 5.** All True:
- antipode recursion;
- coinvariance of E;
- E(b) = 0 iff b has a hole-free component;
- reconstruction;
- Ψ = ev iff independent (758 of 1724).

**Check (5).** dim 𝓜^{co}_n = #B_n against fully blocked:

| n | #B_n | fully blocked |
|---|---|---|
| 0 | 1 | 1 |
| 1 | 1 | 1 |
| 2 | 4 | 3 |
| 3 | 21 | 12 |
| 4 | 142 | 64 |
| 5 | 1207 | 442 |

So the coinvariants are strictly larger than the span of Hazel's indeterminate final forms (R6).

**Controls (recorded; no card).**

| control | object | what (a)–(d) say there |
|---|---|---|
| C-lin | chain with a hole | E(a<b<h) = (a<b<h) − (a<b)∥h − a∥(b<h) + a∥b∥h. This is the Takeuchi sum over compositions of the runnable prefix, i.e. the antipode of the divided-power (Joni–Rota chain) coalgebra, applied to the prefix. Ψ = ev only if the hole is at the bottom. Nothing McBride-specific. |
| C-anti | antichain with holes | Every non-hole is its own hole-free component, so E = 0 unless all positions are holes, and Ψ = ev always. The Hopf module is k[•] ⊗ k[h], trivial. CK core image: forests of single vertices, primitive •. |
| C-N | N, hole at the top with two lower covers | E has 4 terms, Ψ ≠ ev. Meaningful but generic. |
| C-auto | (a;a)∥(a;a)∥(a;a) vs (a;a)∥((a∥a);(a∥a)) | Hole-free, so E = 0 for both and Ψ = P ⊗ 1. It separates them only as basis elements, i.e. no better than Δ. |
| C-root | rooted (root minimal), hole not the root | The root is live and below everything, so Ψ ≠ ev always. Example: E(r<h, r<x) = (r<h, r<x) − (r<h) ∥ x. Directed containers (Ahman–Uustalu): ↑H is the union of the subshapes at the holes (s ↓ h). Nothing further. |
| C-shadow | sets / species | E and Ψ need subtraction, so the statement survives the shadow. But the coinvariant space is ≅ span(B) = 𝓜/𝓗⁺𝓜, the set-level quotient "drop the hole-free components". |
| C-prior | Larson–Sweedler 1969; Radford 1985 (biproduct) | (a), (b) are the fundamental theorem. 𝓜 has a Hopf projection π onto 𝓗, so Radford gives 𝓜 ≅ 𝓜^{co} ⋊ 𝓗. The adjoint action is trivial because 𝓜 is commutative. (c) is the standard 𝓜^{co} ≅ 𝓜/𝓗⁺𝓜. (d) collapses to "b ≅ (hole-free) ∥ (fully blocked)", which is near-tautological. |

So the claim dies at C-prior, and its only non-generic part, (d), is near-tautological.

## 6. Script output (verbatim)

Rerun once on 2026-12-11 (36 s), both modes. The output is identical to the record below.
Refuted and killed items are R1–R6 and K1–K3 in `refuted.md`.

`python -B holes.py` (about 30 s):
```
unlabelled posets by size: [1, 1, 2, 5, 16, 63]
marked posets (all hole sets) <= 5: 1724
(1) live coaction coassociative on all marked <= 5: True
(2a) antipode: m(S (x) id)Delta = 0 on all nonempty posets <= 5: True
(2b) rho(E m) = 1 (x) E m on all marked <= 5: True
(2c) E(b) = 0 iff b has a hole-free component: True
(2d) m = m_(-1) . E(m_(0)) on all marked <= 5: True
(2e) Psi(b) = ev(b) iff no live element is below a blocked one: True (Psi = ev on 758 of 1724) []
(3) live identity, regions=any: holds on all posets <= 5: True
(3) live identity, regions=conn: holds on all posets <= 5: True
(3) live identity, regions=module: holds on all posets <= 5: False first failure ((3, ((0, 1),)), 25, 26)
(4) marked full cointeraction, regions=any: holds: True
(4) marked full cointeraction, regions=conn: holds: True
(4) marked full cointeraction, regions=module: holds: False first failure ((3, ((0, 1),)), 58, 62)
```
`python -B holes.py extras`:
```
(5) n=0: dim coinvariants (#B_n) = 1, fully blocked = 1
(5) n=1: dim coinvariants (#B_n) = 1, fully blocked = 1
(5) n=2: dim coinvariants (#B_n) = 4, fully blocked = 3
(5) n=3: dim coinvariants (#B_n) = 21, fully blocked = 12
(5) n=4: dim coinvariants (#B_n) = 142, fully blocked = 64
(5) n=5: dim coinvariants (#B_n) = 1207, fully blocked = 442
(6) rho(a<h) = {((0, ()), (2, ((0, 1),), (1,))): 1, ((1, ()), (1, (), (0,))): 1}
    Delta(a<b) as live coaction of hole-free a<b = {((0, ()), (2, ((0, 1),), ())): 1, ((1, ()), (1, (), ())): 1, ((2, ((0, 1),)), (0, (), ())): 1}
(7) C-lin  E(a<b<h) = {(3, (), (0,)): 1, (3, ((0, 1),), (1,)): -1, (3, ((0, 1),), (2,)): -1, (3, ((0, 1), (0, 2), (1, 2)), (2,)): 1}
    C-N    E(N, hole at the top of the Z with two lower covers) = {(4, ((0, 1),), (2,)): 1, (4, ((0, 1), (0, 2)), (1,)): -1, (4, ((0, 1), (0, 2), (3, 1)), (1,)): 1, (4, ((0, 1), (2, 3)), (1,)): -1}
    C-N    Psi == ev ? False
    C-root E(r<h, r<x) = {(3, ((0, 1),), (2,)): -1, (3, ((0, 1), (0, 2)), (1,)): 1}  Psi == ev ? False
    C-anti E(h || x || y) = {}  Psi == ev ? True
```
Keys are canonical forms (n, relations, holes) under the minimal relabelling. In (6), the first
line is ρ(a<h) = 1⊗(a<h) + a⊗h. Filling h := b gives 1⊗(a<b) + a⊗b, but Δ(a<b) also has
(a<b)⊗1 (R1).
