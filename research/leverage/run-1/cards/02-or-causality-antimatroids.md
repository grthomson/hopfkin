# Card 02 — OR-dependencies: concurrent dissection for antimatroids

## Imported theorems
- **Rota 1964, crosscut theorem**: μ(x,y) = Σ_k (−1)^k N_k, where N_k counts k-sets of atoms of [x,y]
  whose join is y.
- **Edelman 1980** (Algebra Universalis 10), meet-distributive lattices ⇔ convex geometries/antimatroids,
  with the consequence that μ(x,y) = (−1)^{rk y − rk x} if [x,y] is Boolean and 0 otherwise.
  Stated from memory; verify the exact form and the source of the Möbius statement (Edelman–Jamison
  1985 or Björner–Ziegler 1992 may be the right citation).
- **Korte–Lovász–Schrader 1991** (Greedoids): every antimatroid is given by alternative precedence
  constraints, i.e. each element has a family of "rooted circuits" or alternative prerequisite sets.
- **Schmitt 1994**: the incidence Hopf algebra of a hereditary family of lattices, with antipode = Möbius.

## Statement (definitions inline)
An **antimatroid** on E is a family 𝓕 ⊆ 2^E of *feasible sets* containing ∅, closed under union and
accessible: every nonempty F ∈ 𝓕 has x with F∖x ∈ 𝓕. Down-set lattices J(P) are exactly the antimatroids
also closed under intersection. For F ∈ 𝓕 let Γ(F) = {x ∉ F : F ∪ x ∈ 𝓕} be the *enabled* tasks.
A **pause** is (F, I) with F ⊆ I, both feasible and [F,I] Boolean; equivalently I = F ∪ A with A ⊆ Γ(F)
(union-closure makes every F ∪ A′ with A′ ⊆ A feasible).

Let H_am be Schmitt's incidence Hopf algebra spanned by isomorphism classes of antimatroid lattices,
with ∥ = disjoint union (product of lattices) and Δ(𝓕) = Σ_{F∈𝓕} 𝓕|_F ⊗ 𝓕/F. Here 𝓕|_F is the trace
on feasible subsets of F and 𝓕/F = {G∖F : F ⊆ G ∈ 𝓕}. Intervals of antimatroid lattices are again
antimatroid lattices.

**Claim (PROVED by transfer; one example CODE-CHECKED by hand).** Every result of the paper that uses only
(i) cut-compatibility and (ii) the antipode-as-Möbius identity ζ∘S = p_{−1} transfers verbatim to
antimatroids, with "antichain middle" replaced by "Boolean middle":
1. Division and toggle: F(A,Z,B) = Σ_F B^F (A⊔Z)^{Γ(F)} A^{E∖F∖Γ(F)} ≅ ((A⊔Z) × Quot_ν) ⊔ B^E for any
   selector ν(F) ∈ Γ(F).
2. Uniqueness (thm:status-antipode): the pause encoding Enc_z is the unique cut-compatible operator
   satisfying the remainder identity. Its middle weights are d_z = χ_{−z}∘S, and by crosscut/Edelman
   χ_{−z}∘S(𝓕) = z^{|E|}·[𝓕 = 2^E]. This is the step where the imported theorem is used.
3. Reciprocity (prop:reciprocity): Ω_𝓕(−m) = (−1)^{|E|} Ω̄_𝓕(m), where Ω_𝓕(m) counts multichains
   ∅ = F_0 ⊆ … ⊆ F_m = E of feasible sets (checkpoint schedules) and Ω̄_𝓕(m) counts those with Boolean
   steps (m synchronous rounds).
4. Prefix inversion Pref(h)^{-1} = L(−h) (prop:res-inv) for resumption of a saved state.

**Claim (PROVED, example).** The state complex X_𝓕 (cubes = pauses) is contractible by the paper's toggle
matching, since the finished set still grows along gradient paths. It is **not** locally CAT(0) in general: for
"e needs a or b", the link of the vertex {a,b} is a hollow triangle.

## Programming side
A task may wait for *any one* of several prerequisite sets: a read from either replica, a target buildable
from either of two caches, a join on the first of several inputs without cancelling the others.
These OR-dependencies have no poset of positions, so the paper does not cover them. The claim is that the
concurrent dissection, its division (cursor), the uniqueness of the antichain weights, the
rounds-versus-checkpoints reciprocity and prefix inversion all survive. "Antichain of active positions"
becomes "any set of currently enabled tasks". What fails is non-positive curvature. Example: e depends on
a or b, and both a and b have finished. Then one may retract a, or retract b, or run e, and these are
pairwise compatible but not jointly compatible. This is Winskel's instability of disjunctive causality,
seen as a non-flag link.

## Why this goes beyond an identification
Without the crosscut/Edelman Möbius formula, nothing tells us that the antipode of H_am is
cancellation-free on Boolean intervals. That is exactly what the uniqueness theorem and reciprocity
need. For a general lattice (a state space with conflict) the formula fails: in the pentagon N_5,
μ(0̂,1̂) = 1 on a non-Boolean interval. So the remainder identity forces weights off the pauses, and the
dissection type loses its division.

## Controls
- **C-lin.** Chain antimatroid (feasible = prefixes): identical to the paper and McBride.
- **C-anti.** Free antimatroid 2^E: f = (a+z+b)^n.
- **C-N.** N is a poset antimatroid; the claims reduce to the paper's. The genuinely new control is
  **C-or**, E = {a,b,e} with e ⟸ a ∨ b (checked by hand). Feasible sets: ∅, a, b, ab, ae, be, abe.
  μ(∅,ae) = μ(∅,be) = μ(∅,abe) = 0 and μ(∅,ab) = 1. Ω(m) = m + 5·C(m,2) + 4·C(m,3), so Ω(−1) = 0 and
  Ω(−2) = −3. Ω̄(2) = 3 two-round schedules: {a}{b,e}, {b}{a,e}, {a,b}{e}. Reciprocity holds.
- **Shadow.** The division is set-level (the toggle). Uniqueness and reciprocity need signs and the
  antipode, so they survive the shadow test.

## Status
Transfers 1–4: PROVED (same proofs as the paper, plus the Möbius formula, which follows from Rota's
crosscut theorem using union-closure: the atoms of [F,I] are the F ∪ x with x ∈ Γ(F) ∩ I, and their join
is F ∪ (Γ(F) ∩ I), which equals I only if [F,I] is Boolean). Hopf structure on H_am: PROVED by
Schmitt's construction (the family of antimatroid lattices is closed under intervals and products).
C-or: checked by hand. The converse (which lattices have Möbius supported on Boolean intervals with
sign) is OPEN as stated; it needs the literature.
Lean: the crosscut step is a good small Lean target (finite union-closed families).

## Kill test
- An antimatroid where Ω(−m) ≠ (−1)^n Ω̄(m).
- Or an OR-dependency model whose configuration family is not union-closed (then it is not an
  antimatroid and the card does not apply). Disjunctive causality *with* cancellation (races) is outside
  the card.

## Prior art (Phase 4; 5 standard searches)
Searched:
- antimatroid Möbius / Boolean interval / Edelman crosscut;
- Hopf algebra / Hopf monoid of antimatroids or convex geometries;
- event structures with disjunctive causality ∧ antimatroid;
- Ma arXiv 2506.00380;
- "Hopf monoids of set families" (arXiv 2205.05772).

Found:
- **Hopf monoids on antimatroids exist.** arXiv 2205.05772 ("Hopf monoids of set families") was built to
  put a Hopf monoid on antimatroids by restriction and contraction, and extends it to all grounded set
  families. It gives a cancellation-free antipode for order-ideal lattices by topological methods.
- **Ma 2025** (arXiv 2506.00380, "Convex geometries via Hopf monoids: combinatorial invariants,
  reciprocity, and supersolvability"): the Hopf monoid of convex geometries, containing posets. It recovers
  **Edelman–Jamison reciprocity** and Billera–Hsiao–Provan reciprocity from canonical characters. So the
  reciprocity transfer (3) is very likely known in some form. Read the PDF before claiming it.
- **Latorre** (arXiv 1212.1407): an incidence Hopf algebra of convex geometries.
- Edelman: join-distributive lattices ⇔ antimatroid feasible-set lattices (confirmed via secondary
  sources). No source surfaced for the Möbius formula. My crosscut proof above suffices.
- Disjunctive causality: de Visme–Winskel ("Causal unfoldings and disjunctive causes", arXiv 2003.06267),
  and van Glabbeek's configuration structures (closed under bounded unions). No source links them to
  antimatroids except a one-line remark in Wikipedia.

**Verdict: partly known.** The Hopf structure is known, and reciprocity is probably known (Ma;
Edelman–Jamison). Not found: concurrent dissection, division, the uniqueness theorem, prefix inversion for
OR-dependencies, and the failure of non-positive curvature (hollow-triangle link) as the geometric face of
disjunctive causality.
