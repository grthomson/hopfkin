# Claim S1-1: checkpoints commute with atomic coarsening; coarsening acts on run-semantics characters; inlining cannot join the action

Statement and controls only, copied from the source card.

## Statement

Definitions:
- H is the k-span (char 0) of iso classes of finite posets (dependence orders). Its product is
  disjoint union ∥.
- Δ(P) = Σ_{D ∈ Config P} P|D ⊗ P|Dᶜ is the checkpoint coproduct (done ⊗ pending). This is P17's
  `configParT` bialgebra. It is graded connected, so it has an antipode S.
- An **admissible grouping** ∼ of P is an equivalence relation such that:
  - every class induces a connected suborder;
  - the class order P/∼ (the transitive closure of the cross-class relations) is acyclic.
  These conditions force every class to be convex.
- P|∼ = ∥_K P|K.
- δ(P) = Σ_∼ P/∼ ⊗ P|∼ (coarse program ⊗ atomic chunks).
- A **character** is a ∥-multiplicative φ : H → k with φ(∅) = 1. A run semantics is a
  character; ⋆ = (φ⊗ψ)Δ is "run φ, checkpoint, run ψ".
- A **granularity weight** is a ∥-multiplicative λ.
- (φ ◁ λ)(P) = Σ_∼ φ(P/∼) λ(P|∼).

**(A) Double bialgebra.** δ is coassociative, ∥-multiplicative, and has counit
ε_δ(P) = [P is an antichain]. Δ and δ cointeract:

(Δ ⊗ id) δ = m^{1,3} (δ ⊗ δ) Δ.

**(B) Action on semantics.** Each ◁λ is an endomorphism of the character group (G, ⋆), and
(φ◁λ)◁μ = φ◁((λ⊗μ)δ). So ◁λ commutes with inversion: (φ∘S)◁λ = (φ◁λ)∘S. Consequences:
- **(c1)** S(P) = Σ_∼ (−1)^{#classes(∼)} · P|∼.
- **(c2)** The λ-weighted grouping count Z_λ(P) = Σ_∼ λ(P|∼) has ⋆-inverse
  P ↦ ∏_{components K} (−λ(K)).

**(C) Sharpness against inlining (P17 `compCell` / `cellSub`).** Suppose 𝒜 picks, for every
poset, a set of groupings with acyclic quotient, such that:
- δ_𝒜 satisfies the cointeraction (A);
- 𝒜(•) is the single grouping;
- 𝒜(C₂) contains the one-block grouping.

Then 𝒜(fork) contains a grouping ∼ and a checkpoint D ∈ Config(fork) whose class-status map
(done / straddled / pending) is not a Cell of P/∼.

Module groupings (lexicographic inlining, whose in-flight states *are* cells by `compCell`)
therefore never cointeract.

Context: (A) is the row of paper/P17-theorems.md §9 "connected convex classes, order quotient:
checked ≤ 5, conjectured in general".

## Controls
| control | object | what the claim says there |
|---|---|---|
| C-lin | chain C_n | Groupings = compositions of n, and quotients are chains. Under φ ↦ 1+Σφ(C_n)xⁿ and λ ↦ Σλ(C_n)xⁿ: ⋆ = product of series, ◁ = substitution f∘g, (λ⊗μ)δ = composition. (B) reads (fh)∘g = (f∘g)(h∘g), (1/f)∘g = 1/(f∘g). This is the Faà di Bruno bialgebra for ordinary series (Joni–Rota / Doubilet–Rota–Stanley reduced incidence). (c1) is S(h_n) = Σ_comp (−1)^k h_{n₁}⋯h_{n_k}. Δ on chains is McBride's list deconcatenation. (C) is vacuous on chains: every convex class of a chain is a module. |
| C-anti | antichain •ⁿ | Only the discrete grouping exists. The span is k[•] with • Δ-primitive and δ(•) = •⊗•. The action is t ↦ ct, scaling the additive group. Inside CK this is the single-vertex forests k[•]. (C) is vacuous. |
| C-N | N: a<c, b<c, b<d | 8 groupings, and all their quotients are series-parallel. (c1): S(N) = •••• − 3·C₂∥•• + fork∥• + join∥• + C₂∥C₂ − N (8 terms; Takeuchi sums over chains of J(N)). (A) holds (checked; proof covers it). |
| C-auto | A=(a;a)∥(a;a)∥(a;a), B=(a;a)∥((a∥a);(a∥a)) | With λ≡1, Z(A)=8 and Z(B)=20, so they are separated. Characters are iso-invariant and H is free on connected posets. Step logs merge A and B. |
| C-root | rooted forests | Admissible classes are exactly Hasse-connected subtrees. δ restricts to CEFM 2011 extraction–contraction on CK, and (B) is Chartier–Hairer–Vilmart B-series substitution. Directed containers (Ahman–Uustalu) give only the subshape-at-a-position operation, i.e. the single-cut part of CK Δ. They have no counterpart of δ, so they say nothing about coarsening. |
| C-shadow | ℕ-valued, no signs | (A) and the endomorphism half of (B) survive as bijections. Inverse-compatibility, (c1) and (c2) do not exist without signs/antipode. **(C) is set-level: it does not use the bialgebra.** |
| C-prior | literature | (A), (B) and (c1) are an instance of the double-bialgebra framework: CEFM 2011 for trees; Foissy and Fauvet–Foissy–Manchon 2017 for quasi-posets, where (c1) is Foissy's S = (ε_δ∘S ⊗ id)δ. The poset version is FFM modulo the bi-ideal spanned by non-posets. That reduction is argued but not checked against FFM's text. (c2) is the poset form of "implicit Euler is inverted by explicit Euler with step −h". Novelty is claimed only for (C), and (C) is P17-specific: it is stated against `compCell`. |
