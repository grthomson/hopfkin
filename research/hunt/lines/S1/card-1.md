# Card S1-1: checkpoints commute with atomic coarsening; coarsening acts on run-semantics characters; inlining cannot join the action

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
therefore never cointeract. Spec Δ9 C4's counterexamples are forced, not accidental.

## Structure used
- Product ∥.
- Coproduct Δ.
- Second coproduct δ and the cointeraction (A).
- Antipode: in (B) inverse-compatibility, (c1) and (c2).
- (C) uses the cointeraction only as an identity of multisets.

## Controls
| control | object | what the claim says there |
|---|---|---|
| C-lin | chain C_n | Groupings = compositions of n, and quotients are chains. Under φ ↦ 1+Σφ(C_n)xⁿ and λ ↦ Σλ(C_n)xⁿ: ⋆ = product of series, ◁ = substitution f∘g, (λ⊗μ)δ = composition. (B) reads (fh)∘g = (f∘g)(h∘g), (1/f)∘g = 1/(f∘g). This is the Faà di Bruno bialgebra for ordinary series (Joni–Rota / Doubilet–Rota–Stanley reduced incidence). (c1) is S(h_n) = Σ_comp (−1)^k h_{n₁}⋯h_{n_k}. Δ on chains is McBride's list deconcatenation. (C) is vacuous on chains: every convex class of a chain is a module. |
| C-anti | antichain •ⁿ | Only the discrete grouping exists. The span is k[•] with • Δ-primitive and δ(•) = •⊗•. The action is t ↦ ct, scaling the additive group. Inside CK this is the single-vertex forests k[•]. (C) is vacuous. |
| C-N | N: a<c, b<c, b<d | 8 groupings, and all their quotients are series-parallel. (c1): S(N) = •••• − 3·C₂∥•• + fork∥• + join∥• + C₂∥C₂ − N (8 terms; Takeuchi sums over chains of J(N)). (A) holds (checked; proof covers it). |
| C-auto | A=(a;a)∥(a;a)∥(a;a), B=(a;a)∥((a∥a);(a∥a)) | With λ≡1, Z(A)=8 and Z(B)=20, so they are separated. Characters are iso-invariant and H is free on connected posets. Step logs merge A and B. |
| C-root | rooted forests | Admissible classes are exactly Hasse-connected subtrees. δ restricts to CEFM 2011 extraction–contraction on CK, and (B) is Chartier–Hairer–Vilmart B-series substitution. Directed containers (Ahman–Uustalu) give only the subshape-at-a-position operation, i.e. the single-cut part of CK Δ. They have no counterpart of δ, so they say nothing about coarsening. |
| C-shadow | ℕ-valued, no signs | (A) and the endomorphism half of (B) survive as bijections. Inverse-compatibility, (c1) and (c2) do not exist without signs/antipode. **(C) is set-level: it does not use the bialgebra.** |
| C-prior | literature | (A), (B) and (c1) are an instance of the double-bialgebra framework: CEFM 2011 for trees; Foissy and Fauvet–Foissy–Manchon 2017 for quasi-posets, where (c1) is Foissy's S = (ε_δ∘S ⊗ id)δ. The poset version is FFM modulo the bi-ideal spanned by non-posets. That reduction is argued (derivations §8) but not checked against FFM's text. (c2) is the poset form of "implicit Euler is inverted by explicit Euler with step −h" (refuted.md R7). Novelty is claimed only for (C), and (C) is P17-specific: it is stated against `compCell`. |

## Status
- (A): **proved** (written proof, derivations §§1–2). **Checked**: exact multiset equality of
  iso-class triples on all 88 unlabelled posets ≤ 5. This upgrades the row of
  paper/P17-theorems.md §9 ("connected convex classes, order quotient: checked ≤ 5, conjectured in
  general") from conjectured to proved on paper, modulo review.
- (B), (c1), (c2): **proved** from (A) (derivations §§3–4). **Checked** with generic characters
  (one variable per connected class) on posets ≤ 4 for (B), and ≤ 5 for (c1) and (c2).
- (C): **proved** (derivations §5 d1, d3). **Checked**: the fork is the smallest failure of the
  cell property, and module groupings fail (A) on 69 of the 88 posets ≤ 5.
- Not mechanised. No Lean lemma backs any step.

| step | backing |
|---|---|
| (A) coassociativity | written proof; check ≤ 5 |
| (A) cointeraction | written proof; check ≤ 5 |
| (B) | one line each from (A); check ≤ 4 |
| (c1) | written proof (Foissy's formula); check ≤ 5 against the recursive antipode |
| (c2) | written proof; check ≤ 5 |
| (C) | written proof (positivity ⇒ the RHS triple (•,•,C₂∥•) must appear on the LHS); check ≤ 5 |
| poset δ = FFM δ mod non-posets | argument only |

## Kill test
- Any poset (of any size) where the two sides of (A) differ as multisets of triples. This would
  refute the written proof.
- A grouping family satisfying (A) whose in-flight states are all cells. This would refute (C).
- FFM 2017, or another source, stating (C) or the poset-level cointeraction together with its
  incompatibility with module inlining. This would remove the remaining novelty.

## Why a PL person would care
Read a dependence order as a parallel program and a character as a compositional cost or run
semantics. Then (B) says that choosing an atomicity granularity (fusing convex connected
regions into atomic actions, weighted by λ) is a homomorphism of "run, checkpoint, run". It
commutes with the inverse of a semantics. On trees this is exactly B-series substitution, the
algebra numerical analysts use for modified equations. So "B-series for parallel programs"
exists, with convex connected grouping as the right notion of atomic chunk.

(C) is the practical caveat. A compiler or runtime that inlines blocks lexicographically, as
P17's ∘ does, keeps in-flight states expressible as states of the coarse program. But it cannot
have checkpoints commute with coarsening. Conversely, any coarsening that does commute with
checkpoints must sometimes leave a half-run chunk below a finished one. So a checkpoint/restart
system must choose between restartable coarse states and commuting with checkpointing.
