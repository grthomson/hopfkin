# Card 09 — Rounds of rounds: the round count is the unique semantics compatible with cutting and batching

## Imported theorems
- **Foissy 2022** (arXiv; refs key Foissy22), "Bialgebras in cointeraction, the antipode and the eulerian
  idempotent". For a connected double bialgebra (A, ·, Δ, δ) there is a unique double-bialgebra morphism
  φ_0: A → (ℚ[X], ·, Δ_+, Δ_×). The monoid of δ-characters acts simply transitively on the bialgebra morphisms
  (A,·,Δ) → (ℚ[X],·,Δ_+).
- **Fauvet–Foissy–Manchon 2017**: the quasi-poset case, where φ_0 is an Ehrhart polynomial.
- Hunt card **S1-1(A)** (proved): Δ cointeracts with δ(P) = Σ_~ P/~ ⊗ P|_~ on finite posets, where ~
  ranges over partitions into convex connected blocks.

## Statement (definitions inline)
The δ-counit is the round character p_1 (1 on antichains, 0 otherwise). One way to see this: Σ_~ p_1(P/~)P|_~ = P
because only ~ = "connected components" has an antichain quotient and P|_~ = P. Hence
φ_0(P) = Σ_k p_1^{⊗k}Δ̄^{(k−1)}(P)·C(X,k) = Ω̄_P(X), the **strict order polynomial**: synchronous schedules in
X rounds.

**Claim 1 (PROVED by Foissy's theorem plus S1-1).** Ω̄ is the unique polynomial invariant of task graphs
that is multiplicative under ∥, additive in phases (Ω̄_P(m+m′) = Σ_D Ω̄_{P|D}(m)Ω̄_{P|D^c}(m′)), and
multiplicative under batching:
Ω̄_P(mn) = Σ_~ Ω̄_{P/~}(m)·Ω̄_{P|_~}(n),
summed over partitions of P into convex connected blocks. Read it as: a schedule in m·n rounds is a batching
into blocks, the blocks scheduled in m macro-rounds, and each block in n micro-rounds.

**Claim 2 (PROVED by the same theorem).** Every phase-additive polynomial semantics (in particular Ω, the
checkpoint count) is Ω̄ ← λ = (Ω̄ ⊗ λ)∘δ for a unique batching character λ. For Ω, λ(C_1) = 1 and λ(C_2) = 1;
for Ω̄ itself λ = ε_δ = p_1.

## Programming side
Nested synchronous rounds (tiling the round structure) obey an exact law, and only the round count obeys
it. Every other cost model that composes over phases is a reweighting of rounds by a weight on batches.

## Why this goes beyond an identification
It uses Foissy's uniqueness and transitivity theorems, not just the cointeraction.

## Controls
- **C-lin.** C_2, m = 1, n = 2, checked by hand: LHS Ω̄_{C_2}(2) = 1. RHS: the unbatched term
  Ω̄_{C_2}(1)·1 = 0 plus the fused term Ω̄_{pt}(1)·Ω̄_{C_2}(2) = 1. Equal.
- **C-anti.** No connected blocks except singletons; the law reduces to (mn)^n = m^n·n^n.
- **C-N.** Not computed. N has convex connected blocks {a,c}, {b,c}, {b,d}, {a,c,b}, …, so the law is
  nontrivial there.
- **Shadow.** Uniqueness and transitivity are linear (convolution, the δ-character monoid).

## Status
PROVED by transfer, but **known**: this is FFM/Foissy's theory specialised to posets with convex blocks.
The poset version needs S1-1, which the hunt proved. The novelty is only the programming reading.
Claim 2's λ for Ω is computed only on C_2.

## Kill test
Foissy's theorem requires a connected double bialgebra with δ coassociative and counital. If δ on posets
(convex connected blocks) is not coassociative, the card dies. The hunt proved the cointeraction, but
check coassociativity of δ itself.

## Prior art
Known (Foissy 2022; FFM 2017). Not re-searched.
