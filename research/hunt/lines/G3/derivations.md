# G3 derivations

Notation as in S1 card-1: Adm(P) = groupings with connected classes and acyclic class order;
Config P = downsets; Δ(P) = Σ_D P|D ⊗ P|Dᶜ; δ(P) = Σ_{∼∈Adm P} P/∼ ⊗ P|∼ (FFM δ via π).

## 1. Bridge factorisation of in-flight pairs (proof sketch; checked ≤ 5)
In-flight pair: (∼, D), ∼ ∈ Adm(P), D ∈ Config(P) arbitrary (classes may straddle D).
Map Φ(∼, D) = (D, ∼₁, ∼₂), ∼₁ = components of the classes of ∼|D, ∼₂ likewise on Dᶜ.
- ∼₁ ∈ Adm(P|D): classes connected by construction; a cycle of ∼₁-edges projects to a closed walk
  of ∼-edges, so it stays in one ∼-class K; but distinct components of K∩D have no comparabilities
  between them inside P|D (P|D is an induced suborder), contradiction. Same for ∼₂.
- Fibre over (D, ∼₁, ∼₂): set σ = ∼₁ ⊔ ∼₂ (saturated, admissible: S1 reproof §3 Ψ), Q₀ = P/σ.
  By the coassociativity bijection (S1 reproof §2), ∼ ≥ σ admissible ↔ ≈ ∈ Adm(Q₀).
  Φ(∼,D) = (D,∼₁,∼₂) iff every ≈-class meets the D-side and the Dᶜ-side of Q₀ in Q₀-antichains.
  (⇐ comparable σ-classes inside one ≈-class are joined by a chain inside the class (convexity),
  hence adjacent in P, so they would merge into one component.)
  Call such ≈ a **bridge regrouping**: each nontrivial class is a connected height-2 set
  (done sub-chunks below pending sub-chunks); classes lying on one side are singletons.
- So {(∼,D)} ≅ Σ_{(D,∼₁,∼₂)} Bridge(Q₀, D). Saturated pairs ↔ ≈ discrete (S1's cointeraction).
- Not backed by Lean. The fibre step is a written argument only.

Check: `python research/hunt/lines/G3/bridge.py` -> `triples 5427 mismatches 0` (all 88 unlabelled
posets ≤ 5, every (D, ∼₁, ∼₂): |Φ⁻¹| = #bridges ≥ 1).

## 2. Bridges are not tensor data (the no-go behind (C))
Bridge(Q₀, D) depends on the cross relations between the D-side and Dᶜ-side, which Δ forgets.
Witness (same script): P = C₂ and P = ••, D = {one minimal point}, ∼₁, ∼₂ discrete. Both give the
RHS term • ⊗ • ⊗ (•∥•) of m^{1,3}(δ⊗δ)Δ; in-flight pairs over it: 2 for C₂ (discrete, {a<b}
half-run), 1 for ••. Output: `C2 ... 2`, `anti2 ... 1`.
Consequence: no weight on the RHS triples of the cointeraction counts in-flight (half-run) pairs.
Any identity of the shape (something)∘δ = (…)(δ⊗δ)Δ sees only saturated checkpoints.
Status: proved (two-line example); set-level, no linearity used.

## 3. Weak quotient P//∼ (K < L iff K×L ⊆ <)
In-flight statuses are always cells of P//∼: if L meets D at y and K < L in P//∼, then every
x ∈ K is below y, so K ⊆ D. Proved. For module groupings P//∼ = P/∼ (lexicographic: `compCell`).
But δ_weak(P) = Σ_∼ P//∼ ⊗ P|∼ fails the counit on the fork a<b, a<c: grouping {ab},{c} has
P//∼ = •• (c not above b), so (ε_δ⊗id)δ_weak(fork) ∋ C₂∥• ≠ fork. Hand check.

## 4. Start/end doubling Q^♯ (x ↦ s_x < e_x; e_x < s_y for x < y)
Config(Q^♯) = Cell(Q) (active = s in, e out). δ^♯ = Σ (P/∼)^♯ ⊗ P|∼ cannot cointeract:
|R^♯| is even but Δ(•^♯) = Δ(C₂) has the term • ⊗ •. Hand check.

## 5. rep_unfolds (reading, not a theorem)
`rep b k x t` sequential copies b;b, chunks = copies. A split inside copy 1 makes copy 1 a bridge
(its done part below its pending part, joined only by cross relations). Δ forgets cross relations
(§2), so the done factor cannot record "copy 1 half-run": it is not uniform copies
(`rep_not_closed`). Hence checkpoints must see the unfolded tuple (`rep_unfolds`, rfl).
Parallel copies have no cross relations between copies, so a copy is never a bridge across
copies, consistent with `parClosure_closed`. Status: reading only; set-level.
