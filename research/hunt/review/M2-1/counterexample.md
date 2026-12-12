stands (no counterexample in the checked range; two small corrections to how the bounds are worded, below)

# M2-1 counterexample review

Script: `research/hunt/review/M2-1/cx_check.py`. It uses `research/hunt/lib/posets.py`, exact integers, no sampling, and runs in about 6 s.
Status labels follow AGENTS.md.

## 1. Steps without Lean backing

**Lin is a bimonoid morphism, and Φ_ℕ = K̄(Lin) is a bialgebra morphism out of Config (item 1).** PROVED (short bijections) and CODE-CHECKED.
- Product. A linear extension of p ⊔ q on S ⊔ T restricts to a unique pair (ℓ|S, ℓ|T) of extensions of p and q. Every linear order on S ⊔ T with those restrictions is an extension. So Lin(p⊔q) = μ_{S,T}(Lin p ⊗ Lin q), with each term appearing once. Under K̄, each word pair gives C(n+m, n) position choices, which is the shuffle product with multiplicity.
- Coproduct. If S is a down-set, the extensions ℓ with S initial correspond bijectively to pairs (extension of p|S, extension of p|T). If S is not a down-set, some t ∈ T lies below some s ∈ S, so S is never initial and both sides are 0. Under K̄, the pairs (ℓ, cut position k) correspond to (D = first k elements, ℓ1, ℓ2). So deconcatenation ∘ Φ_ℕ = (Φ_ℕ ⊗ Φ_ℕ) ∘ Δ_C, where Δ_C counts each down-set with multiplicity.
- Code check. (Φ⊗Φ)(Δ_C P) = decon(Φ P) holds on all 88 one-label posets with n ≤ 5 and all 234 two-label posets with n ≤ 4. Φ(P∥Q) = Φ(P) ⧢ Φ(Q) holds on all 246 (one-label) and 676 (two-label) pairs with |P|+|Q| within the same bounds. There were 0 failures.
- Not checked here: that K(Lin) *is* the P17 keyed-log fold (`keyed_split`). This review takes it on the card's C-code citation.

**Witness V = a;(a∥a) vs Λ = (a∥a);a (item 3).** CODE-CHECKED, and it matches a hand computation.
- Φ_ℕ(V) = Φ_ℕ(Λ) = 2aaa.
- Splits of V: (∅, 2aaa), (a, 2aa), (aa, a) ×2, (2aaa, ∅).
- Splits of Λ: (∅, 2aaa), (a, aa) ×2, (2aa, a), (2aaa, ∅).
- The split sets differ, so `Resumable` (FoldConverse.lean:77, which uses splits as a *set*) fails for Φ_ℕ.
- Both terms are series-parallel, so they lie in the Lean syntax. Concatenation is the seqM, so Φ_ℕ is a fold.
- The witness is minimal: with n ≤ 2 there is no collision.

**Item 4, "set logs are resumable with one label".** PROVED. Every poset has a down-set of every size k (take a prefix of a linear extension). So supp-splits = {({a^k}, {a^{n−k}}) : 0 ≤ k ≤ n}, which depends only on n.

**Item 5, "every collision is a resumability failure".** BOUNDED-EVIDENCE, confirmed at the pair level.
- One label, n ≤ 5: 24 collision classes, 92 colliding pairs. All 92 pairs have different split sets.
- Two labels, n ≤ 4: 23 classes, 31 pairs. All 31 differ.
- Correction: the card's "24/24, 23/23" counts *classes*. The pair-level numbers above are the stronger statement.
- These counts include non-series-parallel posets, which lie outside the P17 SP syntax. The SP subset inherits the result.
- For all n this remains CONJECTURED. Nothing found suggests it fails. This review does not search beyond the bounds.

**"No collisions without autoconcurrency".** This is stronger than the card states. It is PROVED for all n, not only bounded.
- Suppose P has no autoconcurrency. Same-label events are then totally ordered, so a word fixes its extension. Every coefficient of Φ_ℕ(P) is 1, and P is recovered: x < y iff x's occurrence precedes y's in every word.
- Suppose x ∥ y share a label. Some extension has x and y adjacent (take everything below them, then x, y). Swapping them gives the same word, so some coefficient is ≥ 2.
- So a non-autoconcurrent poset collides with nothing.
- Code check: 0 colliding pairs have a non-autoconcurrent member (both ranges).

## 2. Controls

| control | result |
|---|---|
| C-N | Φ_ℕ(N) = 5a⁴, and N is the only 4-element poset with that value. So no collision, and resumable there. 2+2 = 6a⁴ collides with exactly a;(a∥a∥a) and (a∥a∥a);a, and all three pairs have different split sets. Confirmed. |
| C-auto | (a;a)^∥3 ↦ 90a⁶ and (a;a)∥((a∥a);(a∥a)) ↦ 60a⁶. Confirmed. With one label, Φ_𝔹 merges them, since both supports are {a⁶}. |
| item 2, pair 1 | a∥(a;b) ↦ 2aab+aba, and a;(a∥b) ↦ aab+aba. Confirmed. |

Small wording issue in C-anti: "maps onto" holds only over ℚ. Over ℕ or ℤ the image is ⊕ n!·ℕ aⁿ. The card goes on to say "not over ℕ", so this is cosmetic.

## 3. Range checked
- All unlabelled posets with n ≤ 5 (1, 1, 2, 5, 16, 63 of each size).
- All {a,b}-labelled posets with n ≤ 4.
- Both checks are exhaustive up to label-preserving isomorphism.
- Nothing larger was checked.
- Not checked: the full-Fock K(Lin) = keyed fold identification, and the prior-art attributions.
