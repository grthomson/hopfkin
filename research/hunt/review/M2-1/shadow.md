Verdict: weakened to "a statement about ℕ-counted linear extensions (multiset logs). Item 1 holds already at set level. Items 2–5 need multiplicities (the ℕ semiring) but never use linearity, subtraction, coassociativity or the antipode."

# M2-1 shadow review

## Shadow constructed
- Objects: finite Σ-labelled posets. Product: disjoint union ∥. Coproduct: the *set* {(P|D, P|Dᶜ) : D down-set}.
- Target: sets of words. Product: the set of all shuffles. Coproduct: the set of (prefix, suffix) pairs.
- Map: Φ_𝔹(P) = {word(ℓ) : ℓ linear extension} = supp Φ_ℕ. Coefficients are Boolean. Nothing is linear, and there is no coassociativity or antipode.
- Resumability is tested exactly as in item 3: Φ(P) must determine {(Φ(P|D), Φ(P|Dᶜ))}. The test is run for Φ = Φ_𝔹 and for Φ = Φ_ℕ.
- Script: `research/hunt/review/M2-1/shadow_check.py`. It uses `lib/posets.py` and is exhaustive.

## Per item
| item | survives 𝔹 shadow? | evidence |
|---|---|---|
| 1 (Lin is a bimonoid morphism) | **Yes, unchanged.** | Φ_𝔹(P∥Q) = Φ_𝔹(P) ⧢ Φ_𝔹(Q), and deconcat(Φ_𝔹 P) = ⋃_D Φ_𝔹(P\|D) × Φ_𝔹(P\|Dᶜ). Every case checked holds: one label, n ≤ 5 (88 coproduct cases, 0 bad; 246 product pairs, 0 bad), and two labels, n ≤ 4 (234 coproduct cases, 0 bad; 676 product pairs, 0 bad). The ℕ version is the same set-level bijection (ℓ, cut k) ↔ (D, ℓ\|D, ℓ\|Dᶜ), counted. It is a Rel-level fact about linear extensions, and the bialgebra adds nothing to it. |
| 2 (separates both pairs) | **No.** | Φ_𝔹 merges a∥(a;b) with a;(a∥b) ({aab, aba} for both). It also merges C-auto ({a⁶} for both). Φ_ℕ gives 2aab+aba vs aab+aba and 90a⁶ vs 60a⁶, as the card states. This item needs counts, which are ext-numbers. It needs no coproduct and no linearity. |
| 3 (V/Λ not resumable) | **No.** | Φ_ℕ(V) = Φ_ℕ(Λ) = 2aaa, and their ℕ-split sets differ. Φ_𝔹 split sets of V and Λ are equal. With one label, n ≤ 5, Φ_𝔹 has 4 collision classes and 2084 colliding pairs, with 0 split-set differences. So Φ_𝔹 is resumable there, as the card says. The failure is a counting phenomenon. The split set is computed by restriction alone, and Δ's algebra is not used. |
| 4 (keyed/autoconcurrent is not full/bosonic; resumability not monotone) | Partly. The non-monotonicity needs ℕ. | It holds only because Φ_𝔹 (one label) is resumable while Φ_ℕ is not. With two labels, n ≤ 4, Φ_𝔹 is itself non-resumable: 54 classes and 554 pairs, 168 of them with different split sets, consistent with P17 `logs_not_resumable`. The phrase "both Fock images are bialgebra morphisms" is item 1, which is set-level. |
| 5 (bounded: every collision is a failure) | **The ℕ part, no. The no-autoconcurrency part, yes.** | Φ_ℕ, one label, n ≤ 5: 24 classes and 92 pairs, all 92 failing. Φ_ℕ, two labels, n ≤ 4: 23 classes and 31 pairs, all 31 failing. This reproduces 24/24 and 23/23. For the 𝔹 shadow the first half is false: with two labels, 554 − 168 = 386 colliding pairs share split sets. Without autoconcurrency, both Φ_ℕ and Φ_𝔹 have 0 collisions (one label n ≤ 5, 6 posets; two labels n ≤ 4, 64 posets). So that clause survives the shadow (the Grabowski-style statement). |

Controls rechecked:
- C-lin: chain₄ ↦ 1·aaaa.
- C-anti: antichain₄ ↦ 24·aaaa.
- C-N: N ↦ 5a⁴, and 2+2 ↦ 6a⁴.
- C-auto and V/Λ: as in the table above.

## What needs what
- Linearity over a ring (negatives, ℚ, rank arguments): **no part.**
- Coassociativity and the antipode: **no part.**
- ℕ multiplicities (the multiset shadow): items 2, 3, 4's non-monotonicity, and 5's first half.
- Set level suffices: item 1, and 5's no-autoconcurrency clause.

## Assessment
The bialgebra-morphism half (item 1) is the standard Lin map, and it already holds in the 𝔹 shadow. The content that is new or interesting (items 2–5) depends on |ext| counts and on restriction to down-sets. These are combinatorics of ℕ-weighted linear extensions. The coproduct enters only as the *set* of down-set restrictions. The card's own C-shadow ("bialgebraic in that weak sense") is accurate only if "bialgebraic" is read as "ℕ rather than 𝔹". A multiset-of-traces shadow without the bialgebra reproduces every item. The card should be restated as a statement about counted linear-extension logs, with the bialgebra framing optional.

## Range checked
- All unlabelled posets with n ≤ 5: 88, including the empty poset.
- All {a, b}-labelled posets with n ≤ 4: 234.
- Product pairs with |P| + |Q| ≤ n_max.
- The named controls.

Status: BOUNDED-EVIDENCE (CODE-CHECKED within this range). This review proves nothing beyond the item 1 bijection remark.
