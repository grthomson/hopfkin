Verdict: weakened to: items 1 and 3 are set-level ST/GSOS facts (not bialgebraic in either the Hopf or the linear sense beyond Klin-style weighted GSOS); only item 2 (marked 2+2 kernel, marked interval-order basis) has content beyond the shadow, and it needs linearity (Q-coefficients, subtraction) but no Δ, coassociativity or antipode.

# M3-1 shadow review

## Shadow
Same Σ_M, same Cell rules, Boolean coefficients: Φ_B(R; o) = supp Φ(R; o) = {w : ext_o(R, I_w) > 0}.
Since ext_o depends on w only through the marked interval order I_w (slot i marked i), and every marked
interval order arises, supp is equivalently the set U(R;o) of marked interval orders T admitting a
mark- and order-preserving bijection R → T. U(R;o) is upward closed under adding relations.

## Item by item
- **Item 1 (GSOS, need for m).** Purely set-level already: an LTS with pointer labels, positive GSOS rules,
  the a⁺∥b⁺ two-start-order witness. Survives unchanged. Not bialgebraic. (Agrees with the card's C-shadow.)
- **Item 3 (congruence, coideal half).** Set level: a monotone bijection P∥_m Q → T is a pair of monotone
  bijections onto T|A, T|B with marks interleaved per m; for P;Q additionally A ≺ B in T. So U(P∥_m Q), U(P;Q)
  are functions of U(P), U(Q): support-equivalence is a congruence. Balanced-prefix splitting of words is a
  function of the word set, so the coideal half survives too. Spot check on the one k=0, n=4 collision
  (2+2 vs N, see below) in all four size-1 contexts (∥ pending, ∥ active, ; below, ; above): equal supports
  preserved, 4/4. The linear form is the Klin 2009 weighted-GSOS instance the card cites. Survives; not
  bialgebraic. The sentence "Δ_W is the TP behaviour iterated along balanced prefixes" is word
  deconcatenation, also set-level.
- **Item 2 (in-flight kernel).** Does not survive as stated; the claim is intrinsically linear.
  - Set-level analogue of the 2+2 relation: U(R) = U(R[a<d]) ∪ U(R[c<b]) (any monotone bijection into an
    interval order sends a<b, c<d to f(a)<f(d) or f(c)<f(b)). The inclusion–exclusion term +R[a<d, c<b]
    and "kernel = span" have no Boolean counterpart.
  - Set-level analogue of the basis: U(T) for marked interval orders T are distinct principal up-sets and
    every U(R) is the union over its minimal elements. This is trivial from upward closure.
  - The set-level identification differs from the linear one in both directions:
    k=0, n=4: U(2+2) = U(N) (both N-extensions of 2+2 are isomorphic) although Φ(2+2) = 2Φ(N) − Φ(A₂;A₂) ≠ Φ(N).
    k=1,2, n=4: U is injective (22/22, 19/19 classes) while the linear quotient has a 1-dim kernel.
  - Which part needs linearity: the kernel description and the basis/dimension count (quotient dim =
    #marked interval orders). Neither uses the Hopf-sense coproduct: item 2 is a statement about a single
    linear map Φ into Q⟨words⟩. So the "bialgebra" in the card is TP-sense for items 1, 3 and absent for item 2.

## Evidence (CODE-CHECKED / BOUNDED-EVIDENCE)
Script `shadow_check.py` (all unlabelled marked posets n ≤ 5, every k), `ctx_check.py` (contexts).

| n | k | marked | marked interval | linear rank | set-level classes |
|---|---|---|---|---|---|
| 4 | 0 | 16 | 15 | 15 | 15 |
| 4 | 1 | 22 | 21 | 21 | 22 |
| 4 | 2 | 19 | 18 | 18 | 19 |
| 5 | 0 | 63 | 53 | 53 | 56 |
| 5 | 1 | 101 | 84 | 84 | 97 |
| 5 | 2 | 106 | 87 | 87 | 106 |
| 5 | 3 | 63 | 54 | 54 | 63 |
| 5 | 4 | 16 | 16 | 16 | 16 |
n ≤ 3 and k = n: no non-interval posets, all counts equal. Linear rank = #marked interval orders in every
case, matching C-trivial counts (101/84, 106/87, 63/54). Non-interval posets whose support equals an
interval order's: n=5 k=0 7/10, k=1 4/17, else 0.

Controls: C-N: k=0 supp(2+2)=supp(N), linear identity Φ(2+2) = 2Φ(N) − Φ(A₂;A₂) checked. C-shadow row
of the card confirmed. C-lin, C-anti: no non-interval posets, shadow and linear agree trivially.
C-auto (n=6) not rerun at set level: both sides have nonempty, generally different supports; its 90 vs 60
separation is a count and is linear-only.

Range: unlabelled marked posets n ≤ 5, all k; congruence only spot-checked on the 2+2/N pair, n=5.
Not checked: that the pointer-word series factors exactly through marked I_w (assumed from the statement).
