# M3 derivations

## D1 GSOS specification (K2)
Σ_M: constants a (pending), a⁺ (active), 0 (done); binary `;`; binary ∥_m for each m ∈ {L,R}*
(m = sides of the currently active slots, in start order). B X = P_f(Lab × X) × 2, Lab = {+a} ∪ {−i : i ∈ ℕ}
(−i = terminate the i-th currently active slot), 2 = done predicate ✓.
Rules (positive GSOS, no copying, no lookahead):
- a —+a→ a⁺ ;  a⁺ —−0→ 0 ;  0 ✓.
- x —ℓ→ x' ⇒ x;y —ℓ→ x';y ;   x ✓, y —ℓ→ y' ⇒ x;y —ℓ→ x;y' ;   x ✓, y ✓ ⇒ x;y ✓.
- x —+a→ x' ⇒ x ∥_m y —+a→ x' ∥_{mL} y ;  x —−i→ x' ⇒ x ∥_m y —−j→ x' ∥_{m∖j} y, j = index of the i-th L in m;
  symmetric rules for y with R;  x ✓, y ✓ ⇒ x ∥_ε y ✓.
Initial term of an SP type: all atoms pending, every m = ε. A state ↔ (cell, start order of its active set).
Converting relative pointers −i to absolute slot numbers is a prefix-determined bijection on words.
Check `python -I gsos.py` part (1): complete-run series of every SP term with ≤ 5 atoms (275 terms, one label)
equals the Cell-machine pointer-ST series Φ of its poset (S2S8 Part II). Result: all agree.
Why it holds (sketch): the rules are cellParT / cellSeqT read as one-step transitions; the m annotation carries
exactly the extra datum (start order of actives) that the absolute pointer needs.

## D2 In-flight series (K4)
A state with residual R (non-done positions) and actives o_1..o_k (start order) has continuation series
Φ(R; o) = Σ_w ext_o(R, I_w^{(k)}) w, where w ranges over pointer words in which slots 0..k−1 are pre-opened,
I_w^{(k)}: i < j iff e_i < s_j (pre-opened s precede everything), ext_o counts order-preserving bijections
R → I_w^{(k)} with o_i ↦ slot i. Proof of each S2S8 reproof step with marks:
- (i) run ↔ (w, g) bijection: unchanged, g fixed on marks.
- (ii) 2+2 generator killed: same inclusion–exclusion inside E_o = mark-respecting bijections; (F1) unchanged.
- (iii) straightening: adding (a,d) or (c,b) never puts anything below a mark (d > c, b > a are not minimal),
  so marks stay minimal and pairwise incomparable; non-relation count drops.
- (iv) (F2) with marks: in Fishburn's construction all minimal elements share l = 1 and every r ≥ 3/2;
  break ties among l = 1 with the marks first, in mark order. Triangularity as before.
So ker Φ on marked posets = marked R_{2+2}; basis = marked interval orders.
Check part (2) (all n ≤ 5, all k ≤ n): rank Φ = #marked interval orders in every (n,k), e.g. (5,1): 101 marked
posets, 84 IO, rank 84; (5,2): 106/87/87; and all 160 marked 2+2 generators at n = 5 (plus 6 at n = 4) are killed.

## D3 Congruence (TP) and its limits
Linear (ℚ-weighted, run-counting) version of the law: every rule is linear in each argument, so the operations
⧢_m and · on ℚ⟨⟨Lab ∪ {✓}⟩⟩ defined by the same behavioural differential equations make the final map a
Σ_M-algebra map; hence ker Φ on states is a congruence for ∥_m and ;. On initial terms this is (A) of S2S8.

## D4 How the two bialgebras relate (K5)
Hopf-sense Δ_W on W is deconcatenation at balanced prefixes; TP behaviour is the one-letter derivative.
Iterating the TP coalgebra along a balanced prefix u: u⁻¹Φ(P) = Σ_{D ∈ Config P} [u]Φ(P|D) · Φ(P|Dᶜ),
because the state reached is quiescent (no active position, every m = ε), and quiescent states are initial
terms of P|Dᶜ (`cellConfig`, `reach_config`). This is the coideal half of S2S8 (B); TP congruence supplies only
the ideal half.
