# M1 refuted

1. **The ladder is a tower of quotients of the ABS map V → QSym (for a suitable character).**
   Refuted by dimension: rank Ψ_ζ,n ≤ dim QSym_n = 2^{n−1}, so dim ker Ψ_ζ,4 ≥ 16 − 8 = 8 > 1 = dim R_{2+2}.
   QSym is exactly the weak (step) rung: V/K_weak ≅ QSym. The top of the tower is the ext duality V ≅ (V,;,Δ_res)*.
2. **K_C is a coideal for every hereditary class C** (i.e. every ∥-congruent observation is checkpoint-compatible).
   Refuted by the antichain class (Δ chain₂ ∋ pt⊗pt, pt ∉ K) and by rooted forests (check.py: coideal False).
3. **K_C is a ∥-ideal for every ;-closed class.** Refuted by "points and 2+2 under ;" and by
   connected∪{∅} (check.py: ideal False).
4. **The kernel at each rung is the ABS kernel of some character.** Refuted for the semiorder and interval
   rungs by the same dimension count as 1 (#semi_4 = 14 > 8, #IO_4 = 15 > 8).
