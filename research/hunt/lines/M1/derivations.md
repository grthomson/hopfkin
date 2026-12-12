# M1 derivations

"Bialgebra" = Hopf-algebraic sense (product + coproduct on a Q-vector space) throughout. No antipode used.

## Setup
V = Q{iso classes of finite posets, one label}, product ∥, coproduct Δ_↓P = Σ_{D downset} P|D ⊗ P|Dᶜ.
V' = same space with product ; (ordinal sum) and coproduct Δ_res Q = Σ_{S ⊆ X_Q} Q|S ⊗ Q|Sᶜ (all subsets).
ext(P,Q) = #order-preserving bijections P → Q; ext_Q := ext(·,Q) ∈ V* (graded dual).
For a class C (iso-closed, ∅ ∈ C): Ext_C = span{ext_Q : Q ∈ C}, K_C = Ext_C^⊥ = ∩_{Q∈C} ker ext_Q.

## Lemmas (written proofs)
- (T) triangularity: ext(P,Q) ≠ 0, |P|=|Q| ⇒ |<_P| ≤ |<_Q|, equality iff P ≅ Q; ext(Q,Q) = |Aut Q| > 0.
  Hence {ext_Q : all Q} is a basis of V*_n, and [ext(Q',Q)]_{Q',Q∈C} is invertible.
  So V = span(C) ⊕ K_C, dim K_{C,n} = #P_n − #C_n, and K_C^⊥ = Ext_C (finite pieces).
- (L) Σ_D ext(P|D,Q1) ext(P|Dᶜ,Q2) = ext(P, Q1;Q2): a bijection P → Q1;Q2 is a downset D = preimage
  of Q1 plus order-preserving bijections on each side; cross relations of P go D → Dᶜ only.
  So ext_{Q1} * ext_{Q2} = ext_{Q1;Q2} (convolution dual to Δ_↓), ε = ext_∅.
- (M) ext(P∥P', Q) = Σ_{S⊆X_Q, |S|=|P|} ext(P,Q|S) ext(P',Q|Sᶜ). So m_∥*(ext_Q) = Σ_S ext_{Q|S}⊗ext_{Q|Sᶜ}.
- Hence P ↦ ext(P,·) is a bialgebra isomorphism V ≅ (V')^{gr*}: the ext pairing is a perfect
  bialgebra pairing between (V,∥,Δ_↓) and (V,;,Δ_res).

## Theorem (proved, written)
(1) V = span(C) ⊕ K_C, dim K_{C,n} = #P_n − #C_n.
(2) K_C is a ∥-ideal ⟺ C hereditary (closed under induced subposets).
    Pf: ideal ⟺ m*(K^⊥) ⊆ K^⊥⊗K^⊥; by (M) and independence of ext_R⊗ext_R', ⟺ every induced Q|S ∈ C.
(3) K_C is a coideal ⟺ C closed under ; .
    Pf: coideal ⟺ K^⊥ = Ext_C is a convolution subalgebra containing ε; by (L) and independence, ⟺ Q1;Q2 ∈ C.
(4) For hereditary C: ;-closed ⟺ C = Forb(F) with every F ∈ F ;-irreducible (incomparability graph connected).
    Pf ⇒: a minimal non-member M = M1;M2 nontrivially would have M1,M2 ∈ C, so M ∈ C. ⇐: an induced
    copy of a co-connected F in Q1;Q2 cannot straddle (cross pairs are comparable), so lies in Q1 or Q2.
(5) Then V/K_C is a bialgebra with basis C, coproduct = Δ_↓ unchanged on C (hereditary), product = ∥
    then straightening (projection along K_C); its graded dual is span(C) ⊂ V', free associative on
    the ;-irreducibles of C (unique ordinal factorisation).
(6) C ⊆ C' ⇒ K_{C'} ⊆ K_C: the classes form a lattice, and the quotients a tower.

## Instances
chains ⊂ weak orders ⊂ semiorders ⊂ interval orders ⊂ all; also SP = Forb(N), width ≤ k = Forb(A_{k+1}).
Weak rung: Ext_weak = span ext_{A_α}; with h_n = ext_{A_n}/n!, (L),(M) give h_α = concatenation and
m*(h_n) = Σ h_k⊗h_{n−k}: Ext_weak ≅ NSym, V/K_weak ≅ QSym, and V → QSym is
P ↦ Σ_α #(downset chains with antichain layers of sizes α) M_α = the ABS map for ζ_anti(P) = [P antichain]
(note ext(P,A_n) = n![P antichain]), i.e. strict P-partitions = St. Mobius.lean's μ = (−1)^|F| on steps
says ζ₁ (≡ 1) has convolution inverse Σ_n (−1)^n h_n, so ζ₁ also lies in the weak rung (same kernel: prior-art §2).
QSym bound: any ABS map Ψ_ζ has rank_n ≤ dim QSym_n = 2^{n−1} = #weak_n, so dim ker Ψ_ζ,n ≥ #P_n − 2^{n−1}
(n=4: ≥ 8 > 1 = dim R_{2+2}). ABS terminality cannot see past the weak rung.

## Checks (`python check.py`, ~50 s; `n4.py`)
- (L) for all P ≤ 5, all Q1,Q2: True.
- (1)–(3) n ≤ 5 for chain, weak, semi, interval, SP, width≤2, all: dim OK, hereditary, ideal, ;-closed, coideal all True.
- Controls: antichain (hered, not ;-closed): ideal True, coideal False. pts;2+2 and connected∪{∅}
  (;-closed, not hereditary): ideal False, coideal True. Rooted forests (hered, not ;-closed): ideal True, coideal False.
- Generators: K_chain = R_{1+1}, K_weak = R_{1+2}, K_interval = R_{2+2}, K_semi = R_{2+2}+R_{3+1}: equal spans, n ≤ 5.
- n4.py: K_SP at n=4 is one 8-term relation (N ≡ 7 SP posets); K_IO at n=4 is 2+2 − 2N + bowtie.
