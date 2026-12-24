# run-1 refuted / killed

Each entry gives the idea (raw.md number or card) and the control or step that killed it.

1. **Raw 3 — cube-polynomial derivative identities (Brešar–Klavžar–Škrekovski).**
   c_P(z) = I(Comp P, 1+z), so the k-th derivative at −1 is k! × #(k-antichains). This is binomial inversion
   with no content. Killed on the shadow test.

2. **Raw 7 — pauses as a super-specialisation of K_P (Stembridge supersymmetric cancellation).**
   The remainder identity is supersymmetric cancellation of a weak letter against a strict letter of
   equal weight. But each fundamental quasisymmetric function cancels by its own sign-reversing involution,
   which is the toggle again (set-level). The Hopf form is already thm:status-antipode. Survives only as a
   related-work pointer, and as the ingredient of card 01 Claim B (K_P determines f_P).

3. **Raw 19 — domino effect / recovery line.**
   Pr[largest consistent cut inside an independent random checkpoint set = D] = b^{|D|}(1−b)^{|N_D|}. The
   total-probability identity is Haiman's identity. It is a set partition of 2^E by down-interior, so it
   dies on the shadow test. Worth a sentence in the paper as an interpretation.

4. **Lens A1 — "Taylor theorem": k-hole dissection as the exponential of the one-hole part.**
   exp_⋆(zδ)(Q) = z^{|Q|}e(Q)/|Q|! is supported on all middle orders, not only antichains. So
   D_k ≠ D_1^{⋄k}/k!, already visible in eq:successive (D_1⋄D_1 − 2D_2 = M_{1_{C_2}}). The correct statement is
   "restrict D_1^{⋄k}/k! to antichain middles", which is set-level. With log: p_z = exp_⋆(−(−z)^{deg}·log ζ),
   where log ζ(P) = [m¹]Ω_P(m). That is true but a reformulation.

5. **Lorentzian version of card 07.** f_P(a,z,b) is not Lorentzian already for C_2: its Hessian has two
   positive eigenvalues, (3+√17)/2 and 1. Killed by C-lin.

6. **Card 07, sub-claim "(c_k) always log-concave".** Refuted by the explicit family C_L ; A_m with m ≥ 15,
   e.g. L = 184320 and m = 15. The step that fails is k = 1. All n ≤ 5 orders are log-concave, which shows why
   bounded evidence was misleading here.

7. **Card 04 — cellular cosheaf of dissection types.** Killed on the shadow test. The total space of the
   set-valued cosheaf is a cube complex on which the toggle lifts directly. Algebraic Morse theory adds
   nothing a set-level matching does not give. It still answers the user's hunch about which cells appear.

8. **Card 06 — poset-metric MacWilliams.** Killed as ornament: no step of the Kim–Oh classification uses Δ,
   and only the full-space enumerator is a character. Keep the reverse reading of Haiman's identity: every
   vector of F_q^E has exactly one down-closed support.

9. **Card 11 — q-Fock deformation.** Killed by C-anti at n = 2: the q-remainder is b² + (1−q)a² ≠ b². The
   bilax property is additivity of crossings, which is set-level. Answer to the brief: q counts clown/joker
   crossings, and q = 0 is McBride's left-to-right dissection.

10. **Card 12 — rowmotion.** Labelled *outside the bialgebra*: no Δ- or ;-compatibility, and no character
    counts orbits. The lineage-only-caching livelock is elementary.

11. **Raw 12 — labelled antipode as a signed sum over partitions into connected blocks with acyclic
    quotient.** I conjectured coefficients ±1 and checked by hand on C_2, A_2, C_3 and V. Not pursued: it is
    very likely the poset case of Aguiar–Ardila's face formula or of Benedetti–Sagan's cancellation-free
    antipodes (not searched), and the hunt already found the conflict version classical.

12. **Raw 6 — ABS even/odd split.** ζ̄^{-1} = p_1 is the paper's reciprocity. The odd part ζ₋ was not
    computed, and no programming statement was found. Abandoned rather than refuted.
