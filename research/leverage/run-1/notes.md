# run-1 notes (Phase 0)

## The setting in my words (≤ 15 lines)

1. A shape has positions E with a causal order P (u < v: v consumes u's result).
2. A cut is a down-set D ∈ J(P); J(P) is a distributive lattice, and its Hasse diagram is a median graph.
3. A pause is D ⊆ I with I∖D an antichain; equivalently a Boolean interval [D,I] of J(P), i.e. a cube of the
   state complex X_P (CAT(0), contractible; the paper's toggle is an acyclic Morse matching).
4. A pause is the same as a map s : E → {fin < act < pend} that is order-preserving, strict at `act`.
5. Concurrent dissection F_P(A,Z,B) = Σ_pauses B^D Z^{I∖D} A^{E∖I}; its count is
   f_P(a,z,b) = (χ_b ⋆ p_z ⋆ χ_a)(P) = a^n G_P(b/a, 1+z/b) (Haiman), and f_P(1,z,1) = Σ_D (1+z)^{|min(P∖D)|}.
6. H = ℚ{finite orders}, product ∥, coproduct Δ(P) = Σ_D P|_D ⊗ P|_{D^c}; Hopf; S = Möbius (Schmitt).
7. p_z = χ_{−z}∘S: an active position is "minus a pending one". This is the paper's uniqueness theorem.
8. Convolution powers: ζ^{⋆m} = order polynomial (checkpoints), p_1^{⋆m} = strict order polynomial (rounds),
   δ^{⋆n} = e(P) (sequential runs); reciprocity Ω_P(−m) = (−1)^n Ω̄_P(m) is already in the paper.
9. The fold: reachable states ≅ J(K_t) (order of starts/finishes); resumption ρ is an H-comodule;
   Pref(h)^{-1} = L(−h); step operators are a Hasse–Schmidt derivation for ∥.
10. B₊ is a Hochschild 1-cocycle, so H_CK → H is the universal map (trees ⊂ orders).
11. Conflicts G: state complex X^G_P, chain complex splits over cuts into suspended independence complexes.
12. Hunt survivor M1-1: ext(P,Q) pairs (∥, Δ) with (;, restriction); kernels give the ladder
    chains ⊂ weak ⊂ semiorders ⊂ interval ⊂ all; R_{2+2} is the ST-trace kernel (counted exchange law).
13. Everything set-level dies; survivors are linear kernels, signed counts, or genuinely imported theorems.

## Five programming-side operations with no algebraic law yet

1. **Abort / roll back an active task** (Z → A without a result). The paper's toggle does this only at the
   selector's position and only as a type isomorphism; there is no law for aborting under ∥, ;, B₊ or Δ,
   and no account of what a cost model does under abort-and-retry.
2. **Work stealing**: splitting the residual of a saved state into two parts run by different workers.
   Δ splits by time (down-set / rest); stealing splits by space (a ∥-factorisation of the residual,
   or a convex subset). There is no law relating "steal then cut" to "cut then steal".
3. **Fire everything enabled** (greedy round, D ↦ D ∪ N_D) and its pipelined/cyclic variant
   (rowmotion-like D ↦ ↓N_D). The frame machine bounds greedy rounds, but there is no algebraic law
   for the round operator itself, e.g. how it interacts with ∥ (it is a product map) and with ; or B₊.
4. **Random scheduling**: choosing uniformly (or with exponential clocks) among enabled moves.
   The distribution of the pause visited at a given time, of the number of active positions, and of
   the makespan have no law in terms of the bialgebra.
5. **Changing the reference traversal** (McBride's left-to-right order vs the causal order):
   the container's spatial order L is a second order on positions. No law says how the dissection
   with respect to (P, L) changes when L changes, or how far a pause is from a left-to-right dissection.
