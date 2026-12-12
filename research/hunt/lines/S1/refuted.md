# S1 — refuted conjectures

Each entry gives the conjecture and what refutes it: a control, a check in `s1_check.py`, or prior
art. A failed novelty claim counts as refuted for carding purposes. Definitions are in
derivations.md §0.

- **R1. Module contraction cointeracts.** The A7 report form: δ contracts modules, the inverse of
  P17's lexicographic substitution / inlining.
  - Refuted by check: 69 of the 88 posets ≤ 5 fail, even with connected modules and an acyclic
    quotient.
  - Smallest failure: the fork 0<1, 0<2, with #LHS 7 vs #RHS 9.
  - Reason: restricting to D = {0,1} makes {0,1} a module of C₂, but it is not a module of the
    fork.
  - Consistent with spec Δ9 C4, which refuted the subterm and all-modules variants.
- **R2. Convex coarsening preserves in-flight cells.** For admissible ∼ and D ∈ Config P,
  classify each class as done, straddled or pending. Conjecture: this is a cell of P/∼, i.e. a
  `compCell` for convex blocks.
  - Refuted by check, smallest: the fork, ∼ = {01|2}, D = {0,2}.
  - The straddled [01] lies below the done [2].
  - Strengthened to the no-go (d3) in derivations §5: no cointeracting grouping family that can
    fuse a 2-chain avoids this.
- **R3. Inlining is a coalgebra endomorphism.** Let σ_R replace each position by a nonempty
  block, lexicographically. Conjecture: (φ⋆ψ)∘σ_R = (φ∘σ_R)⋆(ψ∘σ_R).
  - Refuted by hand on P = • with block C₂. Δ(C₂) has the term •⊗•, but (σ⊗σ)Δ(•) has only
    C₂⊗1 + 1⊗C₂.
  - The defect is exactly the in-flight cells (`compConfig`, `inflight_split`), which are already
    mechanised in P17. No new content.
- **R4. δ is multiplicative for `;`.** Conjecture: δ(P;Q) = δP ·δQ, with `;` on the contracted
  side and ∥ on the extracted side.
  - Refuted at C₂ = •;•. δ(C₂) = C₂⊗•• + •⊗C₂, while δ(•)·δ(•) = C₂⊗•• only.
  - The missing term is the straddling class. The correct law is the seq straddle law
    (derivations §6): at most one straddler, of the form (up-set);(down-set). It is set-level,
    so it is not carded (C-shadow).
- **R5. Convolution powers of ζ are a new semantic invariant.**
  - ζ^{⋆k}(P) counts k-phase barrier schedules, i.e. weak order-preserving maps P → [k]: the
    order polynomial.
  - ζ⁻¹ = μ = (−1)^{|P|}[antichain].
  - Refuted by C-prior: Stanley; Aguiar–Bergeron–Sottile (the canonical character to QSym);
    Schmitt (antipode = Möbius).
- **R6. A B-series exact-flow / Euler theory for parallel programs is new.**
  - The exact flow is Vol_s = exp⋆(s α_•), with Vol_s(P) = s^n e(P)/n! (order-polytope volume).
  - The synchronous step character is ε_δ (forward Euler). Its powers ε_{1/k}^{⋆k} → Vol_1 are
    the strict order polynomial divided by kⁿ.
  - Refuted by C-prior (Stanley's order polytope; the strict order polynomial). Vol_s ◁ λ =
    exp(s λ_conn) is CHV's "exact flow of the modified field" on posets, and its content is a
    bijection (C-shadow).
- **R7. (c2), Z_λ⁻¹ = (−1)^{#components}·λ, is a new identity.**
  - True (proved, checked ≤ 5), but not new in substance. On rooted forests it is "implicit Euler
    on the modified field is inverted by explicit Euler with step −h". For posets it follows from
    ζ⁻¹ = μ together with substitution being a group morphism (CHV / CEFM / Foissy).
  - Kept only as a worked corollary inside card 1, not as its own card.
- **R8. The cointeraction / action theorem (card 1 §§1–3) is new.**
  - Withdrawn as a novelty claim. It is an instance of the CEFM 2011 / Foissy (FFM 2017,
    quasi-posets) double-bialgebra framework.
  - The poset version here is, as argued but not verified against FFM's definitions, their
    quotient by the span of non-posets.
  - The card states it with full proof and flags this. Its only P17-specific content is the
    sharpness against inlining (d1–d4).
