# S6 — refuted / killed conjectures

Each entry gives the conjecture and the control or check that kills it. Details are in
`derivations.md`.

1. **"H° carries a Grossman–Larson structure: the connected part ▷ of the dual (collage) product
   is pre-Lie, so H° ≅ U(L, ▷) as for CK* = GL."**
   - Refuted by check (`prelie_check.py`). Left symmetry fails in 10 of the 16 triples of connected
     posets of total size ≤ 5; first failure `(pt, C₂, pt)`. Right symmetry also fails in 10 of
     16; first failure `(pt, pt, C₂)`.
   - Control: the same code restricted to rooted trees (roots maximal), i.e. GL, has 0
     left-symmetry failures. So the code is sound and the failure is real.
   - Killed by: C-root separates (holds on trees, fails on posets) plus the check.

2. **"The graded dual of the Config/Cell bialgebra is a new algebra of operations."**
   - Killed by C-prior. Via `P ↦ J(P)` (Birkhoff), H is Schmitt's incidence Hopf algebra of
     finite distributive lattices, so Ĥ\* is Joni–Rota's reduced incidence algebra of those
     lattices; H° is its finitary part.
   - The product itself (collage sum) survives at set level as an operation on pomset languages,
     so it also fails C-shadow.

3. **"H° is (isomorphic to) a trace algebra (Cartier–Foata)."**
   - False as an isomorphism. For each `(Σ, I)` the trace monoid algebra is a proper quotient of
     H_Σ°, dual to the sub-coalgebra of dependence graphs.
   - Counterexample: `a ∥ a` (autoconcurrency) is not a dependence graph, since `a` is dependent
     on itself, so `(a∥a)*` is in the kernel.
   - The true statement (common cover of OGF, EGF, GL and Cartier–Foata quotients) is an instance
     of Joni–Rota/Schmitt and Mazurkiewicz: C-prior.

4. **"Cell factorisation `Z = ζ_c ⋆ (ζ_{−a}∘S) ⋆ ζ_j` (cells as a convolution of three
   characters, the middle one via the antipode) is a new result."**
   - True: proved, and checked on all 88 posets with n ≤ 5 plus the controls.
   - Killed by C-prior. Its content is `ζ∘S = μ` = signed antichain indicator: Schmitt (antipode
     = Möbius), EC1 3.9.6, and Cartier–Foata for multilinear traces.
   - Through ABS it is `Ψ(P) ∈ QSym` evaluated at the super-alphabet `c < ā < j`.

5. **"Cell/CoCell reciprocity `Z∘S = (−1)^{|P|} CoCell_P(j, a, c)` is a new reciprocity law."**
   - True: proved, and checked on n ≤ 5 plus the controls.
   - Killed by C-prior. It is the QSym antipode on super-alphabets via the ABS terminal map (an
     ABS instance). At a = 0 it is Stanley's order-polynomial reciprocity at n = 2.
