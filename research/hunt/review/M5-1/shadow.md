Verdict: dies (not bialgebraic). Every part, (F), (H), (Δ) and (∥), holds unchanged in the set-level shadow, and none of them uses linearity, coefficients or the antipode. The only "coassociativity" used is the set bijection (D,E) ↦ (D, D∪E). The bialgebra is a lossy cardinality of this structure, not its source.

# M5-1 shadow review

## Shadow used
The shadow keeps concrete finite posets with their vertex sets, cells (done, active), and the same ↓, o and ⊕. It has no coefficient ring, no iso-class collapse, no linear Δ and no antipode. The coproduct becomes the bare index set {D ∈ J(P)}, and coassociativity becomes the bare map Σ_D J(P∖D) → {D ⊆ E}.

## Part-by-part
- **(F) laws.** Unit, associativity, the residual law s↓(p⊕p') = (s↓p)↓p', and typing (p⊕p' ∈ Cell_A P) each reduce to a one-line set fact. Unions of nested downsets are downsets, and A ⊆ done∪active is carried along by active c ⊆ done c' ∪ active c'. No linear structure is involved. CODE-CHECKED: 0 failures.
- **Reach = progress order.** The map c' ↦ c⊕c' is injective, and its image is exactly {e : status_c ≤ status_e pointwise}. This is set-level. CODE-CHECKED.
- **(H).** The positions of P|_D are the downsets of P contained in D, and ⊕ = second projection. This is trivially set-level. CODE-CHECKED.
- **(Δ).** Σ_D J(P∖D) ≅ {D ⊆ E} is a bijection of finite sets. The linear identity (Δ⊗id)Δ = (id⊗Δ)Δ is its image under "count fibres over iso classes". The implication runs from the sets to the linear identity, not back. CODE-CHECKED, with no multiplicity mismatch.
- **(∥).** This needs only J(P∥Q) = J(P)×J(Q), min(P∥Q) = min P ⊔ min Q, and the fact that the residual of a disjoint union is the disjoint union of residuals. The linear law Δ(P∥Q) = Δ(P)Δ(Q) is the cardinality of this Cartesian fact. The Hancock tensor is componentwise by definition. CODE-CHECKED for cardinality only: |Cell(P∥Q)| = |Cell P|·|Cell Q| over all pairs with |P|+|Q| ≤ 5. The componentwise ↓, o and ⊕ are immediate and were not separately enumerated.

## Which part needs the Hopf structure
None of them does. The card's own C-shadow row concedes that linearity and the antipode are unused. The test also shows a stronger point: **the claim cannot be read off the bialgebra at all.** The Hopf algebra's basis is iso classes, and at that level the container breaks.
- On 59 of the 88 posets with ≤ 5 elements, the support of Δ (the Boolean shadow) is smaller than |J(P)|. For example, on the antichain of n points it has n+1 terms against 2^n positions (C-anti, n = 1..4: 2/2, 3/4, 4/8, 5/16). So positions cannot be recovered from Boolean coefficients.
- With ℚ coefficients the counts are recovered (Σ multiplicities = |J(P)|, checked on all 88). But on 82 of 88 posets two different downsets have isomorphic residuals. With iso-class shapes, the category therefore has parallel arrows: it is not thin, and the residual-position identification is non-canonical.

So the structure lives strictly above the Hopf algebra: concrete restriction species and décalage, as the card's C-prior row already says. The vector-space bialgebra is its decategorification. "The algebra product becomes the tensor of comonads" describes the Cartesian monoidal structure of the restriction species, not the bialgebra.

## Controls
- C-N: 21 concrete shapes are reachable from (N,∅), and (F) has 0 law failures. This confirms the card.
- C-auto: |J| = 27 vs 21. This is plain downset counting, and Δ already separates the pair, so it shows nothing bialgebraic.
- C-anti and C-lin: a set-level product or sum of trivial containers, as stated.

## Range checked
All 88 unlabelled posets with ≤ 5 elements (1, 1, 2, 5, 16, 63), every antichain A ⊆ min P, all cells, and all two-step and three-step ⊕ composites: 16,576 root-level (F) positions. The ∥ check covered every pair with |P|+|Q| ≤ 5. Controls: N, c_auto, and antichains 1..4. Script: research/hunt/review/M5-1/shadow_check.py. Status: CODE-CHECKED / BOUNDED-EVIDENCE for the enumeration. The per-law set identities are elementary (PROVED by the one-line arguments above). Nothing here was mechanized.
