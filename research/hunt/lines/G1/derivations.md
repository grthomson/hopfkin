# G1 derivations

## Definitions
- Σ = {d < a < p}, allowed pairs ok3 = {dd, da, dp, ap, pp} (`Classifier.ok3`). Cell P ≃ Hom((P,<), Σ)
  (`cellHom`); Config P ≃ Hom((P,<), Σ₂) (`configHom`).
- cls b (`Comp.cls`): d if all done, p if all pending, a otherwise ("in flight").
- A pair of blocks (X, Y), X, Y ⊆ P nonempty, is *complete* if x < y for all x ∈ X, y ∈ Y.

## GL (block gluing lemma) — MECHANISED (research/hunt/lines/G1/GL.lean, `G1.gl`, no sorry)
For any g : X → Σ, h : Y → Σ with Y nonempty: (∀x y, ok3(g x, h y)) ⇔ ok3(cls g, cls h).
Proof: if g all done both sides hold. Otherwise some g x₀ ≠ d, so the left side forces every h y = p,
and conversely all-p h makes every pair allowed; the right side with cls g ∈ {a, p} holds iff
cls h = p iff h is all pending. ∎  (`lake env lean research/hunt/lines/G1/GL.lean` -> no output, ok.)
Note: no homomorphism hypothesis on g, h; X may be empty (then cls g = d), Y may not (R3).

Companion fact (E, definitional): d is left-absorbing and p right-absorbing: ok3(d,·) = ok3(·,p) = true.

## Reading off the laws (proof sketches: Classifier + GL + E)
A cross relation that is a union of complete pairs (and nothing else) is checked block-wise by GL.
1. ∥ (`hom_par`, `cellParT`, `configParT`): no cross pairs ⇒ product. No GL needed.
2. ; (`hom_seq`, `cellSeqT`, `configSeqT`): one complete pair (P, Q). GL ⇒
   Cell(P;Q) ≅ Σ_{(u,v) ∈ ok3} Cell_u P × Cell_v Q, with Cell_d = Cell_p = 1. Allowed (u,v):
   dd, da, dp give 1 × Cell Q; ap, pp give CellND P × 1. This is `cellSeqT`. Grade a=0 gives
   `configSeqT` (Config_a = σ − 2 there); Loday–Ronco `configSeqLRT` is the same rearranged.
   GL is the cls-form of `glue_iff` (which uses (hi, lo)).
3. B₊ (`configRule`): Q = one point. Cell(P;•) = Cell P (• = p) + 2·[P all done] (• ∈ {d,a}).
4. ∘ (`hom_lex`, `compCell`, `compConfig`): complete pairs (B_i, B_j) for i <_p j. GL per pair ⇒
   block classes form a cell of p. This is `isCell_lex_iff`; GL is its pointwise core.
5. growth (`configGrow`): grow S P adds z above S; cross relation = complete pair (↓S, {z}).
   GL ⇒ z = p free, or z ∈ {d,a} and ↓S all done; by E, cells of P with ↓S all done ≅ Cell(P ∖ ↓S).
   **Cell growth law (new):** Cell(grow S P) ≅ Cell P ⊕ {d,a} × Cell(P ∖ ↓S); a=0 grade:
   Config(grow S P) ≅ Config P ⊕ Config(P ∖ ↓S) = `configGrow` (its right summand {D ⊇ S}).
   P ∖ ↓S = P|Dᶜ for D = ↓S: the right leg of the checkpoint coproduct term at D = ↓S.
6. subst (`subst`): a dissection with focus e: complete pairs (↓e, {e}) and ({e}, ↑e); GL with
   e = a forces ↓e all d and ↑e all p. Remaining cross pairs (↓e–conc, conc–↑e) are allowed by E,
   so the rest is a Σ₂-hom on conc(e) = Config(conc e). Needs E as well as GL.
7. sum (`configSum`, `cellSumL`): shape-wise; not a gluing (R1).

## Checks (`python research/hunt/lines/G1/g1check.py`)
GL[Sigma] n<=5: 289179 (labelling, complete pair) tested, 0 failures
GL[Sigma2 labels, classes in Sigma] n<=5: 38756 tested, 0 failures
cell growth n<=4 (+1): 307 (P,S) tested, 0 failures   (graded by #active, and configs)
seq via GL n+m<=5: 71 pairs, 0 failures              (C_{P;Q} = C_P + C_Q − 1)
Cell polynomials: C-auto L 27+54x+36x²+8x³; C-auto R 21+38x+22x²+4x³; N 8+10x+3x²;
chain3 4+3x; anti3 8+12x+6x²+x³.
`python research/hunt/lines/G1/r2.py`: class-vectors with >1 distinct M: 5 of 16 (posets n<=4).

## Σ as the class-closure of Σ₂ (proved by GL restricted to Σ₂ labels; checked line 2)
Classes of nonempty Σ₂-labelled blocks are exactly {d, a, p}, and complete-pair compatibility of
Σ₂-blocks is ok3 on their classes. So Σ is forced once modules are black-boxed; and Σ is closed
(classes of Σ-blocks stay in Σ with the same ok3). Σ is not chosen: it is the fixpoint.
