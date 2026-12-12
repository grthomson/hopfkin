# M5 derivations

## Definitions
- Cell = (done d, active a): d is a downset, a is an antichain of minimal elements of P∖d.
- Cell_A(P) = the cells with A ⊆ d ∪ a.
- (F): shapes (P,A); positions Cell_A P; (P,A)↓c = (P∖d, a); o = (∅,A); c⊕c' = (d∪d', a').
- (H): shapes P; positions J(P); P↓D = P|_D; o = P; D⊕D' = D'.

## Proof sketch (F)
1. The residual is a shape. Everything below an active position is done, so a ⊆ min(P∖d).
2. ⊕ is well defined. Take c' ∈ Cell_a(P∖d). Then d ∪ d' is down-closed, because d is down-closed
   in P and d' is down-closed in P∖d. Below an active x of c' lies d' ∪ d. A ⊆ d ∪ a ⊆ d ∪ d' ∪ a'.
3. The laws:
   - ↓(c⊕c') = (P∖d∖d', a') = (↓c)↓c';
   - c ⊕ o_{↓c} = (d, a) = c;
   - o ⊕ c = c;
   - ⊕ is associative because ∪ is.
4. Thinness. c⊕c' ↦ c' is injective (c' = (done minus d, active)). Its image is {e ≥ c pointwise in
   pending < active < done}: e ≥ c gives d ⊆ d_e and d ∪ a ⊆ d_e ∪ a_e, so e∖d ∈ Cell_a(P∖d).
5. The (∥) case. Cells of a disjoint union are pairs of cells (cellParT). ↓, o and ⊕ are all
   componentwise unions, so they act componentwise.

## Proof sketch (H)
A downset of P|_D is a downset of P contained in D. The laws are trivial: ⊕ is the second
projection.

## Link to Δ
(id⊗Δ)Δ P = Σ_{D, D'∈J(P∖D)} P|_D ⊗ (P∖D)|_{D'} ⊗ P∖(D∪D'), and
(Δ⊗id)Δ P = Σ_{D⊆E} P|_D ⊗ P|_{E∖D} ⊗ P∖E.
The (F) bijection (D,D') ↦ (D, D∪D') matches the terms of the two sums; (H) does the same on the
other side. The associativity of ⊕ is the coherence for the four-fold iterate. This is the
Gálvez–Kock–Tonks picture: the two décalages of the decomposition space (directed restriction
species of posets) are Segal. Not mechanised.

## Checks
- `python dc_check.py`: future+history laws on all 88 unlabelled posets with n ≤ 5, 0 failures.
  Controls: chain4 9 shapes, anti3 27, N 21, 2+2 25, all 0 failures. Par = product for
  |P|+|Q| ≤ 5: 0 failures. C-auto: 27 vs 21 root positions.
- `lake env lean research/hunt/lines/M5/Future.lean`: no errors, no sorry.
  - `futureEquiv`: Config(P∖D) ≃ {E ∈ J(P) : D ⊆ E} via ⊕.
  - `plus_empty`: D ⊕ ∅ = D.
  - `empty_plus`: ∅ ⊕ E = E, pointwise.
  - `plus_assoc`: (D⊕E)⊕F = D ∪ E ∪ F, pointwise.
  Config level only. The cell level and (∥) are code-checked, not mechanised.
