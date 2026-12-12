# G4 derivations

## Definitions
- Cell P: maps c : P → {d, a, p} with x < y, c(y) ≠ p ⇒ c(x) = d (`IsCell`). Sub-precubical set of
  the cube {d,a,p}^P with faces unstart/terminate (`cellCub`); a face only changes c.1, so any
  set of cells of the form Cell Q (Q ⊇ P on the same ground set) is a sub-precubical set.
- For an induced 2+2 (a<b, c<d, a∥d, c∥b, a∥c, b∥d): P1 = P[a<d], P2 = P[c<b], P12 = P[a<d,c<b]
  (transitive closures; all acyclic, reproof.md "well-definedness"). Closure formula
  x <′ y ⇔ x < y or (x ≤ a and d ≤ y) is `G4.add`.
- ρ_{P;a,b,c,d} = P − P1 − P2 + P12: the S2S8 generator; R = span of all ρ; ker Φ = R (reproof.md).

## Lemma 0 (`isCell_add`, mechanised). Cell P[a<d] = {c ∈ Cell P : c(d) ≠ p ⇒ c(a) = d}.
(⇐) for x ≤ a, d ≤ y, c(y) ≠ p: c(d) ≠ p (cell, or d = y), so c(a) = d, so c(x) = d.

## Theorem (2+2 square). Cell P = Cell P1 ∪ Cell P2 and Cell P1 ∩ Cell P2 = Cell P12.
- union (`square_union`, mechanised; uses only a < b): if c violates (a,d) then c(a) ≠ d, so
  b is pending (a < b), so (c,b)'s constraint "b started ⇒ c done" holds vacuously.
- intersection (`square_inter`, mechanised): both constraints = Lemma 0 twice.
- Hence, in the presheaf topos of precubical sets, the square of subobjects
  Cell P12 → Cell P1, Cell P2 → Cell P is a pushout (union of two subobjects is their pushout over
  the intersection). PROVED (standard topos fact; no Lean).

## Corollary A (runs; reproof step (ii)). Every complete run of P lies wholly in Cell P1 or in
Cell P2 (`square_run`, `run_in_square`, mechanised; uses a<b AND c<d and `run_chain`-style
pointwise comparability). A run of P lying in Cell P_S is a run of P_S (start x in P_S needs all
y <_{P_S} x done; the next cell is in Cell P_S and has x non-pending) — PROVED (paper).
So runs(P) = runs(P1) ∪ runs(P2) with intersection runs(P12), and inclusion–exclusion on the
pointer words gives Φ(ρ) = 0, i.e. R ⊆ ker Φ. This replaces the (F1) step by the cell square.

## Corollary B (straightening = cover by track objects; C1's non-interval clause).
Induction on non-relations (reproof step (iii)) + union: Cell P = ∪_{Q ⊇ P interval} Cell Q.
Colimit: for each cell c = (D, A, Pend), the interval extensions Q with c ∈ Cell Q are connected
under inclusion: Q ⊆ Q|D ; A ; Q|Pend (interval: ordinal sum of interval orders), then linear
extensions of the D and Pend parts are joined by adjacent swaps L ⊇ L∩L′ ⊆ L′ with L∩L′ a weak
order still containing c. So Cell P = colim_{Q ∈ IntExt(P)} Cell Q in precubical sets.
PROVED (paper sketch), CHECKED n ≤ 5.

## Corollary C (linearised). Any invariant additive on unions of subobjects (graded cell count
Σ_c x^{#active}, #Config, #Diss) kills every ρ. With `cellParT` (Cell(P∥Q) ≅ Cell P × Cell Q) the
cell polynomial is a ∥-character, so it factors through the bialgebra quotient V/R ≅ span(IO),
hence through Φ (ker Φ = R). PROVED (from the square + reproof (iv)).

## Check: g4check.py (posets n ≤ 5, one label; 88 posets, 30 ordered induced-2+2 squares)
Output (run once, 62 s):
  {'squares': 30, 'posets': 88, 'runs_ok': 30, 'union_ok': 88, 'fibre_ok': 88}
  fails: [] 0
  C-auto cellpoly (27, 54, 36, 8) (21, 38, 22, 4)
  2+2: m1 in C1,C2: False True  m2 in C1,C2: True False
Lean: `lake env lean research/hunt/lines/G4/Square.lean` → compiles, no sorry, warnings only
(unused `[DecidableEq α]` in `square_run`).
