# G4 working (one page max)

Seed: universal property of Cell P (precubical, Δ9 C1); dissection as adjoint/derivative.

## Found already in repo (not new) -> refuted.md R2, R3
- Cell P = Hom((P,<), Σ) (`cellHom`, `OCont.cellMap`): representability exists.
- Cell P = Boolean intervals of J(P) (Lattice.lean); a-derivative / hyperplane identity credited
  to Brešar–Klavžar–Škrekovski (spec line 75).

## Main claim (card-1.md): 2+2 square
Induced a<b, c<d; P1=P[a<d], P2=P[c<b], P12=P[a<d,c<b].
Cell P = Cell P1 ∪ Cell P2, Cell P1 ∩ Cell P2 = Cell P12 (pushout); runs lie wholly in one piece.
Linearised = S2S8 generator ρ. Gives R ⊆ ker Φ, C1 colimit of track objects, cell poly kills R.

## Checks
- `python g4check.py` (posets ≤ 5): squares 30/30, runs 30/30, union 88/88, fibre 88/88; 0 fails.
- `lake env lean research/hunt/lines/G4/Square.lean`: compiles, no sorry (1 linter warning).
- C-auto cell polys: (27,54,36,8) vs (21,38,22,4).

## Open / weak
- C-shadow: square is set-level; bialgebra enters only via ρ ∈ R = ker Φ and the ∥-character.
- Fahrenberg et al. (HDA languages) not checked for the colimit (B).
