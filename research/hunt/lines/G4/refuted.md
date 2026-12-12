# G4 refuted / dropped

R1. "Cell P is the free precubical set on P: executions of P in X correspond to maps Cell P → X."
  Refuted for non-interval P by the existing `two_two` / `two_two_runs` (Precubical.lean): the two
  crossing maximal cells of 2+2 are incomparable, so no single execution covers Cell(2+2).
  (This is the Δ9 C1 answer; recorded so it is not re-proposed.)

R2. "Dissection is the derivative/hyperplane of Cell P: {c : c f active} ≅ Cell(P|inc f), so
  ∂_A Cell_P = Σ_f D^{↓f} Cell_{inc f} P^{↑f}, constant term = `subst`."
  Not refuted (the iso is a 5-line argument), but DROPPED as prior art: specs/P17-dissection.md
  line 75 already states the a-derivative identity and credits Brešar–Klavžar–Škrekovski
  (c′(G) = c(∂G) for median graphs); the hyperplane reading is the standard CAT(0)-cube-complex one.
  Fails C-prior.

R3. "Cell P is cofree/representable: Cell P ≅ Hom((P,<), Σ), functorial in strict homs."
  Not new: `cellHom` (Classifier.lean) and `OCont.cellMap` (Containers.lean). Fails C-code
  (nothing added).

R4. "Run-level cover with one pair: for a < b and any x, every run of P lies in Cell P[a<x] or in
  Cell P[x<b]" (the cell-level union does hold with only a < b, `square_union`).
  Refuted by hand on P = {a<b} ∥ x, run: start a, start x, term a, start b, term x, term b.
  The cell (a, x active) violates a<x; the cell (b, x active) violates x<b. The run lemma needs
  the second relation c < d (`square_run` uses `hcd`).

R5. "The coideal half of the S2S8 bi-ideal follows from the vertex-level square
  J(P) = J(P1) ∪ J(P2), J(P1) ∩ J(P2) = J(P12) alone."
  Dropped: the direct coideal proof (reproof.md step (v)) also needs how restriction to D and Dᶜ
  interacts with the added pairs; that step has no backing from the square. Not claimed.
