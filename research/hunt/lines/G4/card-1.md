# G4 card 1 — the 2+2 square: the ST-kernel relation is a pushout of cell complexes

**Statement.** P a finite strict order; Cell P = maps c : P → {done, active, pending} with
x < y, c(y) ≠ pending ⇒ c(x) = done, a precubical set under unstart/terminate (`cellCub`), sitting
in the cube {d,a,p}^P. Let a<b, c<d be an induced 2+2 in P and P1 = P[a<d], P2 = P[c<b],
P12 = P[a<d, c<b] (transitive closures). Then
 (S) Cell P = Cell P1 ∪ Cell P2 and Cell P1 ∩ Cell P2 = Cell P12, so
     Cell P12 → Cell P1, Cell P2 → Cell P is a pushout of precubical sets;
 (R) every complete run of P lies wholly in Cell P1 or wholly in Cell P2.
Linearised, (S)/(R) is the S2S8 generator ρ = P − P1 − P2 + P12 of the bi-ideal R = ker Φ.
Consequences: (A) R ⊆ ker Φ (pointer-ST run series) by inclusion–exclusion over (R);
(B) Cell P = colim of the track objects Cell Q over interval extensions Q ⊇ P (Δ9 C1's
non-interval clause, previously "conjectured (paper proof)"); (C) the graded cell count
Σ_c x^{#active} (a ∥-character by `cellParT`) kills R, so factors through V/R ≅ span(interval
orders), hence through Φ.

**Kind.** (a) Unification (one square gives C1's cover and the ST-kernel's step (ii)); secondarily
(d): it answers G4 — Cell P is not free on P (R1) but is the colimit of free objects (track
objects) over its interval sequentialisations, glued along 2+2 squares.

**Structure used.** Product (∥: `cellParT`, ideal property, character in (C)); the bi-ideal R and
Φ (a bialgebra morphism, reproof (A)) in (A),(C). No coproduct beyond what Φ carries; no antipode;
no cointeraction.

| control | object | what the claim says there |
|---|---|---|
| C-lin | chain | interval: no 2+2, square vacuous; Cell = one track object, its 1-cells are McBride's list dissections (clowns D^i × jokers P^{n−1−i}). Nothing new. |
| C-anti | antichain | interval: vacuous; Cell = full cube {d,a,p}^n (the CK core image of Kock 2017 has forests of single vertices; the square says nothing there). |
| C-N | N (a<c, b<c, b<d) | N is interval, so vacuous at N; but N is the piece: Cell(2+2) = Cell N ∪ Cell N′ over Cell(2;2-weak order K₂,₂). The crossing maximal cells m₁, m₂ of `two_two` land one in each N (checked). |
| C-auto | (a;a)∥(a;a)∥(a;a) vs (a;a)∥((a∥a);(a∥a)) | both contain 2+2 and straighten; their cell polynomials differ: 27+54x+36x²+8x³ vs 21+38x+22x²+4x³ (checked), so the R-invariant cell count separates them. |
| C-root | rooted trees (directed containers, Ahman–Uustalu) | a branching tree r<a<b, r<c<d contains an induced 2+2, so its Cell is a nontrivial colimit of track objects. Directed containers have no ∥ and give no such gluing; no claim about their comonad structure. |
| C-shadow | set level | **Weak point.** (S) and (R) are set/precubical statements and survive in the shadow. What is bialgebraic is only that their linearisation is the generator of the bi-ideal R = ker Φ, and that (C) factors through the bialgebra quotient. Reviewer may kill as "set-level". |
| C-prior | known results | Not Joni–Rota/Schmitt/Takeuchi/ABS/Kock/Abbott ∂/McBride/Bird/Cartier–Foata/Lodaya–Weil. Close to: Fishburn's interval axiom (F1) (the run case (R) is (F1) on runs); Fahrenberg–Johansen–Struth–Ziemiański track objects and subsumption-closed HDA languages (the colimit (B) may be implicit there — NOT checked against the paper); CAT(0)/median cube complexes (Cell P = Boolean intervals of J(P), spec, already credited). |
| C-code | framework | Uses/extends `cellCub`, `two_two`, `two_two_runs`, `run_chain`, `pairwise_mem_or` (Precubical.lean), `IsCell` (Cell.lean), `cellParT` (CellLaws.lean); P17-theorems §1 row "track object iff interval order" (supplies the non-interval half); hunt S2S8 reproof steps (ii),(iii). |
| C-trivial | generalisation | New instance: the cell-level cover needs only a<b (`square_union`): Cell P = Cell P[a<x] ∪ Cell P[x<b] for any x, while the run-level cover needs both relations (refuted.md R4). Independent interest: modest. |
| C-reading | programmer | A checkpoint/cursor state of a program whose dependence order has two independent 2-step threads is always a checkpoint of one of two more-sequential programs (thread 1 finishes a before thread 2 reaches d, or thread 2 finishes c before thread 1 reaches b), and the overlap is the fully staged program. So the cursor space is glued from execution tracks, and the algebraic "2+2 straightening" relation of the run series is just that gluing counted. |

**Status.**
- (S) union and intersection, (R): **mechanised** in scratch `research/hunt/lines/G4/Square.lean`
  (`isCell_add`, `square_union`, `square_inter`, `square_run`, `run_in_square`; compiled with
  `lake env lean`, no sorry).
- pushout reading of (S): proved (standard presheaf fact).
- (A): proved (paper) from (R) + "runs of P inside Cell P_S are runs of P_S" (paper step).
- (B): union proved (paper, straightening induction + `square_union`); colimit (fibre
  connectivity) proved by paper sketch; both checked for all posets n ≤ 5 (`g4check.py`).
- (C): proved from (S), `cellParT`, reproof (iv).

**Kill test.** A poset with an induced 2+2 and a cell of P in neither Cell P1 nor Cell P2 (impossible
by the Lean lemma), or a run leaving both; a cell whose interval-extension fibre is disconnected
(would break (B) as a colimit); or a citation showing (B) is already in Fahrenberg et al.
(would downgrade the card to a re-derivation — the run-level unification (A) would remain).

**Why a PL person would care.** The straightening relation that makes pointer-ST run series lose
exactly the 2+2 information is not an algebraic accident: it is the inclusion–exclusion of a
pushout of cursor spaces. That gives a uniform answer to "what is the state space of a partially
ordered program?": glue the HDA tracks of its interval sequentialisations along the 2+2 squares.
