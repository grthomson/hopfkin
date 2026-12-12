# Hunt handoff (2026-12-11)

Full per-card record: research/hunt/LEDGER.md. Reviews: research/hunt/review/<card>/.
Shared toolkit: research/hunt/lib/posets.py. Nothing committed.

## Track 1 — outward (BRIEF.md, seeds S1–S8)

**Survivors**
- **S2S8 Part II(B)** (pointer-ST kernel). Φ(P) = Σ over Cell-machine runs of pointer ST words is a
  bialgebra morphism (∥ ↦ shuffle, Δ ↦ balanced deconcatenation, ; ↦ concatenation); ker Φ = R_{2+2}
  (span of P − P[a<d] − P[c<b] + P[a<d,c<b]), a bi-ideal; V/R_{2+2} has basis the interval orders.
  Status: proved (card), independently re-proved (reproof.md), counterexample review supplied a third
  proof; checked ≤ 5; inclusion–exclusion core in scratch Lean `S2.straighten22` (no sorry, not
  re-run by reviewers). Prior art: none known for the pointer-ST kernel (no web access; unchecked:
  Fishburn/ascent-sequence Hopf algebras, MQSym). Shadow: weakened (supp Φ(2+2) = supp Φ(N); the
  card's own C-shadow argument was wrong) but the linear relation has no set-level counterpart.
  Relevance: a quantitative exchange law (a;b)∥(c;d) = N + N′ − (a∥c);(b∥d), not expressible in
  idempotent CKA. Open: (C) injectivity on series-parallel posets (conjectured, checked ≤ 5).
  G4's 2+2 square is folded in as its explanatory lemma (see Track 2).
- **S1-1 (A)** (cointeraction of checkpoint Δ with the connected-convex-grouping coproduct δ).
  Proved for all finite posets (card + independent reproof): closes the P17-theorems §9 row
  "checked ≤ 5, conjectured in general". Not new: instance of Foissy / Fauvet–Foissy–Manchon 2017
  via the collapse map π (the card's "mod non-posets" reduction is wrong). Before citing, check
  FFM/Foissy definitions against the PDFs. (C) (inlining cannot cointeract) has no known source but
  is set-level.

**Refuted / abandoned**
- S2S8 Part I (classification of linear checkpoint semantics): Loday–Ronco + textbook; classification
  survives set level; "SF" was mislabelled (no pointers ≠ ST-traces).
- S4 (status provenance → ABS/Schmitt), S5 (undo involution = general commutative-Hopf fact),
  S6 (dual = Joni–Rota/Schmitt incidence algebra), S7 (holes: set-level or standard Hopf modules).
- S3 moved to a separate build-systems delta (untouched).

## Track 2 — internal (BRIEF-internal.md, seeds G1–G5)

- **G1-1** (one gluing lemma yields ;, B₊, ∘, growth, subst laws): DEAD on C-shadow (all set-level);
  GL already in the project as `glue_iff` / `glue_good`. Byproduct: the cell-level growth law
  Cell(grow S P) ≅ Cell P ⊕ {d,a} × Cell(P∖↓S) (proved on paper, checked ≤ 5, not in Lean).
- **G2-1** (status structures = FIFO window families): OPEN. FIFO = classical unit-interval
  representation (needs distinct instants); convolution/placements/matrix law set-level. Only the
  semiorder quotient bialgebra (common kernel R_{2+2}+R_{3+1} of all good structures, basis
  semiorders) could survive: shadow part 4, counterexample and literature check not done.
- **G3**: abandoned (half-run chunks only set-level; Δ forgets cross-checkpoint relations;
  set-level explanation of `rep_unfolds`).
- **G4-1** (2+2 square: Cell P = Cell P1 ∪ Cell P2, ∩ = Cell P12; runs lie in one side): RETIRED into
  S2S8 II(B) as its explanatory lemma (straightening relation = cell-complex gluing, counted);
  Fishburn on cells/runs; cite Fahrenberg–Johansen–Struth–Ziemiański 2021 for the colimit (B).
  Scratch Lean `Square.lean` (no sorry).
- **G5-1** (Core logs = P17 checkpoints iff events keyed): LEAN TARGET. Bridging lemma: the log map
  Config → trace coalgebra is a coalgebra morphism iff events are keyed; links Core `TraceEq` to
  P17 `keyed_split`. IF direction classical (Diekert–Rozenberg); ONLY-IF elementary.

## Judgment
Another review round on Tracks 1–2 would add little except for G2's semiorder kernel (a direct
analogue of S2S8 II(B)) and the literature checks that need the PDFs.

## Track 3 — categorical (BRIEF-categorical.md, seeds M4, M3, M5, M1, M2)
Stopped at user request for cost. No reprover run; M1/M2 relevance not run.

- **M1-1 — strongest result of the whole hunt.** ext(P,Q) (order-preserving bijections) is a
  perfect pairing between (posets, ∥, downset Δ) and (posets, ;, restriction Δ). For a class C of
  target shapes, K_C = ∩_{Q∈C} ker ext(·,Q) has complement span(C); it is a ∥-ideal iff C is
  hereditary and a coideal iff C is ;-closed; for hereditary C, ;-closed ⇔ C = Forb(;-irreducible
  patterns). The semantics ladder chains ⊂ weak ⊂ semiorders ⊂ interval ⊂ all gives kernels
  R_{1+1} ⊇ R_{1+2} ⊇ R_{2+2}+R_{3+1} ⊇ R_{2+2}; QSym (ABS) reaches only the weak rung (rank ≤ 2^{n−1}).
  New rungs: Forb(N) (SP), width ≤ k. Shadow: stands (the ladder collapses at set level).
  Counterexample: stands (≤ 5; pairing perfect for all n). Prior art: weakened — the pairing is
  Malvenuto–Reutenauer's double-poset pairing, the criterion is annihilator duality on Schmitt's
  hereditary classes, ABS/QSym known, SP rung trivial. Not seen published: the semiorder and
  interval-order ext-kernels and the linear "tower of quotients" reading of the semantics ladder.
  This one statement subsumes S2S8 II(B), G2's semiorder kernel and the Féray/QSym step level.
- **M3-1** (Cell machine as Turi–Plotkin GSOS law with start-order-annotated ∥; in-flight kernel
  on marked posets): survives weakened. GSOS and congruence are known (ST semantics, Klin weighted
  GSOS) and set-level; the marked kernel is S2S8's proof with marks (correct, easy, unpublished as
  far as known) and gives programmers nothing new. Fold into S2S8 II(B) as a remark.
- **M2-1** (Lin as a bimonoid morphism; counted logs separate the mechanised counterexample pairs
  yet are not resumable: a;(a∥a) vs (a∥a);a both 2·aaa): survives weakened as a negative result
  about ℕ-counted logs; explains `logs_not_resumable`/`steps_not_resumable` as set-level shadows.
  Prior art: Lin/Fock morphisms known; the witness is elementary; "counted logs are not
  resumable, keys are needed" is not yet in paper/ or specs/. Keyed vs autoconcurrent ≠ full vs
  bosonic Fock.
- **M4-1** (relational B₊ universal property for splits): DEAD on C-shadow. Config is not a free
  commutative applicative (chain a<b: 3 states, not 4).
- **M5-1** (cells as an indexed directed container / comonads, ∥ as Hancock tensor): DEAD on
  C-shadow (all laws are one-line set facts; the bialgebra is a lossy count of a décalage). Its
  refutation of the spec note "directed containers cannot express ∥" (true only with events as
  positions) is worth recording.

## Best outputs (in order)
1. **M1-1** — the unifying theorem: semantics = ext-kernels of shape classes; bi-ideal criteria;
   the ladder as a tower. Needs: relevance review, reprover, literature check (Foissy–Malvenuto–
   Patras, Malvenuto–Reutenauer) with the PDFs.
2. **S2S8 Part II(B)** — pointer-ST kernel R_{2+2}, proved three times; with G4's 2+2 square
   (cell-complex gluing; FJSZ 2021) and M3's marked extension as lemmas/remarks.
3. **S1-1 (A)** — proof of the P17-theorems §9 cointeraction row (cite Foissy/FFM via π).
4. **G5-1** — Lean target: log map is a coalgebra morphism iff events are keyed.
5. Smaller: G1's cell growth law; G2's semiorder quotient (now an instance of M1); M2's
   "counted logs are not resumable".

## Lessons
- **C-shadow is the decisive filter.** Most cards died or shrank because their content was a set
  bijection (G1, M4, M5, S2S8 I, S7, S5). What survives is always a *linear kernel* statement: which
  formal combinations of programs a counting semantics identifies. Run shadow first.
- **The hunt converged.** Independent seeds (S2, S8, G2, G4, M1, M3) all arrived at the same object:
  kernels of run-observation maps and their interval/semiorder bases. M1 is the frame for all of
  them; future work should start from it rather than reopen seeds.
- **Prior art needs the PDFs.** Agents had no web access and could only flag likely sources; the
  outside review settled G4/G5 faster and better. Do literature checks by hand.
- **Outward briefs rediscover known algebra** (Joni–Rota, Loday–Ronco, ABS, FFM); inward and
  categorical briefs produced more project-relevant results.
- **Cost.** Full four-mode review per card is expensive; gated reviews stopping at the first "dies"
  and a 2-agent cap worked better. Agents leaving background jobs and running past turn limits
  wasted runs. Reviewers cannot read research/hunt/lines/, so they cannot see scratch Lean —
  pass Lean file paths explicitly in future.
- **Shared toolkit** (research/hunt/lib/posets.py) removed per-seed reimplementation; keep it.
