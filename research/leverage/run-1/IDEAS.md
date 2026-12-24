# run-1 IDEAS — ranked survivors

Run: run-1, 2026-12-23.
Files: `notes.md`, `raw.md` (48 ideas), `cards/01–12`, `refuted.md`, `checks/check_f.py`.
Computation: one script, all orders with n ≤ 5, plus hand checks on the controls. Web: 22 standard
searches (Phase 4 only). No Lean, no builds, nothing committed.

Scores are 1–5 for leverage / programming relevance / novelty after search / feasibility / surprise.

| # | Card | Lev | Rel | Nov | Feas | Surp | Status |
|---|------|-----|-----|-----|------|------|--------|
| 1 | 01 The pause polynomial determines a tree-shaped computation | 4 | 3 | 3 | 4 | 4 | A proved modulo GM; B proved; C conjectured (checked n ≤ 5) |
| 2 | 02 OR-dependencies: concurrent dissection for antimatroids | 3 | 5 | 2 | 5 | 3 | transfers proved; one non-poset control checked by hand |
| 3 | 07 Tasks in flight: real roots (claw-free) and a log-concavity counterexample | 4 | 3 | 3 | 4 | 4 | claims 1–2 proved; unimodality conjectured |
| 4 | 03 Resumption is Koszul; pauses are the syzygies | 3 | 3 | 2 | 4 | 3 | proved given citations; gl.dim = width is known |
| 5 | 05 Counting resumable states is #BIS-hard; signed counts are free | 3 | 4 | 2 | 4 | 2 | claim 1 needs DGGJ's reverse direction |
| 6 | 08 Task start time under random interleaving is log-concave | 4 | 3 | 1 | 5 | 2 | imported (Stanley 1981); block version proved |
| 7 | 09 Rounds of rounds: Ω̄ is the unique cut- and batching-compatible semantics | 3 | 3 | 1 | 4 | 2 | proved by transfer; known (Foissy) |
| 8 | 10 Pause-closed datatypes (Dyson–Schwinger) | 3 | 3 | 2 | 3 | 3 | transfer proved; **fails C-N** |

Killed (refuted.md):
- 04: cosheaf (shadow).
- 06: MacWilliams (ornament).
- 11: q-Fock (the remainder fails at A_2).
- 12: rowmotion (outside the bialgebra).
- 7 raw ideas, including the log-concavity sub-claim of card 07, refuted by C_{184320} ; A_15.

## Next concrete steps

**1. Card 01 — tree shape from pauses.**
- The work is done by Gordon–McMahon's injectivity theorem. The bialgebra contributes Claim B: since
  f = χ_b ⋆ (χ_{−z}∘S) ⋆ χ_a and the ABS morphism is Hopf, K_P determines f_P, so GM gives a short proof of
  Hasebe–Tsujie for rooted trees.
- Next, (a) read GM's PDF and White's megagreedoid paper to confirm the definitions and that Claim B is not
  already there.
- (b) Write the identification "pause polynomial = greedoid Tutte polynomial of the order antimatroid"
  (half a page; the proof is on the card).
- (c) Claim C, f injective on series-parallel orders, would put every fold order K_t under the theorem. The
  deciding small computation is all series-parallel orders with n = 6, which is outside this run's size
  limit; it needs authorisation. A proof would show that f of a connected ;-irreducible series-parallel
  order is irreducible in ℤ[a,z,b], then use f_{P∥Q} = f_P f_Q and
  f_{P;Q} = a^{|Q|}f_P + b^{|P|}f_Q − b^{|P|}a^{|Q|}.
- Lean target: define f via `Finset` of down-sets and prove the product law, the B₊ recursion
  f_{B₊F} = a f_F + (z+b) b^{|F|}, and the ;-law. GM itself is not worth mechanising.

**2. Card 02 — OR-dependencies.**
- Highest programming relevance of the run. Disjunctive causality without races (replicated reads,
  either-cache builds) is outside the paper's posets, and the cards show that division, the uniqueness
  theorem and prefix inversion survive. The imported step is the crosscut/Edelman Möbius formula, which
  makes the antipode cancellation-free on Boolean intervals.
- The new geometric fact is that the state complex is contractible but not CAT(0) (hollow-triangle link).
  This is Winskel's instability made visible.
- Next: read Ma 2025 and arXiv 2205.05772 to see how much of the uniqueness and reciprocity they
  already contain. Then draft a short "OR-dependencies" section or a separate note.
- Lean target: the crosscut Möbius formula for finite union-closed accessible families (small, self-contained).

**3. Card 07 — tasks in flight.**
- c_P(z) = I(Comp P, 1+z) turns pause counting into independence polynomials. Chudnovsky–Seymour then
  gives real roots for claw-free programs, so the in-flight count of a random pause is a sum of independent
  Bernoullis.
- The surprise is that log-concavity, true for every order with n ≤ 5, fails for C_{184320} ; A_15. The
  smallest such m is 15, which is a warning about bounded evidence.
- Next: check the median-graph "cube polynomial" literature (Brešar–Klavžar–Škrekovski), since c_P is
  the cube polynomial of J(P). Then try to prove or refute unimodality.

**4. Card 03 — Koszul.**
- Known mathematics: gl.dim = width is Iyama–Marczinzik, and Koszulity is Polo–Woodcock.
- New reading: moves, squares and cubes are the syzygies of resumption, Ext is the algebra of mergeable
  synchronous rounds, and the paper's z = −a weight is a Koszul sign.
- Also, Iyama–Marczinzik's "incidence algebra Auslander regular iff lattice distributive" gives a
  homological test that a state space has neither conflicts nor OR-dependencies.
- Next: one remark in the paper near cor:quiet/prop:res-inv, citing Iyama–Marczinzik and Reiner–Stamate.

**5. Card 05 — complexity.**
- Next: verify that DGGJ prove #BIS ≤_AP #DownSets (not only ≥). If so, a one-paragraph remark:
  approximate state-space size is #BIS-hard, runs have an FPRAS, and the antipode's signed counts are exact.

**6–8. Cards 08, 09 and 10** are correct but known or narrow.
- 08 needs only a citation if used.
- 09 is Foissy's theory. The "rounds of rounds" law is a nice sentence but not a result.
- 10 needs the open extension to constructors with N-ordered children before it passes C-N.

## Judgment

**Most productive lens:** the stranger lens on **greedoids and antimatroids** (Korte–Lovász–Schrader,
Gordon–McMahon, Edelman). It is not named in the brief. It produced the two best cards, and in both the
bialgebra stayed central: the antipode-as-Möbius in 02, and ABS universality plus the antipode in 01.
The underlying reason is structural: J(P) is the poset case of an antimatroid, and the pause polynomial is
its greedoid Tutte polynomial. The second most productive was positivity (lens C9) via the comparability
graph. The Aguiar/Fock lens, the user's hunch (cosheaves), rowmotion and coding theory all died: either
the statement was set-level or the bialgebra did no work.

**Second run:**
1. Claim C of card 01, with authorisation for n = 6 series-parallel checks, or a proof via irreducibility.
2. OR-dependencies for the resumable fold and frame machine: which datatypes with "first-of" children
   keep thm:exact?
3. Conflicts together with OR, i.e. general event structures. Möbius is no longer supported on Boolean
   intervals. Is there a Greene-type class of lattices with Möbius ±1/0 that plays the role of pauses?
4. Ma's ab/cd-index for convex geometries read as statistics of OR-schedules.
5. Re-run the brief's lens 17 (half-shuffles / bm-independence), which this run did not develop.

**Blind review in the /hunt style:**
- **01:** the identification proof and Claim B. Failure modes: misreading GM's variables or ground set;
  ABS argument gaps.
- **02:** transfers 2–4 and the non-CAT(0) claim. Failure mode: Schmitt's construction or the
  coproduct's coassociativity for antimatroid minors.
- **07:** the counterexample arithmetic and the claw-free ⇔ local width ≤ 2 equivalence.
