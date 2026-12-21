# Round 9 — fresh Opus JLAMP referee (full paper, detailed), 2026-12-19

Recommendation: MAJOR revision. No error found in any stated theorem.

Checked by hand (all correct): prop:conflict-test (1)(2), the Races paragraph, thm:rigid, prop:remainder, prop:antipode-division (2)–(4), thm:local, thm:lifting, thm:detect, cor:least-detect, thm:history, cor:fusion, subterm abstraction, the App. B masks and bijection, prop:seq, the Hochschild cocycle, the antipode recursion, thm:mark, thm:status-antipode, the H_z transport, and the counts 70 and 90.

## Ranked concerns (summary)
1. Diffuse: seven threads, several classical. The reviewer wants an enumerated contributions list tagged new / new proof / classical and by the structure used (Δ, ∥, S). It says the bialgebra is not essential for thm:local, thm:exact, prop:genstack or cor:fusion. It suggests moving to an appendix: the transport paragraph (s04 l.314–323), prop:antipode-division(6), prop:freezip, thm:history, thm:refinement.
2. Overclaim: "T₂ is needed exactly for cross merges" holds only under hypothesis (2). Counterexample: M = configurations of α, β, γ>α, δ>β with γ#β and δ#α; N = two squares sharing their lower three points; F sends {α,β} to one top and {α,γ}, {β,δ} to the other. It passes the single-move test, has no cross merge, and fails T₂. The remark "conflict-free M … for such targets" misuses (2); it is true via ↑F(s) directed.
3. The race model is non-cancelling, unlike async's `race`. Say so, and explain that the continuation is duplicated per winner. Define the target N of the speculative example explicitly.
4. Thin "theorems": thm:rigid, cor:fusion, thm:local (the directed link criterion). Downgrade some, or say what is new against HaglundWise08, FahrenbergLegay14, JNW96, Malcolm90.
5. Density; notation collisions (T, F, A, Z, M, L, R, I, S, E). Suggested renames: T_f→Θ_f, F→Φ, A→E, R→Ρ, Z(s)→ζ_M. A_n is used before its definition.
6. §7.4: who keeps a "linear summary of work"? Give one scenario or shorten.
7. Mechanisation table (statement / Lean scope / extra hypotheses); Lean is v4.29.0-rc1; no artefact DOI.

## Presentation notes
- §1: about 20 forward refs in the bialgebra paragraph; race material is premature; lead with fig:firstcut and parity migration.
- s05: W omits first arguments; say so.
- s04: ∂₂ vs ∂◇∂ is excellent; l.314–323 is disconnected.
- s03: the longest; A is overloaded at l.283–289; division (5)(6) could be remarks.
- §6: display Run/Wait in eq:frames; "keyed" used before it is defined.
- §7: the opening roadmap is too long; move races after prop:conflict-test.
- Related work: species/Yorgey, Hinze–Jeuring zippers.

## Minor
"arguments of r" / "in w" (s09 l.289); r_f (s06 l.196); "targets"→"sources" (s09 l.797); \hat vs \widehat; "configurations form a PES" (should be the events); the arXiv proposition numbers (s09 l.1021); ArdilaOwenSullivant cite for a trivial fact; label prefixes (taste); "This is a semantics paper" reads abruptly (taste).

## Acted on (this round)
- Concern 2: intro and §7 now say "for races"/"between races"; the counterexample was added after prop:conflict-test; the proof (2) join phrasing is fixed. The remark became a STRENGTHENING: thm:local's conflict-free clause now needs only M conflict-free (↑F(s) is directed by lifting). Mechanized as `directed_source_iff` (no UniqueTops, no Directed N) via `Bij.directed`.
- Concern 3: the race is non-cancelling; async's cancellation is set aside; the continuation is copied per winner; "events form a PES"; the example target is J(P′), constructed explicitly; "cover of the state after the left's finish".
- A_n is defined in §2. Fixed run/wait leftovers in s09 and s06.
