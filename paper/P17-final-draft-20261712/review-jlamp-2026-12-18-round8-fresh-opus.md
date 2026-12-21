# Round 8: fresh Opus reviewer, full paper

Verdict: major revision.

Strengths:
- rigidity;
- reduction to McBride on chains;
- general stack and free-monad zipper;
- exact runs and resume;
- conversion theorem;
- careful status labelling.

Proofs checked, no errors found: status-antipode, prop:remainder(2), the noncommutativity example, rigid, local (conflict-free case), detect, fusion, and the Appendix B masks and counts.

Errata (all fixed):
- p undefined in the proof of prop:antipode-division(2);
- the history-projection proof wording was reversed;
- Dep(v) is series-parallel iff the shapes occurring in v are;
- the transport claim for H_z had no proof (one line added).

Weaknesses:
- Notation overloaded: F, T, A, d, Z/B.
- Interleaving semantics should be stated early (scope sentence added).
- Lean coverage is partial; no artefact DOI.

Coherence:
- Conflict thread is weak: there is no theorem about races.
- "T_i = ∂_i on states" holds by construction.
- Several core results do not use the bialgebra; "organises" is partly vocabulary.

Peripheral for JLAMP: QSym/Berg-Serrano, refinement, the Stanley footnote, CAT(0).

Wants a single statement of what is new and what is repackaged.
