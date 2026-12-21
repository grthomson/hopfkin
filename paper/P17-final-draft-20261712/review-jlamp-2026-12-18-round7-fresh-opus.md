# Round 7: fresh Opus reviewer, full paper (read from the sources)

Verdict: major revision.

Strengths:
- thm:rigid answers McBride's remark that dissection needs a total order.
- The chain rule, with Haskell types.
- genstack and freezip.
- thm:exact.
- Fusion at cuts.
- Detection quotients and omega.
- Honest mechanisation scoping.

Proofs checked, no errors found: status-antipode, rigid, lifting, local, detect, least-detect, history, seq/cocycle, the noncommutativity example, and the Gamma involution in Appendix B.

Weaknesses:
- Proofs too thin for thm:bialgebra, thm:mark, thm:exact (the special cases of def:pcata) and thm:chain.
- The antipode's role in division is mostly interpretive.
- T_i as "∂_i on states" is notational beyond open maps.
- The refinement counts are computational; state them as such and say how to reproduce them.
- No artefact DOI.

Coherence:
- §7 reads as a second paper. Conflict arises only through the history tree, and there is no programming scenario (effects, choice) that produces it.
- The bialgebra is decorative in §6 and §8; scale back the claim.

Notation: heavily overloaded (M, D, p, q, F, A, r, e). Add a notation table.

Proposed cuts: thm:history, thm:refinement, the parallel check, and parts (2), (5), (6) of prop:antipode-division.

Cosmetic:
- Labels do not match statement kinds.
- Industry documentation is cited.
- State that this is a semantics paper (no performance claims).
