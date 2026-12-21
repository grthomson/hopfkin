# Round 5 (Sonnet, light): sections 6-7 after the proofs and the compression of section 7

Verdict: minor revision.

Strengths:
- thm:exact is the strongest result.
- The comodule square for U.
- thm:local and thm:detect, with the omega obstruction.
- The dichotomy of cor:least-detect and thm:history.
- The section is careful about its limits.

Proof gaps:
- genstack: on a chain, the running positions form an antichain (from legality). State this.
- freezip: the focus is a node with ready arguments, and the path runs through Wait nodes. State this restriction.
- thm:exact: injectivity uses positional slots and R=1. State the "each destination listed once" corollary.

Haskell figure:
- fig:pcata is not self-contained: Cel, begin, allDone/toC, next, Start and Finish are undefined.
- The F+ constraint is not visible in the type.

Step law:
- Correct, but it is a reformulation. Cite open maps (Joyal-Nielsen-Winskel) and the discrete opfibration.

Presentation:
- sec:obs-alg is too dense for programmers. Move "What a detecting summary records" earlier.
- Add one sentence linking T_1 to the one-hole derivative in genstack.

Conflict and unity:
- The paper mostly reads as one paper.
- The Temporal citation is a gesture: say that a linear event log is a history in T_s M.
- The abstract phrase "need a scheduler" is opaque.
