# G1 working (one formulation)

Status: DRAFT card in card-1.md (kind (a)).

Statements
- GL (block gluing): for labellings g, h of nonempty blocks with every g-position below every
  h-position: all cross pairs allowed <=> ok3(cls g, cls h). (cls: all d -> d, all p -> p, else a.)
- Reading: a module seen across a complete dependence is one task in state cls; "a" from outside
  = in flight (mixed), whether or not anything inside is active. Sigma = class-closure of Sigma2.
- Cell growth (new instance): Cell(grow S P) ~= Cell P + {d,a} x Cell(P \ downset(S)).

Checks
- `python research/hunt/lines/G1/g1check.py` ->
  GL on Sigma, n<=5, all labellings: 289179 cases, 0 failures; GL with Sigma2 labels: 38756, 0;
  cell growth graded by #active, n<=4 all S: 307, 0; seq law C_{P;Q}=C_P+C_Q-1, n+m<=5: 71, 0.
- `lake env lean research/hunt/lines/G1/GL.lean` -> no output (GL mechanised, no sorry).
- `python research/hunt/lines/G1/r2.py` -> 5 of 16 class-vectors have >1 status matrix (R2).

Refuted: R1 (sum and subst not from GL alone), R2 (class vector does not determine M), R3 (GL
fails for empty blocks). Main weakness: C-shadow (GL is set-level).
