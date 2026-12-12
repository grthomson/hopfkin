# S1 working notes (resumed session)

State found: derivations.md, refuted.md (R1-R8), s1_check.py / s1_check.out present; card-1.md
referenced by derivations.md but never written.

This session:
1. Re-read the paper proofs of derivations §1 (counits, coassociativity), §2 (cointeraction
   bijection), §4 (c1) and §5 (d1, d3) step by step. No gap found. Two points made explicit:
   - (c1) uses that a one-sided inverse in the group G is two-sided (G is not commutative,
     Δ is not cocommutative).
   - (d3) needs 𝒜(P) to be a *set* of groupings with acyclic quotient (coefficients 0/1);
     class connectivity is not assumed: the only groupings of the fork with P|∼ ≅ C₂∥• are
     {01|2} and {02|1}, both connected.
2. Audited s1_check.py: `cointeraction` and `check_coassoc` compare multisets of iso-class
   triples in the right tensor order; `adm` uses comparability-graph connectivity (rel is
   transitively closed). Not re-run (output on file; AGENTS.md: no rerun of an unchanged command).
3. Corrected two control readings in derivations §7 (C-anti wording; C-root now compares with
   Ahman-Uustalu directed containers as BRIEF asks).
4. Wrote card-1.md. Headline is the one thing that is P17-specific and adds a status upgrade:
   paper/P17-theorems.md §9 last row ("checked ≤ 5, conjectured in general") is PROVED on paper
   here; plus the sharpness no-go explaining *why* the A7 module version had to fail.

Honest weak points, carried into the card:
- Structure (§§1-3, c1) is an instance of CEFM 2011 / FFM 2017; reduction to posets argued,
  not checked against FFM's text.
- The no-go (d3) is set-level (C-shadow) - it uses the cointeraction only as a multiset identity.
- Nothing mechanised.

Line status: one card, then stop.
