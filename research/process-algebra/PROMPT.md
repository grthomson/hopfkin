# Brief: Hopf algebras, Hopf monoids and species against classic process algebra

Source of questions: Luca Aceto, "Some of My Favourite Results in Classic Process Algebra",
BEATCS Concurrency Column 81 (2003), https://staff.ru.is/luca/BEATCS/column81.pdf

## The question
Our bialgebra H: basis finite (labelled) posets, product ∥, coproduct Δ = sum over down-sets, antipode S;
also the ordinal sum ; and the named version (Hopf monoid in species, Aguiar–Mahajan). Counting semantics are
quotients H/K, K a graded ideal with ΔK ⊆ K⊗H + H⊗K. Can this structure ANSWER, REFINE or give a counted
analogue of any result or open problem in the column? Say so plainly where it cannot.

## Leads, most promising first (test them; do not assume them)
A. Result 12 (Tschantz: theory of languages under concatenation and shuffle; ST-traces) and Problem 17
   (multiplicities over semirings, measures of non-determinism, scheduling, cost). Our Theorem 10.1 says counted
   ST-observations are linearly independent on series-parallel programs. What does this give for languages with
   multiplicities (ℕ- or ℚ-weighted languages, series under concatenation and shuffle)? Is there a
   weighted Tschantz theorem: equations valid for all substitutions of weighted languages = bimonoid laws +
   linearity? Watch substitution: ordinary words with multiplicity against ST-words is the crux.
B. Result 7 (Moller; Milner–Moller unique parallel decomposition). H/K is a polynomial algebra (Leray).
   What decomposition theorem does this give for programs modulo counted observers? Primes are
   generators over ℚ, perhaps not programs: is that real unique decomposition, or weaker? Which cases of Moller's use
   of decomposition have a counted analogue?
C. Result 3 and Problem 8 (left merge, communication merge). (x⌊y)⌊z = x⌊(y∥z) is the half-shuffle
   (Zinbiel / commutative dendriform) law, and communication merge suggests (commutative) tridendriform algebras.
   Does freeness of these algebras, or the operadic structure, say anything about completeness of the axioms, or
   about necessity of the auxiliary operators, for LINEAR (trace-like, counted) semantics? Bisimulation is
   branching: + is idempotent and prefix does not distribute over it. State where the linear method stops.
D. Results 5 and 8, Problem 14, as time permits: split-2/ST congruence and refinement; expressiveness (which
   orders or functions ;, ∥ and further operations define) via sub-Hopf-monoids or species.

## Read first (project)
- paper/P17-final-draft-20261712/sections/s097-observers.tex (Theorem 10.1, Proposition 10.3), s05-bialgebra.tex
- research/hunt/HANDOFF.md (what is dead, and why), research/leverage/run-3/IDEAS.md (skim)

## Standards
- Apply the shadow test: if forgetting multiplicities leaves the same statement with the same proof, it is
  set-level; say so. What survives usually concerns linear relations between programs.
- State the known theorem used and its exact hypotheses. Idempotent + kills counting: 0 = 1 in any ring where
  1 + 1 = 1. Never apply a ℚ-linear result to bisimulation classes without dealing with this.
- Label claims PROVED (proof written out), CHECKED (bounded computation), CONJECTURED, KNOWN (source read),
  KNOWN-UNREAD (abstract or summary only). No novelty claims; list the searches made.
- Do not confuse the parallel product with logical Mix, or admissible cuts with logical Cut. The antipode is not an inverse program.
- Look for prior art on each surviving idea: at least Hopf algebras in process algebra/concurrency, weighted
  languages and shuffle (Clemente CONCUR 2024 is one lead), dendriform algebras and left merge.

## Output, in research/process-algebra/ only
- REPORT.md, at most 1500 words: a table (column item | what our structure says | status | survives shadow?), then
  the best one to three results in full with proofs, then what failed and why, then searches and sources.
- Any check scripts, each finishing in about a minute.
