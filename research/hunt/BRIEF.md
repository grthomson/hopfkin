# Hunt brief

## Goal
Find a meaningful, unifying or wider consequence or application of the P17 bialgebra
(Config/Cell over a dependence order; sum, ∥, ;, B₊, ∘; status matrices; cointeraction),
of interest to PL / datatype-generic programming. The bialgebra must do work.
Proof theory is out of scope.

## Contract
- Real attempts. Adversarial review stays on. "Nothing survived" is a valid, reportable outcome.
- Encouragement licenses breadth, never substitutes for checking.
- Every claim carries a status: conjectured / checked (say what was checked, e.g. the controls and unlabelled posets ≤ 5) / proved (written proof) / mechanised (Lean, no sorry).
- For each claim, list which steps are backed by a proof, a Lean lemma or a check, and which are not. A check is evidence, not a proof.
- Say "Hopf" only where the antipode is used. Prefer algebraic/semantic statements to counting.
- If the bound or theorem you seek is vacuous, look at its dual/transpose/opposite before giving up.
- Proofs are the goal. Computer checks are for sanity and for finding counterexamples, so keep them small: the controls, plus unlabelled posets up to about 5 elements. Do not push the size up. No random testing.

## Controls (every claim card must fill this table)
| control | object | what the claim says there |
|---|---|---|
| C-lin | a chain (linear order) | should reduce to McBride / Joni–Rota; say exactly to what |
| C-anti | antichain | should reduce to the CK core image (Kock 2017); say exactly to what |
| C-N | N-poset (non-series-parallel) | must be meaningful here |
| C-auto | (a;a)∥(a;a)∥(a;a) vs (a;a)∥((a∥a);(a∥a)) | does it separate them? |
| C-root | rooted order | compare with directed containers (Ahman–Uustalu) |
| C-shadow | set-level shadow: same operations, no linearity / coassociativity / antipode | if the claim survives unchanged, the bialgebra is ornament: claim dies as "not bialgebraic" |
| C-prior | known results | not an instance of: Joni–Rota incidence coalgebra; Schmitt (antipode = Möbius); Takeuchi; Aguiar–Bergeron–Sottile (QSym terminality); Kock 2017; Abbott et al. ∂; McBride; Bird et al. 2013; Cartier–Foata/heaps; Lodaya–Weil SP rational languages |

## Seeds (one explorer each; deliberately distant)
S1 Characters as semantics: character group, convolution = sequencing, A7 cointeraction as substitution action ("B-series for parallel programs").
S2 Derivatives: is dissection a Brzozowski/Antimirov derivative for SP pomset expressions; is Cell the derivative automaton (Lodaya–Weil; pomset automata)?
S3 Build systems: BSalC Def 3.1 resumption correctness as a coalgebra/comodule morphism; dynamic dependencies as growth steps.
S4 Provenance: status matrices over any commutative semiring as how-provenance of partial runs (Green–Karvounarakis–Tannen).
S5 Reversibility: does the antipode do more than (−1)^k here — e.g. causal-consistent undo? Must use more than Möbius.
S6 Duality: identify the graded dual of the Cell bialgebra; is it a known algebra of operations/traces?
S7 Holes: fill-and-resume (Hazel-style live programming) as a coaction.
S8 Free: no seed. Find the most consequential thing you can.

## Claim card format (research/hunt/lines/<seed>/card-<n>.md)
Statement (self-contained, definitions inline) · Structure used (product / coproduct / antipode / cointeraction) ·
Controls table · Status · Kill test (what would refute it) · Why a PL person would care (one paragraph).
Proof sketches, definitions and check scripts with their output go in derivations.md, not in the card.
Conjectures that failed go in refuted.md, each with the control or check that refutes it.
