# Hunt brief: internal track

Same contract and claim-card format as research/hunt/BRIEF.md, except where stated below.

## Goal
Unify, abstract, improve or extend the EXISTING P17 framework, keeping the bialgebra, so that
its meaning for programs and datatypes becomes clearer. The framework is:
- Hopfkin/Dissect (Lean);
- haskell/ (Dissect checkers);
- specs/P17-dissection.md (and specs/P17-exploration.md for Δ9 C);
- paper/P17-theorems.md.

Making the code smaller is not a goal. Proof theory is out of scope.

A card succeeds if it gives one of:
- (a) **Unification:** one statement from which at least two existing results follow, with a
  reading that explains why they belong together.
- (b) **Alternative:** a different construction of an existing object or operation that keeps the
  bialgebra and has a clearer or more natural programming interpretation.
- (c) **Extension:** a new instance or case, of independent interest, where the framework still
  works and means something.
- (d) **Abstraction:** a universal property or characterisation that makes an existing
  construction canonical rather than chosen.
Say which of (a)–(d) the card claims.

## Contract
As in BRIEF.md:
- Real attempts. Adversarial review stays on. "Nothing survived" is a valid, reportable outcome.
- Every claim carries a status: conjectured / checked (say what was checked) / proved (written
  proof) / mechanised (Lean, no sorry).
- For each claim, list which steps are backed by a proof, a Lean lemma or a check, and which are
  not. A check is evidence, not a proof.
- Say "Hopf" only where the antipode is used.
- Checks stay small: the controls plus unlabelled posets up to about 5 elements. No random testing.
- Tools: use research/hunt/lib/posets.py and the haskell/ checkers. Do not write a new per-seed
  poset toolkit; short scripts importing the library are fine.
- Scratch Lean only under research/hunt/lines/<seed>/. Never edit Hopfkin/, haskell/src, specs/,
  paper/. Commit nothing.

## Controls (every card fills the full table: BRIEF.md's seven rows plus these three)
| control | object | what the claim says there |
|---|---|---|
| C-lin, C-anti, C-N, C-auto, C-root, C-shadow, C-prior | as in BRIEF.md | as in BRIEF.md |
| C-code | the existing framework | Name each existing Lean declaration, Haskell function or P17-theorems row that the card unifies, replaces, extends or characterises. |
| C-trivial | the generalisation | A generalisation must have at least one new instance of independent interest, else it dies. (Precedent: the quasi-order generalisation, withdrawn.) |
| C-reading | a programmer / a datatype | In two or three sentences: what the result means for a programmer or a datatype, and what it improves over the current reading. If nothing improves, the card dies. |

## Seeds (one explorer each)
- **G1 One formulation.** Can the sum, ∥, ;, B₊ and ∘ laws, the substitution theorem and the
  growth law all be read off the status-classifier formulation (Classifier.lean,
  StatusMatrix.lean) plus one gluing lemma? What does that single formulation say a partial
  execution is?
- **G2 The family of status structures.** Which allowed-pairs relations R give bialgebras (cf.
  Δ9 C2)? Place McBride's dissection, our cells and configurations, and the hunt's ST kernel
  (research/hunt/review/S2S8) in this family. Does each R correspond to a natural notion of
  partial run, and does the ST kernel follow from the matrix law for some R?
- **G3 A better ∘.** The S1 card (C) (research/hunt/lines/S1/card-1.md; reviews in
  research/hunt/review/S1-1/) shows lexicographic inlining can never commute with checkpointing.
  Find a substitution that does (chunks may be half-run), so that A7 becomes a genuine
  cointeraction. Say what it means for inlining a subprogram mid-run, and whether it explains
  `rep_unfolds`.
- **G4 A universal property.** Is Cell P free or cofree in some natural category (cf. Δ9 C1,
  precubical sets; ordered containers; Abbott et al.'s ∂)? Is dissection an adjoint or a
  derivative there? Check against Kock 2017 and directed containers before claiming.
- **G5 Holes.** Connect P17 to hopfkin's core hole calculus (Hopfkin/Core: site-keyed holes,
  fill-and-resume, revision, negative results). Is fill-and-resume a coaction or comodule of the
  Cell or Config bialgebra on hole states, and do keyed logs fit there? The outward seed S7 was
  abandoned: read research/hunt/lines/S7/refuted.md and working.md first.

## Claim card format (research/hunt/lines/<seed>/card-1.md; at most one card per seed)
Statement (self-contained, definitions inline) · Kind ((a)–(d)) · Structure used (product /
coproduct / antipode / cointeraction) · Controls table (all ten rows) · Status · Kill test ·
Why a PL person would care.
Proof sketches, definitions and check scripts with their output go in derivations.md; failed
conjectures go in refuted.md, each with the refuting control or check; keep working.md under one page.
