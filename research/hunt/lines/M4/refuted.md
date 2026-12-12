# M4 refuted / withdrawn

1. **"The SP term algebra with syntactic splits is the initial object of the category of resumable
   interpretations (as H_R is initial among (algebra, cocycle) pairs)."** Refuted: the free term
   algebra `SPTerm` violates `UnitLaws` (`seq nil leaf ≠ leaf`), so it is not an object. The
   initial object would be a quotient by the unit congruence; that the syntactic split descends to
   it is not proved (no Lean lemma). Replaced by the card's uniqueness/existence statement, which
   needs no initial object.

2. **"`pcata` is the unique morphism out of an initial Cell/Config bialgebra."** Refuted as
   posed: `Cell`/`Config` are state spaces (sets of down-sets/labellings), not algebras for the
   signature (nil, leaf, ;, ∥, rule), so there is no morphism *out of* them. What holds
   (`VT.run_fold`): `VT M` is the free algebra for the signature over `M` (terms with values in
   place), `VT.den` is the evaluation induced by `A`, and each `Step` is one instance of the
   algebra law; `pcata = cata` is then uniqueness of the catamorphism (`SPTerm.fold_unique`). No
   bialgebra (either sense) is used — `Sched.lean` says so itself. Reading only; no new theorem.

3. **"Config P is the free commutative applicative over the dependency order P."** Refuted:
   an Applicative computation has no data dependence between its effects, so every subset of
   performed effects is a consistent state; its state space is Config of the *antichain* (2^n).
   Control C-lin, chain a<b: |Config| = 3 ≠ 4. The order needs sequencing with data flow (`;`),
   i.e. bind. The defensible match is weaker and known: Config P = consistent partial builds of a
   static-dependency (BSalC "Applicative task") build graph P — a restatement, no new theorem.

4. **"Selective is the boundary: SP `sum` (p+q) is Selective's conditional."** Refuted as
   posed: every P17 theorem quantifies over a *given* shape `s : Shape t` (`Config(p+q) ≃
   Config p + Config q`), i.e. the branch is chosen before running; Selective's `select` chooses
   at run time from an earlier effect's value. No P17 object models a run-time branch, so there is
   nothing to compare.

5. **"Multiset logs (linear extensions with multiplicity) are a resumable interpretation (relational
   sense)."** Refuted by `kercheck.py`: relational KerCond fails on 24 of 40 classes of unlabelled
   posets ≤ 5. (They are resumable in the *linear* sense — card, C-shadow row.)
