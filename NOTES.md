# NOTES

## Axiom audit (2026-12-06, commit 4f616af, `#print axioms`)

```
'Hopfkin.instance_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.instance_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.instance_sound_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.instance_count_symbolic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.N1_naive_count_unsound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.N2_positional_not_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.N4_conditional_strict' depends on axioms: [propext, Quot.sound]
'Hopfkin.TraceEq.perm' does not depend on any axioms
'Hopfkin.TraceEq.of_perm' depends on axioms: [propext]
'Hopfkin.TraceEq.append' depends on axioms: [propext]
'Hopfkin.TraceEq.symm'' does not depend on any axioms
```

Only Lean's standard axioms. No `sorryAx`; no `Lean.ofReduceBool` (the `decide` proofs of
N1, N2, N4 are kernel-checked, not `native_decide`). `Classical.choice` enters through
Mathlib's `Finset` (decidable-equality instances on `Finset`), not through our proofs.

T0 addendum (2026-12-07):

```
'Hopfkin.HasType.substG' depends on axioms: [propext, Quot.sound]
'Hopfkin.preservation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.no_wrong' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.stuck_on_holes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.graded_result' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.GHasType.static' depends on axioms: [propext, Quot.sound]
'Hopfkin.grade_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.counts_from_types' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.eval_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.eval_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.fundamental' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.normalise' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.resume_plug_typed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hopfkin.diamond_typed' depends on axioms: [propext, Classical.choice, Quot.sound]
```
