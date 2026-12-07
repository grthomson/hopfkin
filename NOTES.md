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

## Pure holes (Thm 2a, empty bound): design (2026-12-07)

**Why equality fails.** With an empty bound two evaluation rules proceed past the hole, and
both leave filler *code* under a suspension where the rerun has its *value*:
- liveness: `letbox x = ?u in box x` resumes to `box (opn (box 5))`, reruns to `box 5` (N9);
- β with an indeterminate argument: `(λx. box x) ?u` resumes to `box ((λy.y) 5)`, reruns to
  `box 5` (N9b).
Both are kernel-checked in `Core/NegativePure.lean`. So the theorem is stated up to ≈.

**The relation.** A mutual inductive, parameterised by `E`:
- `Sim t₁ t₂`: congruence for every constructor; `val`: both closed, both evaluate with the
  empty log to `HSim`-related values; `trans`.
- `HSim v₁ v₂` on completed values: `const`, `pair` (componentwise `HSim`), `box` and `lam`
  (contents related by `Sim`).
Putting `trans` in `Sim` and head information in `HSim` avoids a head-inversion lemma through
`trans` (results are related head-first by construction).

**Lemmas, in order.** `Sim` preserves `occ` (so closedness) and `tag` (via `eval_tag`); the
substitution lemma (closed `val` terms are untouched by `substG`); `HSim → Sim`; a closedness
lemma for evaluation results without `Known` (`eval_ck` needs `Known`).

**Simulation (complete terms, right to left).** `Sim t₁ t₂`, both complete, `eval t₂ = (r₂, l)`
⟹ `eval t₁ = (r₁, l)` with `HSim r₁ r₂`. Outer induction on fuel, inner on the derivation.
Complete terms give completed results, so nothing is pending: no blocking, no liveness, β always
fires; only the head of each result matters.

**Thm 2a, pure.** Adapt `resume_effectful`. Conclusion: resume reaches `v₁` with `HSim v₁ v`
and `lp ++ lr ≡ lf`. New cases: liveness (`Sim (opn (fill r₀)) W` by `val`; silence because
the filler is pure and `footAll r₀ = []`), β with a pending-free indeterminate argument
(`Sim (fill ra) RA` by `val`). Elsewhere the IH's `HSim` replaces equality, and the simulation
lemma carries the rerun across.

Estimated 800–1200 lines. Risk: ergonomics of mutual structural recursion in Lean.
