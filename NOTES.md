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

## Earlier programme (not part of the current paper)

Results from the Hopf-algebraic account of distributing graded derivations; none is mechanised.
Moved here from the claims ledger on 2026-12-07.

| Result | Statement | Status |
|---|---|---|
| Prop. D | without grades, copying an input breaks the input coaction (degree argument) | proved |
| Lemma 1 | graded box against contraction: Δ(a·b) = Δ(a)Δ(b) in k[x] (Vandermonde) | proved for the grade algebra; tree-level lifting open |
| Lemma 2 | box against box realises nest; flat vs uniform plans related by cointeraction | proved for the grade algebra; tree-level lifting open |
| Lemma 3 | weakening against box: grade 0 is the counit | proved |
| Lemmas 4–5 | linear steps and permutations preserve inputs but not all prunings (principal ⊗: 2q + q² vs q) | proved by example |
| Prop. A | divided powers ≅ monomials over ℚ (interchangeable vs distinguishable uses) | proved |
| Prop. B | forgetting labels is a Hopf morphism with no section over ℤ | stated (standard); symmetry-breaking cost conjectured |
| Prop. C | caching a delegated result is sound exactly for group-like outputs | proof sketch; leakage checked on tiny groups |
| Prop. E | conservation and locality of external rules via component relations | proof sketch |
| Resource filters | edge-local restrictions on Δ keep coassociativity; budget cutoffs and depth-dependent rules break it | checked on 90 random coloured forests |
| Graded Faà di Bruno | nested graded holes: plan polynomial f(g(h)) with grades as exponents | checked for (n₁, n₂) = (2,3), (3,2), (2,2) |
| Schedule identities | strict/weak order polynomials under Δ, δ and reciprocity | checked on all 242 labelled posets with ≤ 4 elements |
| Main conjecture | graded input preservation and cointeraction under cut elimination | conjecture |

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
