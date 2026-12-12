# G5 derivations: Core logs (Mazurkiewicz traces) vs the P17 Config coproduct

## 0. Definitions
- Labels Σ; I ⊆ Σ×Σ symmetric. Core's `EffCtx.indep` may be reflexive (E₀ is all-true), but a
  swap of two equal adjacent labels is the identity, so `TraceEq I = TraceEq (I ∖ diag)`
  (Core/Trace.lean). Below, I means I ∖ diag (irreflexive, as in Mazurkiewicz).
- M = M(Σ, I), the trace monoid. Deconcatenation: Δ_M[w] = Σ_{([u],[v]) : [u][v] = [w]} [u]⊗[v],
  each pair once. Core's `TraceEq I (lp ++ lr) lf` (conclusion of `resume_plug`,
  `resume_effectful`) says exactly that [lp]⊗[lr] is in the support of Δ_M[lf].
- P a finite labelled strict order (an event order). P is **I-consistent** if incomparable
  elements have equal or I-independent labels. Then all linear extensions of P have label words
  in one trace class; call it Φ(P). (Swaps of adjacent incomparable elements connect all linear
  extensions: `Swaps.runs_connected`.)
- Δ_C(P) = Σ_{D downset} P|D ⊗ P|Dᶜ (P17 Config coproduct, with multiplicity; `posets.delta`).
- P is **keyed** if (i) no two incomparable elements share a label (no autoconcurrency) and
  (ii) the order of P is the transitive closure of its comparable pairs with dependent or equal
  labels.

## 1. Theorem (G5-T). For I-consistent P: (Φ⊗Φ)Δ_C(P) = Δ_M Φ(P) iff P is keyed.
Proof sketch.
1. (Every downset gives a factorisation.) For D a downset, a linear extension listing D first
   exists (`KeyedLogs.osum_log`), so ([P|D],[P|Dᶜ]) is a factorisation of Φ(P). Hence
   supp LHS ⊆ supp RHS always. [proof; Lean lemma `osum_log` for the order-theoretic part]
2. (Keyed ⇒ equality.) Under (i), same-label elements form chains in P, so elements of P are
   identified canonically with events (label, k-th occurrence) of any linear extension word w.
   The dependence graph dep(w) orders dependent/equal-label pairs as in w; these pairs are
   comparable in P (I-consistency + (i)), so dep(w) ⊆ P, and by (ii) dep(w) = P.
   Mazurkiewicz: factorisations [u][v] = [w] ↔ downsets of dep(w) bijectively. [CITED, Diekert–
   Rozenberg, Book of Traces ch. 2; not mechanised] So D ↦ factorisation is a bijection and every
   coefficient is 1. [proof given the citation]
3. (Not (ii) ⇒ inequality.) Assume (i). The map of step 2 is still injective (D is recovered as
   an event set). dep(w) ⊊ P, so dep(w) has a downset that is not a P-downset; its factorisation
   is not hit, so supports differ. [proof given the citation]
4. (Not (i) ⇒ inequality.) Let x ∥ y share label a. A := (↓x ∪ ↓y) ∖ {x, y} is a downset;
   D₁ = A∪{x}, D₂ = A∪{y} are distinct downsets. For any linear extension o_A of A and o_R of
   R = P ∖ (A∪{x,y}), the word o_A·a is a linear extension of both P|D₁ and P|D₂, and a·o_R of
   both complements (x, y are maximal in D₁, D₂ resp. and minimal in the complements). So D₁, D₂
   give the same pair, LHS has a coefficient ≥ 2, RHS has all coefficients 1. [proof, elementary]

Product (remark, not a claim): if alph(P) × alph(Q) ⊆ I, then P∥Q is I-consistent,
Φ(P∥Q) = Φ(P)Φ(Q), and Δ_M is multiplicative on such products, matching `configParT`. Outside
that case (k[M], concatenation, Δ_M) is not a bialgebra (refuted.md G5-R3).

## 2. Checks (`traces.py`, `traces3.py`; posets from `research/hunt/lib/posets.py`)
`python traces.py` (I = all distinct pairs, and I = ∅):
```
a I=all: posets 87, I-consistent 87, linear-equal 5, support-equal 87, keyed 5, keyed!=equal 0
a I=none: posets 87, I-consistent 87, linear-equal 5, support-equal 87, keyed 5, keyed!=equal 0
ab I=all: posets 233, I-consistent 233, linear-equal 14, support-equal 67, keyed 14, keyed!=equal 0
ab I=none: posets 233, I-consistent 102, linear-equal 30, support-equal 102, keyed 30, keyed!=equal 0
5||5 (dup) : LHS a⊗a coefficient 2, RHS 1
a<b indep  : RHS has the extra term b⊗a
N (1 label): LHS 1,2,2,2,1 vs RHS 1,1,1,1,1
```
`python traces3.py` (labels a,b,c; I = {a–b}; n ≤ 3):
```
abc I=a-b: posets 118, I-consistent 81, linear-equal 32, keyed 32, keyed!=equal 0
C-auto: phi equal True #Config 27 21 keyed False False
```
Ranges: one label n ≤ 5; two labels n ≤ 4; three labels n ≤ 3. No mismatch between "keyed" and
"linear-equal" anywhere.

## 3. Reading in Core
- `Fill.lean` `dup` with filler `eff 5`: the two instances are concurrent events with the same
  label (event order 5∥5). Core logs it as [5,5]; 4 checkpoints vs 3 trace splits (step 4).
- Site-keyed instance names (`NegativeThm.N2`, order-invariant) make labels (k, inst) distinct,
  which gives (i). `KeyedLogs.keyed_split` is the case "all labels distinct, I = incomparability"
  of step 2 (Φ(P) = Lin P as one trace class).
- Not mechanised: Core has no event-order semantics for terms, so "the event order of a
  program" is not a Lean object; the link to `resume_plug` is a reading, not a theorem.
