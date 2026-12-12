# M4 derivations

## (U) uniqueness — proof sketch (Lean `split_unique`)
m ∈ Img ⇒ m = den t s (`img_den`). By `fold_split` for each Sᵢ: Sᵢ(den t s) = Spl t s
(Spl and den do not depend on the split: `spl_with`, `den_with`). Hence S₁ m = S₂ m.

## (E) existence — proof sketch (Lean `exists_iff`)
⇒: as (U), S(den t s) = Spl t s, so equal denotations give equal Spl.
⇐: take `canon`. Resumable: canon(den t s) d p ⇔ ∃ t' s', den t s = den t' s' ∧ Spl t' s' d p
⇔ Spl t s d p (KerCond). Then `laws_of_resumable` (UnitLaws transported, `img_with`).

## Linear vs relational (C-shadow) — `kercheck.py`
Output: 88 unlabelled posets ≤ 5; set logs relational KerCond 0/6 bad; multiset logs relational
KerCond 24/40 bad; linear identity Δ_deconcat L(P) = Σ_D L(P|D)⊗L(P|Dᶜ) true on all 88 and on
both labelled controls; a∥(a;b) vs a;(a∥b): set logs equal, KerCond bad (1/1), multisets differ;
C-auto: multiset logs 90·a⁶ vs 60·a⁶.
Proof of the linear identity (classical): a linear extension w of P cut at position k gives the
down-set D = first k events, w = w₁w₂ with w₁ ∈ L(P|D), w₂ ∈ L(P|Dᶜ); bijective.

## Reading of `pcata`/`run_fold` (no theorem): see refuted.md #2.
