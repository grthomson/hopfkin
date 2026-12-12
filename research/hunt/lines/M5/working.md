# M5 working

Seed: comonads/monads for Cell and resumption. Outcome: card-1 (checkpoint comonads).

- (F) future container: shapes (P,A), positions Cell_A P, ↓c = (P∖done, active), ⊕ = ∪.
  (H) history container on J(P). ∥ = product, i.e. the Hancock tensor.
- `python research/hunt/lines/M5/dc_check.py`: 88 posets n ≤ 5 plus chain4, anti3, N and 2+2,
  0 failures. Par = product, 0 failures. C-auto 27 vs 21.
- `lake env lean research/hunt/lines/M5/Future.lean`: clean. It proves futureEquiv, plus_empty,
  empty_plus and plus_assoc (pointwise).
- (b) monad side: nothing beyond restating resume_effectful (refuted.md 3–4).
- Risks: C-shadow (set-level; uses coassociativity only) and C-prior (GKT décalage plus
  Ahman–Uustalu may already cover the configuration level).
