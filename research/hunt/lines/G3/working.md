# G3 working — ABANDONED (no card)

Goal: a substitution whose cointeraction with Δ admits half-run chunks (A7 genuine).

Outcome: no such substitution in the cointeraction shape (Δ⊗id)δ' = m^{1,3}(δ'⊗δ')Δ.
- Positive (set-level): in-flight pairs (∼, D) = saturated triples (D,∼₁,∼₂) × bridge regroupings
  of P/(∼₁⊔∼₂) (half-run chunk = connected height-2 bridge of done sub-chunks below pending ones).
  check: `python research/hunt/lines/G3/bridge.py` -> triples 5427 mismatches 0 (posets ≤ 5).
- No-go: bridges depend on cross relations Δ forgets; C₂ vs •• share the RHS term •⊗•⊗(•∥•) but
  have 2 vs 1 in-flight pairs (same script). So half-run chunks cannot enter any identity
  factoring through Δ; S1 (C) is the cell-level form of this.
- Weak quotient P//∼: cells yes, counit fails (fork). Start/end doubling: parity obstruction.
- rep_unfolds: reading only — a half-run sequential copy is a bridge; Δ forgets its cross edges,
  so the done part is not uniform copies (rep_not_closed). Parallel copies never bridge.

Why abandoned: the only surviving statement is a set-level bijection (dies on C-shadow) and is not
a cointeraction. Details: derivations.md; failures: refuted.md (R1–R5).
