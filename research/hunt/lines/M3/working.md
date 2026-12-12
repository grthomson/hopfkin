# M3 working (bialgebraic operational semantics)

Two meanings: **TP-bialgebra** = Σ-algebra + B-coalgebra on one carrier, compatible with a GSOS law
ρ: Σ(X×BX) → B T X (Turi–Plotkin). **Hopf-sense bialgebra** = (V, ∥, Δ) on a vector space (no antipode used).

Conjectures / steps
- K1 The Cell machine is a GSOS law over syntax {atoms, ∥, ;} with pointer-ST labels. REFUTED (see refuted.md):
  the pointer of a termination is not a function of the term state (a⁺∥b⁺ witness).
- K2 It is a positive GSOS law over Σ_M = {a, a⁺, 0, ;, ∥_m (m ∈ {L,R}*)}, labels {+a, −i, ✓}; its complete-run
  series (absolute pointers) = S2S8 Φ. CHECKED: `python -I gsos.py` (1): all SP terms n≤5 agree.
- K3 TP congruence theorem gives (B)'s kernel R_{2+2} as congruence: true but adds nothing over (A)
  (Φ already an algebra map); survives set-level shadow → refuted as "new" (refuted.md).
- K4 In-flight extension: Φ on cell states = Φ on marked posets (active = ordered marked minimal elements);
  ker = marked R_{2+2}, basis = marked interval orders. CHECKED (2) n≤5 all k; written proof = reproof + marks.
- K5 Hopf coideal half of (B) is not a TP consequence; it is the quiescent-closure property
  (Machine `reach_config`, Cell `cellConfig`): balanced prefixes land on initial terms of P|Dᶜ. PROVED (reproof §1 Δ).

Check: `cd research/hunt/lines/M3 && python -I gsos.py` → (1) 275/275 SP terms agree (slow, ~2 min);
`python -I gsos.py skip1` → (2) rank = #marked IO for all n≤5, k≤n; all marked 2+2 generators killed.
Card: card-1.md (draft).
