# G5 refuted conjectures (S7 R1–R6, K1–K3 not repeated)

**G5-R1. Core's log map is a coalgebra morphism for every program**: (Φ⊗Φ)Δ_C(P) = Δ_M Φ(P) for
all I-consistent event orders P (so "partial run = checkpoint" with multiplicity).
- Refuted by Core's own example `Fill.lean` `dup` filled with `eff 5`: P = 5∥5, Config gives
  a⊗a with coefficient 2, the trace [55] has one factorisation 5·5. (`traces.py`, control line.)
- Also refuted by a<b with a, b independent: Δ_M[ab] has b⊗a, which no checkpoint gives.
- Survivor: G5-T (equality iff keyed), derivations §1.

**G5-R2. The set-level version already characterises keyed orders** (supports equal iff keyed).
- Refuted by `traces.py`: one label, supports equal on 87/87 posets ≤ 5, keyed on only 5.
  Autoconcurrency is invisible at set level; only multiplicities see it. (This is the C-shadow
  test of the card.)

**G5-R3. Φ is a bialgebra morphism (∥ ↦ trace concatenation) into (k[M], ·, Δ_M).**
- Refuted by hand: for I = ∅, Δ(a)Δ(b) = ab⊗1 + a⊗b + b⊗a + 1⊗ab but Δ(ab) has no b⊗a; so
  (k[M], ·, Δ_M) is not a bialgebra. Multiplicativity holds only for mutually independent
  alphabets, where ∥ is defined on I-consistent orders anyway.

**G5-R4. The Core diamond (`PlugDiamond.diamond`) is the bialgebra law Δ(P∥Q) = Δ(P)Δ(Q).**
- Refuted at the proof step: `diamond` assumes only good, disjoint, covering fills, not
  independent effects, so the event order after the partial run need not split as a ∥-product.
  Its content is two chains of downsets ∅ ⊆ D ⊆ D₁ ⊆ P and D ⊆ D₂ ⊆ P (coassociativity,
  set-level), which is C-shadow material.

**G5-R5. Fill-and-resume is a coaction of the Cell/Config bialgebra on hole states.**
- No new version survives: plugging is a monoid action (`plug_plug`, `plugAfter`), the algebra
  side, not a coaction; the coaction on frozen states is S7's live coaction (killed, K1), and
  fill is not a comodule map (S7 R1). Core's partial run is deterministic (one maximal downset),
  so there is no sum over partial runs to form a coaction from. Abandoned at the definition step.
