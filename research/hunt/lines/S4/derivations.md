# S4 derivations (provenance of partial runs)

Line status: **ABANDONED** (no card). Every bialgebraic statement found reduces to
Aguiar–Bergeron–Sottile (ABS) terminality and Schmitt/Joni–Rota (antipode = Möbius of J(P));
the semiring-specific parts survive C-shadow (they do not use the bialgebra). See refuted.md.

## Definitions
- H: span of finite posets (unlabelled), product ∥ (disjoint union), coproduct
  Δ(P) = Σ_{D downset} P|D ⊗ P|D^c (lib `posets.delta`), antipode S (Takeuchi, lib `posets.antipode`).
- Cell = f: P → {d<a<p} with x<y ⇒ f(x) ≤ f(y) and not f(x)=f(y)=a (Classifier.lean `cellHom`).
- Status provenance over a commutative semiring K with tokens x (done), y (active), z (pending):
  Z_P(x,y,z) = Σ_{cells f} x^{#d} y^{#a} z^{#p} ∈ N[x,y,z]; any K-valued version is the image under
  the valuation N[x,y,z] → K (GKT universality; this step is free and uses no bialgebra).
- Characters (∥-multiplicative): ζ_x(P) = x^{|P|}; α_y(P) = y^{|P|} if P antichain, else 0.

## D1. Three-phase convolution (PROVED, checked)
Z = ζ_x * α_y * ζ_z (convolution over Δ^{(2)}), and α_y = ζ_{-y} ∘ S.
Proof. A cell is the same as a pair of downsets D ⊆ E with E\D an antichain (D = f⁻¹d, E = f⁻¹{d,a});
these index the terms of Δ^{(2)} with an antichain middle factor. For the second identity,
(ζ_x * α_{-x})(P) = x^n Σ_{A ⊆ max P} (−1)^{|A|} = 0 for n ≥ 1, so α_{-x} = ζ_x^{*-1} = ζ_x∘S.
This is μ_{J(P)}(D,E) = (−1)^{|E\D|}[E\D antichain] (Mobius.lean, checked on 5 posets) = Schmitt.
Check: `python research/hunt/lines/S4/check_conv.py` → 93 posets (all n ≤ 5 + controls):
0 failures of Z = ζ_x*α_y*ζ_z, 0 failures of α_y = ζ_{-y}∘S.

## D2. Z factors through ABS Γ (PROVED)
Γ = Ψ_ζ : H → QSym, Γ(P) = Σ_{chains ∅=D0<…<Dk=P} M_{(|D_i\D_{i-1}|)} (ABS terminal morphism for ζ).
Since Γ is a coalgebra map and every factor in D1 is χ∘Γ for a QSym character χ, Z = χ_Z ∘ Γ with
χ_Z = χ_x * (χ_{-y}∘S_QSym) * χ_z. Check (prov5.py): M_full factors through Γ for all posets n ≤ 5.

## D3. Resumable closure of Z is exactly Γ (PROVED)
Let I = largest coideal in ker Z (largest subspace on which every iterated split of Z vanishes).
(⊇) ker Γ is a coideal inside ker Z by D2. (⊆) For v ∈ I, (Z^{⊗k})Δ^{(k-1)} v = 0 for all k; setting
y = z = 0 and x = x_i in slot i (so Z becomes ζ_{x_i}) gives Γ(v)(x_1,…,x_k) = 0 for all k ≥ deg v, so Γ(v) = 0.
Consequence: no status-matrix grading is itself resumable unless it already contains Γ, and the
resumable completion uses only ζ_x (size), so the status matrix contributes nothing beyond ABS.

## D4. Existing checks (prov*.py, n ≤ 5; outputs re-run this session)
- prov.py: ker M_n is not a coideal: n=4 full 8 of 9 kernel vectors, n=5 50 of 52 (modes x, one similar).
- prov2.py: colliding pairs never resumable (set and bag): n=4 1/1, n=5 full 14/14, x 19/19.
  Weak interchange holds for exactly the 20 up-closed relations on {d,a,p}; ALLOWED is one.
- prov3.py: C-N: M_full(N) = M_full(chain3 ∥ pt), 21 cells each; split sets differ. C-auto: 125 vs 85 cells.
- prov5.py: Γ distinct on all posets n ≤ 5 (63/63); M_full 52/63; M_full SP–SP collisions 0; x/one 4 at n=5.
- prov6.py: Z(x,c,1) certified irreducible for all connected SP posets n ≤ 5 (30/30 at n=5);
  Boolean-semiring support collides on SP (n=4: 14 supports / 15 SP posets).
