# S4 refuted conjectures

1. **Status summaries are resumable** (ker M is a coideal, so M_P determines the multiset of split
   values; modes full / x / one). Refuted by C-N: M_full(N) = M_full(chain3 ∥ pt) but their split
   sets differ (prov3.py); ker M_4 has 8 of 9 basis vectors with (M⊗M)Δ ≠ 0 (prov.py).
2. **Z (full status polynomial) separates posets.** Refuted by C-N: Z(N) = Z(chain3 ∥ pt) (prov3.py).
3. **Coarse gradings (x^#active only, or none) separate SP posets.** Refuted at n = 5: 4 SP–SP
   colliding pairs (prov3.py / prov5.py, modes x, one).
4. **Boolean (set/why-level) status provenance separates SP posets.** Refuted at n = 4: 15 SP
   posets, 14 distinct supports (prov6.py).
5. **Z is injective on SP posets (conditional argument of prov6).** Not refuted, but unproved: the
   irreducibility lemma (Z of a connected SP poset is irreducible) has only a check (n ≤ 5, via
   specialisations), no proof or Lean lemma; and the statement is a counting statement about a
   specialisation of Γ (C-prior: P-partition generating functions distinguishing posets). Dropped.
6. **Status provenance is a new bialgebraic invariant of partial runs.** Fails C-prior: Z is a
   three-phase convolution ζ_x * (ζ_{-y}∘S) * ζ_z (derivations D1), i.e. Schmitt's antipode = Möbius
   of J(P) inside the ABS morphism Γ (D2); its resumable closure is exactly Γ (D3). The semiring
   (GKT) generality is only the universal property of N[x,y,z]; it survives C-shadow unchanged.
