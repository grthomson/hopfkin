# S4 working — STATUS: ABANDONED (no card)

Reason: the bialgebraic content of status provenance is ABS (Γ) + Schmitt (antipode = Möbius of J(P));
the GKT/semiring content is the universal property of N[X] and survives C-shadow. Details: derivations.md.

Statements
- D1 Z = ζ_x * α_y * ζ_z, α_y = ζ_{-y}∘S. PROVED; check_conv.py → 93 posets, 0 failures.
- D2 Z = χ_Z ∘ Γ (ABS). PROVED; prov5.py → M_full factors through Γ, all posets n ≤ 5.
- D3 largest coideal in ker Z = ker Γ (resumable closure of Z is Γ). PROVED (written sketch).

Checks (one-line results, re-run this session)
- `python prov.py` → ker M not a coideal (n=4: 8/9 bad; n=5: 50/52 bad, full mode).
- `python prov2.py` → all colliding pairs non-resumable (set and bag), n=4,5.
- `python prov5.py` → Γ distinct 63/63 at n=5; M_full 52/63; C-N: M(N)=M(C3∥pt).
- `python prov6.py` → Z irreducible for connected SP n ≤ 5 (30/30); Boolean support collides n=4.
- `python check_conv.py` → 0 failures (D1) on n ≤ 5 + controls.

Refuted: 6 entries in refuted.md.
