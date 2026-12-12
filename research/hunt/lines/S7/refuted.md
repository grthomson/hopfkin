# S7 — refuted and killed conjectures

Notation as in `derivations.md` §0. "(k)" refers to check (k) of `holes.py`. Its output is in
derivations.md §6; it was rerun on 2026-12-11 with identical output.

## Refuted (false)

**R1. Fill is a comodule map.** Δ ∘ fill_Q = (id ⊗ fill_Q) ∘ ρ, where ρ is the live coaction.
- Refuted at C-lin, m = a<h, h := b. Check (6) gives ρ(a<h) = 1⊗(a<h) + a⊗h. Filling yields
  1⊗(a<b) + a⊗b. But Δ(a<b) also contains (a<b)⊗1: the "all done" term crosses a hole, and ρ never
  produces it.
- **R1b** (variant). Use the full marked coproduct Δ_𝓜 (holes allowed on both sides) and
  require (fill⊗fill)Δ_𝓜 = Δ∘fill.
  - This holds trivially for singleton fillers, which only relabel.
  - It fails for h := b<c, by hand. Δ(a<b<c) contains (a<b)⊗c, which splits the hole block. No term
    of (fill⊗fill)Δ_𝓜(a<h) splits a block.
  - The missing terms are exactly the in-flight cells of `compConfig`. This is the A7 gap already
    in P17-theorems §9, so the variant is not new.

**R2. Punching holes at syntactic subterms is a comodule morphism.** With `module` regions,
(ρ⊗id)δ_m = (id⊗δ_m)Δ.
- Refuted by check (3, module). First failure: (a<b)∥c, with #LHS 25 vs #RHS 26.
- Mechanism: for D = {a}, the residual b∥c has the module {b,c}, which is not a module of T.

**R3. Marked cointeraction with module contraction.** (Δ⊗id)δ = m^{1,3}(δ⊗δ)Δ on marked posets.
- Refuted by check (4, module): (a<b)∥c, 58 vs 62.
- This agrees with the existing refutation in P17-theorems §9 (a;(b;c), (a<b)∥c), so it is a
  re-confirmation, not a new result.

**R4. δ with `any` regions is multiplicative**, so (𝓗, δ) would be a bialgebra without
connectedness.
- Refuted by hand. δ(•∥•) contains (one hole)⊗(•∥•), from the region {x,y}, whose skeleton has 1
  element. Every skeleton in δ(•)·δ(•) has 2 elements.
- Not script-checked. The argument is a one-line degree count.

**R5. Hazel's "evaluate around holes" is the Hopf-module trivialisation.** Ψ(b) = ev(b) for every
live program.
- Refuted by check (2e): it holds on 758 of 1724 marked posets ≤ 5.
- Explicit failures:
  - C-N, hole at the top with two lower covers;
  - C-root, E(r<h, r<x) = (r<h, r<x) − (r<h)∥x.
- Exact range: Ψ = ev iff no live element lies below an element of ↑H. This is (2e), with a
  paper proof in derivations.md §5(d).

**R6. The coinvariants are Hazel's indeterminate forms.** 𝓜^co is spanned by the E-images of the
fully blocked marked posets.
- Refuted by check (5). dim 𝓜^co_n = 1, 1, 4, 21, 142, 1207, against 1, 1, 3, 12, 64, 442 fully
  blocked. The first gap is at n = 2.
  - B₂ = {h∥h′, h<x, h<h′, x<h}.
  - The fully blocked elements are the first three.
  - x<h (one live element below a hole) has the nonzero coinvariant E(x<h) = (x<h) − x∥h, which
    is not an indeterminate final form.

## Killed by controls (true, but not cards)

**K1. The live coaction makes marked posets a Hopf module.** (derivations §1, §5(a)–(c))
- True: proved, and checked on all marked posets ≤ 5.
- Killed by C-prior. (a) and (b) are Larson–Sweedler. 𝓜 ≅ 𝓜^co ⋊ 𝓗 is Radford's biproduct, with
  trivial adjoint action because 𝓜 is commutative. (c) is 𝓜^co ≅ 𝓜/𝓗⁺𝓜.
- The only non-generic part is §5(d), which is near-tautological: b ≅ (hole-free) ∥ (blocked).

**K2. "Choose holes, then evaluate around them" = "evaluate a prefix, then choose holes".** For
`any`/`conn` regions, (ρ⊗id)δ_m = (id⊗δ_m)Δ. (derivations §3)
- True: proved on paper, and checked on all posets ≤ 5.
- Killed by C-shadow. The proof is a bijection of index sets, so the statement holds verbatim for
  species. No linearity, coassociativity or antipode is used.
- Killed by C-prior: it is the marked restriction of the CEFM/FFM cointeraction.

**K3. Connectedness is unnecessary for the C4 cointeraction identity.** Acyclic quotients suffice.
(derivations §4)
- True: proved on paper, and checked on all posets ≤ 5.
- Killed by C-shadow, since it is set-level, and by C-prior, since it is a remark on FFM 2017.
- Still useful as a sharpening of P17-exploration C4. Connectedness is needed only for the
  multiplicativity of δ (R4).
