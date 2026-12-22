# Round 18: re-review by the round-13 reviewer (light), 2026-12-21

Scope: the changed .tex files were read in full. s03, s05 and binary-fold were spot-checked by grep. Nothing was compiled. BinaryFold.hs and ValidateBinaryFold.hs were not opened.

**Recommendation:** accept after minor edits. There are no mathematical errors in the new material.

## Checked
- Prop. quiet, both directions:
  - the antichain case gives Q(B) ≅ T(B);
  - the converse holds because i in progress with j finished would break i < j.
- Cor. quiet: its entries are the Möbius values p₋₁.
- The 26 / 123 count: ((2+z)²+z+1)²+z+1 = 26+51z+35z²+10z³+z⁴, which sums to 123.
- Cor. future: injectivity follows from recovering the cut in Thm 7.2.
- The overlap claim at s09:583.

## (b) Round-17 items
**Resolved:**
- the t clash (now h, s09:437);
- P∘Q (now P∘**Q**, s03:282);
- the rhetorical questions;
- binary-fold "Nothing" (binary-fold:6);
- s05:21 (now |P| = |E_P|, s05:21–22);
- the stray moves_φ subscript (s09:376).

**Remaining:** only 𝒟 next to D, which is cosmetic.

## (c) New issues
1. **G′ is undefined** (s09:156). Elsewhere derivatives are written ∂_Z F_P. Write ∂G, or define G′.
2. **T and Q clash in s09.**
   - T(B) = Free(G)(B) (s09:143) collides with:
     - T of §5 (inversion:36ff.);
     - T⋄T′ (s09:489);
     - (S,T) (s04:41).
   - Q(B) (s09:141) collides with the order Q (s09:481, 499).
   - Rename the free monad (Free_G B or G*) and the quiet-state type (Quiet(B)).
3. **Abstract** (main:50–55):
   - The exact-runs result (Thm 7.2) has dropped out.
   - Cor. quiet is promoted in its place, but it restates the Möbius function of a distributive lattice (Stanley Ex. 3.9.6), which the proof cites.
   - Restore the exact-runs sentence, and present the inversion as a reinterpretation or drop it.
4. **Terminology (optional).**
   - "Quiet" (s09:139, main:50) is a coinage; the standard word is "quiescent".
   - It duplicates Suspended_0 (s09:94); define the notion once.
   - "Free-term substitution" (main:52) and "free terms" (s01:111) are better put as substitution for result variables (bind in the free monad).
5. **s09:582–585 (optional).** Zouari et al.'s "subsumes" is introduced and never used again. Either use it or drop it.

**Must fix:** 1–3.
