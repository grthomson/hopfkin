# Round 17: re-reviews by the round-13 and round-14/15 reviewers (Opus, light), 2026-12-21

## Round-13 reviewer

**Recommendation:** accept after minor edits.

**(a) Better.**
- The structure is now division → remainder theorem (§5) → substitution → fold → scheduling (§8), with fusion at the end. This fixes the earlier zig-zag.
- The new example at inversion:155–163 is good.
- The substitution proof is airtight.

**(b) Earlier points.**
- **Resolved:**
  - all four proof slips;
  - the k-hole definition;
  - p_z;
  - the R and z clashes.
- **Resolved by the author's own edits:**
  - "marking" became `Enc_z` / "weighting the middle";
  - the claim is hedged to "among linear operators compatible with further cuts";
  - the structure is fixed.
- **Not resolved:**
  - s05:21, "its size";
  - 𝒟 next to D (cosmetic).

**(c) New problems.**
1. **The t clash:** the input tree versus the indeterminate in Pref(t), L(t), χ_t (s09:356–377). Rename the indeterminate (e.g. h).
2. **P∘Q is ambiguous** (s03:278 versus s03:349–350).
3. **Rhetorical questions are back** (s01:91–93, s09:262–263). Acceptable, but they reverse the earlier style decision.
4. **binary-fold:7–8.** "Returns Nothing if no move is available before completion" cannot happen by Thm 7.2. Say the Maybe is defensive.

**(d) Must fix:** the t clash, P∘Q, and s05:21. No new mathematical errors; the CK statements are correct.

## Round-14/15 reviewer

**Recommendation:** accept, after two small copy-edits.

**(a) Better.**
- The substitution proof is complete.
- The k-hole terms are consistent.
- The new §8 has a clear purpose.
- Placing §5 straight after division reads naturally.
- The 2z(1⊗C₂) example is correct.

**(b) Not resolved or regressed.**
- binary-fold.tex no longer says how the code specialises the §7.3 interface. The earlier sentence was removed (binary-fold.tex:3–8).
- `Suspended` partly reintroduces the thunk connotation, but this is tolerable.

**(c) New issues.**
1. **The t clash** (s09:20–258 versus 356–385).
2. **The P∘Q double meaning** (s03:278, 354 versus 349–350).
3. **Rhetorical questions are back** (s01:91–93, s09:262–263).
4. **s09:292** says φ is suppressed from now on, but s09:297 still writes `moves`_φ.

No mathematical errors in the changed parts. The D/I argument, max I ∩ min D^c, the CK sentence for proper cuts, and 2za² are all correct.

**(d) Fixes.**
- Must fix:
  1. Rename the formal variable (e.g. r).
  2. P∘**Q** for the general case.
- Optional:
  - restore the binary-fold interface sentence;
  - drop the stray φ subscript.
