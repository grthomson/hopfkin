# Round 18: re-review by the round-14/15 reviewer (light), 2026-12-21

Scope: the changed .tex files, BinaryFold.hs and ValidateBinaryFold.hs were re-read. Nothing was compiled.

**Recommendation:** accept after two small notation fixes.
- Prop. prop:quiet (s09:138–181) is a real gain for FP readers. Quiet states are the free monad exactly when sibling children are independent, which pairs neatly with thm:rigid. Its proof, the frame isomorphism and the counterexample are correct.
- Cor. cor:quiet and the worked example are correct. (5+5z+z²)²+z+1 = 26+51z+35z²+10z³+z⁴ gives 123 nonzero entries, which matches ValidateBinaryFold.hs:89.

## (b) Round-17 items
**Resolved:**
- the t clash (now h, s09:448–459, s10:108);
- P∘Q: P∘𝐐 is used in general (s03:282–433), and P∘Q only for the uniform case (s03:354);
- the rhetorical questions (none remain in s01, s03 or s09);
- the stray φ subscript (s09:376);
- "returns Nothing": binary-fold.tex:5–6 now calls the Maybe a safeguard that thm:exact rules out.

**Partly resolved:** the interface sentence. binary-fold.tex:3 now says "binary instance of §7.3", which is enough. Optionally, also say that State b inlines Suspended/InProgress (BinaryFold.hs:8–9).

**Unchanged and tolerable:** Suspended.

## (c) New problems
1. **G′ is undefined** (s09:156). It appears nowhere else, and the paper otherwise writes ∂_Z. Use ∂G, defined as the derivative of the container (one-hole contexts, [McBride01, AAGM05]). *Must fix.*
2. **Symbol clashes** (s09:141–155). *Must fix.*
   - Q(B) clashes with Q for orders and blocks.
   - T(B) clashes with the T of §5 (inversion.tex:36–52), with T_r, and with (S,T) (s04:41–43).
   - Rename them, e.g. Quiet(B) and Free_G(B).
3. **Nonstandard terms.**
   - "quiet" → *quiescent*.
   - "free-term substitution" (main.tex:52) → "substitution in the free monad".
   - "reachability matrix" (main.tex:54) → "zeta matrix of the reachability order".
   - "ideals and filters" (appendix.tex:20–21) → "down-sets and up-sets".
4. **The abstract's emphasis has shifted** (main.tex:50–57).
   - It no longer states the result of thm:exact: reachable states are exactly the down-sets of the split order.
   - It headlines cor:quiet instead, which is thm:exact plus the classical Möbius formula (Stanley Ex. 3.9.6).
   - Restore the thm:exact sentence and shorten the cor:quiet one.
5. **Minor.**
   - s04:41–43 introduces Prisacariu's (S,T) only to equate it with (I,D). Saying "Prisacariu writes started/terminated first" avoids two letters.
   - ValidateBinaryFold.hs is not cited anywhere in the paper. If it is evidence, add one sentence to app:code.

No mathematical errors were found in the changed material. The new s01:52–57 paragraph and the coaction paragraph (s09:423–428) read well.
