# Round 20: fresh referee re-review after author revisions, 2026-12-21

**Recommendation:** major revision, now close to minor. The reviewer found no errors in the main results, and the substitution and exact-runs proofs are cleaner. Length and the Lean appendix are unchanged, and the title and abstract still oversell the classical Möbius and antipode material.

## (b) The six must-fix items
1. **Overclaiming: partly resolved.**
   - Fixed:
     - the cursor claim is limited to the full one-hole type (main:45-46, s01:101);
     - thm:three is credited to Johansen (s04:52-54);
     - b=0 is stated as sufficient (inversion:106-107);
     - prop:update is dropped from the contributions;
     - Gessel is cited via ABS Example 2.3 (s05:93-94).
   - Still open:
     - the title;
     - the abstract still lists Möbius inversion on quiescent states (main:52-53);
     - the Connes–Kreimer remarks (s05:108-126, s04:102-106, s09:37-39);
     - thm:three is still a Theorem, with its number taken from the arXiv precursor (s04:53).
2. **Prior art: partly resolved.** FJSZ21 and vGP09 are now cited (s10:19-30), but the ipomset comparison is one sentence that does not say what differs. Joni–Rota, Carlier, and Mattern or Chandy–Lamport are still uncited.
3. **"Active": partly resolved.** The overload is acknowledged (s03:340-342) but not removed. The table still labels as "Active" a child that may contain no active application (s09:72-73).
4. **Lean appendix: not resolved** (unchanged).
5. **Proof gaps: mostly resolved.**
   - thm:exact now has an explicit induction (s09:285-334), and the substitution proof is tighter (s03:356-380). Both were re-checked.
   - Still open:
     - "the stated isomorphisms" (s04:184-185);
     - ∂_Z F versus F⁺ (s09:103 against s09:60).
6. **Length: not resolved.** §8 (s09:378-640) and Appendix B are untouched, and two paragraphs were added (s03:382-396, inversion:167-184).

## (c) What the revision introduced
- **Correct new material.**
  - f_{P∘Q}(a,z,b) = f_P(aⁿ, m, bⁿ) and the G-identity (s03:383-391) were verified.
  - So was f_P(a,−a,b) = b^{|P|} ⇔ G_P(q,(q−1)/q) = q^{|P|} (inversion:177-179).
  - The typed division and substitution rules now give structural proofs of Haiman's two identities. This is a genuine strength, but it is buried in remarks.
- **New overclaim.** "His remainder identity forces the antichain test" (main:48-49) and "Haiman's remainder identity … determines the linear dissection operator" (s01:102-104) overstate what is used.
  - The forcing uses only b=0, i.e. d₋ₐ ⋆ χₐ = ε.
  - That is the defining property of the convolution inverse (the Möbius function of J(Q)), not Haiman's identity at general q.
- **Pronouns.** Two consecutive "His" sentences refer first to McBride, then to Haiman (main:45-49).
- **Undefined term.** "Linear dissection operator" (s01:103), presumably Enc_z.
- **Citations.**
  - Johansen is cited with the Prisacariu14 theorem number (s04:52-53), and readers are not told these are the same author.
  - Not checked: Exercise 3.73(a) (s03:389), "3.73 and solution" (inversion:172), ABS Example 2.3.

## (d) Most useful change
Refocus and shorten to about 20–22 pages, around:
- typed concurrent dissection;
- the substitution rule, with Haiman's identities as corollaries;
- the exact resumable fold with ∂_Z frames.

Reduce §5's characterisation, Cor. quiet, §§8.2–8.3 and Appendix B to remarks labelled as classical. Retitle so that "bialgebra" does not suggest it drives the typed results.
