# Round 18: re-review by the round-11/12 reviewer (light), 2026-12-21

**Recommendation:** accept, subject to copy-editing. All round-17 items are fixed, and the new §7 material is sound and a gain. What remains is notation hygiene.

## (b) Round-17 items: all resolved
- **t clash.** The formal variable is now h: Pref(h), L(h), χ_h, p_{-h} (s09:437-467, s10:108).
- **P∘Q.** Bold **Q** = (Q_e)_e (s03:282-298, 347). Plain Q is kept for the uniform case (s03:353-354).
- **Thm three attribution.** It is now in a remark after the proof (s04:94-95).
- **Definition title.** Now "k-hole configuration" (s04:106).
- **Rhetorical questions.** Both are now declarative (s01:95-98, s09:345-348).
- **Orphaned F¹_P sentence.** It is now in an example after Prop genstack (s09:129-136).
- **Unchanged leftovers** (raised before):
  - "layer" (s09:125);
  - "gap" (s09:486, 494);
  - "completed structure" (s03:89).

## (c) New material
**Mathematics checked by hand:**
- Prop quiet (s09:150-174), with the counterexample.
- Cor quiet (s09:315-329). It is Stanley's Möbius function of J(P) together with Thm three.
- 26+51z+35z²+10z³+z⁴: 26 quiet states, 123 states in total (s09:337-338).
- Cor future (s09:640-659).
- The chain-versus-antichain observation (s09:176-180), a good addition.

**Notation clashes:**
- Q(B) (s09:141, 151, 155) clashes with Q as an order (s09:481, 499-511). Suggest Quiet(B).
- T(B) (s09:143) clashes with the operators T (inversion.tex:52-105; T⋄T′ at s09:489). Suggest Free_G(B).
- h also names the update map h_{Γ,Γ′} (s04:320, 339). Suggest λ or q for the formal variable.

**Undefined notation:** G′ (s09:156). Define it as G′(Y) = ∐_s ∐_{i∈E_s} Y^{E_s∖{i}}. Then note that, with antichains, List(G′(T B)) × G(B) is Huet's zipper on free-monad terms.

**Terminology:**
- "quiet" (s09:139 onward; main.tex:50, 54) → "quiescent".
- "free-term substitution" (main.tex:52) and "ordinary term substitution" (s09:151) → the free monad's bind (>>=). The Lean name is already bindClosed_iff (appendix:46).

**Abstract (main.tex:53-55):**
- "recovers the indices of all reachable states" is vague.
- It gives a direct corollary of a classical result the weight of a main theorem.
- Suggested wording: "Möbius inversion of reachability between quiescent states recovers all reachable states, including those with active applications."
