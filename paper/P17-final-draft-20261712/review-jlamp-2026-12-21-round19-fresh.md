# Round 19: fresh independent referee (blind to earlier reviews), 2026-12-21

**Recommendation:** major revision.

**Summary.** The paper indexes the paused states of a concurrent traversal by ST-configurations, attaches a three-sorted polynomial type to each, and builds a resumable fold whose reachable states correspond exactly to the down-sets of the split order. The constructions checked are correct and the writing is careful. However, much of the algebra is classical, the contribution statements overclaim, and the paper is too long for what is new.

## Strengths
- F_P(A,Z,B) (s04:171-175) adds a work-in-progress sort and recovers McBride's dissection on chains (s04:216-225).
- The substitution rule with Mid_Q (s03:344-404) cleanly generalises McBride's chain rule. Prop. extra describes exactly what a fixed linear extension misses.
- Thm. exact is a genuine programming result. The ∂_Z frame keeps partially evaluated siblings that a chain-based frame loses (s09:129-136).
- The arithmetic checks out: D_1(V), D_2(V), the extra summand, 26/123, and 33,264 runs (14!/∏ subtree sizes).

## Must-fix
1. **The contribution statements overclaim; the new part is the typed layer.**
   - Thm. three (s04:52-92) and the split isomorphism (s04:256-264) are the ST-configuration and split construction. Prisacariu14 is the arXiv precursor of Johansen16 (JLAMP 2016), by the same author. Cite the published version and its numbering, and present the result as recalled.
   - Thm. status-antipode (inversion:100-153):
     - the proof sets b=0 (l.113) and never uses general b;
     - uniqueness is uniqueness of convolution inverses, and the value is the classical Möbius function of J(Q);
     - Lemma mark is the standard correspondence between bicomodule maps and functionals; Carlier's incidence bicomodules are in refs.bib but uncited;
     - call it a reformulation in the abstract (l.48-50) and in contribution 2 (s01:103-105).
   - Cor. quiet (s09:345-359) and Prop. res-inv (s09:466-491) are Möbius inversion on J(P), the latter a local form of Cartier–Foata. The abstract (l.53-54) lists Cor. quiet as a result.
   - Thm. rigid (s03:221-247) is a cardinality check for Ctx = F¹_P. A non-chain still has the cursor bijection with Ctx = F¹ of a linear extension, so "His cursor bijection requires a total order" (abstract l.46-47; s03:222) overstates.
   - Title and abstract:
     - the bialgebra of isomorphism classes plays no part in the typed results;
     - types are built before terms are collected (s01:86-89, s04:167-168, s05:98-100), which is the level of GKT's decomposition spaces;
     - the Connes–Kreimer remarks (s01:79-82, s05:109-127, s04:100-104) are decorative, since Ord(t) is not a forest in general (s09:39-42).
   - Prop. update (s04:317-343) is trivial and should not be listed as a contribution (s01:98-100).
2. **Missing prior art.**
   - Higher-dimensional automata: an antichain of active events is an interface (conclist), and gluing composition of ipomsets is composition across pauses. FJSZ21 and vGP09 are in refs.bib but uncited; compare explicitly.
   - Cite Joni–Rota for incidence coalgebras.
3. **"Active" is overloaded.** It means both a running application and a child in progress (s03:341-342; s09:72 versus s09:166). Use "in progress" for positions throughout.
4. **Lean appendix** (appendix:3-80).
   - There is no artifact reference, and the toolchain is a release candidate (v4.29.0-rc1).
   - The main text never says which results are mechanised.
   - "Under abstract cut laws" and "assumes enumeration by down-sets" suggest the Lean statements differ from the paper's.
   - Give a precise correspondence for each result, or drop the appendix.
5. **Proof gaps.**
   - The proof of Thm. exact is a sketch. "These three conditions also suffice" (s09:319) and "no other states are reached" (s09:328-329) need explicit inductions.
   - s04:182-183 refers to "the stated isomorphisms" before any isomorphism is stated.
   - Say that ∂_Z F⁺ = ∂_Z F (s09:103).
6. **Length** (about 31 pages is too long).
   - Cut §8 (s09:373-635) to about two pages.
   - Fold Appendix B into a remark (it is the Aguiar–Bergeron–Sottile map to QSym, truncated).
   - Shorten §5.

## Clarity and notation
- **Clashes:**
  - A: input type versus antichain A_n.
  - 1: empty order, unit type and hole superscript, as in F¹_P(A,1,B).
  - 𝒟: into H^⊗3 at eq:three, but 𝒟_k into H^⊗2 (s04:147).
  - S: antipode and the (S,T) notation.
  - J, K: position sets and J(P), K_t.
  - U: pending set and U(m).
  - e: a position and a functional.
  - The superscript + has four meanings.
- **Argument order:** F_P(A,Z,B) versus Diss g b a (s03:80-81).
- **"Cut"** for a down-set clashes with the Connes–Kreimer cut. Write "down-set (consistent cut)" and cite Mattern or Chandy–Lamport.
- No rhetorical questions.

## Fit
The topic fits JLAMP (Johansen's ST-structures appeared there). Sharpen the core: concurrent dissection, substitution, the exact fold, and frames.

## Optional
- A generic Haskell implementation that enforces the order (a GADT, or Agda); the signatures at s09:227-229 are only schematic.
- Motivate closure under bind (Prop. quiet).
- L² − 2L₂ (s09:617-630) can be computed directly. Show what the algebra adds, or drop it.
- Compare with Foissy's composition and cointeraction results (FFM17, Foissy22). Mention Yorgey's species dissection.
- Check citations:
  - Gessel84 at s05:94 may not support the bialgebra claim;
  - pinpoints: Prisacariu Thm 3.10 and Thm 3.29, GKT Lemma 6.13, Stanley Ex. 3.73, Zouari Def. 3.3.
