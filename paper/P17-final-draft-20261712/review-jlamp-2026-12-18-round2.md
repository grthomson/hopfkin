# Round-2 re-review (same referee agent, 2026-12-18)

Scope: only the changed passages and the new Lean declaration headers were read. Nothing was built or run. cor:tau, prop:genstack, the revised thm:seq-spec and the schedule-count paragraph were re-checked; the other passages were only checked against the round-1 comments.

## (1) Status of M1–M7

**M1 (two papers in one; the algebra is decorative): partly resolved.**
- The Contributions now admit that the fold and the local criteria need only orders, down-sets and Möbius inversion.
- The structure and length are unchanged, so the paper is still two papers.

**M2 (the quotient theorems; "two-hole dissection is required"): resolved, with one new imprecision.**
- The remark after cor:least-detect now says honestly that the choice of p_2 is not canonical. The schedule-count reading is correct.
- **New imprecision.** The abstract, the introduction and the paragraph "What a detecting summary records" say a summary detects iff it "determines" e(P), or the counts with parts ≤ 2. This must say *linearly* (e = ē∘q). Counterexample: H/ℚC_1 is a graded coalgebra quotient that is injective on every basis order outside degree 1, and q(C_1) = 0 is taken by no other order. So e(P) is a set-function of q(P), yet q does not detect.
- "A summary … is therefore a table of bounded-width schedule counts" should read "must determine such a table". Coarsest does not mean every detecting summary has that form.

**M3 (recovery of McBride overstated): largely resolved.**
- Per-part hypotheses, empty blocks, composition summed over shapes, and the typed `right` were checked and are correct.
- **New overclaim in (3).** "If some P_s is not a chain … no such choice-free step exists" is not what is proved. Any fixed linear extension gives a natural `right` of exactly this type. Say instead: "the step is not determined by the order; any such function fixes a scheduler or a linear extension."
- **Under-claim.** On chains `right` is a bijection, as in McBride. Say so.
- **cor:tau is correct.** Two wording problems:
  - In s03, "F_P is affine in each middle variable" holds for every P. The right condition is total degree ≤ 1 in the middle variables, equivalently "∂_e F_P is free of middle variables".
  - In the introduction, "derivative is constant" should become "independent of the middle variables". With that change, "exactly when P is a chain" is right.
- **prop:genstack is correct**, including the free-monad reading, since T ⊔ M⁰ ⊔ B ≅ F*(B) for antichains. But the abstract's "one-hole contexts of a free monad" is wrong. The layers are one-hole contexts of F at F*(B), and the frame is a zipper into F*(B).

**M4 (Grothendieck framing; "continuations"): the categorical overclaim is resolved.** The fibres are now said to be singletons for folds. The title and the term "continuation" are still non-standard.

**M5 (classical results; missing literature): mostly resolved.**
- Now credited: the cofree bicomodule, Cartier–Foata, the kernel condition, pomsets/CKA, van Glabbeek–Plotkin, HDA languages, tree contraction, DSU and Ehrenborg.
- Still missing: interval orders and ST-structures (Johansen, JLAMP), and the cube-complex literature (C2 below).
- "We expect H to be [a directed restriction species bialgebra]" should be checked and stated. It looks immediate.

**M6 (prop:modular near-vacuous): resolved.** It is now a Remark with a candid paragraph; the boundary-event case is open.

**M7 (mechanisation and artefact): partly resolved.**
- Added: the Lean and mathlib versions, a no-sorry statement, a list of paper-only results, ✓* on thm:mark, and the assumption after thm:lifting.
- Still missing: a repository URL, DOI or archived artefact.

## (2) Recommendation

Minor revision on correctness and honesty, once the four wording fixes are made and the artefact is archived. Whether the paper is too long or too unfocused (M1) is now an editorial judgement rather than a technical objection.

## (3) Conceptual avenues, ranked by payoff for JLAMP

**C1. Dissection as a divided difference indexed by a poset (highest payoff).**
- F_P(A,Z,B) = Σ_s B^{|D|} Z^{|R|} A^{|U|}.
- For chains, F¹(A,1,B) = (Bⁿ−Aⁿ)/(B−A), a divided difference. For antichains, F¹(A,1,B) = n(A+B)ⁿ⁻¹.
- For every P, F_P(A,−A,B) = Bⁿ and F_P(A,−B,B) = Aⁿ. This is the Möbius identity of thm:status-antipode at payload level.
- On chains these give McBride's isomorphism G_∅(A) + G¹×B ≅ G¹×A + G_⊤(B). For general P, `right` becomes an inclusion–exclusion identity, whose categorification is the batch Möbius inversion.
- This unifies cor:tau (the chain rule for divided differences), prop:genstack and the antipode.
- The chain case is folklore. No poset-general version is known to the referee.

**C2. Cube complexes explain Thm 7.5 (high payoff, with a risk to its novelty).**
- Configurations of prime event structures with binary conflict are the rooted CAT(0) cube complexes: Ardila–Owen–Sullivant posets with inconsistent pairs, and Barthélemy–Constantin on median graphs.
- Thm 7.5 has the shape of local-isometry/covering criteria (Haglund–Wise): covers correspond to vertices of the link, squares to edges of the link.
- Dimension ≤ 2 suffices because cells are determined by their vertices (flagness). This fails in HDAs, where a hollow cube and a filled cube share a 2-skeleton.
- So Thm 7.5 is not new in spirit for the median case. Novelty is plausible for non-median checkpoint orders; say so explicitly.

**C3. q_k as k-worker schedule statistics (medium payoff).**
- The reading is correct. It connects to unit-time precedence scheduling (P|prec, p_j=1|C_max, Coffman–Graham) and to Breuer–Klivans.
- The conjecture "missing cells up to dimension k need ∂_1..∂_k" is **false inside checkpoint systems**: q_2 already detects everything there.
- It is meaningful only for HDA-like systems with cells not determined by vertices, which needs ipomsets as the work.

**C4. τ as an operad morphism (medium payoff; expected).**
- τ is a morphism from the operad of posets under substitution (Fauvet–Foissy–Manchon) to multivariable endofunctors of Set³.
- This is more accurate than "tangent-like", since there is no zero section or addition.
- Probably not in the literature in this form.

**Lower priority:**
- Series–parallel types: the Cel combinators are complete exactly for SP shapes, by Prop 6.1.
- Interval orders / ST-traces: known.
- Directed restriction species: likely immediate.
- The general stack: correct but expected.
