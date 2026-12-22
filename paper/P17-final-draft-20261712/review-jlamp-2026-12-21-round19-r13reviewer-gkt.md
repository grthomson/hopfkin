# Round 19: round-13 reviewer on the GKT attribution paragraphs, 2026-12-21

Scope: s05:93–101, s04:185–193 and s10:19–29. The citations were checked against text extracted from the GKT papers.

## (a) Correctness and citations
Both paragraphs are correct, and the citations are accurate.
- **s05:93–98.**
  - GKT §2.5 credits Aguiar–Bergeron–Sottile and traces the coalgebra back to Gessel.
  - §7.4: R_k consists of structures with "k − 1 compatible admissible cuts".
  - §7.10(1): posets are the terminal directed restriction species.
- **s04:185–193.**
  - GKT II §3.1 defines convolution as tensor followed by comultiplication.
  - Lemma 6.13 gives local discreteness, and its fibre over P is {P → 2}.
  - The fibre over P in degree 3 is {P → 3}, the nested pairs D ⊆ I.
  - The middle functor is ∅ on non-antichains, so the convolution gives F_P, with cardinality χ_b ⋆ p_z ⋆ χ_a.

Small imprecisions:
- The value at P is F_P up to natural isomorphism.
- C is introduced in §6, so cite §6 together with §§7.4 and 7.10.

## (b) Originality and recommendation
The attribution lowers the algebraic novelty:
- the dissection type is now GKT's objective convolution with an antichain test in the middle;
- ST-configurations come from Prisacariu;
- the inversion results are classical Möbius inversion.

**What remains original is the programming content:**
- convolution read as concurrent dissection, with McBride's dissection on chains;
- rigidity (the cursor bijection forces a chain) and Prop. extra;
- typed substitution and the composition rule;
- the Suspended type, with ∂_Z frames that keep unfinished sibling work;
- Thm 7.2 (exact runs);
- Prop. quiet (closure under substitution holds exactly when children are independent);
- steps acting on values, and fusion at every pause.

That is enough for JLAMP, and the better scholarship strengthens the paper. **The recommendation is unchanged: accept after minor edits.**

s10:27–29 is still accurate but should cite GKT, e.g. "…via the objective convolution of [GKT]; our contribution is its reading as dissection and the program-level results."

## (c) Over- and underclaims
- **No overclaim.** For precision:
  - s04:189: "is naturally isomorphic to F_P";
  - s05:99: "the fibre over P is the set of cuts".
- **Underclaim.** GKT II §3 is objective Möbius inversion. Cite it at Thm status-antipode, Prop. res-inv and Cor. quiet, as the numerical counterparts of known objective Möbius inversion.
