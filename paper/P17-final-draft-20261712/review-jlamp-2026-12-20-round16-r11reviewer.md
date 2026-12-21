# Round 16: re-review by the round-11/12 reviewer (Opus, light), 2026-12-20

**Recommendation:** minor revision, effectively accept after a light pass.

## (a) Better overall
- **Gains:**
  - The abstract and introduction state the problem directly.
  - Events and positions are separated cleanly (s05:16-21).
  - The task-state vocabulary is standard.
  - Concurrency hooks are in place: ST-configurations, steps, higher-dimensional automata, and the shuffle derivative.
  - FP hooks are in place: frames, defunctionalisation, cactus stacks, species, and `Diss`.
  - The chunked-array example is helpful.
  - The lexsum paragraph, Lemma lexcut and the Haskell appendix are improvements.
- **Costs:**
  - §§7–8 are dense.
  - The inversion section mixes division with the scheduling operators. The link between division and scheduling is formal (the same p₋ₜ appears in both) rather than conceptual.

## (b) Rigor: four gaps
- **Thm three (s04:52-53, 73-76).** The "ST-construction of Prisacariu" and the "asynchronous step" are not defined, and the proof verifies the claim directly anyway. Drop them or define them.
- **Thm substitution, s03:353-354.** "Every event of every preceding block has finished, by Lemma lexcut" overstates the lemma, which gives only "started in full". "Finished" also needs the antichain condition.
- **Thm substitution, s03:367-368.** Membership in St(Q_e) also needs Thm three.
- **Thm exact (s09:215).** "A legal suspended subtree for each child" is wrong for children that are pending or finished, which are `fresh`/`done`. Say "a state for each child".
- **p_z** is defined inside a proof (inversion.tex:131-137) but used later in Prop. res-inv. Define it outside the proof.

## (c) Terminology
- Keep only "k-hole dissection", not "k-hole configuration" (s04:109-114).
- The `Partial` type suggests partiality or the delay monad. Prefer `Suspended`.
- The name `Dep` (s09:32) is still used.
- "Schedule" means a linear extension at s09:22 but a list of steps at step-summaries:20.
- Leftovers:
  - "layer" (s09:119);
  - "intervening piece" / "gap" (s09:423, 432);
  - "completed structure" (s03:85,87; s10:85).
- "Residual" is used at s09:184 before it is introduced.

## (d) New errors and inconsistencies
- R is the composite at s03:275 but the active set at s04:43.
- The intro's "roots of the forest pruned by the second cut" (s01:75-77) follows "general causal order" but holds only for trees; s04:103 states it correctly.
- The abstract (main.tex:44-45), "an antichain, the ST-configurations", attaches the noun to the wrong thing.
- "Every cut has this antichain" (s04:106) is vague. Say max I.
- The subsections after \input{inversion} now belong to §8, so the section title should signal scheduling.

## (e) Top three fixes
1. Close the rigor gaps in (b).
2. Unify the terminology:
   - one k-hole name;
   - rename R in §6;
   - `Partial` → `Suspended`;
   - rename `Dep`;
   - give "schedule" one sense;
   - remove the leftovers.
3. Restrict the intro CK sentence to trees, fix the abstract's grammar, and trim §8 so that status-antipode, res-inv and enabled stand out. Consider moving pairs/exposing and the Cartier–Foata remark to the code appendix.
