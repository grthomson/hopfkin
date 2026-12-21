# Round-3 re-review (trimmed version, 11.9k words / 37 pp)

The reviewer read the abstract, the introduction, all of §5.4 (division), and the theorem outline of §§3, 4, 6, 7 and 8. They spot-checked the cube-complex paragraph. §7 was not reread in detail and nothing was built.

## 1. Is this an improvement?
Yes, clearly: it is shorter, more honest, and for the first time the antipode does real programming work.
- `prop:remainder` (1)–(4) and `prop:antipode-division` (1)–(6) were checked and are correct.
- `right` is now derived as the composite of the two involutions, with choices off chains being a scheduler. This is the link that makes the bialgebra earn its place.
- The terminology fix works (run/future, plus Danvy–Nielsen).
- The abstract is accurate ("linearly determines", scheduler reading).
- The cube-complex paragraph is an honest positioning: a directed link criterion, with flagness explaining why dimension 2 suffices and non-median orders going beyond CAT(0).
- The cuts (regrouping, `prop:history-tests`, reciprocity) were peripheral.

## 2. One paper or two?
Keep it as one paper; shrink §7 rather than split.
- The halves now share real structure:
  - the checkpoint coaction is the same Δ;
  - the detection tests are the same p₁ and p₂ that define ∂₁ and ∂₂;
  - migration needs the preservation criterion.
- Splitting would leave a dissection paper without its application, and a thin concurrency paper.
- §§3–6 plus §5.4 read as one bialgebra-organised JLAMP paper. §7 is the longest and least algebraic in practice.

## 3. Remaining issues (ranked)
1. **§7 is still laboured and the paper is lopsided.**
   - `thm:history` has lost its motivation now that `prop:history-tests` is gone.
   - Compress §7 to: coaction → lifting → local criterion → one detection theorem with the schedule-count reading.
   - Move `thm:history` and "Retaining reachability" to an appendix, or cut them.
2. **Provenance was lost.**
   - The introduction no longer says up front what is classical: the Hopf algebra of finite orders, the Möbius function of J(P), the cofree-bicomodule classification, the fusion kernel condition, and the cube-complex analogue.
   - The Kock contrast also left the introduction: the same polynomial and P-tree under both orders, while ∂₂ distinguishes them.
   - Restore a provenance paragraph of four or five lines in the Overview.
3. **The division section needs an explicit bridge to McBride.**
   - Spell out the specialisation of (4) to p x ≅ x·p̂(0,x) + p 0.
   - State the direction of composition for `right` explicitly.
   - Say plainly that (2) and (3) are counting identities, and that only (4) and the involutions are categorified.
4. **The Overview overstates "organises the theory".** The fold machine and the lifting/local criteria use only orders, down-sets and Möbius inversion. Keep a one-sentence admission.
5. **Folding results into prose may hide load-bearing statements.**
   - Check that the forest ⊂ SP ⊂ all-orders statement is still findable.
   - Check that `prop:genstack` still says chains give McBride's stack.

# Round 4 (quick check of the revisions)

**Verdict:** minor revision. Coherent and correct; no false claim found.

**Issues 1–4:**
- Issues 2–4 are addressed.
- Issue 1 (§7) is partly addressed; the reviewer did not re-measure it.

**Checks:**
- The noncommutativity witness was verified by hand.
- Left and right division are correct.
- The T_1/T_2 restatement of `thm:local` is the most convincing new link ("earned").

**Caveat:** "dividing out reachability with the antipode" in the lifting step is decorative. Reword to "equivalently, by Möbius inversion, on batches". Done.

**Items, all fixed:**
1. ∂_k vs T_k notation drift.
2. The "Division here is literal" paragraph was too dense; it is now split.
3. The McBride dictionary should say that division and remainder hold only as counts over general orders, and need a scheduler to become isomorphisms.
4. Display the chain specialisation, which is McBride's division.
