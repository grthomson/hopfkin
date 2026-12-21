# Round 16: re-review by the round-14/15 reviewer (Opus, light), 2026-12-20

**Recommendation:** minor revision, close to accept.

## (a) Better overall
- Fusion now closes §6 (s09:320–350), and §7 groups inversion, the coaction and enabling, which matches the roadmap.
- `lem:lexcut` and the rewritten substitution proof (s03:275–391) make the weakest argument rigorous.
- "Causal order", "descend along q" and "H-bicomodule morphism" are standard.
- The chunked-array example (s04:220–224) gives FP readers a case that is not a tree.
- Costs:
  - the formal rewrite brought in new symbol clashes;
  - the substitution proof is now about 40 lines and dense.

## (b) Proofs: largely rigorous
- **s04:73–75 (thm:three).** "An asynchronous step … in the cited construction" is not defined, and the proof doesn't need it. Delete it or define it.
- **s09:214–216 (thm:exact).** "A legal suspended subtree …, an ST-configuration of Dep(t_i)" treats a value as its index. Write "a suspended subtree indexed by an ST-configuration".
- **s03:361–362.** The step from "cuts with antichain difference" to (D̄,Ī) ∈ St(P) should cite thm:three.
- **prop:fusion (s09:337–344).** Still a sketch, but adequate.

## (c) Terminology
- **Standard:** causal order, ST-configuration, step, schedule, Hasse–Schmidt derivation, bicomodule, descend.
- **Three names for one object:**
  - "k-hole configuration" (s04:113);
  - "k-hole dissection" (s04:189);
  - "one-hole context" (s03:241).
- **`Dep`** (s09:32) keeps the old "dependency" name.
- **"Division by a hole"** (main:49, s01:80) is not standard. Use "division with remainder".
- **"Rigidity of traversal" and "legal"** are informal coinages, but tolerable.

## (d) New errors and inconsistencies
- **Symbol clashes:**
  - Z is the intermediate set at s04:75 and also the work-in-progress type.
  - R is P∘(Q_e) at s03:275, but I∖D at s04:43 and s09:94.
  - v is the value map (s04:181), an event (s05:5) and an input tree (s09:65).
  - J is a cut in lem:lexcut (s03:287) and the starting set in prop:update (s04:312).
  - z is a bound variable at s03:236 and also the indeterminate.
- **CK remark** (s04:103–107). It says every cut's antichain corresponds to the edges of a CK cut. That fails for I = E_P; s05:113 correctly restricts to proper down-sets.
- **Intro remark** (s01:75–77). The same slip, plus it mentions a "forest" right after "a general causal order".

## (e) Top three fixes
1. Rename the clashing symbols at s04:75, s03:275, s04:181 and s03:287.
2. Unify the k-hole terminology, delete "asynchronous step", and write "indexed by" in thm:exact.
3. Restrict the CK correspondence to proper cuts (s04:103–107), and mark the intro remark (s01:75–77) as tree-specific.

**Not checked:** the BinaryFold output claim (binary-fold.tex:14–17).
