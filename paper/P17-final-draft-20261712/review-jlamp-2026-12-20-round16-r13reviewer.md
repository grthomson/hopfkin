# Round 16: re-review by the round-13 reviewer (Opus, light), 2026-12-20

This reviewer previously said major (borderline minor).

**Recommendation:** minor revision.

## (a) Better overall
- Clearly better. Ten of the reviewer's twelve earlier comments are met.
- The typed `steps` and the coaction ρ answer the main earlier weakness: the step algebra now acts on saved values.
- The chunked-array example and Lemma 6.1 are useful.
- The cost is the story's shape:
  - division (§4) and its remainder theorem (§8) are separated by the fold;
  - the step material sits in two places (7.4 and 8.3–8.4).

## (b) Rigour
The substitution, rigidity and exact-runs proofs are complete and readable. Remaining slips:
- **s04:73–76.** "Asynchronous step" is undefined, and Z clashes with the payload type. Delete the sentence, or define the term and rename the variable.
- **s03:353–354.** The lemma gives that preceding blocks have *started*, not *finished*; "finished" needs the antichain argument at 357–362. Say "started" here.
- **"Legal"** (s03:362; s09:213–216) is undefined. Write ∈ St(P). The s09:215 gloss equates a value with an index.
- **s09:388.** `Cut_d` is defined inside the proof of Prop. 8.4 but used in the statement of Cor. 8.5. Define it before the proposition.
- **s04:109–114.** Define the k-hole configuration as (D,I) ∈ St(P) with |I∖D| = k, not by "leaving positions unfilled".

## (c) Terminology
- **"Marking"/`Mark_z`** (main:49, s01:81, inversion:18, 36) collides with Petri-net markings.
- **`Partial`** (s09:48) should become `Suspended`.
- **"Move"** comes from game semantics, but it is defined, so it is acceptable.

## (d) New errors and inconsistencies
- **Symbol clashes:**
  - R means the active set (s04:43) and the composite (s03:275).
  - z is a bound element at s03:236.
  - 𝒟 sits next to D.
- **s05:21.** "its size" now refers to the position.
- **Overclaim.** The abstract (main:49–51) and intro (s01:84) say division and the causal order give "the same dissections". Thm 8.2 holds only on isomorphism classes, i.e. for the counting polynomial, as inversion:162–165 concedes. Hedge both passages.

## (e) Top three fixes
1. Repair the proof slips in (b).
2. Rename "marking" and `Partial`, and remove the R/z/Z clashes.
3. Hedge "same dissections" to the counting level. Explain why the remainder theorem comes after the fold, or move 8.1–8.2 next to §4.
