# Round 24: FP-reader third look, with a recommendation, 2026-12-21

Reading path: the abstract, s01, s05 and s04, plus a skim of s09:1-120. s03, inversion, the later fold sections and the appendices were not read, and correctness was not checked.

## 1. The five notions and the abstract
- **Trunk: clear.** Defined at first use (s01:90-91; s05:125-126).
- **Middle piece: clear** (s04:14-15). The intro now says "the positions I∖D between the cuts" (s01:94-95).
- **Cursor: clear.** A one-hole dissection with a focus (s04:237-240), i.e. a zipper. Fig. cursor is cited four lines before the definition, which is harmless.
- **Division: adequate.** Informal at s01:119-122, with McBride §6 cited; the formal version is at s03:3.
- **Remainder law: no longer named.** It is stated three ways, which the reader linked only on a second pass:
  - "opposite weights" (main:47-49);
  - "this division … recovers two identities of Haiman" (s01:122-124);
  - "the counting identity for division" (s01:132-133).
- **Abstract: now parses.** The quiescent-states sentence (main:56-60) is clear, and "admissible pairs" is gone.

## 2. Still confusing
- main:49: "linear rules" — say for what (e.g. "for assigning weights to middle orders").
- s05:39 versus s01:115-116: still does not say that the isomorphism classes exist for counting.
- s01:141-142: "inversion on the remaining order selects simultaneous moves" is vague.

## 3. Recommendation
**(a)** Yes, the reader would recommend it to FP and types colleagues working on zippers, parallel folds or resumable computation. Suggested route: s01, §4.3 (s04:166-246), s09 and the Haskell appendix first; skim s05.

**(b) As a JLAMP referee from the FP and types side: minor revision.**
- The FP value fits JLAMP well:
  - a polynomial type for paused concurrent traversals, reducing to McBride on chains (s04:226-235);
  - a recursive Suspended type with zipper frames, List(Frame)×G(B) (s09:56-113);
  - free-monad closure and fusion at every pause.
- On this reading path the bialgebra mainly organises and counts. Name one place where it predicts or constrains a type or program, rather than recounting one.
- Wording: unify the three phrasings of the remainder law, and gloss "linear rules".
