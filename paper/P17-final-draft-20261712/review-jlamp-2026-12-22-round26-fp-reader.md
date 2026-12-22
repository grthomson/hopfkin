# P17, round 26: FP/types reader (JLAMP)

Reader: a functional programmer and type theorist. Knows Haskell, F-algebras,
free monads, zippers, McBride's derivatives and dissection, and basic
concurrency. Does not know combinatorial Hopf algebras.

Read this round: the abstract (main.tex:37-71), sections/s01-intro.tex,
sections/s05-bialgebra.tex and sections/s04-states.tex in full, plus the
changed passage in sections/inversion.tex:162-165. I did not reread s03, s09
past line 120, s10 or the appendices this round. I made no edits to the paper
and compiled nothing.

## Recommendation: accept

Pages 1-7 now read straight through for this reader. What is left is three
small wording fixes, none of which affects the content.

## Do the first seven pages read more easily?

Yes, clearly.

- **The abstract (main.tex:37-71) now parses on the first read.**
  - Cuts are defined in words at :40-41.
  - The polynomial functor is named at :47-49.
  - The antipode and Möbius result is stated without formulas at :51-56.
  - The fold paragraph uses "We show that" and "folding algebra" (:58-70).
- **The intro (s01) flows.**
  - The antichain reason is given once, at s01:47-49: no event starts before
    its predecessors finish.
  - "Tree signature" and "pure fold" are glossed at s01:52-56.
  - The division sentence at s01:139-141 is exactly McBride's `right` in
    words.
- **s05 gives me anchors I already have.**
  - The fold as the unique map out of the initial algebra (s05:25-27).
  - Atomic events, with subprograms entering by substitution (s05:27-30).
  - Consistent cuts in the Chandy-Lamport sense (s05:44-46), which
    concurrency readers will know.
  - The explicit counit law (s05:99-104).
  - The program reading of 1⊗V and V⊗1 (s05:205-207).
- **s04 has three good additions.**
  - The proof of thm:three is now symbolic and short (s04:80-102).
  - The 5-versus-9 multiplicity example (s04:128-132) finally makes it
    concrete why the types need uncollected terms.
  - The Leibniz rule is written out before the phrase "derivation along Δ"
    appears (s04:175-180).
- **The earlier loose end in inversion.tex is closed.** inversion.tex:162-165
  gives the Enc_{-b} identity a program reading: the remainder of the dual
  division is the state where nothing has started.

## Do fig:bialgebra and the Turi-Plotkin paragraph help or get in the way?

- **The Turi-Plotkin/Rutten paragraph (s01:107-125) helps.** Its first two
  sentences are the warning an FP reader needs. Listing m, η, Δ and ε with
  their program meanings is short and concrete.
- **fig:bialgebra (s05:118-166) helps, as a summary.** It comes after the
  prose has already explained each law on V, so it does not block the
  reading. Commutative diagrams are familiar ground. Its best feature is the
  caption, which ties each law to the result it supports:
  - (a) gives the pairs of cuts;
  - (c) gives F_{P∥Q} ≅ F_P × F_Q;
  - (d) gives the inversion in sec:inversion.

  Diagram (c), with H^{⊗4} and the twist τ, is the only one I had to look at
  twice, and the caption carries it.

## New or remaining points (all small)

1. **The second half of rem:positional uses material defined later**
   (s04:251-263). It relies on the remainder identity, the grouping by D of
   sec:division, eq:rightdiv, ν(D), a_e+z_e and Quot_e. In main.tex the
   sections run s01, s05, s04, s03, so all of these come after the remark.
   The first half (:242-250, positional types and the product law) reads
   fine. I could not follow the second half on a first pass.
   - Suggestion: end the remark at :250 with one sentence such as "the
     remainder identity and division extend with a weight per position (see
     sec:division)". Move :251-263 there.
   - I checked the factorisation itself by hand. For fixed D, I = D ∪ R
     with R ⊆ min D^c, which gives ∏(a_e+z_e) over min D^c. It holds.
2. **A non sequitur at s01:122-124.** "Only some bialgebras have one, and it
   is unique when it exists, so H is a Hopf algebra." The "so" follows from
   uniqueness, but the conclusion needs existence. Suggestion: "Since H has
   one, H is a Hopf algebra; when an antipode exists it is unique."
3. **The abstract sounds circular at main.tex:55.** "The weighted count of
   all pauses" should be "the weighted count of all nested pairs of cuts".
   Pauses are already the antichain pairs, so as written the sentence seems
   to assume its conclusion.

Optional, lower priority:

- main.tex:38. "We use a bialgebra to represent the intermediate states" is
  slightly off. The bialgebra enumerates the pairs of cuts; the types
  represent the states. "To enumerate" or "to organise" would be more
  accurate.
- s05:202-205. "The whole tree contributes V⊗1 separately" still puzzles a
  reader for whom both are ordinary terms of eq:coproduct. The program
  reading that follows rescues it. "Separately" could become "as a separate
  term, which Connes and Kreimer write apart from the admissible cuts".
- s04:158. "Clearly," can go.

## Has my opinion changed?

Yes, it has moved from "minor revision, close to accept" to "accept".

- The FP payoff is visible on page 2 (s01:62-87).
- The bialgebra is introduced with the right warning (s01:107-112) and is
  tied to results rather than left as decoration.
- The three items above are copy-edits.

Caveat: this round covers only the abstract, s01, s05, s04 and
inversion.tex:162-165. I have still not checked that the Haskell appendix
matches the sketch at s01:76-79.
