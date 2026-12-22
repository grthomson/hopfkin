# Referee report, round 26: "Concurrent Dissection in the Bialgebra of Finite Orders"

Scope: the abstract (main.tex), s01, s05, s04, s03 (including inversion.tex) and the changed parts of s09. I read the .tex sources only. Nothing was compiled or run, and the Lean appendix was skipped as agreed. The title, the bialgebra framing and the length are treated as the author's decisions.

## Recommendation: accept

Two copy-edits are needed; neither needs another round. All four changes I set as the condition for acceptance are made. Three of the four recommended fixes are made too; the pinpoint citations are still unverified. No new mathematical errors.

## Earlier concerns

The earlier concerns are now better addressed.

The four changes required for acceptance:
- Naturality is now defined before it is used (s04-states.tex:205-206).
- The paper now states that ∂_Z F⁺ = ∂_Z F (s09-evaluation.tex:102-103).
- "Linear dissection operator" is gone. The contribution now says that the remainder identity forces a convolution inverse, which the antipode supplies (s01-intro.tex:150-154).
- "Restriction and gluing are inverse bijections" is restored (s03-calculus.tex:292-293).

Recommended fixes:
- Done: the table column now reads "In progress" (s09:73-74).
- Done: Johansen and Prisacariu are identified as the same author (s04:56-58).
- Done: Joni–Rota is cited (s01:100, :125).
- Still open: the pinpoint citations (Stanley Ex. 3.73(a)/(b), ABS Ex. 2.3, GKT Lemma 6.13) remain unverified by me.

Also improved:
- The paper now says plainly that the coalgebraic-semantics sense of "bialgebra" is a different object (s01:107-125). JLAMP readers will need this.
- The consistent-cut citations are added (s05-bialgebra.tex:44-46).
- The middle piece is defined explicitly (s04:15-16).
- π is now a linear map (s04:51-53).
- The multiplicity example now tells the reader why positions matter (s04:128-132).
- The abstract no longer contains formulas and describes the remainder result accurately (main.tex:51-56).

## Checked and correct

- fig:bialgebra, diagrams (a)–(d) (s05:118-166).
- D_1 as a derivation along Δ (s04:175-180).
- The multivariate remainder in rem:positional (s04:251-256). Setting z_e = −a_e kills every D ≠ E_P because N_D is nonempty.
- The position-wise division (s04:257-263).
- The new multiplicativity argument (inversion.tex:118-123). S is multiplicative because H is commutative, so d_z is a character and M_{d_z} is multiplicative.
- The dual-division reading of Enc_{−b} (inversion.tex:162-165).
- The antipode described as the convolution inverse of id (inversion.tex:80-82).

## New issues

1. **s01-intro.tex:122-124 (copy-edit, please fix).** "Only some bialgebras have one, and it is unique when it exists, so H is a Hopf algebra" is a non sequitur. Existence of the antipode makes H a Hopf algebra; uniqueness does not. Suggested wording: "A bialgebra with an antipode is a Hopf algebra; the antipode is then unique."
2. **s04-states.tex:241-263 (notation, please fix).** rem:positional uses A_e for the input type at position e. Two pages earlier A_k means the antichain on k events (s04:166; inversion.tex:14-16). Rename the per-position types, for example to A^{(e)} or α_e. Also, Quot_e depends on the selector ν; write Quot_{ν,e} or say so.
3. **s05:161-162, caption (c) of fig:bialgebra (optional).** The caption says the compatibility law "gives F_{P∥Q} ≅ F_P × F_Q". The law on isomorphism classes does not give the typed isomorphism. The bijection J(P∥Q) ≅ J(P) × J(Q) on named cuts does, as s01:130-131 says correctly. Add "on named cuts".
4. **main.tex:53-54 (optional).** It is the operator that commutes with further cuts, not the weighting. Something like "among weightings whose operator commutes with further cuts" would be accurate.
5. **Trivia.**
   - s03:5 still uses Q for the generic quotient, which clashes with orders Q now that the instances are named Quot.
   - "Clearly," at s04:158 adds nothing.
   - The caption of fig:bialgebra omits εη = id.
   - inversion.tex:118: "forces" could be "recovers", since thm:three already proves the product law.

## Length

The draft is now 34 pages, up from 31. The new figure and remark account for part of the growth, and both earn their place. I do not pursue length further.
