# Fresh independent JLAMP referee #2 (Opus, ~110k tokens, 13 tool calls)

**Scope:** read the abstract and intro, all theorem statements, and these proofs in detail: status-antipode, both division propositions, local criterion, detect, least-detect, history, and the subterm conversion.

**Recommendation:** major revision.

## Strengths
- Δ^(3) with antichain middles is a natural, clearly put setting; ∂₂ shows polynomials cannot see dependency (Fig. 1).
- Remainder congruences for every order via p₋ₐ = χ_a∘S; the scheduler appears exactly off chains. "Illuminating."
- Exact runs gives a precise scheduler-agnostic semantics.
- General stack recovers McBride's stack, with the free-monad zipper as the antichain case.
- The detection results are new and correct.
- Honest about what is classical; mechanisation is labelled.

## Weaknesses
- **Antipode overclaim:** the antipode yields only the counting identities; the isomorphisms are proved directly and need choices.
- **Involution composite is loose:**
  - it holds only on McBride's domain, with the slot identifications Z = A and Z = B;
  - an involution is its own inverse, so "inverse of the second" is odd;
  - the domains should be stated.
- **Near-trivial theorems:**
  - resume-fold (save and restore a pure snapshot);
  - fusion (2)⇔(3) is classical;
  - both should be labelled as observations.
- **Thin programming content:**
  - no typed frame or catamorphism code in the main text;
  - the migration examples are contrived;
  - no real system is named that keeps a cut-closed linear log.
- **Telegraphic style:** exact-runs, genstack and the free-monad zipper proofs are sketches.

## Coherence
- **Partly credible.** Structures genuinely over H: states as Δ^(3) terms, M_d, division as convolution inverse, the coaction, and the detection quotients. The parallel check needs a *bi*algebra quotient.
- **What does not run through H:** payload rules, chain rule, machine, exact runs, fusion. Typed dissections are not elements of H.
- **Reads as two papers:**
  - (a) concurrent dissection plus parallel fold (conflict-free);
  - (b) preservation and detection with conflict.
  - The bridge through histories is thin.

## Errors
None found in the checked proofs. Imprecisions:
- "neither choice is needed" is undefined;
- the domains and typing of the involution composite.

## Top 3 changes
1. Calibrate claims: classical versus new, exact domains, and which results use the Hopf structure.
2. Programming content: typed frame and catamorphism code, a realistic migration example, implementation discussion.
3. Motivate the detection part operationally or split it; expand the sketched proofs; loosen the style.
