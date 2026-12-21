# Referee report: "Concurrent Dissection in the Bialgebra of Finite Orders"

Submitted to the Journal of Logical and Algebraic Methods in Programming (JLAMP). Reviewed on 2026-12-20.

## 1. Summary

The paper generalises McBride's dissection from lists and other chain-ordered containers to positions under an arbitrary finite dependency order. A suspended traversal is a pair of nested down-sets D ⊆ I whose difference is an antichain, i.e. an ST-configuration. These pairs are read off the iterated coproduct of the incidence bialgebra of finite posets and are typed as a polynomial functor F_P(A,Z,B). The paper then proves:
- a product law, division, and a decomposition against any linear extension;
- that McBride's `right` bijection forces a chain;
- a Möbius-inversion characterisation of the antichain test;
- a substitution (chain) rule;
- for a resumable parallel tree fold, that reachable states correspond exactly to the down-sets of the split order;
- that step operators form a Hasse–Schmidt derivation, and that fold fusion commutes with moves and steps.

## 2. Verdict: minor revision

The core contribution is coherent, well illustrated and in scope for JLAMP. It consists of the concurrent dissection type, the rigidity result, frames that keep sibling work in progress, and exact reachability for the fold. None of the problems below needs new research. They concern:
- how the novelty is placed against the concurrency literature;
- the place of the inversion material in the story;
- notation clashes and a few coined terms;
- the lack of concrete code for an FP audience.

If the authors cannot show a programming payoff for the later algebraic sections (§5, end of §7, Appendix A), those sections should shrink. That would be a larger change, but still an editorial one.

## 3. Strengths

1. **A natural question with a clean answer.** The question is what a traversal must save when several positions can be in progress at once. The answer ("two cuts, antichain middle") is simple and recovers McBride's clowns and jokers exactly on chains (s04-states.tex:187–199).
2. **The rigidity result is crisp and useful.** Prop. `thm:rigid` (s03-calculus.tex:198–218) shows why McBride's `right` is sequential in principle. Prop. `prop:extra` with Fig. `fig:extra` says exactly which states a fixed left-to-right traversal omits.
3. **A real programming insight about stack frames.** The frame uses the derivative in Z, not the one-hole part. So a frame can keep a partly evaluated sibling (s09-evaluation.tex:93–129). This is exactly the case a naive "one child in progress" frame would lose.
4. **An excellent running example.** The expression (2+3)×(4+5) carries the reader through cuts, holes, the split order, the fold state, step counting and fusion. The parity-by-fusion ending (s09:509–512) is a nice touch.
5. **Plain, economical prose.** I found no purple prose. Sentences are short, and claims are scoped honestly, e.g. "Scope and limitations" (s10-related.tex:59–65).

## 4. Weaknesses

1. **The concurrency novelty is understated in one place and unclear in another.** Several facts are known for conflict-free event structures:
   - the order-theoretic half of Thm. `thm:three` (ST-configurations are down-set pairs with antichain difference);
   - the split-order isomorphism (eq. `eq:split`);
   - the Boolean-interval / HDA-cell picture.

   The paper cites the sources but does not say plainly that the new part is the *typed payload* and its programming uses. Concurrency readers will look for that sentence.
2. **The inversion section reads as a detour.** §5 (inversion.tex) re-derives the antichain test that §3 already proved. Its only later use is Prop. `prop:res-inv`. Its last subsection (Stanley's G_P, the divided difference versus the derivative) has no programming consequence. The section also breaks the flow from division (§4) to substitution and the fold (§6–7).
3. **The FP payoff of the later algebra is thin.** The paper builds a coaction ρ, an operator calculus (M_d, ◇, Cut_d, Pref(t), L(t)), Hasse–Schmidt derivations and Appendix A's quotient. All of this yields identities such as L² − 2L₂ = Cut_{1_{C₂}}. Table `tab:programs` tries to justify these rows, but several rows (Pref inversion, L² − 2L₂) name no operation a programmer would write or run.
4. **No executable code.** The Haskell interface is explicitly schematic (s09:133–148). The text says the shape-indexed invariant "can" be enforced with a GADT or a smart constructor, but no such code is shown. JLAMP's FP readers will want at least `moves` for the binary-tree example.
5. **Notation and terminology drift.** Several symbols carry two or three meanings, and the basic objects have several names (see comments 3 and 7).

## 5. Specific comments

1. **main.tex:35–47 (abstract).** The abstract opens with "the bialgebra of finite orders" before saying what problem is solved. "Cutting the remaining order determines which moves can be made together" is vague. *Fix:*
   - lead with the problem: saving a traversal with several positions in progress;
   - name ST-configurations for concurrency readers;
   - state the three concrete results: rigidity of `right`, frames that keep sibling progress, and exact reachability.
2. **s01-intro.tex:91–95 (contribution 2).** "Independently, compatibility with cuts and a remainder law recover the antichain condition" cannot be parsed before §5. *Fix:* "The antichain condition is also the unique marking compatible with re-cutting for which division leaves remainder b^n."
3. **Terminology: positions, calls, events, applications and endpoints.**
   - s05-bialgebra.tex:16–18 says that a position "denotes one event … an application".
   - s04-states.tex:31–35 and the intro use "call".
   - s09:26 uses "application".
   - s04:220ff use "endpoint" for x^±.
   - "Position" also means container position (s04:212, s09:10–11).

   *Fix:* use "event" (or "call") for elements of P. Reserve "position" for container positions and "start/finish event" for x^±. Say once that an event of the fold is an application.
4. **s04:92–97, 163–172 ("hole", "dissection type").** In FP a hole is unfilled. Here holes carry values of type Z, and the "dissection type" F_P also includes 0-hole summands. *Fix:*
   - call I∖D the *active positions*;
   - keep "hole" for Z = 1;
   - call F_P the *configuration type* or *suspension type*, and keep "k-hole dissection" for F^k_P(A,1,B).

   Also, s04:41–43 reverses the literature's (I,D) order. Either adopt (I,D) or write the record as ⟨finished, started⟩ throughout.
5. **s04:51–69, 217–232 (Thm. `thm:three`, eq. `eq:split`).** *Fix:*
   - attribute the order-theoretic equivalence to the ST-configuration literature inside the theorem statement, e.g. "(cf. [Prisacariu14])";
   - mark the coproduct formulation and the product law as the contribution;
   - add a sentence to s10-related.tex:19–32 saying what is new for concurrency readers.
6. **s05:100–126 ("Where tree cuts enter").** The Connes–Kreimer paragraph serves the Hopf-algebra audience, not JLAMP readers. Lines 123–126 ("Specifying the down-set itself also works when paths meet or split") are unclear. *Fix:* reduce the paragraph to two sentences ("on rooted trees a down-set's edge boundary is an admissible CK cut") and move the rest to related work.
7. **Notation clashes.** *Fix:* rename one member of each pair.

   | Symbol | First meaning | Second (or third) meaning |
   |---|---|---|
   | ρ | the division map (s03-calculus.tex:61) | the coaction (s09:320) |
   | S | the antipode (s05:96, inversion.tex:85) | a set of endpoints (s04:286, s09:262) |
   | I | the started set | container position sets I_s (s04:212, s09:10) |
   | C | a chain C_n | a cut of P̂ (s04:271); the codomain coalgebra (step-summaries.tex:10) |
   | a, b | weights (inversion.tex:91) | leaf applications (s09:163) |
   | m | a state | m(I), the number of maximal elements (inversion.tex:209) |
   | H | the bialgebra (bold H) | the one-hole type H (s03:54); also 𝖧_z |

8. **s03-calculus.tex:52–56 and 198–206.** "Take Z = ∅" and then H = F^1(A,1,B) uses two different Z values within three lines without saying why. *Fix:* add one sentence: Z = ∅ for the pauses, Z = 1 for the marked context. Also, the proof of `thm:rigid` uses ℓ (line 213), which the statement never introduces. *Fix:* add "fix any linear extension ℓ". Consider retitling the result "McBride's `right` requires a total order", since "rigidity" is a coinage.
9. **inversion.tex (whole section, especially 168–221).** *Fix:*
   - move §5 after §7.3, just before Prop. `prop:res-inv`, which is its only consumer;
   - move "What remains after counting" (the G_P link and the divided difference versus the derivative) to an appendix or cut it;
   - keep eq. `eq:positive` with Prop. `prop:extra`.

   Also, inversion.tex:113–115 ("As a is an indeterminate, this determines the whole polynomial d_z") should say explicitly that the step is the substitution a = −z.
10. **s09-evaluation.tex:49–57, 93–98 (`Susp`, F′_P).** In FP "suspension" usually means a thunk. *Fix:*
    - rename `Susp` to `Partial` or `InProgress`;
    - write ∂_Z F_P for the derivative in Z, matching McBride's ∂ notation and making the contrast with F^1_P visible on the page.
11. **s09:133–148 and 242–248.** *Fix:* give a complete Haskell (or Agda) implementation of `moves` and `steps` for the binary `+`/`×` tree with independent children, in the paper or an appendix. Separately, "without a fairness assumption" (s09:245–246) is trivial for a finite acyclic system and invites the wrong comparison with fairness in concurrency. *Fix:* delete it, or say "every run terminates after exactly |U(m)| moves".
12. **Coined terms in s09:312–426 and step-summaries.tex:10–16.**
    - "Compatible with cuts", "Inversion of prefixes", the ◇ product, and "summary / sufficient / coarsest" (borrowed from statistics) are all new labels.
    - Appendix A's motivation (s09:479–481) is one sentence.

    *Fix:*
    - use standard names: "comodule map / bicomodule condition" for eq. `eq:compatible`; "Möbius inversion on the prefix lattice" for Prop. `prop:res-inv`; "the coarsest coalgebra quotient through which the step operators factor" for Appendix A;
    - state one scheduling use of L² − 2L₂ (e.g. detecting causal enabling, i.e. critical-path information for a scheduler), or drop Cor. `cor:enabled` from Table `tab:programs`.
