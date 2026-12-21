# Second-round referee report: "Concurrent Dissection in the Bialgebra of Finite Orders"

Submitted to the Journal of Logical and Algebraic Methods in Programming (JLAMP). Reviewed on 2026-12-20.

## 1. Verdict: minor revision (close to accept)

The revision deals with nearly all first-round points:
- the novelty is now stated honestly against the ST-configuration literature;
- the notation is largely cleaned up;
- executable Haskell now gives the step-inversion rows of Table 1 a concrete use.

One remaining problem is structural and new: moving §5 has split the fold section. It is quick to fix, together with a few small notation slips.

## 2. Status of first-round points

**Addressed:**
- W1 (novelty versus concurrency);
- W3 (FP payoff: `pairs` and `exposing`, and the honest "local test, not a critical path" at s09:489–491);
- W4 (executable code, Appendix A);
- comments 1, 2, 4, 5, 6, 8, 10 and 11.

**Partly addressed:**
- **W2 / comment 9.** The inversion material moved and the G_P digression shrank (inversion.tex:163–172). The divided difference and eq. `eq:positive` now sit with Prop. `prop:extra` (s03:197–215), and a = −z is now explicit (inversion.tex:109–110). But the move creates the section-structure problem in N1.
- **W5 / comment 7.** ρ/λ, S/Ω, I_s/E_s, C/Γ, a,b/x,y, m(I) and H/Ctx/𝖬𝖺𝗋𝗄 are all fixed. One new clash appears (N3).
- **Comment 3.** s05:16–19 now defines events, visits and endpoints well. But s04:31–44 and s04:97–101 still switch between "events" and "positions" within one paragraph (N5).
- **Comment 12.** The prefix-inversion proposition and Appendix B are renamed. "Sufficient" (step-summaries.tex:11–15) is still a borrowed coinage, and "bicomodule identities" is imprecise (N4).

## 3. New problems introduced by the revision

- **N1 (structure; the main issue).** inversion.tex opens with `\section` but is `\input` in the middle of §6, at s09-evaluation.tex:311. The rest of the fold chapter (s09:313–527) is therefore numbered as subsections of the new §7, "From the division law to enabled steps":
  - "Cutting a saved state";
  - "Two successive moves or one step?";
  - **"Fusion at every pause"**.

  Fusion is a property of the fold machine and has nothing to do with the division law. The intro roadmap (s01:105–108) still says §6 develops the fold.
- **N2 (code versus interface).** §6.3 (s09:137–142) gives
  - `data State g b = Fresh … | InProgress (Partial g b) | Done b`
  - and `moves :: (g b -> b) -> State …`.

  BinaryFold.hs:7–16 instead fixes φ = `eval` and B = `Integer`, and puts `Children` and `Active` directly in `State`. The mismatch is harmless but unexplained, and because φ is fixed the code cannot illustrate Prop. `prop:fusion`.
- **N3 (notation).** step-summaries.tex:11 names the quotient coalgebra Q. Q already denotes an order throughout the paper, including in the same proof (step-summaries.tex:71, c_α(P∥Q)). Also, s09:479 writes the candidate move as m → n, while n = |P| elsewhere and `n` is a state in BinaryFold.hs:35.
- **N4 (terminology).** inversion.tex:38–39 calls eq. `eq:compatible` "the bicomodule identities". Precisely, the equations say that T is a morphism of H-bicomodules from H to H⊗H, with Δ on the source and Δ⊗id and id⊗Δ on the target.

  inversion.tex:172 ("The first identity is polynomial after expansion") is cryptic.
- **N5 (minor drift).** "Visit" is new (s05:17, s03:124–137) and fine. But s04:37–44 says "finished events … started events" and then "active positions" two lines later.

## 4. Remaining edits, in priority order

1. **Fix N1.** Move "Fusion at every pause" (s09:498–527) to just before s09:311, so that §6 ends with fusion. Then retitle §7 to cover what it now contains, e.g. "Inverting prefixes: from division to enabled steps". Alternatively, demote inversion.tex to subsections of §6. Check that the roadmap at s01:105–108 matches the result.
2. **Fix N2.** Add one sentence to binary-fold.tex:3–11: the code specialises the §6.3 interface to the binary shape, inlines `InProgress`, and fixes the algebra. Better still, parametrise `steps` by `alg :: Layer b -> b`, so that the fusion example of s09:524–527 can be run.
3. **Fix N3.** Rename the quotient coalgebra (e.g. 𝒬 or K) at step-summaries.tex:10–64. Write m → m′ at s09:479.
4. **Fix N4.**
   - At inversion.tex:38–39, write "…is compatible with cuts when it is a morphism of H-bicomodules".
   - Replace inversion.tex:172 with "Expanding G_P makes the right side a polynomial in a, b, z, so the identity also holds at a = 0 or b = 0."
   - At step-summaries.tex:11, consider "step-closed" in place of "sufficient".
5. **Fix N5.** After s05:19 add "In a traversal we identify each position with its visit, so an active position is one whose visit is active." Use "events" consistently at s04:31–44.
