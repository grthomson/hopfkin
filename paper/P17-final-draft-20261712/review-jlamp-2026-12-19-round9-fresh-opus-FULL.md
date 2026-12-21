# Referee Report — JLAMP: "Concurrent Dissection and Resumable Parallel Folds"

(Fresh Opus reviewer, full paper, 2026-12-19. Verbatim report as returned. Line numbers refer to the sources before the round-9 fixes.)

## Summary

The paper extends McBride's dissection from left-to-right positions to an arbitrary dependency order. The organising structure is the classical Hopf algebra of finite posets (product ∥, coproduct by down-set splitting). Marking the middle factor of Δ⁽³⁾ gives bicomodule maps M_d; among them are the k-hole operators ∂_k, obtained all at once via the antipode (Thm "Simultaneous holes by inversion"). Typing terms gives payload functors F_P with a chain rule for order substitution. Division and the remainder theorem hold as count identities (χ_b⋆χ_a⁻¹⋆χ_a=χ_b) and become typed isomorphisms once a scheduler ν is chosen; without one, McBride's traversal bijection exists only on chains (thm:rigid). A resumable parallel fold machine has reachable states exactly J(K_v) (thm:exact), with frames as generalised stacks, and a free-monad zipper for antichain shape orders. Checkpoint systems are H-comodules. A conversion preserves futures iff it is a discrete opfibration (thm:lifting), iff it commutes with T₁ (and T₂ with conflict) (thm:local). The coarsest detecting coalgebra quotients are the Berg–Serrano quotients q₁, q₂ of QSym. Migration of a suspended fold is possible iff fold fusion's kernel condition holds (cor:fusion).

## Recommendation: Major revision

Every theorem I checked by hand is correct; I found no error in any stated theorem. The synthesis is original and fits JLAMP's remit. The reasons for "major" rather than "minor" are:
(1) the paper is a compendium of seven threads, several classical or near-classical, so the new contribution is hard to isolate, and "a single bialgebra organises the theory" is only partly borne out;
(2) the prose overclaims what the two-hole test characterises (abstract, intro, §7), and one remark relies on an unchecked hypothesis;
(3) the race model is cited against Haskell's `race` but does not model cancellation;
(4) extreme density and heavily overloaded notation.
All four are fixable without new mathematics.

## Strengths

- **Genuine generalisation of McBride.** Every construction reduces to McBride's on chains: the dissection functor, the chain rule (cor:tau, thm:seq-spec), the stack (prop:genstack) and division. The rigidity theorem shows that the traversal bijection is what fails off chains, and that even a single cardinality identity at |A|=2, |B|=1 forces a chain.
- **Division as literal convolution division.** Reading the remainder theorems as left and right division in the noncommutative character group is genuinely illuminating. The explicit example ([x]∥[y]);[w] (s03 l.530) is good. The observation that the typed isomorphisms are the sign-reversing involutions behind the antipode identity (prop:antipode-division(3)) is elegant.
- **The step-function law.** For folds, thm:local becomes `map F (step m) ≡ step' (F m)` up to permutation (s09 l.732–750). This is a practical, testable law and the most programming-relevant result in §7.
- **Careful bookkeeping.** Occurrences versus collected tensors, the seam convention, empty blocks, and ∂₂ ≠ ∂◇∂ are all handled with care.
- **Honest scoping.** Classical ingredients are cited, and the mechanisation scope is stated per result.

## Weaknesses and concerns (ranked)

**1. Diffuseness; what is new (whole paper; intro l.131–190).**
The paper contains typed dissection and the chain rule, division, rigidity, the fold machine, the lifting/local/conflict theory, QSym observation quotients, history projection, refinement, and migration. Several pieces are classical or nearly so:
- the poset Hopf algebra;
- J(P̂), which is the ST-configurations;
- Möbius inversion;
- the bicomodule classification;
- (2)⇔(3) of cor:fusion;
- the discrete-opfibration and open-map reading of thm:lifting;
- the directed link criterion behind thm:local.

The Hopf structure is essential for ∂_k, division and the q_k. It is not essential for thm:local, thm:exact, prop:genstack or cor:fusion, which use only covers, squares and structural induction.

*Fix:*
- Add an enumerated contributions list near the end of §1, tagging each item as new, new proof of known, or classical, and saying whether it uses Δ, the product, or S.
- Move peripheral material to an appendix or a companion paper: the transport paragraph (s04 l.314–323), prop:antipode-division(6), prop:freezip, thm:history and thm:refinement.

**2. Overclaim on the two-hole test, and a gap in a remark (abstract l.55–57; s01 l.124–129; s09 l.400–404, 793–798).**
The prose says T₂ is needed "exactly" for cross merges. prop:conflict-test(2) proves this only under its hypothesis on N: distinct squares with a common bottom have distinct pairs of middle points. Without that hypothesis the claim fails.

*Counterexample.*
- M: s⋖a, s⋖b, a⋖w, b⋖w, a⋖t_a, b⋖t_b. This is the configuration poset of a prime event structure with γ#β and δ#α.
- N: s'⋖a', s'⋖b', with two tops y₁, y₂ each covering both a' and b'. N is a valid checkpoint order, and s09 l.642 explicitly allows it.
- F: s,a,b ↦ s',a',b'; w ↦ y₁; t_a, t_b ↦ y₂.

The first bijection holds everywhere and there is no cross merge: the only conflicting covers are w and t_a at a, and w and t_b at b, and none of these has covers. Yet t_a ≠ t_b both lift y₂ from s, so futures are not preserved, and only T₂ detects it.

*Fix:* replace "exactly" by "for event-structure configurations", or include this example.

Separately, the remark at l.796–797 ("A conflict-free M has no cross merge, so for such targets…") has two problems: "targets" should be "sources", and it invokes (2) without verifying its hypothesis on N. The claim is true but needs an argument such as this. Lift a maximal saturated chain from F(s) via the cover bijections. It ends at a covers-free state of ↑s, which in a conflict-free M is ⊤. Hence ↑F(s) = [F(s), F(⊤)] is a distributive lattice, so squares over F(s) are determined by their middle points. Since (2) uses the hypothesis only at F(s), this suffices. Please add it.

**3. The race model does not match `race` (s09 l.384–404, 800–824; s01 l.121–123).**
Haskell's `race` cancels the loser; the paper excludes cancellation (s01 l.190). The text also leaves implicit that the continuation must be duplicated per winner, because PES events have unique causes. Binary symmetric conflict cannot express cancellation here: conflict between the winner's finish and the loser's pending events would forbid the winner finishing after the loser has progressed. Expressing it needs asymmetric conflict or the configuration structures the paper itself cites [vGP09].

*Fix:*
- Call the model a non-cancelling race and explain the duplication.
- Discuss the cancelling case or mark it as future work, and soften the `async` comparison.
- In the speculative example, define the store's target checkpoint system N explicitly. Its square [F(s), t] is asserted, not constructed.

**4. Some named theorems are thin.**
- thm:rigid reduces to "|F¹(1,1)| = n iff P is a chain" plus counting.
- In cor:fusion, (1)⇒(2) is evaluation at the full cut and (3)⇒(1) is structural recursion.
- thm:local is the directed link criterion, which the paper itself acknowledges (s10 l.62).

*Fix:* downgrade some to propositions, or state precisely what is new relative to [HaglundWise08, FahrenbergLegay14, JNW96, Malcolm90].

**5. Density and notation.** Proofs are often one-paragraph sketches, for example thm:bialgebra, thm:exact and the inverse in thm:seq-spec(3). Notation collides badly:

| Symbol | Meanings in the paper |
|---|---|
| T | trees; T_f, T_i; compatible maps T; 𝒯_s |
| F | base functor; F_P; conversion F: M→N; free monad F* |
| A | allowed pairs; element/input type; A_n |
| Z | running payload; Z_z; Z(s) |
| M | maximal events; M_d; systems M; 𝓜_R |
| L | labels; checkpoint order; L_D; L_s; machine L |
| R | running set; frame data; R_φ |
| I | started set; I_y; I_s |
| S | antipode; shapes; 𝖲 |
| E | E_P; E_M(s) |

*Fix:* rename at least T_f→Θ_f, conversion F→Φ, element type A→E, frame data R→Ρ, and Z(s)→ζ_M. Define A_n in §2 beside C_n, since it is used at s03 l.242 and l.612 before its definition at s09 l.548.

**6. Programming significance of the observation quotients (§7.4).**
Who keeps a "linear summary of work" to test conversions?

*Fix:* give one concrete scenario (checkpoint logs, a profiler counting rounds), or shorten.

**7. Mechanisation and artifact.**
- The ✓/✓* marks need a decoder ring. Several results are mechanised only for series–parallel orders (prop:payload, prop:seq) or under extra laws (thm:local with the target decomposition law).
- Lean is v4.29.0-rc1, a release candidate.
- No artifact link or DOI is given for the Lean or Haskell code (`Dissect/*.hs`).

*Fix:* add a table with columns for statement, Lean scope, extra hypotheses and paper-only steps, and add an archived artifact.

## Correctness — what I checked

| Result | Finding |
|---|---|
| prop:conflict-test(1) | Correct. [F(s), y] is distributive of rank 2 with two atoms, hence a square. A preimage square forces t ≥ a, b. A one-line alternative: t_a ≠ t_b, both in ↑s, share an image, contradicting thm:lifting(3). |
| prop:conflict-test(2) | Correct under its hypothesis. Injectivity on J does not need it; surjectivity does (counterexample above). The proof writes "a∨b", but in a general M the join depends on the chosen u, since two squares may share middle points. This is harmless (any square [s,w] with middle points a, b in the distributive [s,u] maps to y), but it should be phrased that way. |
| Races paragraph | Correct for non-cancelling races. The only conflicting covers are the two root finishes when both are enabled, and PES configurations satisfy (2). In the speculative example I verified the single-move test on ↑s and the degree-2 discrepancy A₂ − 2C₂ = ω at t. "A state one step after the left's finish" is ambiguous between a and t_a; it means a cover of a. |
| thm:rigid | Correct, including m = 2ⁿ − 1, the surjection onto nonempty subsets (S ∩ ↓x∖{x} = ∅ by minimality of x) and the two preimages for an incomparable pair. |
| prop:remainder | Correct. Running sets are arbitrary subsets of Rdy(D), respectively of Top(I) with D = I∖R a down-set. |
| prop:antipode-division | (2)–(4) correct, including ρ∘λ⁻¹ = right on chains and the a²b example (1 vs 2). |
| thm:local, thm:lifting | Correct. |
| thm:detect | Correct, including degree-2 injectivity from the (1,1) component. |
| cor:least-detect | Correct, including the kernel inclusion via iterated Δ_C. |
| thm:history | Correct. |
| cor:fusion | Correct. |
| Subterm abstraction | Correct: fold_{b_s} = abs_s; h = abs_r sub_s is an algebra morphism; abs_s sub_s = id on B_s. |
| Appendix | Predecessor masks correct; the bijection (a b)(d e)(f g) proving Γ(P) = Γ(Q) correct. |
| Other checks | prop:seq; the Hochschild cocycle; the antipode recursion; thm:mark classification; thm:status-antipode; the transport (φ⊗φ)Δφ⁻¹ = M_h; the counts 70 and 90. All correct. |

## Section-by-section presentation

- **§1:** Too many forward references, about twenty in the bialgebra paragraph (l.152–190). The race material in l.121–129 is premature. Lead with fig:firstcut and the parity migration, which are very good.
- **§3 (s05):** Clear. The running example W silently omits first arguments; say so explicitly at l.9–14.
- **§4 (s04):** The ∂₂ vs ∂◇∂ discussion is excellent. l.314–323 (transport of Δ, then "future … split order") is disconnected; cut it or explain why it matters.
- **§5 (s03):** The longest and hardest. thm:seq-spec bundles three results. A serves as both the fixed element type and the pending-input type above it (l.283–289), which is confusing. The division subsection has six parts; (5) and (6) could be remarks.
- **§6 (s09 first part):** Good. Def frames should display the constructors Run and Wait in eq:frames. "Keyed" is used at l.9 before keys are defined at l.37.
- **§7:** The opening (l.373–424) is a page of roadmap mixing motivation, races and results before checkpoint systems are defined. Move the races material after prop:conflict-test.
- **§8 (s06):** Clear. The parity readout example helps.
- **§9:** Thorough. Consider combinatorial species and datatypes (Yorgey) and generic zippers (Hinze–Jeuring).

## Minor issues and typos

1. s09 l.289–290: "arguments of r", "in w": undefined (presumably run, wait).
2. s06 l.196: "r_f" should be run_f.
3. s09 l.797: "targets" should be "sources" (see concern 2).
4. s04 l.28 uses \hat P; elsewhere the paper uses \widehat P.
5. s09 l.393: "The configurations form a prime event structure." The events form the PES; the configurations form a checkpoint order.
6. s09 l.1021: cite the published proposition numbers, not "of the arXiv version".
7. s04 l.177: citing [ArdilaOwenSullivant12] for "vertices of the cube are D∪B" is odd for a trivial fact.
8. Taste: labels such as prop:coaction on a Theorem and thm:history on a Proposition are invisible in print but confusing for editors.
9. s01 l.161: an overlong source line merges two sentences ("…summarise work. Cutting twice…"); check the reflow.
10. fig:cell-types and fig:pcata cite files not included in the submission; give a repository path or DOI.
11. Taste: "This is a semantics paper" (s01 l.186) reads abruptly; fold it into the scope sentence.
