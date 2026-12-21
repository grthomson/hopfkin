# Referee report: "Concurrent Dissection in the Bialgebra of Finite Orders"

Journal: JLAMP. Round 10. Date: 2026-12-20.

Scope of this review: I read only the `.tex` sources listed in the brief (current version in the root folder; previous version in `archive-17-pages-2026-12-20/`). I compiled nothing and opened no PDFs. As instructed, I take the mathematics to be correct and ignore the artefact and the bibliography. Line references are to the current sources unless they are marked `old:`.

---

# PART 1. Review of the current version

## 1. Summary

The paper asks what has to be saved when a computation with several calls in progress is paused. A pause is modelled as a nested pair of down-sets D ⊆ I of a finite dependency order P: D holds the finished calls and I the started ones. The calls in I \ D are running, and they can run together exactly when no upward path meets I \ D twice, that is, when I \ D is an antichain (Theorem "three pieces", `s04-states.tex:44-83`). The iterated coproduct Δ^(3) of the classical bialgebra of finite orders lists all nested pairs. Projecting the middle factor onto antichains gives the generating object 𝒟(P), and attaching result, running and input payloads to positions gives the type F_P(A,Z,B) of *concurrent dissections* (`s04-states.tex:155-158`). On a chain, the one-hole part is McBride's dissection (`s04-states.tex:181-190`).

The paper then develops:

1. Two typed divisions, one at the finished cut and one at the started cut (`s03-calculus.tex:10-39`), and from them McBride's `right` and division on chains (`s03-calculus.tex:41-82`).
2. An exact description, for any linear extension ℓ, of the states a sequential traversal misses: they form a summand (A⊔Z)×(Z⊔B)×W_ℓ (Prop. "two distinguished positions", `s03-calculus.tex:124-157`).
3. A rigidity result: McBride's traversal bijection exists, even as a bare bijection at |A|=2, |B|=1, only when P is a chain (`s03-calculus.tex:173-193`).
4. A second characterisation of the antichain test. Among operators that commute with further cuts, one remainder law, solved by convolution inversion, forces the antichain weighting (`inversion.tex:97-154`). Cardinality corollaries follow, including a link to Stanley's G_P (`inversion.tex:171-210`).
5. A typed chain rule for substituting orders into positions (`s03-calculus.tex:259-279`), which specialises to McBride's composition rule on chains.
6. A resumable tree fold (`s09-evaluation.tex`). It has a recursive frame type built from F^+ with Z := frames. Frames with one running application are isomorphic to a list of layers times arguments, and the layers use the Z-derivative rather than the one-hole part (Prop. `genstack`). The reachable states are exactly J(K_v), the down-sets of the split order (Thm "exact runs"). The next moves can be read off ∂_1 of the residual, and fold fusion holds at every pause.

An appendix tabulates which parts are mechanised in Lean and which rest on paper arguments.

## 2. Verdict

**Minor revision.**

Justification. The paper is coherent and short, and its scope is deliberately narrow. It states its restriction clearly: pure calls, fixed dependencies, pauses only between steps (`s01-intro.tex:104-107`). Several of its results are new as far as I can tell and are clearly useful to a functional-programming reader:

- the concurrent dissection type;
- the exact "missed states" summand;
- the typed chain rule;
- the generalised stack whose layers use ∂_Z instead of F^1;
- fusion at every pause.

The writing is plain and precise. The running example (2+3)×(4+5) is used consistently from the first page to the last.

The problems are in positioning and exposition, not in the results:

- **(W1)** The paper does not yet make the case that the bialgebra *on isomorphism classes* does work that the labelled cut lattice J(P) does not already do. The title puts the bialgebra at the centre.
- **(W2)** There is no code and no datatype declaration. JLAMP readers coming from FP will want to see M, `step` and McBride's `right` as types.
- **(W3)** Related work omits the most obvious programming neighbours (defunctionalised continuations and abstract machines, species derivatives, series-parallel/fork-join orders).
- **(W4)** The body gives no explicit contributions list and no pointer to what is mechanised.

None of these requires new mathematics. If the author chose not to address W1, by either earning or toning down the bialgebra framing, I would regard the revision as major, because the title and the abstract would then promise something the paper does not deliver.

## 3. Strengths

**S1. A good question with a clean answer.** The opening question, "what should we save?" (`s01-intro.tex:3-38`), together with the observation that one cut cannot distinguish "about to take the arguments" from "about to return 9", motivates the second cut in a few lines. The path criterion for the middle piece is elementary and memorable.

**S2. The McBride connection is exact, not just an analogy.** The paper recovers several of McBride's constructions as special cases:

- `right` as ρλ⁻¹ (`s03-calculus.tex:50-69`);
- division (`s03-calculus.tex:71-79`);
- the composition rule (`s03-calculus.tex:305-321`).

It also explains why these stop working off chains. The rigidity proposition is a crisp negative result. The missed-states proposition is a crisp positive one.

**S3. The ∂_Z-versus-F^1 observation is a real programming insight.** The point at `s09-evaluation.tex:113-120` is that a stack following one running call needs layers that can hold *paused but unfinished* siblings, so the layer type is the Z-derivative of the concurrent dissection type and not its one-hole part. An implementer of a parallel fold with work-stealing would actually make this mistake. It deserves more prominence (see C29).

**S4. Exactness of the machine.** Theorem "exact runs" (`s09-evaluation.tex:171-217`) gives an isomorphism between reachable states and J(K_v), not just soundness. The corollary that any saved state resumes under any scheduler to f(v) (`s09-evaluation.tex:219-224`) is the operational guarantee a reader wants.

**S5. Figures.** The new figures carry real explanatory weight, in particular the five cuts, the three pairs including the impossible one, the square, the cursor and the block. Fig. `fig:middle` showing an *impossible* pair is especially helpful.

**S6. Honest scope statements.** The paper repeatedly separates what the coefficient (on isomorphism classes) records from what a traversal needs (named positions), for example at `s04-states.tex:92-98`, `inversion.tex:156-164` and `s09-evaluation.tex:237-240`. That candour is welcome.

## 4. Weaknesses

### W1. Does the bialgebra earn its central place?

The title is "… in the Bialgebra of Finite Orders", and the abstract says the iterated coproduct "gives the three pieces". Concretely, the bialgebra contributes the following:

| Use | Where | Essential? |
|---|---|---|
| Δ^(3) enumerates nested cut pairs; coassociativity | `s05-bialgebra.tex:63-76` | Organising device. The same enumeration is "pairs D ⊆ I in J(P)". |
| Product law Δ(P‖Q)=Δ(P)Δ(Q), ∂_k product law | `s05:78-87`, `s04:139-143` | Useful, but also immediate on J(P‖Q) ≅ J(P)×J(Q). |
| B₊ formula and Connes–Kreimer link | `s05:95-122`, `s09:37-38` | Remark only. Never used in a proof. |
| Characterisation by remainder (convolution inversion) | `inversion.tex:97-154` | The one genuinely bialgebraic theorem. |
| Cardinality polynomial f_P = χ_b ⋆ p_z ⋆ χ_a, Stanley's G_P | `inversion.tex:171-210` | Counting corollaries. |
| Next moves from (ε⊗id)∂₁(U(m)) | `s09:226-240` | A nice operational reading, but it lives on isomorphism classes, so it counts moves rather than producing them. |

Everything a program uses lives at the *labelled* level: F_P, both divisions, the missed-states decomposition, the chain rule, the frames and the exact-runs theorem. The paper says this itself, for example "A traversal needs the actual choice" (`s04:97-98`), "The typed isomorphisms … additionally use the positions" (`inversion.tex:162-164`) and "Here the positions are endpoints" (`s09:237-238`).

The central theorem in the bialgebra is also, at its core, the classical Möbius function of a distributive lattice: μ(D,I) = (−1)^{|I\D|} if I \ D is an antichain, and 0 otherwise. The new content is the *reading*: the remainder law plus compatibility with cuts forces it. That reading is fine and interesting, but it should be presented as a reinterpretation, and the exact classical statement should be cited where the proof uses it (see C21).

There are two honest ways to resolve the tension. Either is acceptable:

- **(a) Make the bialgebra do typed work.** Work in the labelled setting, the Hopf monoid of posets in species [AguiarMahajan10, §13], which the paper already cites. There the coproduct is indexed by actual cuts, so F_P, the divisions and the chain rule become statements in that monoid, and the isomorphism-class bialgebra is their image under the counting (Fock) functor. A compact table would suffice: "algebraic identity on H ↦ typed isomorphism that categorifies it". Examples: remainder at z=−a ↦ (`eq:rightdiv`); the factor (a+z)(z+b) ↦ (`eq:extra`); Δ of a composite ↦ Thm `thm:chain`; ∂₁ on residuals ↦ `step`. With such a table the bialgebra earns the title.
- **(b) Retitle and reframe.** Keep the bialgebra as the counting shadow and the source of one characterisation theorem, and give the title back to the programming payoff (see Part 2, §2.6).

As written, the paper sits between the two.

### W2. No code, no datatypes

JLAMP is not JFP, but the paper's claimed audience is programmers ("Two consequences concern programs", `s01:89`), and its key objects are datatypes and functions. Readers would benefit from even half a page of Haskell or Agda-style declarations:

- the frame type (`eq:frames`) as a `data` declaration;
- the layer type 𝓛;
- `step :: M -> [M]`;
- the signature of McBride's `right` beside the paper's ρλ⁻¹.

At present the cursor step is described in a dense paragraph of prose (`s03-calculus.tex:60-69`) that four lines of code would make transparent.

### W3. Motivation for general dependency orders P_s

For a *pure* fold all children are semantically independent, and the paper says so: "Changing the dependency order can change the schedules while leaving this equation unchanged" (`s09:23-25`). So P_s is a scheduling policy, not a data dependency. The paper should say this in the introduction, where `s01:57-62` currently only hints at it. It should also say which cases matter:

- P_s an antichain, which gives forest orders and Connes–Kreimer cuts;
- P_s a chain, which gives McBride;
- intermediate P_s, for example resource limits or partial strictness. A sentence of motivation here would help, ideally with a concrete program.

The generality over arbitrary finite orders is justified anyway, because Dep(v) and its split K_v are non-chains even for antichain P_s. The paper should make that justification explicitly.

### W4. Missing signposting

- There is no contributions list. The previous version had one (see Part 2).
- There is no roadmap. The paper has eight sections, and their order (division, then inversion, then substitution) is not obvious.
- The body never refers to the appendix. `app:lean` is not cited anywhere in `s01`–`s10`, and the mechanisation markers `\mech`/`\pmech` (`macros.tex:28-30`) are defined but unused. The macro comment still refers to "§2". A reader of the body does not learn that anything is mechanised.

### W5. Related work gaps for a programming venue

`s10-related.tex` omits several lines of work that JLAMP readers would expect to see positioned:

- The functional correspondence between evaluators and abstract machines via defunctionalised continuations (Danvy and co-authors; Ager, Biernacki, Danvy and Midtgaard). The frame type M is, in effect, a defunctionalised continuation of a parallel fold.
- Zippers as delimited continuations (Kiselyov).
- Derivatives of combinatorial species (Joyal; Bergeron, Labelle and Leroux), since ∂_Z F_P is a species derivative.
- Series-parallel and fork-join DAGs. ‖ and ; generate exactly the series-parallel (N-free) orders, which gives the natural boundary between what `Dep` produces with chain/antichain P_s and what general P_s adds.
- Event structures and configurations (Winskel) beyond the ST-semantics citations, as the setting where conflict would live (see Part 2 on races).

### W6. Terse definitions of key auxiliary objects

Several objects that proofs depend on are defined only in words:

- Q_ν (`s03:21-26`);
- Q′_μ (`s03:34-36`);
- W_ℓ (`s03:131-133`);
- Mid_Q (`s03:250-254`, where it is defined only as "the middle component" of a split).

Each needs a one-line displayed formula.

## 5. Numbered comments

### Front matter and introduction

1. **`main.tex:34-51` (abstract).** The opening question is effective. The abstract omits two of the most programmer-relevant results: the stack of ∂_Z-layers and fusion at every pause. It also omits any mention of mechanisation. Consider replacing the sentence on convolution inversion ("A second argument …", lines 44-47) with one on these, or shortening it.
2. **`s01-intro.tex:57-62`.** "The polynomial alone leaves the scheduling policy open." State plainly that the paper adds a dependency order per shape as extra data, and that for pure folds this order is a scheduling policy (see W3).
3. **`s01-intro.tex:81-87`.** Before any definitions, "marking the middle piece commutes with further cuts on either side, convolution inversion forces exactly the antichain test" will mean little to an FP reader. Give the intuition instead, for example: "signs that cancel pending against running at one position, as in polynomial division by (a+z)".
4. **`s01-intro.tex:89-102`.** Add a short contributions list with forward references, and a one-paragraph roadmap (W4).
5. **`s01-intro.tex:104-107`.** The scope statement is good. Consider also promising a short limitations/future-work paragraph in §8 (effects, cancellation, races).

### Section 2 (`s05-bialgebra.tex`)

6. **`s05:3-12`.** V is the remaining work at an *earlier* moment than Fig. 1. Say explicitly that the leaves are calls too, which is only stated at `s09:36`, and that V is the restriction to the three non-leaf calls.
7. **`s05:43-50`.** "Finishing u leaves the value 5 in the left slot" is a good bridge to typed payloads. Keep it.
8. **`s05:91-93`.** The antipode is introduced here but used only in §5. A forward reference would help.
9. **`s05:95-122` ("Where tree cuts enter").** This paragraph is longer than its use. It is never needed in a proof, only in the remark at `s09:37-38`. Either shorten it, or make it pay. The B₊ identity at `s05:100-102` is the Hochschild 1-cocycle property, and `eq:fold-order` builds Dep recursively by B₊. When every P_s is an antichain, Dep is the image of the input tree under the Connes–Kreimer universal property. Saying so would connect the Connes–Kreimer algebra to the fold rather than to the picture only.
10. **`s05:119-122`.** "Specifying the down-set itself also works when paths meet or split" is vague. Say that for non-forest orders a cut cannot always be specified by a set of edges, so one specifies the down-set.

### Section 3 (`s04-states.tex`)

11. **`s04:44-62` (Theorem three pieces).** The statement bundles three claims: the path criterion, the formula, and the product law. Consider splitting the product law into a corollary. More importantly, "lists the checkpoints, one term per pair before collection" (line 59) mixes levels. The left side lives in H^{⊗3} on isomorphism classes, where terms *are* collected, and only the right-hand indexed sum keeps the pairs. Either state the theorem at the labelled level or add a sentence separating the two readings (W1).
12. **`s04:85-90` (Definition).** "We retain their identities and the order P in which the cuts were made" reads as though P were a temporal order of cut-making. Rephrase as "We retain the named positions and the order P."
13. **`s04:92-95`.** "Exchanging u and v gives two more dissections" is ambiguous: two more one-hole dissections with v pending and u running? Spell it out.
14. **`s04:120-126`.** "We must therefore distinguish two simultaneous holes from two successive single holes." The point is made geometrically but then never cashed out. Name the operator for successive holes (the previous version had ∂₁⋄∂₁ = M_{δ⋆δ}; see Part 2) and forward-reference where the distinction is used: moves versus running calls at `s09:237-240`, and Fig. `fig:runtree`.
15. **`s04:128-131` and `s09:81`.** Notation clash: ∂_k is an operator on H⊗H, ∂_Z is the derivative of a functor in its middle argument, and `\Diss` = ∂ is also defined. In a paper about McBride's ∂, use distinct symbols, for example D_k or Δ_k for the k-hole operator.
16. **`s04:152-165`.** The definition of F_P is the paper's central typed object. Display it next to a one-line Haskell-like rendering (W2). Also note that payload order B × Z × A follows McBride's clowns-left/jokers-right convention.
17. **`s04:203-207`.** The container paragraph sits awkwardly inside "Where McBride's dissection appears". Move it to the start of §3.4 or to §7.1, where containers are actually used.
18. **`s04:230-260`.** Fig. `fig:split-cuts` is inline, while every other new figure lives in `figures/`. This is cosmetic. The caption is good.

### Section 4 (`s03-calculus.tex`, first part)

19. **`s03:21-29`, `s03:31-37`.** Define Q_ν and Q′_μ by formulae (W6), for example Q_ν = ∐_{D≠E_P} B^D × (A⊔Z)^{L_D∖{ν(D)}} × A^{D^c∖L_D}.
20. **`s03:41-69`.** The prose account of λ⁻¹ and ρ is correct but hard to follow. Four lines of code, or a small table with input, chosen cut and output, would do better. Give McBride's type of `right` explicitly for comparison.
21. **`s03:124-157` (Prop. extra).** This is a good result. State W_ℓ by a formula (W6). The example at `s03:159-171` is excellent. Keep the underbraces.
22. **`s03:173-193` (Prop. rigid).** The proof refers to ℓ, which is fixed in the subsection rather than in the proposition. Make that explicit. After the proof, say what replaces `right` on a general order: a *list-valued* step (§7) whose carrier is the frame type. At present the reader has to assemble this link from `s03:195-198` and `s09:226-240`.
23. **`s01:93-95` vs `inversion.tex:192-194`.** The introduction promises that "these positions explain why division survives on every order while the cursor bijection forces a chain". The explanation is the factor (A⊔Z)×(Z⊔B), which vanishes in cardinality at both z = −a and z = −b. In the current text it appears only as a single sentence at `inversion.tex:192-194`. Move it next to Prop. rigid and state the identity f_P − f_{C_ℓ} = (a+z)(z+b)·w_ℓ, together with the remark that Prop. extra explains why the quotient has nonnegative coefficients. The previous version had this; see Part 2.

### Section 5 (`inversion.tex`)

24. **Placement.** This section interrupts the programming arc: division, then *inversion*, then substitution and the fold. Two options would improve the flow. The first is to move it after §7 as "A second characterisation". The second is to keep it but open with two sentences on why a programmer should care, namely that it shows the antichain test is *forced* by asking division to work, not chosen. The current opening (`inversion.tex:3-13`) is close to the second option and could be sharpened.
25. **`inversion.tex:70-71`.** "This is the standard description of bicomodule maps into the cofree bicomodule" needs a citation.
26. **`inversion.tex:107-146`.** Cite the classical Möbius function of a finite distributive lattice (Stanley, EC1, Example 3.9.6, or Rota) *inside* the proof, at the point where p_{−a} ⋆ χ_a = ε is verified, not only afterwards at line 157. Readers should see immediately that the computation is classical and that the contribution is the characterisation and its reading (W1).
27. **`inversion.tex:115-127`.** The C₂/A₂ hand computation is welcome. It is effectively the "two-hole test" in signed form; say so, and link it back to Fig. `fig:square`.
28. **`inversion.tex:166-169` ("The side of cancellation matters").** The example is correct, but its consequence is not stated. Either explain what non-cocommutativity means for the program (finished-first vs pending-first bookkeeping) or remove it.
29. **`inversion.tex:185-191`.** This divided-difference identity is one of the best FP hooks in the paper. McBride presents dissection as a divided difference. On an antichain the paper's f_{A_n} = (a+z+b)^n has linear coefficient n(a+b)^{n−1}, the *derivative* of x^n at a+b. The concurrent dissection therefore interpolates between the divided difference (chain) and the Leibniz derivative (antichain). State this; it was half-present in the previous version.
30. **`inversion.tex:196-210` (Stanley's G_P).** Interesting, but only loosely connected to the programming story. It could be shortened to three lines.

### Section 6 (`s03-calculus.tex`, second part)

31. **`s03:247-257`.** Define Mid_Q explicitly (W6), as F_Q(X) minus its all-pending and all-finished summands, and relate it to F^+_Q, which is used at `s03:291` and in `eq:frames`.
32. **`s03:259-279` (Thm chain).** This is a clean generalisation of McBride's chain rule. The specialisation F_{P∘Q}(X) ≅ F_P(τ_Q(X)) is the line FP readers will remember, so consider displaying it on its own.
33. **`s03:295-303`.** "Following one hole" anticipates Prop. `genstack`. Add a forward reference.

### Section 7 (`s09-evaluation.tex`)

34. **`s09:52-66`.** Give the frame type M as a datatype declaration (W2).
35. **`s09:91-111` (Prop. genstack).** This is a key programming result. Mention it in the abstract.
36. **`s09:139-155` and `figures/F7-runtree.tex`.** The caption does not explain the three fill styles. White, grey and black evidently mean 0, 1 and 2 running calls (styles `cut`, `diss`, `two`). Add a legend sentence. Also consider whether the history tree on the right is worth a figure in this paper. It is used only for the single sentence at `s09:142-143`.
37. **`s09:171-177` (Thm exact).** Define "ordered by reachability" (the reflexive-transitive closure of `step`).
38. **`s09:219-224`.** Consider stating the resumption guarantee as a numbered corollary. It is the operational headline.
39. **`s09:242-268`.** Fusion at every pause is a natural FP result and deserves a numbered proposition. Present the general statement first and the parity example as its instance; at present the order is reversed.

### Section 8 and appendix

40. **`s10-related.tex`.** See W5. Also add a short limitations/future-work paragraph: effects, cancellation, races or conflict, and non-fixed dependencies.
41. **`s10:45-58` (Conclusion).** Good. "This agreement explains why division continues to work" overstates slightly. The *types* explain it (Prop. extra); the inversion shows that the test is forced.
42. **`appendix.tex`.** Not reviewed as artefact. As exposition: the body must reference it (W4). Several headline results are listed there as paper arguments rather than mechanised: Thm three, the inversion theorem, Prop. extra and Thm exact. The introduction should say plainly which results are mechanised.
43. **`macros.tex`.** Many macros are unused (`\Stat`, `\Reach`, `\Conc`, `\allst`, `\grow`, `\ext`, `\Hch`, `\step`, `\mech`, `\pmech`), and the comment at line 28 is stale. Clean these up before submission.

---

# PART 2. Comparison with the previous version (`archive-17-pages-2026-12-20/`)

## 2.1 Overall judgement

**The new version is better.** It is clearer, it tells a more natural story to a programming reader, its central theorem is stated properly, and it has far better figures. It is somewhat worse in two respects:

- the argumentative case for the bialgebra's centrality, which is now weaker even though the title emphasises the bialgebra;
- a handful of short algebraic connections that were dropped and should be restored in a few lines each.

No substantive theorem was lost.

## 2.2 A factual note on the title

Both versions I was asked to compare already carry the title "Concurrent Dissection in the Bialgebra of Finite Orders" (`archive-17-pages-2026-12-20/main.tex:32` and `main.tex:32`). The title "Concurrent Dissection and Resumable Parallel Folds" occurs in the earlier archives (`archive-before-condensation-2026-12-19/main.tex:33`, `archive-full-2026-12-18/main.tex:33`). The title change therefore predates the rewrite under comparison. I assess the title in §2.6 anyway.

## 2.3 What the rewrite gained

1. **Construction first, inversion second.** The old order was: bialgebra (with the antichain condition already in Prop. `layers`); then "Selecting simultaneous holes by division", which had the inversion theorem as the main result; then "From cuts to types". The new order is: cuts; the three pieces with a path argument; types; divisions; inversion as a *second* recognition. An FP reader now meets F_P and McBride's dissection before Möbius inversion. This is the single biggest improvement in readability.
2. **A proper central theorem.** Old Prop. `layers` (`old: s05-bialgebra.tex:110-122`) became Theorem "three pieces" (`s04:44-83`). It now includes the Hasse-path criterion, the explicit formula 𝒟 = (id⊗π⊗id)Δ^(3), and the product law. Definition `def:dissection` makes "k-hole dissection" a defined term.
3. **Figures.** The old version had essentially three figures (first cut, split cuts, extra states). The new version adds five cuts, three pairs including an impossible one, the square, the cursor, the block and the run tree. Each of the first five supports a specific sentence of the argument.
4. **Intuition for the antichain condition.** "No path can pass through two of them" (`s01:66-71`) and the impossible pair in Fig. `fig:middle` give an operational reason before any algebra.
5. **Fuller Connes–Kreimer explanation.** Admissible cuts are now derived from "we leave the down-set at most once" (`s05:104-111`), not merely asserted.
6. **Better worked examples.** The underbraced per-position extra summand for V (`s03:161-171`), the hand computation for C₂/A₂ in the inversion proof (`inversion.tex:115-127`), and the concrete "pause inside a block" figure (`fig:block`) are all new.
7. **New material.** The connection to Stanley's G_P (`inversion.tex:196-210`) and the Agarwal–Thakkar citation (`s10:35-37`) are new.
8. **Abstract.** The new abstract opens with a question and describes the construction in plain words. It is more inviting than the old abstract, which was a dense list of claims (`old: main.tex:34-49`).

## 2.4 What the rewrite lost or weakened

1. **Contributions list.** The old introduction had "What the bialgebra explains" with three numbered items: selecting, typing and using the holes (`old: s01-intro.tex:64-95`). The new introduction replaces this with "Two ways to recognise a dissection" plus two consequences (`s01:64-102`). This reads better, but there is no longer an itemised statement of what is new. **Restore a compact list (3–5 items).**
2. **The algebraic two-hole test.** The old subsection "Two holes or two moves?" (`old: s04-states.tex:142-182`) defined successive marking as ∂₁⋄∂₁ = M_{δ⋆δ} and compared it with ∂₂ in a small table:

   |    | ∂₂  | ∂₁⋄∂₁ |
   |----|-----|-------|
   | C₂ | 0   | 1⊗1   |
   | A₂ | 1⊗1 | 2(1⊗1) |

   The new version keeps only the geometric version: the square and its two paths (`s04:100-126`, Fig. `fig:square`). The geometry is clearer. But the algebraic operator was one of the few places where *convolution* in the bialgebra expressed a programming distinction (simultaneous versus successive holes). **Restore it as a three-line remark plus the table after Fig. `fig:square`.** It directly strengthens W1.
3. **The quotient interpretation of the extra summand.** The old version stated f_V − f_{C₃} = a(a+z)(z+b) and, in general, f_P − f_{C_n} = (a+z)(z+b)·w_ℓ. It added: "The two remainder laws alone imply divisibility by both factors. Prop. extra tells us why the quotient has nonnegative coefficients and which data it counts" (`old: s03-calculus.tex:218-231`). This was the clearest single point where the algebra and the types meet. The new version reduces it to one sentence (`inversion.tex:192-194`). **Restore the displayed identity and the sentence**, ideally next to Prop. rigid (see C23).
4. **Derivative versus divided difference.** The old version observed f_{A_n} = (a+z+b)^n, whose linear coefficient is the derivative of x^n at a+b, and contrasted it with the chain's divided difference (`old: s03-calculus.tex:117-128`). The new version keeps only the chain half (`inversion.tex:185-191`). **Restore the antichain half (one line).** It frames concurrent dissection as interpolating between McBride's divided difference and the ordinary derivative, which is an attractive hook for this audience (see C29).
5. **Motivation for division from the algebra.** The old "Dividing at a cut" opened by asking, given that f_P − b^n is divisible by a+z, "What does it mean to extract such a factor from a value?" (`old: s03-calculus.tex:46-48`). This sentence is gone because of the reordering. The new reverse direction ("The clue comes from (rightdiv)", `inversion.tex:8-13`) is acceptable. Note, though, that the old direction was the stronger argument that the bialgebra *drives* the construction.
6. **The bialgebra's argumentative role.** In the old version the antichain test was *derived* from a remainder law (Thm `status-antipode` was the main theorem of §3). In the new version it is derived from a path argument, and the inversion "recovers the same antichain test" as a check. This is the right pedagogical choice. Combined with a title that names the bialgebra, however, it widens the gap described in W1. One of the two must move: either strengthen the bialgebra's typed role, or rebalance the title.
7. **Minor losses.** "In particular V = B₊(A₂)" (`old: s05:97`) and the explicit statement "p_z is a character" (`old: s04:146`) are gone. Neither matters much. The second would cost one clause to keep, and it is used implicitly in the ∂_k product law.

## 2.5 Threads the brief asks about

- **Conflict / races.** These are absent from both the current version and the immediately previous 17-page version. They were last present in `archive-before-condensation-2026-12-19` (abstract at `main.tex:52-57`; introduction at `s01-intro.tex:119-127`), so they were dropped in an earlier condensation, not in this rewrite. **I do not recommend restoring them as content.** The present paper's premise of fixed dependencies with pure calls gives distributive lattices of configurations. Races need conflict, hence event structures, which do not have distributive configuration lattices, and a different coalgebraic setting. Bringing races back would blur a currently coherent story. **Do restore one or two sentences** in a new limitations/future-work paragraph: "with conflict (races) configurations no longer form a distributive lattice; extending the cut account there is future work." Readers will ask.
- **Checkpoint systems.** As a system-level notion these are likewise absent from both compared versions (they were present only in the pre-condensation archive, `s01-intro.tex:186`). The word "checkpoint" survives as the name for reachable pairs (D,I) (`s04:35-37`), which is fine. I see no need to restore the system-level material in this paper.
- **The two-hole test.** The previous version had it (the ∂₂ vs ∂₁⋄∂₁ table). The current version keeps the square picture but drops the algebraic test. **Restore it briefly** (§2.4 item 2).
- **Other threads.** The resumable-fold material (frames, generalised stack, exact runs, next moves, fusion) is essentially unchanged between the two versions. The new version adds Fig. `fig:runtree` and the short "two paths, one state" paragraph (`s09:139-143`). Divisions, the cursor, Prop. extra, Prop. rigid, the chain rule and the composition rule are textually almost identical.

## 2.6 The title

"Concurrent Dissection and Resumable Parallel Folds" (earlier) names the programming payoff. "Concurrent Dissection in the Bialgebra of Finite Orders" (both compared versions) names the mathematical setting.

For JLAMP the new title is defensible: the venue values algebraic methods. It promises, however, that the bialgebra is where the work happens. Given W1, and the rewrite's own demotion of the inversion argument to a second characterisation, that promise is not yet kept. Roughly half the paper (§§4, 6, 7) works with labelled cuts and types, not with the bialgebra.

I recommend either:

- doing option (a) of W1 (a labelled-level formulation or a categorification table), in which case the current title is earned; or
- a hybrid title that keeps both halves visible, for example "Concurrent Dissection: Cutting Finite Orders Twice, with Resumable Parallel Folds" or "Concurrent Dissection and Resumable Parallel Folds via the Bialgebra of Finite Orders".

Keeping "resumable" and "folds" in the title would also help FP readers find the paper.

## 2.7 Restore list (short form)

| Item | Source in old version | Suggested size | Suggested place |
|---|---|---|---|
| Contributions list | `old: s01-intro.tex:74-95` | 4–6 lines | end of §1 |
| ∂₁⋄∂₁ = M_{δ⋆δ} and the C₂/A₂ table | `old: s04-states.tex:157-173` | 6 lines | after Fig. `fig:square` |
| f_P − f_{C_ℓ} = (a+z)(z+b)w_ℓ; nonnegative quotient | `old: s03-calculus.tex:218-231` | 4 lines | after Prop. rigid |
| f_{A_n}=(a+z+b)^n; derivative vs divided difference | `old: s03-calculus.tex:126-128` | 2 lines | `inversion.tex` near line 191 |
| "p_z is a character" | `old: s04-states.tex:145-146` | 1 clause | `inversion.tex` near line 145 |
| Races/conflict as future work only | pre-condensation archive | 2 sentences | §8 |

With these restorations, together with W2–W6 and a decision on W1, the current version would be clearly stronger than any earlier version.
