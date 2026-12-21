# Referee report (simulated JLAMP review, fresh-context agent, 2026-12-18)

**Manuscript:** "Concurrent Dissection and the Preservation of Continuations"
**Journal:** Journal of Logical and Algebraic Methods in Programming

---

## 1. Summary of claims

The paper generalises McBride's dissection from the total left-to-right order on positions to a dependency partial order on the recursive positions of a container. A state assigns each position one of three statuses: not started, running or terminated. The states of an order P are the down-sets of its split order P̂ (Thm 4.2). The operators ∂_k mark k simultaneously running calls. They are built from the cut coproduct of the Hopf algebra of finite posets, and by inversion they give the Möbius function of J(P) (Thms 4.4, 4.5). On chains the typed states recover McBride's product, composition and traversal rules (Thm 5.6).

A parallel fold machine is defined, and its reachable states for a fixed input are shown to be J(K_v) (Thm 6.4). The paper then studies "checkpoint systems", which may have conflict. A state conversion preserves all futures iff it is a discrete opfibration (Thm 7.4), iff it matches covers bijectively and, when there is conflict, also matches squares (Thm 7.5). It characterises the coarsest graded coalgebra quotients of the work algebra that detect preservation, and identifies them with Berg–Serrano's QSym^(1) and QSym^(2). It also shows that QSym^(1) is the finest quotient compatible with projecting histories to states. Finally, it gives fold-fusion criteria for migrating a suspended fold to a new algebra, and a module criterion for regrouping child calls.

## 2. Recommendation: major revision

The mathematics is, as far as I can check, correct. I found no false theorem, and the proofs I was asked to examine hold up (Section 6). The problems are elsewhere:

- **Two papers in one.** The manuscript combines a modest programming-language contribution (partially ordered dissection, a resumable parallel fold, migration by fusion) with an algebraic-combinatorics contribution (coalgebra quotients, QSym^(k), reciprocity). The link between them is mostly rhetorical.
- **Much of the content is classical.** A substantial share of the theorems are classical facts or near-tautologies once the definitions are in place. Examples are bicomodule maps H → H⊗H, Möbius inversion on distributive lattices, Stanley reciprocity, the kernel condition for fold fusion, and "regrouping preserves futures iff it does not change the order". Some of these are credited to the literature; others are presented as theorems.
- **Some headline claims are stronger than what is proved:**
  - the full recovery of McBride's rules;
  - that the two-hole dissection is "exactly" what detection requires;
  - the Grothendieck/opfibration framing of "the types".
- **Related work** misses several directly relevant lines from concurrency theory and programming languages.
- **Weak motivation** for the quotient question, which the paper itself admits ("for a given conversion, reachability already suffices").
- **Accessibility.** The paper is long and notation-heavy for a JLAMP audience.

I think a focused paper of about 20–25 pages could be publishable in JLAMP: ordered dissection, the parallel fold, the opfibration and local criteria, and migration, with the QSym material compressed to a section or moved elsewhere. In its current form it is not ready.

## 3. Fit to JLAMP

**Partial fit.** The following are squarely in scope for a JLAMP reader (programming languages and formal methods):

- datatype-generic programming (containers, dissection, McBride's `right`);
- resumable and migratable folds;
- open-map-style preservation criteria for concurrent systems;
- the event-structure reading of conflict.

**Too far into algebraic combinatorics for most readers:**

- Berg–Serrano's QSym^(k);
- the Aguiar–Bergeron–Sottile terminal morphism;
- Gessel's strict P-partitions and order-polynomial reciprocity (Cor 7.9);
- the Faà di Bruno and linear-fractional digression on Kock's binary P-trees (end of §7.6);
- Foissy's extraction–contraction coproduct (footnote in §5.2);
- Birkhoff duality and incidence Hopf algebras of distributive lattices;
- the labelled batch generating function (§7.2).

None of these items changes a programming conclusion. A PL reader will also be misled by the title. "Continuation" here means a finite sequence of legal future moves, not a continuation in the control-operator or CPS sense. Likewise, "migration" means changing the fold algebra, not moving a process. Readers will expect the standard meanings. I recommend "futures", "residual schedules" or similar.

## 4. Novelty and significance

**McBride (POPL 2008).**
- Genuinely new: allowing a partial order on positions, the three-status typed states F_P(A,Z,B), and the payload chain rule Thm 5.5 (F_{P∘Q} via the triple τ_Q). Thm 5.5 is the cleanest new programming result in the paper and deserves more prominence.
- The idea that a parallel traversal has an antichain frontier is natural. The recovery of McBride's rules on chains is expected.
- McBride's generic `right` is a typed function. The paper proves only a status-level statement (see Major issue 3).

**Kock (P-trees, 2016).** The paper is candid that fold orders with independent children are cores of Kock's P-trees, and that the dependency order is extra data. That extra data is the real novelty relative to Kock, but it is thin. One could encode the order in the shapes of a polynomial.

**Schmitt, Aguiar–Mahajan.**
- The Hopf algebra is classical; the paper says so.
- Thm 4.4 is the general fact that bicomodule maps H → H⊗H are classified by H* (the cofree bicomodule), specialised to H. It should be presented as such.
- Thm 4.5 is the Möbius function of J(P) with a variable for each running event. The paper itself concedes that its content is "read through M". It is not theorem-level novelty.

**Aguiar–Bergeron–Sottile and Berg–Serrano.**
- Γ is ABS's canonical morphism for the antichain character, which is Gessel's strict P-partition enumerator; this is known.
- That the span of m_α with a part larger than k is a Hopf ideal is a one-line check.
- The new content is the identification "coarsest detecting quotient = q_2". As shown under Major issue 2, this reduces to "injective in degrees ≤ 2", and the identification with QSym^(2) is then a relabelling.
- Ehrenborg's quasisymmetric function of a graded poset (Adv. Math. 1996) should be cited alongside ABS.

**Fahrenberg–Legay, Winskel.**
- Thm 7.4 (opfibration ⇔ the coaction is preserved ⇔ reachability is preserved) is elementary but cleanly stated.
- Thm 7.5 (covers plus squares suffice, and covers alone suffice without conflict) is the most interesting concurrency result. It is close in spirit to open-map characterisations for transition systems with independence and HDAs, where lifting low-dimensional cells suffices. The paper should compare explicitly with those results rather than only with Fahrenberg–Legay's unfolding lemma.
- Checkpoint orders, with distributive principal ideals and possibly several squares sharing a bottom and both covers, are more general than prime-event-structure configuration domains (they need not be bounded complete). This should be related to Nielsen–Plotkin–Winskel and to non-stable or general event structures.

**Missing prior work** (where I am unsure of a detail, I say so):

- **Cartier–Foata / trace monoids, and Viennot's heaps.** B(s) = Σ(−1)^{|P|}t over Boolean intervals is the Cartier–Foata Möbius inversion over cliques. "Batches" are Foata-normal-form steps. Diekert–Rozenberg is in the .bib but never cited.
- **Mattern (1989) and Chandy–Lamport.** The lattice of consistent global states and the term "consistent cut" come from here. ChandyLamport85 is in the .bib but never cited.
- **ST and split semantics.** van Glabbeek–Vaandrager (in the .bib, uncited); van Glabbeek–Plotkin on configuration structures; and, I believe, Johansen's "ST-structures" in JLAMP (2016). P̂ is exactly split-2.
- **Interval orders and interval/ST traces** (Janicki–Koutny; Fahrenberg et al. on HDA languages; FJSZ21 is in the .bib, uncited).
- **Pomsets and concurrent Kleene algebra** (Pratt; Gischer; Hoare–Möller–Struth–Wehrman), relevant to ∥ and ; and highly relevant to JLAMP.
- **Series–parallel = N-free** (Valdes–Tarjan–Lawler), used in Prop 6.1(2).
- **Modular decomposition of posets** (Gallai; Möhring), for §8.3.
- **Parallel tree reductions.** Miller–Reif tree contraction; Morihata–Matsuzaki–Hu–Takeichi, "The third homomorphism theorem on trees" (POPL 2009); Gibbons on accumulations.
- **The kernel condition for factoring a fold through another** (Gibbons and others). Cor 8.2 (2)⇔(3) is the homomorphism theorem.
- **Dynamic software updating** (e.g. Stoyle, Hicks et al.): converting suspended frames is exactly what Thm 8.2 addresses.
- **Kiselyov**, "zipper as a delimited continuation", given the title.
- Possibly Yorgey's work on species and L-species, where positions carry linear orders. I am not certain how much of it overlaps.

## 5. Major issues

**M1. The algebra is largely decorative for the programming results; the paper is two papers.**
*Where:* §1 "Contributions" ("The bialgebra is the primary structure"); §8 opening; §9.
*Problem:* The paper itself says that §8 "uses the coalgebraic structure only through Thm 7.5", and that reachability (ζ) already decides preservation. Thms 6.4, 6.5, 7.4, 7.5, 8.2 and Prop 8.3 can be stated and proved with posets, down-sets and Möbius inversion alone. The Hopf product is used substantively only in the "checking a conversion in parallel" paragraph.
*Fix:* Either (a) refocus on the programming story and present the Hopf structure as a compact bookkeeping device, or (b) split off the quotient/QSym material into a combinatorics or concurrency paper. In either case, the introduction should state plainly which results need the coproduct.

**M2. The quotient theorems are close to tautological, and "the two-hole dissection is exactly what detection requires" is not canonical.**
*Where:* Thm 7.7, Thm 7.10 (`cor:least-detect`), the abstract and the introduction ("they are exactly the tests that detection requires").
*Problem:*
1. Thm 7.7 says that q detects iff q is injective on H_1 (conflict-free systems), or on H_1 ⊕ H_2 (all systems).
2. The coarsest graded coalgebra quotient injective in degrees ≤ k is, generically, the annihilator of the subalgebra of the graded dual generated by H*_{≤k}.
3. Degree 2 of the dual is spanned by p_1⋆p_1 and p_2. The indicator of C_2 equals p_1⋆p_1 − 2p_2, so 1_{C_2} can replace p_2 everywhere.
4. Hence "∂_1 and ∂_2 descend" ⇔ "∂_1 and M_{1_{C_2}} descend" ⇔ "∂_1 and the chain-indicator operator descend". The two-hole dissection is one choice of complement to ∂◇∂, not a forced one.

The motivation is also thin: §7.5 motivates summaries "that support further cuts", but gives no program, tool or analysis that would store such summaries.
*Fix:* State the generic lemma first, then identify q_k with Γ followed by QSym^(k) as a corollary. Remove "exactly" and say that any degree-2 test independent of p_1⋆p_1 suffices. Either supply a concrete use case for coalgebra-quotient summaries (for example compositional checking under parallel context, which the "Checking a conversion in parallel" paragraph begins to address) or shorten §7.5–7.7 substantially.

**M3. Recovery of McBride's dissection is overstated (Thm 5.6, `thm:seq-spec`; abstract; §1).**
1. *Inconsistent hypotheses.* "Let every order be a chain, with P, Q and each Q_e nonempty", yet part (1) discusses C_0 and part (3) discusses "if P is not a chain".
2. *Empty inner shapes are excluded* (also flagged in the Fig 3 caption). McBride's composition rule holds for arbitrary polynomial q, including shapes with no positions (Maybe, List). The formula survives with the conventions F^1_∅ = ∅ and X^∅ = 1, but the block status in Def 5.3 is ambiguous for empty blocks, so the proof route via Thm 5.4 does not cover this case.
3. *Functor level.* "With every Q_e equal to Q" gives the rule shape-wise only. McBride's rule ∂(p∘q) ≅ ∂p(qB, qA) × ∂q requires summing over the inner shapes at each position and distributing. This step is missing.
4. *Part (3) is status-level only.* McBride's `right` is a typed function: it takes a dissection together with a result for the hole, and returns either the next input with a new dissection, or the completed structure. It also handles the initial start. Neither the typed statement (using part 2) nor the initial step is given.
5. *Proof of (1).* "Running elements form an antichain, so the chain P has no other running block" is the wrong reason. A block with status ● may contain no running event at all. The correct argument is that the block statuses form a state of the chain P (Thm 5.4), and a state of a chain has at most one ●.

*Fix:* Correct the hypotheses, handle empty inner shapes, add the functor-level composition rule, and state `right` as a typed function. Note that the product rule (via Prop 5.2) does not need chains.

**M4. "Continuations", "types form a functor" and "Grothendieck construction" are stronger than what is proved.**
*Where:* §1 ("Over a general dependency order the types form a functor on checkpoints. The states form its Grothendieck construction"); §7.3 ("Thus the typed states of §5 form one family of sets indexed by checkpoints, and the coaction transports them").
*Problem:* F_P(A,Z,B) carries no transition maps between checkpoints unless an algebra and an input are fixed. Once they are fixed, Prop 3.4 and Thm 6.4 give one reachable payload per cut, so the functor is trivial on reachable states and the opfibration has singleton fibres. The categorical framing therefore adds little for folds.
*Fix:* Say precisely which functor is meant: the boundary functor X_D of Prop 3.4 for a fixed algebra. Drop the "types form a functor" phrasing and rename "continuation".

**M5. Classical results are not consistently identified as such.**
The following should carry explicit attribution and be demoted to lemmas, remarks or citations:
- Thm 4.4 (cofree bicomodule);
- Thm 4.5 (Möbius function of J(P));
- Thm 7.3 (`prop:coaction`; connectivity of linear extensions under adjacent transpositions is standard);
- Cor 7.9 (Stanley reciprocity);
- Cor 8.2 (2)⇔(3) (homomorphism theorem / kernel condition);
- Prop 8.3 (see M6).

The "What is not new" paragraph in §1 helps but is incomplete. Add the missing literature listed in Section 4.

**M6. Modelling limits that make some results nearly vacuous.**
*Where:* §8.3, Prop 8.3 (`prop:modular`).
*Problem:* With "no new events for group boundaries", P^π ⊇ P, and the result reduces to "the inclusion St(P^π) ↪ St(P) is an opfibration iff it is the identity iff P^π = P iff every block is a module". Practical regrouping (chunking children into tasks) introduces join events. In that case the interesting map goes from the regrouped system to the original by hiding events, which is not an inclusion.
*Fix:* Either treat regrouping with boundary events (a non-injective projection, where Thm 7.5 would actually have work to do) or present Prop 8.3 as a remark.

Two related gaps:
- Nothing is said about the cost of checking Thm 7.5's local criterion. The state spaces J(K_v) are exponential in the input. The constructor-level check of Thm 8.2 is the scalable route and should be emphasised as such.
- The assumptions (deterministic updates, R = 1, no effects, an intact snapshot) should appear in the abstract, not only in the conclusion.

**M7. Mechanisation and artefacts.**
*Where:* the ✓ marks throughout; Appendix A; Fig 3; §8.2 (`app/ResumeFold.hs`).
*Problems:*
1. Thm 4.4 is marked ✓, but the appendix says that "the poset instance and Thm 4.5 are proved on paper", and the Lean statement is over an axiomatised coalgebra. By the paper's own convention this is at best ✓\*. More accurately, it is an abstract lemma mechanised, with the instance proved on paper.
2. Thm 7.4 ✓\* represents coaction rows as lists of basis terms "assuming isomorphic intervals give the same work order". That assumption is the bridge to the actual coaction and must be stated next to the theorem.
3. Prop 5.2 is mechanised with the seam in the second summand, while the paper puts it in the first. This is harmless but should be said.
4. Central results are paper-only: Thm 6.4, Thm 7.5, the quotient theorems, Thm 7.12 and Prop 8.3. The ✓ marks may give readers a misleading impression of overall verification.
5. There is no repository URL, DOI, commit hash, Lean or mathlib version, or statement about `sorry` and extra axioms. The Haskell modules `Dissect/Core.hs`, `Dissect/Cell.hs` and `app/ResumeFold.hs` are cited, but no artefact is provided.

*Fix:* Provide an archived artefact. Add a table listing each result as fully mechanised, abstract lemma only, special case, or paper-only. Correct the ✓ on Thm 4.4.

## 6. Correctness

I checked the requested proofs line by line.

**Thm 5.6 (`thm:seq-spec`).**
- The product rule is correct: restricting Prop 5.2 to one running call works because F^1 ⊆ F^+.
- The composition rule is correct shape-wise for nonempty blocks.
- The McBride specialisation ∐_e B^{⋯} × F^1_{Q_e} × A^{⋯} = F^1_P(A^{E_Q}, 1, B^{E_Q}) × F^1_Q(A,1,B) checks out.
- In part (3), (↓x ∪ ↓y) \ {x,y} is a down-set when x, y are incomparable, and both can start from it.
- Gaps are as listed in M3: hypotheses, empty shapes, functor level, the proof step about "running blocks", and the status-level `right`.

**Thm 4.5 (`thm:status-antipode`).** Correct.
- (Z_{−z} ⋆ h)(P) = Z_z(P) Σ_{U⊆max P} (−1)^{|E|−|U|} = ε(P), because up-closed antichains are exactly the subsets of the maximal elements.
- The right inverse of a character equals its two-sided inverse Z_{−z}∘S.
- I also checked:
  - the counit Z_{−z};
  - coassociativity of M_h;
  - the transport identity H_z ρ_h = (ρ_h⊗ρ_h)Δ;
  - ∂_2(C_2) = 0 versus (∂◇∂)(C_2) = 1⊗1;
  - (∂◇∂)(A_2) = 2(1⊗1).
- Minor points:
  - The inverse is taken in the ◇-monoid of compatible maps; say so.
  - The letter h denotes two objects (equal, but introduced twice).
  - "Coefficient of P|_D ⊗ P|_U" should be "weight of the flag (D,I)", because collected tensors can coincide.
  - §1's "with unit weights" should read z = −1.

**Prop 6.1 (`prop:hierarchy`).** Correct.
- (2) relies on SP = N-free for closure under induced restriction; cite Valdes–Tarjan–Lawler.
- The claim that the root applications of the child blocks induce P_s is right, because every block contains its root.
- (1) is only an implication. A chain shape with leaf children still gives a chain, which is a tree. Readers should not read the "hierarchy" as exact.

**Cor 7.9 (`cor:reciprocity`).** Correct.
- p^{⋆k} counts strict order-preserving maps (antichain layers), and ζ^{⋆k} counts weak ones.
- The binomial-series extension to negative exponents and the commutation of the sign σ with ⋆ are fine.
- The paper's form Ω̄(P,−k) = (−1)^{|P|}Ω(P,k) is equivalent to Stanley's Ω̄(P,m) = (−1)^{|P|}Ω(P,−m). Stating Stanley's form would help.

**Thm 7.4 (`thm:lifting`).** Correct.
- (1)⇒(2) by applying the signed antichain test.
- (2)⇔ Z_N F_* = F_* Z_M by Lemma 7.4.
- The counting identity gives both monotonicity and unique lifting.
- The order-reflection argument for (3)⇒(1) is right.
- The step P_{st} ≅ P_{F(s)F(t)} uses only the fact that Irr depends on the isomorphism type of the interval; this is fine on paper, but see M7.2.

**Thm 7.5 (`thm:local`).** Correct.
- The first bijection gives monotonicity, because every relation is a chain of covers.
- In the square step, the middle points of the lifted square map to distinct covers of F(s) lying below y. This uses injectivity on E_M(s) and monotonicity, so they are a, b.
- In the conflict-free case, F(t) covers a′ and b′, hence F(t) = a′ ∨ b′ = y by semimodularity.
- The square-exchange argument for uniqueness is sound. The existence of a lift for every y and the uniqueness of the lifted endpoint should be separated explicitly in the final paragraph.

**Thm 7.7 (`thm:detect`).** Correct.
- Δω = 1⊗ω + ω⊗1: the (1,1) terms 2C_1⊗C_1 − 2C_1⊗C_1 cancel.
- In Fig 7, the difference γ_N F_* − (id⊗F_*)γ_M is ω⊗t at s and zero elsewhere.
- Collapsing a two-state chain to a point is a valid conflict-free counterexample.
- The degree-2 injectivity argument via the (1,1) component, (2a+b) q(C_1)⊗q(C_1), is correct.
- Coefficient comparison also handles rank-2 elements t whose images have a different rank, because positive sums cannot vanish.

**Thm 7.10 (`cor:least-detect`).** Correct.
- M_d descends iff d(ker q) = 0.
- K_k = ∩ ker p_α is right, given that QSym^(k) kills the m_α with *some* part larger than k. Please confirm this convention against Berg–Serrano, since I recall it as dual to the subalgebra of NSym generated by H_1, …, H_k.
- Minimality via iterated Δ_C is fine.
- "The Hopf property follows from the construction" should be the one-line check that span{m_α : some part &gt; k} is closed under quasi-shuffle and deconcatenation.
- (7.6) holds because q_k(P_{st}) = Σ_α p_α(P_{st}) m̄_α.
- See M2 on non-canonicity.

**Thm 7.12 (`thm:history`).** Correct and elementary. The coefficient of v after projection is e(P_{uv}) q(C_n), and testing J(P) from ∅ to E_P covers every P. The uniqueness argument is fine.

**Prop 7.13 (`prop:history-tests`).** Correct.
- r is primitive because R is ∥-indecomposable.
- Finite type holds for unlabelled H. It fails for the labelled H_L with infinitely many labels, so restrict explicitly.
- Convolution words evaluate on convex differences of nested down-sets.
- The diamond argument is right: x⁻ and x⁺ have identical comparisons with every third element of a split order, so a convex diamond would contain both endpoints of some x, and the other middle element separates them. Convex subsets of convex sets are convex, so fold work intervals never contain the diamond.

**Prop 8.3 (`prop:modular`).** Correct. For modules, B ≺ C gives B×C ⊆ &lt;. Conversely, at the all-fresh state the opfibration forces surjectivity, and χ_{↓_P z} witnesses any added comparison. But see M6: the statement is essentially "P^π = P".

**Numerical checks.** Correct:
- 45 and parity 1;
- ζ⋆ζ(C_2) = 3 and ζ⋆ζ(A_2) = 4;
- Γ(ω) = m_(2);
- ω ∥ C_1 = A_3 − 2(C_2 ∥ C_1);
- B_M(s) and B_N(s) in Fig 7;
- (1+z_s)^{|S|}(1+z_f)^{|R|};
- "two preimages in parallel, one in sequence";
- h_4 = 4C_3 + A_2;C_1;
- Σ e = (n−1)!;
- f_y ∘ f_x = f_{x+y};
- ½D_u² g(u,u) = g(∗,∗);
- Fig 4 colourings, the heavy path in Fig 6, and the five terms of Fig 8 against Prop 3.2.

**One inconsistency:** h_1 = 1, h_2 = C_1 counts internal nodes only. Under (6.1), leaves are applications, so the fold order of a single leaf is C_1, not 1. Say that leaves are excluded (Kock's cores), or redefine h_n.

## 7. Presentation

**Structure.**
- A PL reader meets the Hopf algebra (§3) before any program. Leading with the fold and machine (§§5–6) and introducing the algebra only where needed would help.
- §8 opens by announcing regrouping, but regrouping appears last (§8.3), after the abstraction application.
- The paragraph "Checking a conversion in parallel" carries a ✓\* and a real claim; it should be a numbered proposition.

**Notation overload.** This is severe. For example:
- D: down-set, dependency order D(v), state d(b), layer 𝒟, replacement D_s;
- h: antichain test, character, fold_ψ, h_n, A_rE_s, history;
- q: quotient, payload maps q_c, q_k;
- S: antipode, shapes, startable set, statuses;
- R: running set, extra data, R_φ, pattern R;
- 1: empty order and unit type, side by side in F^1_{P_s}(T,1,B);
- also M, T, P, L, A, B, Z, E, U, each with three to five meanings;
- Δ^{(3)} for three tensor factors is nonstandard.

A notation table and systematic renaming are needed.

**Running example.** It is fragmented across t, W, g(l,r), N, the diamond, g(u,u), and sum/count. One example carried throughout would help JLAMP readers.

**Figures.**
- Generally clear; Fig 7 (`fig:lift`) is particularly effective.
- Fig 3 (Haskell) is incomplete (CelND and CelMid undefined, no `Prog` instance) and refers to unavailable code.

**Style.** The prose is very terse. Terms such as "conversion", "keys", "keyed moves", "summary of work" and "unlabelled work" are used before they are defined; the abstract is hard to parse without the body.

**Length (about 37 pages).** Cut or move to appendices:
- the Foissy footnote;
- the binary-tree Faà di Bruno paragraph;
- Cor 7.9 (cite it instead);
- the labelled batch generating function;
- the Cranch–Doherty–Struth paragraph, which makes an unproved new claim inside related work;
- Remark 8.4;
- the Apache Beam citation;
- Prop 7.13;
- the detailed proofs of Thm 6.4 and Thm 7.10.

**Claims stated more strongly than proved:**
- "The dissection operators are exactly the maps compatible with cuts" (§1). In fact the compatible maps are exactly the M_d, and the ∂_k are particular ones.
- "exactly the tests that detection requires" (M2).
- "including his product and composition rules and his traversal step" (M3).
- "the types form a functor … Grothendieck construction" (M4).
- "The bialgebra is the primary structure" (M1).

**Mechanisation labelling.** The appendix is honest in its prose, but the ✓ marks are not consistently aligned with it (M7). The fact that the central results are paper-only should be visible in the main text.

## 8. Minor issues

1. Abstract: "conversion", "unlabelled work" and "summaries" are undefined. "The resulting Hopf quotients are … QSym^(1) and QSym^(2)": the quotients are of H, and these are their images.
2. §1: "with unit weights this is the classical Möbius function" should say z = −1.
3. §2, Def 2.1: strict and reflexive order conventions are mixed between orders, states and checkpoints. State one convention.
4. §2 source: the comment "% not read in full" after the Birkhoff citation, and "verify (from memory)" comments throughout refs.bib. Please verify all bibliographic metadata before resubmission, in particular Kock16, BergSerrano12 (cite the published version if there is one), Rota64 and Gessel84.
5. Def 2.7 points forward to "Prop 8.4" (`prop:replace`), which is a Remark in §8.
6. §3: "Write 1 = ∅" clashes with "1 denotes a singleton" in §6.1.
7. §4.3, Thm 4.4: "preserves products" should be "is a unital algebra map".
8. §4.1: cite van Glabbeek–Plotkin and/or Johansen for ST-configurations, not only Prisacariu's arXiv note. Citing Ardila–Owen–Sullivant for the cube vertices D∪B is unnecessary.
9. §4.1, Thm 4.2 / Def 4.1: "A consistent cut is …" uses Chandy–Lamport/Mattern terminology without citation.
10. §5, Thm 5.6: see M3.1 on hypotheses.
11. §5.2: "Take Q_e = C_2 everywhere … we recover St(P) ≅ J(P̂)". Note explicitly that P∘C_2 = P̂.
12. §6, Def 6.2: the Run and Wait constructors are not visible in (6.2); label the two summands.
13. §6, Thm 6.4: the last sentence ("A sequence is maximal when …") is a definition inside a theorem.
14. §6.3, Thm 6.5: "Every maximal continuation returns fold_φ(v), even if the scheduler changes" should be stated for fair or terminating schedulers, or note that finiteness suffices.
15. §7.1: "least element" is required, but for M_X the bottom checkpoint may carry many payloads. Clarify that conflict-freeness is a property of L.
16. §7.2: (7.3) uses a single variable z, while Thm 4.5 is multivariate; say so.
17. §7.6: name the function ζ ("value one on every order") once and reuse it consistently with Z_1.
18. §7.6: "as in Foissy [Props 30 and 32]". The bib note says the numbering follows the arXiv version, while the citation is to the journal version; align them.
19. §8.1, Prop 8.1: q_c clashes with the quotient q.
20. §8.1, Thm 8.2: R_φ clashes with the running set and the extra-data type R.
21. §8.2: the claim that A_sE_s = id on B_s needs to rule out an occurrence properly containing an inserted copy, not just the coinciding and disjoint cases. The same "s cannot contain itself" argument works; say it.
22. §8.2: for "app/ResumeFold.hs" and the `mapSaved … finish` snippet, provide the code or remove the reference.
23. §8.3: "Assume ≺ acyclic". Say what happens otherwise: the regrouping is invalid.
24. §8.3, final paragraph: the remark about complete subtrees being modules of the tree order is about regrouping tree nodes, not child positions; clarify how it connects to Prop 8.3.
25. §9: the Cranch–Doherty–Struth claim ("the support of cut convolution is the closure …") is new mathematics without a proof.
26. Labels and environments: `prop:coaction`, `cor:least-detect` and `cor:fusion` are Theorems and `prop:replace` is a Remark. This is harmless in print but suggests a renumbering pass is due.
27. macros.tex refers to "Appendix B"; the appendix is A.
28. refs.bib contains uncited entries that are actually relevant (Diekert–Rozenberg, van Glabbeek–Vaandrager, Vogler, FJSZ21, Chandy–Lamport, Uustalu–Vene). Either cite them where they belong or drop them.
