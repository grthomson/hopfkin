# Referee report (JLAMP): "Concurrent Dissection in the Bialgebra of Finite Orders"

## Summary of the paper

A pause in a traversal whose positions carry a finite causal order P is represented by nested down-sets D ⊆ I. Results sit on D, work in progress on I\D and inputs outside I. The reachable pairs are Johansen's ST-configurations. They are exactly the nested cuts whose middle piece is an antichain, which makes them the antichain projection of the iterated coproduct of the Hopf algebra of finite posets (thm:three). Summing over them gives a trifunctor F_P(A,Z,B) with the following properties:
- it recovers McBride's dissection on chains;
- it has two division isomorphisms;
- it obeys a product law for ∥ and a substitution theorem for lexicographic sums;
- a `right`-style bijection on the full one-hole type exists only for a chain (thm:rigid).

The antichain weight is characterised by a remainder identity (thm:status-antipode). Nesting F over node shapes gives a resumable fold. For a fixed input, its reachable states are exactly the down-sets of the split order (thm:exact). Further results cover bind on quiescent states, Möbius inversion of prefixes, and fusion. I did not review the artifacts.

## Recommendation: major revision

I found no mathematical errors. I checked thm:three, (eq:split), prop:update, both divisions, prop:extra, thm:rigid, lem:mark, thm:status-antipode, thm:substitution, prop:genstack, prop:quiet, thm:exact, cor:quiet, prop:batch, prop:res-inv, cor:enabled, prop:fusion, cor:future and prop:summary. I also checked every worked example: Δ(V), 𝒟₁(V), 𝒟₂(V), ∂_Z F_V, 26+51z+35z²+10z³+z⁴, 123, 33 264, and L²(P)=3C₃.

The typed and operational part is a genuine and suitable contribution for JLAMP: frames that keep partially traversed siblings, and an exact correspondence between reachable states and cuts. However:
1. much of the algebra restates classical results, and the title, abstract and contribution list give it more weight than it carries;
2. the typed theorems are stated in terms of a bialgebra on isomorphism classes, using an informal "before collection" device, but they actually live at a labelled level;
3. the action-refinement literature, which bears directly on the substitution theorem, is missing;
4. the paper is dense and longer than its content needs.

These call for rewriting, not new results. I would expect to support a refocused version.

## Major issues

**1. Novelty is overstated on the algebraic side.**
- thm:three is Johansen's construction (s04-states.tex:56-58), and (eq:split) is vGV97.
- The content of thm:status-antipode is μ_{J(Q)}(∅,E_Q) = (−1)^{|Q|}[Q antichain] (Rota; Stanley Ex. 3.9.6). Its identification with χ∘S is Schmitt's theorem that antipodes compute Möbius functions in incidence Hopf algebras (Schmitt, "Antipodes and incidence coalgebras", JCTA 46, 1987; please cite it).
- Given lem:mark, the hypothesis at b=0 reads d_{−a}⋆χ_a=ε, so uniqueness is just the definition of a convolution inverse. The proof checks a guessed inverse (inversion.tex:140-152) rather than deriving it, so "derive" (main.tex:52-53) overstates.
- The motivation is circular. The remainder identity is taken from the division (inversion.tex:3-9), but the division (eq:rightdiv) is built on the antichain-indexed F_P.
- cor:quiet and prop:res-inv are Möbius inversion on J(P), the Haiman identities are recovered rather than new, and prop:summary is ABS Thm 4.1.

Please add a short paragraph or table to the introduction separating new results from reformulated and recovered ones. Mark thm:three as Johansen's in its heading. Demote thm:rigid to a remark: it is a counting argument (s03-calculus.tex:251-266).

A non-circular reason for the remainder identity is available. At a=b=1, z=−1, f_P is the Euler characteristic of the cube complex of ST-configurations, where k-hole configurations are k-cells (fig:square). That complex is CAT(0) and hence contractible (Ardila–Owen–Sullivant, already in refs.bib). This would also tie the result to HDA.

**2. Labelled versus collected level.**
- ℋ has a basis of isomorphism classes (s05-bialgebra.tex:54-58), but every typed result needs named positions. The paper repeatedly appeals to terms "before collection" (s01-intro.tex:130; s04-states.tex:75, 188-189; inversion.tex:25-27; s05-bialgebra.tex:162-164).
- As written, "one term per pair before collection" (s04-states.tex:75) is not a statement about ℋ.
- The typed law F_{P∥Q} ≅ F_P × F_Q does not follow from the collected identity Δ(P∥Q)=Δ(P)Δ(Q), contrary to s01-intro.tex:127-134. It follows from the set bijection J(P∥Q) ≅ J(P)×J(Q).
- The assignments Q ↦ B^{E_Q} (s04-states.tex:213-218) are not functions on isomorphism classes.

Please state the typed results at a labelled level and obtain ℋ by taking cardinalities. Either the Hopf monoid of posets in species (Aguiar–Mahajan, already cited) or the objective level of the Gálvez–Kock–Tonks decomposition space would do. The latter is already gestured at, without explanation, by the "discrete set" remark (s04-states.tex:219-220). The bimonoid axioms would then *be* the typed isomorphisms.

**3. The bialgebra mostly organises; it does little typed work.**
- F_P, division, substitution, `Suspended`, thm:exact and fusion use only J(P), the interval isomorphism (eq:jinterval) and J(P∥Q) ≅ J(P)×J(Q).
- The algebra does real work in counting and scheduling: Möbius inversion (the incidence algebra suffices; the paper itself notes "Only the coalgebra has been used", inversion.tex:69), the Hasse–Schmidt law (prop:batch) and the ABS quotient (step-summaries.tex).
- The antipode enters only through χ∘S.

Table tab:programs (s10-related.tex:65-106) is honest about this, but the title and abstract are not. There are two ways to fix this. One is to strengthen the algebra: follow issue 2, and relate P∘𝐐 (s03-calculus.tex:295-301) to the operad of finite posets and cointeracting bialgebras (Fauvet–Foissy–Manchon 2018; Foissy 2022, both in refs.bib but uncited). The other is to tone down the title and abstract.

**4. Related work.**
- (a) *Action refinement.* thm:substitution (s03-calculus.tex:356-392) is the ST-configuration form of refining events by pomsets, which is the classical motivation for ST-semantics (van Glabbeek–Goltz, Acta Inf. 37, 2001; Gorrieri–Rensink, Handbook of Process Algebra, 2001, which is in refs.bib but uncited). Please compare, and say whether the decomposition of St(P∘𝐐) is already known there.
- (b) *HDA.* St(P), with k-hole configurations as k-cells, is the cubical state space of the pomset (Pratt 1991; van Glabbeek, TCS 2006). The paragraph at s10-related.tex:26-30 is too brief. Subsumption (s09-evaluation.tex:614-617) predates Zouari et al.: it goes back to Gischer (1988) for pomsets and to FJSZ21 for ipomsets.
- (c) *Parallel tree evaluation.* Miller–Reif tree contraction and Morihata et al. (POPL 2009) handle partially evaluated subtrees and one-hole contexts. Both are in refs.bib but uncited. Please position the frames against them in s10-related.tex:38-49.
- (d) *Traversal order in FP.* Traversable and applicative traversals (McBride–Paterson 2008; Gibbons–Oliveira 2009; Jaskelioff–Rypáček 2012) and commutative applicatives bear on thm:rigid and on the limitation at s10-related.tex:60-61.
- (e) *Containers.* s04-states.tex:301-303 cites AAGM05 (the derivatives paper) for containers. Please cite Abbott–Altenkirch–Ghani (TCS 2005) instead.

**5. Presentation, focus and length.**
- *Synonyms.* Several terms name the same thing:
  - cut, prefix, down-set and configuration (s05-bialgebra.tex:44; s09-evaluation.tex:446);
  - event, position, visit and application (s05-bialgebra.tex:24-32);
  - pause, ST-configuration and state.
- *Argument order.* It changes repeatedly: F_P(A,Z,B) against factors B×Z×A (s04-states.tex:197-199), `Diss g b a` (s03-calculus.tex:100-101), and reordered factors (s03-calculus.tex:87-88). Please fix one convention.
- *Abstract.* It is two dense paragraphs (main.tex:38-71). The sentence at main.tex:53-57 omits "at z=−a" and is false without it.
- *Contributions.* Item 2 (s01-intro.tex:147-156) mixes three results.
- *Suggested cuts:*
  - drop App. B, or reduce it to a remark (it is used once, s09-evaluation.tex:630-633);
  - merge the counting paragraphs (s03-calculus.tex:221-239, 394-408; inversion.tex:177-194) into one remark;
  - compress s09-evaluation.tex:443-628 (prop:res-inv, cor:enabled, `exposing`) into one proposition and one example;
  - move the full listing (binary-fold.tex:22) into the artifact.

  About 25 pages seems achievable.
- *For the FP reader.* Please gather the product law (eq:typed-product), the sequential rule (s03-calculus.tex:416-421) and thm:substitution into a compositional rule table over polynomial-functor syntax with annotated products (∥ versus ;), mirroring McBride's. At present the orders P_s are supplied per shape from outside (s09-evaluation.tex:10-11). Please also say whether the artifact enforces P_s and the "+" condition by types or by smart constructors (s09-evaluation.tex:230-232).

## Minor issues

- s04-states.tex:56-58: "the author's preprint under the name Prisacariu" reads as the present author. Write "Johansen's earlier preprint (as Prisacariu)".
- s03-calculus.tex:3-7: division is defined "by X", but the extracted factor is A⊔Z. Define division by a chosen position.
- s03-calculus.tex:123-125: unclear sentence.
- s03-calculus.tex:228-229: "the quotient" should be specified as (f_P−f_{C_n})/((a+z)(z+b)).
- s03-calculus.tex:241-249: "natural" plays no role in the necessity direction.
- inversion.tex:38-47: state the ℚ[z]-linear coactions on (ℋ⊗ℋ)[z].
- s09-evaluation.tex:187-211: prop:quiet is unmotivated. The encoding is always injective, and an equivalent, cleaner statement is that it is surjective onto Free_G(B) exactly when every P_s is an antichain. Closure under bind then follows. The converse needs B nonempty.
- s09-evaluation.tex:350-364: "Only the endpoints need be quiescent" is unclear. cor:quiet is thm:exact plus Stanley 3.9.6, so a remark suffices.
- s09-evaluation.tex:411: m/Ω is used before m/D is defined (s09-evaluation.tex:447).
- s05-bialgebra.tex:3-8: V is the residual after the leaves, whereas Ord(t) includes them (s09-evaluation.tex:33, 366-378). Say so.
- s10-related.tex:33-35: polynomial trees and cores are developed in Kock's "Categorification of Hopf algebras of rooted trees" (2013). Check that Kock16 is the intended source.
- macros.tex:28-30: the \mech markers are defined but never used, and the main text never says which results are mechanised (only s01-intro.tex:173 mentions Lean). Add per-result markers.

## What I found strongest

- The central idea is simple and right: two cuts give an ST-configuration, and one hole on a chain gives McBride's dissection. The running example (2+3)×(4+5) is used consistently across the figures.
- The distinction between ∂_Z F and F¹ (s09-evaluation.tex:132-139, fig:block) is new and practical: frames keep partially traversed siblings, and McBride's frames are the chain special case (prop:genstack).
- thm:exact is precise. It works even when different subtrees have equal results, and it supports cor:future.
- thm:substitution is neat. It recovers McBride's composition rule and Haiman's substitution identity.
- Attribution is careful (Johansen, Haiman, ABS), limitations are stated openly (s10-related.tex:58-63), and every computation I checked is correct.
