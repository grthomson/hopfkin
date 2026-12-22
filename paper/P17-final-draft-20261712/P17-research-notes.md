# Research notes after P17

Private working notes · Updated 21 December 2026 · [Current draft](main.pdf)

## What does the bialgebra actually buy us?

The order of discovery matters. We started with cuts of finite orders and found McBride’s dissection on chains. A reader could reasonably ask how much of this follows from familiar operations on polynomial datatypes.

**Test.** Try to reconstruct the results using only sums, products, substitution and datatype differentiation. Where do we first need the incidence coproduct, its compatibility with parallel composition or its convolution inverse? Compare with existing work before claiming novelty. In particular, distinguish a familiar law expressed in new notation from a converse that determines which contexts are possible.

## 1. Can the remainder law determine a type?

**Proved in P17, Theorem 5.2.** Compatibility with further cuts on either side and one polynomial remainder identity uniquely determine the linear marking. The middle order survives exactly when it is an antichain.

**Open question.** Can analogous conditions characterise the functor

$$
F_P(A,Z,B)=\coprod_{(D,I)\in\mathrm{St}(P)}
 B^D\times Z^{I\setminus D}\times A^{E_P\setminus I}
$$

up to natural isomorphism? Ask separately for naturality in the payload types and for compatibility with relabelling the positions of $P$.

Keep each cut as a witness. A span from orders through orders with a chosen cut to pairs of orders retains the information hidden in a coefficient such as $2C_1\otimes C_2$. Iterating gives nested cuts. The challenge is to state a typed remainder law without assuming the antichain condition in advance.

**First obstruction.** Take two independent positions, no finished positions and singleton payloads for pending and active work. The even subsets of active positions are the empty and full sets. Swapping the positions fixes both. The two odd subsets are exchanged. So the signed count cancels, yet no bijection between the two sides respects the swap. Choosing a position makes a toggle possible. Can we prove a choice-independent characterisation even if the cancellation proof uses a choice?

Starting point — [Gálvez-Carrillo, Kock and Tonks on decomposition spaces and restriction species](https://arxiv.org/abs/1708.02570).

## 2. Specialisation at every pause

P17 resumes a fold on a fixed input. Try a symbolic fold that specialises $(2+3)(x+5)$ to $5(x+5)$ while $x$ remains unknown. Show that evaluating residual expressions in any environment extending the known inputs is an algebra homomorphism. Apply Proposition 7.6 to relate the possible next moves at **every pause**, including pauses in independent branches. Then ask what scheduling information permits specialisation to continue when one branch needs an unknown value.

## 3. A proof-theoretic interpretation of independent work

[Session types already give a Curry–Howard correspondence for communicating processes](https://www.cs.cmu.edu/~fp/papers/concur10.pdf). What logic, if any, explains the intermediate states of a partially completed fold?

Start with one independence square. Find proof rules whose two orders of application yield the same typed state, then ask whether every machine move has a corresponding proof step and conversely. Keep incidence cuts distinct from logical Cut. A categorical model of the coproduct alone would leave this operational question open.

## 4. Can the algebra distinguish dependence from contention?

Prompted by Dagnino, Giannini, Pun and Torrella, *Fair Termination for Resource-Aware Active Objects* (TYPES 2025). Their actors can hold resources across moves. Begin with the simpler case of a budget renewed at each step.

**Proved for this model.** Give each move a fixed positive integer cost. Keep the costs on residual orders. Let $L_{k,r}$ sum the residuals after choosing $k$ minimal moves of total cost exactly $r$. Splitting that choice between parallel components gives

$$
L_{k,r}(P\parallel Q)=
\sum_{i+j=k,\;s+t=r}L_{i,s}(P)\parallel L_{j,t}(Q).
$$

Impose a shared budget $c$ by retaining $r\le c$ *after* combining the components. Assume every move fits alone. Write $L_2^{\le c}=\sum_{r\le c}L_{2,r}$. P17, Corollary 7.5 then gives

$$
L^2-2L_2^{\le c}
=\underbrace{(L^2-2L_2)}_{\text{newly enabled}}
 +\underbrace{2(L_2-L_2^{\le c})}_{\text{independent but over budget}}.
$$

Two independent unit-cost moves with budget one can run in either order. Neither enables the other. Dropping the unaffordable pair before applying the original test would count both paths as causal.

**Open question.** What must a cut remember when a start acquires a resource and the matching finish releases it? Appendix A bounds the size of each step. A bound on simultaneous active calls applies across steps. Can an enriched coproduct recover the legal moves by inversion in this setting?

## 5. Which updates can we express as optics?

Prompted by Bartosz Milewski’s *Linear Lenses in Haskell* (2024). Fix a cut $C$ and a step $S$ with starts $J$ and finishes $K$. Proposition 3.3 gives the two maps of a type-changing optic in sets, with $Y$ carrying all untouched values.

$$
X_C \longrightarrow Y\times(A^J\times Z^K),
\qquad
Y\times(Z^J\times B^K)\longrightarrow X_{C\cup S}.
$$

**What follows already.** With fixed local maps, the updates form a functor from the cuts ordered by inclusion to sets. The identity is the empty update and Proposition 3.3 gives composition. This says nothing yet about linear use of the payloads.

**First test.** In Figure 10 compare performing $u^+$ and $v^-$ separately with focusing on both positions at once. Can we identify the untouched coordinates canonically in either order, before choosing the update functions? Ordinary optic composition focuses *inside* a focus. Here we need to combine disjoint foci. Then try $v^-v^+$, where the second move consumes the intermediate value produced by the first. What information must survive cutting this update in two?

**Larger question.** Can such decompositions explain the coaction on saved states in §7? The hard case is a parent assembling its arguments from several completed children. The local maps of Proposition 3.3 alone do not cover that case.

## 6. A barrier changes who may write

Milewski’s *Generic Types for Concurrency* (2009) suggests a small test for §4. Two workers update disjoint array slices, synchronise, then exchange slices. Compare a second run in which they keep their slices. Both have dependency order $A_2\,;\,A_2$ and identical counts of active workers at corresponding cuts. The permitted writes differ.

**Experiment.** Label each position by its worker and slice. At the barrier, compare the identity assignment with the swap. Can a typed update transfer each exclusive write permission exactly once and still allow independent updates within each phase to commute? A successful model should reject a proposed assignment giving both workers the same exclusive slice.

## 7. Which queues can a split order describe?

The old [FIFO observations](../P17-theorems.md#L153) constrain the order of completions in a log. Now ask for the order of *all reachable queue states*. Fix a single directed channel, initially empty, with two messages sent in a fixed order. Allow the sender to get ahead of the receiver.

**Proved for this example.** With sends $s_i$ and matching receives $r_i$, impose $s_1<s_2$, $r_1<r_2$ and $s_i<r_i$. The middle events $s_2,r_1$ are incomparable. The cuts are the six pairs $(i,j)$ with $0\le j\le i\le 2$, counting sends and receives. At $(2,0)$ both messages are in flight. Splitting a chain of two messages gives five cuts and forbids this overlap. Splitting an antichain gives nine and allows the second send first. Neither split gives the FIFO order.

Apply the incidence coproduct directly to the **endpoint order**. One cut determines the queue contents by position. The antichain of enabled next endpoints answers a different question. At $(2,0)$ the queue holds two messages and only $r_1$ is enabled.

**Typed test.** Give message $h$ a payload type $V_h$. The queue at $(i,j)$ carries $\prod_{j<h\le i}V_h$. Include the unsent inputs and delivered outputs in the state. Prove that appending the second value and delivering the first commute at $(1,0)$. Then ask which local process states must be retained for this square to commute when sends compute their payloads.

## 8. Can a session correspondence transport typed updates?

[Castellani, Dezani-Ciancaglini and Giannini, Theorem 8.27](https://www-sop.inria.fr/members/Ilaria.Castellani/Fund-Inf-2024-final.pdf#page=48) identify the configuration domains of a typable network and its asynchronous type. Their calculus exchanges labels. Start with finite domains. Reuse the [archived construction for conflict](archive-before-condensation-2026-12-19/sections/s09-evaluation.tex#L442), including [inversion on states](archive-before-condensation-2026-12-19/sections/s09-evaluation.tex#L580).

**Proved at the level of orders.** An order isomorphism $h$ restricts to an isomorphism $[c,d]\cong[h(c),h(d)]$. It therefore preserves the order of join-irreducibles in each interval and the property of being Boolean. Thus the same intervening work and the same signed step coefficients occur on both sides. Conflict can prevent two enabled moves from sharing an upper bound. In that case there is no square for the pair.

**Open question.** Specify the network payloads $X_c$ and protocol observations $Y_{h(c)}$ independently. Can we define maps $q_c:X_c\to Y_{h(c)}$ such that for every cover $c\lessdot d$,

$$
q_d\,u_{cd}=v_{h(c),h(d)}\,q_c?
$$

Require $q$ to preserve the ordered queue of values and delivered outputs. Otherwise forgetting every value would pass the test. Start with §7, then allow a choice of two labels with different payload types. Which information can the protocol forget while still determining the next observable update?

## 9. Who may resume a saved state?

[Hieb and Dybvig, §§4–5](https://doi.org/10.1145/99163.99178) allow repeated invocation of a captured process continuation. Van Rooij and Krebbers, *A Substructural Type and Effect System*, slides 25–29, show how resuming twice can free the same captured reference twice. [Gouni, Pfenning and Aldrich, §4.3](https://doi.org/10.1145/3776669) thread a linear capability through operations that require exclusive access.

**First test.** Give two independent children one shared capability. A start takes it and the corresponding finish returns it. Either child may run first, but their active intervals cannot overlap. No order on the two children expresses exactly this policy. A chain fixes the first child and an antichain allows overlap. Unlike the budget in §4, the capability stays with its holder across pauses.

**Open question.** Can we enumerate legal choices without duplicating the right to execute them? Try returning a list of move descriptions, then consuming the saved state once to perform the chosen move. Check that resuming one branch preserves the ownership recorded in a suspended sibling.

## 10. Which parts of a run can a proof forget?

Garg and Pfenning, *Type-Directed Concurrency*, §3, interpret concurrent computation as proof search that builds proof terms for functional evaluation. Revisit §3 of these notes with two independent leaf moves. Derive both orders, then ask whether exchanging the two proof steps preserves the saved values and the possible next moves. A stronger test is to cut either derivation after its first move. The intermediate states should still be distinguishable even when both derivations have the same conclusion.

Keep scheduling and information flow separate. In [Gouni, Pfenning and Aldrich, §2](https://doi.org/10.1145/3764116), dependency annotations constrain information flow. In P17 we can order the left child before the right without passing its result to the right. Can a proof record that scheduling constraint while establishing that the right result is independent of the left input?

## 11. Which changes of order preserve dissections?

Prompted by Conor McBride, *Presheaves on Purpose* (TYPES 2025, pp. 37–39). The following observation concerns P17. McBride's example concerns scopes and thinnings.

**PROVED.** A function $f:P\to Q$ between finite orders pulls every ST-configuration of $Q$ back to one of $P$ by
$(D,I)\mapsto(f^{-1}D,f^{-1}I)$ exactly when $x<y$ implies $f(x)<f(y)$.

For necessity, apply the condition to $(D,D)$ for every principal down-set $D$ of $Q$. Taking $D=\downarrow f(y)$ gives $f(x)\le f(y)$ whenever $x<y$. If both images equal $q$, pull back $(\downarrow q\setminus\{q\},\downarrow q)$. Its active set would contain both $x$ and $y$, a contradiction. Conversely a strict map pulls down-sets back to down-sets and antichains back to antichains. Identities and composition follow from inverse image. Precomposition on each payload gives the same contravariant action on $F_P(A,Z,B)$.

**The number of holes can change.** A single active $q$ pulls back to $|f^{-1}(q)|$ active positions. Thus among strict maps, preserving every one-hole configuration as one-hole is equivalent to bijectivity on positions. A bijective strict map can still add comparisons. For a linear extension $\ell:P\to C_n$, pullback gives exactly the inclusion of traversal states studied in §4 of P17.

**Open question.** In the typed characterisation sought in §1 of these notes, how much does naturality under refinements of the order add to naturality under relabelling? General strict maps may copy or discard payloads. Test bijective strict maps first.

## 12. Two further leads from TYPES 2025

- **Session progress.** Guillaume Allais, *Type-safe Bidirectional Channels in Idris 2*, pp. 165–169, especially p. 166, uses a simplified McBride context to justify an offset into fixed message sums as the session changes. He removes loops from the recorded protocol path. For the queue in §7 of these notes, try two sends of the same payload type. Which occurrence information must survive when the protocol returns to the same control point with different messages outstanding?
- **Derivatives of problems.** Cécilia Pradic and Ian Price, *Weihrauch Problems as Containers*, p. 255, Table 1, leave the interpretation of the container derivative unspecified. Before proposing a computational reading, check whether taking a derivative respects the equivalence on problems. Their parallel product corresponds to the tensor of containers. P17 uses disjoint union of orders for parallel composition.

## 13. Which paths may a scheduler identify?

[Zouari, van Glabbeek and Ziemiański, Definitions 3.2–3.3 and Figure 1](https://doi.org/10.4230/LIPIcs.CONCUR.2026.49) distinguish exchanging two starts or two finishes from changing whether two events overlap. In P17, Figure 10, $u^+v^-$ and $v^-u^+$ reach the same typed state. Only the second visits $Z\times Z$.

**First test.** Impose a bound of one active addition. Both paths have the same destination and length, yet only the first respects the bound. Can we annotate a path by its peak number of active positions and compose such annotations at a cut? For consecutive segments with known boundary states the peak is the maximum of the two peaks. The harder case is parallel composition with a choice of interleavings.

[Esposito and Bernardo](https://doi.org/10.4230/LIPIcs.CONCUR.2026.33) compare counts of incoming transitions with explicit event matchings. Test repeated labels on two identical children. Which observations require a persistent matching of occurrences across successive cuts? P17's quotient preserves counts of schedules of prescribed step sizes. A claim about history-preserving bisimulation would require a separate proof.

## 14. Can typed computations be glued across active positions?

[Erlich, Ledent and Ziemiański, §2](https://doi.org/10.4230/LIPIcs.CONCUR.2026.32) glue pomsets along matching interfaces of ongoing events. Begin with segments of a single run of P17. At the join, identify each active occurrence once and pass its $Z$ value through the interface. Check associativity on three segments with one event active across both joins. Then try two equal labels with different values.

**Open question.** Can the typed update maps factor through an interface description of the run? Specify what happens to pending inputs and finished results across the boundary. Distinguish the arbitrary dependency order of P17 from the interval order observed in one run. The cited model also carries labels and an auxiliary event order.

## 15. Forest recognition and the information in a cut

[Almagor, Cadilhac and Shoham, §§2–4](https://doi.org/10.4230/LIPIcs.CONCUR.2026.9) use horizontal forest concatenation, vertical composition of contexts and an action by filling. A default hole $\square_f$ remembers exactly which forest to restore. [Foissy's planar Hopf algebra](https://arxiv.org/abs/math/0105212) combines ordered forest concatenation with admissible cuts. Compare the two by retaining the extracted forest and its address at each cut. Keep concatenation distinct from filling.

**PROVED over $\mathbb Q$.** Suppose the alphabet is nonempty. No map sending every forest to a basis element of a fixed finite set of recognition values can extend linearly to a coalgebra map for the full admissible-cut coproduct. For a single vertex $x$, multiplicativity gives

$$
\Delta(x^n)=\sum_{i=0}^n\binom ni x^i\otimes x^{n-i}.
$$

If the map identifies $x^m$ and $x^n$, applying the map in both factors must give equal tensors. Evaluate each factor by the linear functional taking every target basis element to $1$. This forces $2^m=2^n$, impossible for distinct $m,n$. Finiteness forces such a collision. This functional counts all terms and differs from the counit.

**Next test.** Keep the degree alongside the recognition value. Can two forests of the same degree and recognition value still have different multisets of recognised cut pairs? Compare the resulting equivalence with Appendix B of P17.

## 16. Which histories can be rolled back?

[Lanese et al., §§5–6](https://doi.org/10.4230/LIPIcs.CONCUR.2026.41) require descendants to undo their work before a parent can reverse. Start with a finite, conflict-free history $H$ of executed occurrences. A permitted reversal removes a maximal occurrence. Keep the occurrence witnesses before collecting isomorphic terms.

**PROVED in this model.** Applying the counit on the other side of P17's dissection operator gives

$$
R_k(H)=(\mathrm{id}\otimes\varepsilon)\mathcal D_k(H)
=\sum_{\substack{S\subseteq\max H\\|S|=k}} H|_{H\setminus S},
\qquad
R_k(H\parallel K)=\sum_{i+j=k} R_i(H)\parallel R_j(K).
$$

The counit forces the pending part to be empty. The active antichain then consists of maximal events, and the product law splits the choice between the components. This determines permissible deletions. The antipode inverts characters under convolution and supplies no lost values.

**Typed problem.** For $\varphi:G(B)\to B$, a result $b$ leaves a choice of predecessor in $\varphi^{-1}(b)$. The additions $2+3$ and $1+4$ show the ambiguity. Fix what remains available at rollback, especially whether the original input can be reread. Seek a history type making each finish recoverable and show that undoing independent finishes in either order restores the same typed state. Then compare with [reversible event structures for CCSK](https://mrg.cs.ox.ac.uk/publications/event-structure-semantics-of-controlled-reversible-ccs/), including how a communication key links the two participants.

## 17. A coordinator for rollback signals

[Lanese et al., Example 6.1, Definition 6.2 and Remark 6.3](https://doi.org/10.4230/LIPIcs.CONCUR.2026.41) give a process tree accepting one rollback signal from each child in any order. They also discuss the smaller encoding obtained by fixing an order.

**PROVED for the isolated coordinator.** Let $N$ contain $n$ distinct signal names. After receiving the subset $D$, the remaining process is $\mathrm{tr}(N\setminus D,R)$ regardless of the order in which $D$ arrived. Share all such nodes in the tree. The resulting graph is the cut lattice of the labelled antichain $A_N$. There are $n!$ complete orders of arrival and $2^n$ states up to release of $R$. The transition $D\to D\cup\{x\}$ is labelled $x$ for each $x\notin D$. For each name, half the subsets omit it, giving $n2^{n-1}$ edges for $n\ge1$.

The coproduct keeps both $D$ and $N\setminus D$ before collection. The counit on the outstanding factor tests whether to release $R$. Retaining just its size loses which names may still arrive. Indeed distinct outstanding sets have distinct languages of completing suffixes, so a deterministic recogniser for exactly these permutations needs at least $2^n$ reachable states, even before adding a rejecting sink.

**Open question.** Can an implementation use one bit per child, accept every order and preserve the required behavioural correspondence? Compare graph size, process syntax and runtime storage separately. Check the administrative transitions of a proposed implementation against Definition 6.6. The shared graph alone gives no encoding of unrestricted CCSK and does not evade Theorem 5.10.

## 18. Obligations, resource orders and compositionality

- **Obligations at a pause.** In Kobayashi, *A New Type System for Deadlock-Free Processes* (CONCUR 2006, §5), a list of channels carries distinct obligations for its head and tail. Try a suspended broadcast. Partition outstanding obligations by occurrence and prove that resuming one branch retains the obligations of its siblings. P17's finite progress argument alone gives no guarantee that a communication partner will respond.
- **Which order belongs to the program?** [CONCUR 2026, article 23](https://doi.org/10.4230/LIPIcs.CONCUR.2026.23) separates intended causal constraints from incidental ordering in an implementation. Return to the shared capability in §9. Can we derive an order from a chosen allocation while retaining the alternative allocations as distinct runs?
- **Two uses of bialgebra.** [Jourde et al.](https://doi.org/10.4230/LIPIcs.CONCUR.2026.38) study compositional trace semantics via abstract GSOS. Begin with the two rules lifting a move of either component to a move of the parallel pair. Which semantics of transitions preserves the multiplicities in P17's Leibniz law when two different moves have isomorphic residuals? Compare sets of successors with multisets before attempting a general correspondence.

## 19. Which stored results may be reopened?

**MECHANIZED in P17, Propositions 4.2 and 7.2.** McBride’s cursor bijection forces a chain. At the opposite extreme, the type of quiet states with arbitrary stored results is closed under ordinary free-term substitution exactly when each shape order is an antichain. Two variable names suffice to witness failure. The same frame type specialises to McBride’s dissection on chains and to $G'(\operatorname{Free}(G)(B))$ on antichains. See [Rigidity](../../Hopfkin/Dissect/Rigidity.lean), [FreeFrame](../../Hopfkin/Dissect/FreeFrame.lean) and [QuietSubstitution](../../Hopfkin/Dissect/QuietSubstitution.lean).

**First problem.** Characterise admissible substitutions for the intermediate orders. Take the right addition in Fig. 8 and require the left child to finish before the right starts. Reopening the returned $4$ is possible while $5$ is fresh. Once both have returned, reopening $4$ alone violates the order. Distinguish changing one occurrence from replacing every occurrence of a variable.

**CONJECTURED for a single occurrence.** A returned child can be replaced by any valid quiet term precisely when it is maximal among the started children of its parent, assuming an unfinished replacement exists. A later started sibling would still require that child to be finished. Check whether repacking an all-fresh parent can invalidate any ancestor. For simultaneous replacements a successor may itself become fresh, so derive a joint test before trying to compose substitutions. The target is an associative substitution operation with an explicit domain of definition.

Compare the [free polynomial monad](https://arxiv.org/abs/0906.4931) with [Claessen’s concurrency transformer](https://doi.org/10.1017/S0956796899003342). Our operation replaces saved results. Forking and scheduling processes has a different interface. Establish what an indexed or graded formulation would predict before introducing one.

## 20. How much of a computation can reachability recover?

**MECHANIZED in P17, Theorem 7.3 and Corollary 7.4.** Fix an input and pure algebra. Quiet reachable states form $J(P)$, with reachability inherited from the full machine. Nonzero entries of its inverse zeta matrix index all reachable states. This is the support of an integer matrix, with payloads supplied by the fixed fold. See [ExactRuns](../../Hopfkin/Dissect/ExactRuns.lean) and [QuietMobius](../../Hopfkin/Dissect/QuietMobius.lean).

**PROVED on paper, awaiting Lean.** Even the unlabelled directed move graph determines $P$ up to isomorphism for this machine. Take reachability, then the join-irreducibles of $J(\widehat P)$ to recover $\widehat P$. Each minimal start has a unique upper cover, its finish. Remove all such pairs and repeat. Each round leaves the split order of the remaining positions. Formalise this inverse to splitting and test its boundary on the more general endpoint orders of §7. The argument recovers neither the original constructors nor discarded values.

**A useful invariant.** For $c_k$ states with $k$ active applications, choosing any subset of the minimal positions remaining after $D$ gives
$$
\sum_k c_k z^k=\sum_{D\in J(P)}(1+z)^{|\min(P\setminus D)|}.
$$
At $z=-1$ only the full ideal contributes. For the running example, $26-51+35-10+1=1$. Compare this cancellation with the cubical interpretation of pauses and ask which part survives conflict.

## 21. Convolution on quiet states

**PROVED by cutting the interval.** For an order weight $d$ put $\rho_P(d)_{DI}=d(P|_{I\setminus D})$ on $D\subseteq I$ and zero elsewhere. Intermediate ideals $D\subseteq J\subseteq I$ correspond exactly to cuts of the difference, so
$$
\rho_P(d\star e)=\rho_P(d)\rho_P(e).
$$
The constant-one weight gives quiet reachability and its inverse gives §20. The family over all finite orders is faithful since the bottom-to-top entry is $d(P)$.

**Open question.** Which weights can a fixed datatype distinguish? Its observable entries sample only interval differences of orders realised by that signature. Characterise those differences and compare the resulting information loss with the bounded-step quotient in Appendix B. For the type-valued problem in §1, first try composing families of witnesses over intermediate ideals before passing to integer matrices.

**Implementation check for later work.** In the Haskell example, constructing `Done (alg a)` may retain a thunk. If studying space or actual parallel execution, state exactly when the result is forced and which arguments can be released. The current exhaustive checks concern the transition relation and returned values.

## 22. Can linear consumers give computational meaning to cancellation?

[Marshall and Orchard, *How to Take the Inverse of a Type*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2022.5) take $A^{-1}=A\multimap 1$. Evaluation gives a map $A\otimes A^{-1}\to 1$ in one direction. P17's antipode gives a convolution inverse $\chi_a\star(\chi_a\circ S)=\varepsilon$ by signed addition. What data would a consumer need to witness this second kind of cancellation in the type-valued remainder problem of §1?

**First obstruction.** For a nonempty order, the signed sum over subsets of its minima cancels by toggling a chosen minimum. On $A_2$ no such pairing of even and odd subsets commutes with all symmetries. The empty set is fixed by the swap and neither singleton is fixed. Try giving the consumer a distinguished minimum. Can one then forget that choice in the observable result while accounting for each payload exactly once?

## 23. Can the order grading appear in a typing rule?

P17 grades orders by cardinality. Parallel composition adds degrees and the coproduct distributes the degree between its factors. In the residual **endpoint** order, $p$ pending events and $r$ active events leave $n=2p+r$ moves. Starting or finishing one event decreases $n$ by one. This counts work independently of elapsed time.

**Proposed interface.** Inspired by [Granule's graded modalities](https://granule-project.github.io/granule.html), try indexing the state by remaining work,

$$
\mathsf{steps}_k:\mathsf{State}_{n+k}\longrightarrow
  \mathsf{List}(\mathsf{State}_n).
$$

The list is empty when fewer than $k$ moves are enabled. A chain and an antichain of two remaining endpoints have equal degree but different available parallelism. Can the higher derivation law for $L_k$ give a typed decomposition of this list under parallel composition? Does fusion preserve the grade at every pause?

## 24. Grafting, execution and integration

In P17 §§2 and 7, $B_+(P)=P\,;\,[o]$ adjoins a greatest element to **any finite order**. Here $;$ denotes ordinal sum. On rooted forests with roots maximal this is Connes–Kreimer grafting. On an order with one minimum below two incomparable maxima it gives a diamond. The fold uses this generality when it puts the parent after the ordered family of child computations.

**PROVED directly on orders.** Let $J(P)=[o]\,;\,P$ adjoin a least element. Forward execution $L$ removes a minimum and $R_1$ of §16 removes a maximum, summing over all choices. The new extremum is unique, so

$$
LJ=\mathrm{id}=R_1B_+.
$$

Neither deletion recovers the full order in reverse. For example $L(A_2)=2L(C_2)$. For a complete event we must add both endpoints, giving $\widehat{[o]\,;\,P}=C_2\,;\,\widehat P$ and $L^2(C_2\,;\,\widehat P)=\widehat P$.

**Where ordinary integration appears.** For $e(P)$ linear extensions put $\Phi(P)(x)=e(P)x^{|P|}/|P|!$ and extend linearly. Shuffling extensions proves multiplicativity for parallel composition. Sorting extensions by first or last position proves the derivative identities below. Adjoining a forced first or last position preserves the number of extensions and raises degree by one, giving the integral identities.

$$
\Phi(LP)=\Phi(R_1P)=\frac{d}{dx}\Phi(P),\qquad
\Phi(JP)(x)=\Phi(B_+P)(x)=\int_0^x\Phi(P)(t)\,dt.
$$

**Limit of the analogy.** The weight-zero Rota–Baxter identity for integration fails before applying $\Phi$. At the empty order $1$, its two sides are

$$
J(1)\parallel J(1)=A_2,\qquad
J\bigl(J(1)\parallel 1+1\parallel J(1)\bigr)=2C_2.
$$

Both map to $x^2$. P17's $L^2-2L_2$ still separates them. Thus even this small instance of the integral law would erase a distinction between independence and causal enabling.

**Open typed question.** Can we wrap a suspended computation in a fresh event whose forced start and finish expose the original state, preserving its payloads and continuation naturally? Compare [Leroux and Viennot, equation (2.15)](https://curien.galene.org/Damien/LNM-1234-Joyal.pdf), which sets aside the least label in an integral of ordered species, and [Clavier and Vargas, *Graftings and cograftings for species*, §1.1](https://arxiv.org/abs/2610.38996) on adjoining and deleting roots in forests.

## 25. Ultrafilters, cuts and observations of infinite runs

**Terminology.** In P17 a cut is any down-set of $P$, also called an order ideal. Its complement is an up-set, or order filter. Domain theory often requires an ideal to be nonempty and directed. In a finite poset such an ideal has a greatest element and is principal. In the two-element antichain the full cut has no greatest element.

**Which filters recover positions?** Every ultrafilter on the powerset of a finite set selects a singleton. For a general finite order, the lattice of cuts $J(P)$ is distributive and need not be Boolean. Finite Priestley duality gives the Birkhoff picture (see [Harding, *Duality*](https://math.nmsu.edu/people/personal-pages/files/ESSLLI3.pdf)). Each position $x$ gives a prime filter **of cuts**

$$
\mathcal F_x=\{D\in J(P)\mid x\in D\}=\mathord{\uparrow}_{J(P)}(\downarrow x).
$$

It asks whether $x$ has occurred. We recover $x\le y$ precisely when $\mathcal F_y\subseteq\mathcal F_x$. Maximal proper filters would retain only minimal positions. For a single split event $x^-<x^+$, this would lose the test for its finish.

**PROVED for finite causal pasts.** Suppose every $\downarrow x$ is finite, allowing infinitely many events. The Scott-open prime filters of $J(P)$ are exactly the $\mathcal F_x$. Scott openness means that if a directed union passes the test, some member already passes. Each $\mathcal F_x$ has this property. Conversely, $P$ is the directed union of its finite cuts, so a Scott-open prime filter contains a finite cut $D$ of least size. Since $D$ is a finite union of principal cuts, primeness and minimality give $D=\downarrow x$. Intersecting $D$ with any other member shows that member contains $D$. This also proves the finite claim, since every filter is Scott-open in a finite lattice.

For the chain $\mathbb N$, the filter $\{\mathbb N\}$ in $J(\mathbb N)$ is prime. It asks whether the entire chain has occurred. No finite prefix witnesses this, so it is not Scott-open.

**Possible follow-up to §§20–21.** [Nielsen, Plotkin and Winskel, Theorems 3–4](https://www.cst.cam.ac.uk/~gw104/PetriNetsPart1.pdf) identify events with complete primes in the configuration domain. Apply this to the split order. Which typed states on finite cuts fit together along a directed run, and which observations of the limit can be answered at a finite pause? Start with a productive stream. An infinite bottom-up fold may give the root infinitely many predecessors, so its start need never be reached in finitely many moves. For inversion, each interval $[D,I]$ with finite $I\setminus D$ still reduces to the finite lattice $J(P|_{I\setminus D})$. This leaves open how to assemble those local calculations into a calculus of resumptions.
