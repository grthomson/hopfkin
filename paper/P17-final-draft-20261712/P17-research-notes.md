# Research notes after P17

Private working notes · 20 December 2026 · [Current draft](main.pdf)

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
