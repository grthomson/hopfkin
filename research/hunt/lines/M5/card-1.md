# M5 card 1: checkpoint comonads. The checkpoint coproduct is two directed containers, and ∥ is their tensor

"Bialgebra" here always means the Hopf-algebraic one: the Config/Cell algebra with product ∥ and
the checkpoint coproduct Δ P = Σ_{D ∈ J(P)} P|_D ⊗ P∖D. Turi–Plotkin is not used.

## Statement
Let P be a finite strict order. J(P) = Config P is its downsets. A *cell* is (done, active):
done is a downset, active is an antichain of minimal elements of P∖done.
For A ⊆ min P an antichain, Cell_A(P) is the set of cells with A ⊆ done ∪ active.

**(F) Future container.** The following is a directed container in the sense of Ahman–Chapman–Uustalu:
- shapes: pairs (P, A);
- positions of (P, A): Cell_A(P);
- residual: (P, A)↓c = (P∖done c, active c);
- root: o = (∅, A);
- c ⊕ c' = (done c ∪ done c', active c').
Its laws are the unit and associativity laws of ⊕ and ↓. So
W X = Σ_{(P,A)} (Cell_A(P) → X) is a comonad: extract evaluates at o, and duplicate re-roots at each c.
The category it presents (Ahman–Uustalu 2016: directed containers = small categories) is thin. On
the cells of one program it is the progress order, pointwise pending < active < done. So the
positions of (P,A)↓c are exactly the cells reachable from c.
Restricting to A = ∅ and cells with no active position gives the *configuration* sub-container:
- positions J(P);
- residual P↓D = P∖D;
- o = ∅;
- D ⊕ D' = D ∪ D'.

**(H) History container.** The dual on configurations:
- shapes: posets;
- positions: J(P);
- residual: P↓D = P|_D;
- root: o = P;
- D ⊕ D' = D'.

**(Δ)** Take the index bijection ⊕ : Σ_{D ∈ J(P)} J(P∖D) ≅ {D ⊆ E in J(P)}, together with its (H)
counterpart. These are exactly the index-level witnesses of the two sides of coassociativity
(Δ⊗id)Δ = (id⊗Δ)Δ. The container laws are the coherence of these witnesses.

**(∥)** The bialgebra law Cell(P∥Q) ≅ Cell P × Cell Q is an isomorphism of directed containers
onto the product container. The product container has shapes (P,A)×(Q,B), positions
Cell_A P × Cell_B Q and componentwise ↓, o and ⊕. So W restricted to P∥Q is the Hancock tensor
W_P ⊗ W_Q. The algebra product of the Hopf algebra becomes the tensor of comonads.

## Kind
(a) unification and (c) extension. (a): one structure gives reach_iff_cell (the positions of
the residual), coassociativity of Δ (the ⊕ bijection) and cellParT/configParT (the tensor).
(c): the new instance is a comonad of signals over partially ordered time, which generalises the
non-empty-list comonads (see C-lin).

## Structure used
Coproduct: coassociativity and counit at index level. Product: ∥ ↦ tensor, the bialgebra
compatibility. No antipode, no cointeraction.

## Controls
| control | object | what the claim says there |
|---|---|---|
| C-lin | chain n | Shapes ℕ, positions {0..n}, n↓k = n−k, o = 0, ⊕ = +. This is the directed container of non-empty lists. (F) is the suffix comonad and (H) the prefix (history) comonad of Uustalu–Vene dataflow, whose coKleisli maps are causal functions. McBride's zipper is the special case with one focus on a list; it is not used here. |
| C-anti | antichain of n points | Positions are 2^[n]. The container is the n-fold tensor of the 1-point container {I↓∅ = I, I↓{x} = K}, which is NEList truncated at length 2. On CK forests of single vertices, Δ is the binomial (shuffle) coproduct. The container is its index-level witness. Nothing beyond that. |
| C-N | N = a<c, b<c, b<d | Not SP. (F) is still a directed container (checked, 21 shapes reachable). For example, N↓{b} = (a<c)∥d. Induced suborders of N-free orders are N-free, so the SP shapes form a sub-container. N itself needs the general (poset-indexed) shapes. |
| C-auto | (a;a)^∥3 vs (a;a)∥((a∥a);(a∥a)) | Separates them: 27 vs 21 root positions. In general J(P) determines P (Birkhoff), so the containers are isomorphic iff the orders are. |
| C-root | rooted order | Directed containers whose *positions are events* have a rooted position preorder, so they cannot express ∥ (the spec's note, Containers.lean (d)). Here positions are *states* (checkpoints or cells) and the root is the initial state o. ∥ is the product. This corrects the spec note's scope; it does not contradict it. |
| C-shadow | set-level shadow | The claim is set-level, but it needs coassociativity: drop the ⊕ bijection's coherence and the container laws fail. Linearity and the antipode are not used. Verdict: it survives the shadow that drops linearity and the antipode, so it is a statement about the coassociative coalgebra structure (a décalage, see C-prior), not about the vector-space bialgebra. Flagged as a risk. |
| C-prior | known results | The thin category is the progress order on cells, i.e. the lattice of consistent global states of the distributed-computing literature (Mattern; Garg). The fact that a category gives a directed container is Ahman–Uustalu. The fact that a decomposition space's two décalages are Segal is Gálvez–Kock–Tonks. (F) and (H) on configurations are the upper and lower décalages of the directed restriction species of posets, and the novelty there is only the identification. Not found in prior work: the cell-level container with A-indexed shapes, and ∥ as the Hancock tensor. |
| C-code | existing framework | reach_iff_cell (Machine.lean): the positions of (P,A)↓c are the cells ahead of c. configParT and cellParT (SP.lean, CellLaws.lean): ∥ = tensor. startEquiv and terminateEquiv (Undo.lean): the generating morphisms of the thin category. configSplit (Distributed.lean): consistent cuts. GlueCheck.J_seq_glue: ; in the configuration category. ps.delta: the ⊕ bijection. OCont (Containers.lean): the (F) container is not an OCont; OCont positions are events. |
| C-trivial | generalisation | New instance: comonads of signals over the checkpoint lattice of a concurrent program, closed under ∥ by tensor. A coKleisli arrow (H) is a monitor whose verdict at a consistent cut D depends only on P|_D and on the values at earlier cuts. This is runtime verification over consistent cuts as a comonadic program. For chains it is exactly causal dataflow. |
| C-reading | programmer | A checkpointed concurrent program has a "future" comonad: at any checkpoint or in-flight cell you see the residual program and its own checkpoints. It also has a "history" comonad. Composing coKleisli arrows composes checkpoint-local analyses: (H) for causal monitors, (F) for anticausal ones such as remaining-cost or liveness estimates. Running two programs in parallel tensors their comonads. The previous reading ("directed containers cannot express ∥") is wrong once positions are states. |

## Status
- (F) and (H) laws, the progress-order identification and (∥): CODE-CHECKED on all unlabelled
  posets ≤ 5, plus chain4, anti3, N and 2+2 (`dc_check.py`, 0 failures).
- The residual bijection on configurations is MECHANIZED in `Future.lean` (see derivations.md).
- The rest is PROVED by hand. These are elementary set identities, sketched in derivations.md.
- Resumption/monad part (M5(b)): not established; see refuted.md.

## Kill test
1. Exhibit P, A and a cell c with (P∖done c, active c) not a shape, or with ⊕ failing to be
   associative or unital. dc_check found none on n ≤ 5.
2. Exhibit prior work that already presents the checkpoint lattice of a poset with A-indexed
   in-flight shapes as a directed container or comonad with ∥ as tensor. That kills (c), and the
   card falls back to (a) only.

## Why a PL person would care
Uustalu–Vene's comonadic dataflow is for linear time. This gives the partially-ordered-time
version: indexed by the program, closed under ∥, and with in-flight (active) states as foci.
The coassociativity of the checkpoint coproduct is exactly what makes "re-root at a later
checkpoint" a lawful duplicate.
