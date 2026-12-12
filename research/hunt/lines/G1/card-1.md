# G1 card 1 — The block gluing lemma: one formulation of the P17 laws

## Statement
Let Σ = {d < a < p} (done, active, pending) with allowed pairs ok3 = {dd, da, dp, ap, pp}; a cell of
a finite strict order P is a map c : P → Σ sending every x < y to an allowed pair (`cellHom`).
For a labelling b of a nonempty block, cls b = d if all done, p if all pending, a otherwise.
Two blocks X, Y ⊆ P form a *complete pair* if every x ∈ X is below every y ∈ Y.

**GL (block gluing).** For any labellings g of X and h of Y (Y nonempty) of a complete pair,
every cross pair is allowed iff ok3(cls g, cls h). Together with **E** (d is left-, p right-absorbing:
ok3(d,·) = ok3(·,p) = true), GL turns each of the following into "decompose the cross relation into
complete pairs, apply GL":
- ; : Cell(P;Q) ≅ Σ_{(u,v) allowed} Cell_u P × Cell_v Q = CellND P + Cell Q  (`cellSeqT`);
- B₊ : the case Q = one point (`configRule`);
- ∘ : block classes form a cell of p (`isCell_lex_iff`, `compCell`);
- growth: **Cell(grow S P) ≅ Cell P ⊕ {d, a} × Cell(P ∖ ↓S)**, whose a = 0 grade is `configGrow`;
- subst: focus e forces ↓e done, ↑e pending (GL), the rest is Config(conc e) (E) (`subst`);
- ∥ needs neither (no cross pairs, `hom_par`).
**Reading.** A partial execution is a Σ-labelling checked edge by edge; GL says any module seen across
a complete dependence is a single task whose state is its class, and class a means *in flight*
(mixed), not "something is executing". Σ is forced: the classes of nonempty Σ₂-blocks (configurations)
are exactly Σ with ok3, and Σ is closed under taking classes.

Not covered: the sum law (shape-wise, not a gluing; refuted.md R1), and blocks must be nonempty (R3).

## Kind
(a) Unification (GL + E ⇒ ;, B₊, ∘, growth, subst), with a (c) extension: the cell-level growth law.

## Structure used
Product (∥) only implicitly; coproduct only in the growth reading (P ∖ ↓S is the right leg P|Dᶜ of
the checkpoint coproduct at D = ↓S). No antipode, no cointeraction. GL itself is set-level.

## Controls
| control | object | what the claim says there |
|---|---|---|
| C-lin | chain n | Every split is a complete pair; GL gives cells = d^k p^{n−k} (n+1 configs) or d^k a p^{n−k−1} (n dissections): McBride's dissection of a list (done prefix, focus, pending suffix); the configs are the Joni–Rota split points of the chain. chain3: 4+3x. |
| C-anti | antichain n | No cross pairs: GL is vacuous; Cell = Σⁿ, polynomial (2+x)ⁿ (anti3: 8+12x+6x²+x³); configs = all subsets, the binomial coproduct of the CK image of n roots (Kock 2017). Only ∥ is used. |
| C-N | N: 0<1, 2<1, 2<3 | N is lex-prime, so ;/∘ say nothing, but growth does: N = grow {2} (wedge 0<1>2), Cell(N) = (5+5x+x²) + (1+x)(3+2x) = 8+10x+3x² (checked); configs 5+3 = `n_growth`. subst needs E here (cross pair 2<1 with focus 3 is not complete). |
| C-auto | (a;a)∥(a;a)∥(a;a) vs (a;a)∥((a∥a);(a∥a)) | Separated (27+54x+36x²+8x³ vs 21+38x+22x²+4x³), but only because the claim is about the order itself; it says nothing new about logs. |
| C-root | rooted order (root on top) | Adding the root is growth with S = all = B₊: Cell(B₊P) = Cell P + 2. The residual P ∖ ↓S is the *context* complement, not the Ahman–Uustalu subtree at a position; the directed-container subshape does not appear. |
| C-shadow | sets, no linearity / coassociativity / antipode | GL, E and every derived iso are set-level bijections and survive unchanged. As a *bialgebra* claim the card dies here; it is a unification of the set-level isomorphisms that underlie the bialgebra and Loday–Ronco identities (`configParT`, `configSeqLRT`). |
| C-prior | known results | Not an instance of Joni–Rota, Schmitt, Takeuchi, ABS, Kock, Abbott ∂, McBride, Bird et al., Cartier–Foata, Lodaya–Weil. Close to standard facts on ideals of lexicographic sums / substitution decomposition (Möhring-style); GL is elementary and `isCell_lex_iff` already contains it in proof. Prior-art search not done. |
| C-code | existing framework | Unifies `hom_seq`/`glue_iff`, `cellSeqT`, `configSeqT`, `configSeqLRT`, `configRule`, `hom_lex`/`isCell_lex_iff`/`compCell`/`compConfig`, `configGrow`, `subst`; uses `cellHom`, `configHom`, `Comp.cls`, `cls_eq_done`, `cls_ne_pending`. Extends `configGrow` to cells. Does not cover `configSum`/`cellSumL`, `Mx_seq`, `Mx_par` (M is finer than classes, R2). |
| C-trivial | the generalisation | New instance: the cell-level growth law (Growth.lean is Config-only). Independent interest is modest: it is the dissection/cell version of an existing law, plus the reading "adding a task after S adds the in-flight and finished states of that task over every resumption from checkpoint ↓S". Borderline. |
| C-reading | programmer / datatype | A partial run is a per-task state in {not started, running, finished}, checked edge by edge, and any subprogram that all of a later subprogram depends on can be black-boxed as one task with state "finished", "not started" or "in flight". This replaces five separately proved laws with one lemma, and explains why inlining (∘) needs nonempty subprograms: an empty block has no class (R3). |

## Status
- GL: **mechanised** (`research/hunt/lines/G1/GL.lean`, `Hopfkin.Dissect.G1.gl`, no sorry; `lake env lean` clean).
- E: definitional (`ok3`).
- Derivations of ;, B₊, ∘, growth, subst from GL + E: **proved** (written sketches, derivations.md);
  not mechanised as derivations (the repository proves them separately).
- Cell growth law: **proved** (sketch) and **checked** (graded by #active, all unlabelled P ≤ 4, all S: 307 cases).
- Σ as the class-closure of Σ₂: **proved** (GL with Σ₂ labels) and **checked** (n ≤ 5).

## Kill test
A complete pair of nonempty blocks where cross compatibility differs from ok3 on classes (impossible
by the Lean proof); a poset P and S with |Cell(grow S P)| ≠ |Cell P| + 2|Cell(P ∖ ↓S)|; or a
reviewer showing that GL is already stated as such in the repository or in the literature on
lexicographic sums, which would leave only the reading.

## Why a PL person would care
Every law is the same move: a dependence that is total between two subprograms is checked by looking
at each subprogram's coarse state, and the coarse state of a subprogram is again a task state. That is
the abstraction principle behind inlining and checkpointing a module as a unit; "in flight" is the
right external state of a half-run module even when nothing inside is running.
