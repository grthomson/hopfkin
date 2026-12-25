# Grafting and cografting: Clavier–Vargas, and what they suggest for proof theory

Part 1: reading notes on "Graftings and cograftings for species" (arXiv 2610.38996, 28 Oct 2026).
Part 2: ideas for the proof theory paper, collected 24 December 2026.

# Part 1. The preprint


Read: introduction, §2.5, §3.1, §3.3–3.4, §4.1–4.2, §5, §6.4, Remark 6.6, Theorem 6.11. No occurrence of McBride, containers, data types,
integration or posets of tasks in a text search. Trees and forests only.

## What it gives us
1. Theorem 5.1, Cor 5.3, Theorem 6.11 (classical form: Kreimer, Moerdijk): forests with B+ are INITIAL among commutative algebras with an
   operator L; if ΔL = L⊗1 + (id⊗L)Δ the unique map respects Δ. In our terms: an observer computed by a fold with step L respects
   pauses as soon as L satisfies the cocycle law. Instances already in the draft, for folds with independent children:
   Ord (L = B+ on H), logs (append a letter), rounds Ψ (append a round of size 1), timed runs v_t (L = ∫_0^t on ℚ[t]).
2. Remark 6.6: for ordered forests, (id·B·id)Δ_dec^(2): prefix, grafted interval, suffix. "Future work" there.
   Proposition 6.3: the same with the unshuffle coproduct: 3^r assignments.
3. Theorem 4.4 / eq (4.6): a grafting comes from an up operator exactly when it factors through the product.

## Common generalisation (ours). PROVED by inspection, no independent review
For a shape order P with a structure x_e at each position, put u_P = (id · B · id)Δ^(3), summing over nested cuts D ⊆ I.
- P a chain: D, I∖D, I^c are prefix, interval, suffix: Remark 6.6. Middle of size 1: McBride's clowns | hole | jokers.
- P an antichain: each position goes independently to one of three parts, 3^r terms: Proposition 6.3.
- Middle restricted to antichains (π): concurrent dissection. On a chain this leaves size ≤ 1.
Their "up coderivation" property for deconcatenation should be compared with eq:compatible (Lemma 5.1): not worked out.

## Rule-constrained grafting (jlc v56)
There B_e^+(t) adds rule occurrence e below its ORDERED, TYPED premises, with an affine law
δ_H[B_e t] = (id⊗B_e)δ_G[t] + [t]⊗[Cor(e)]. So B_e is defined only on matching premises and does not factor through the forest
product. By 3 above it is a genuine grafting and not an up operator. A typed (coloured) version of the initiality theorem, with one B_e per
rule, would say: any interpretation of the rules extends uniquely to derivations, and respects cuts if each rule satisfies its
cocycle law. CONJECTURED as a statement about their framework (they have no coloured species); the uniqueness half is ordinary
initiality of derivations. Belongs to the hypersequent paper.

## Earlier Potkin drafts (Downloads and potkin/), read 2026-12-24
- ck_hypersequent_root_operator_rewrite.tex (17 June 2026), §"Root constructors": a unary rule is a PARTIAL operation Ω with
  Δ̄(Ωt) = t⊗□_Ω + (id⊗Ω)Δ̄(t); a binary rule B(t,u) sums over pairs of cuts, retaining B(R^c, R^d). "Boundary-compatible grafting":
  R[h↦u] is defined only when the conclusion of u is the sequent required at h. This is the cocycle law, for one operator per rule.
- connes_kreimer_hopf_algebra_and_proof_trees_plan.pdf (26 Aug 2026), §4.2: "the derivative of the recursive family of proof trees is
  its family of one-hole contexts", with McBride cited; several holes = antichain of addresses.
- potkin/docs/hopf-recurrence-v56.md: Δ B_a(v) = B_a(v)⊗1 + (id⊗B_a)λ(v) for a rule occurrence a with ordered typed inputs.
Clavier–Vargas have the same law for one total, untyped operator. They add initiality; the drafts add types, order and partiality.
Dictionary: sequents = sorts, rules = shapes, premises = positions, derivation = tree of an INDEXED container, B_a = one constructor.
A fold of the P17 kind is the one-sort case, with a causal order on the premises of each rule.

## Candidate theorem (hypersequent paper). CONJECTURED, proof expected by induction on derivations
Fix a calculus. Interpret each sequent G by a comodule M_G over a commutative bialgebra A, and each rule a: (G1..Gn) → G by a map
M_G1 ⊗ … ⊗ M_Gn → M_G obeying the typed cocycle law. Then there is exactly one interpretation of all derivations compatible with
the rules, and it respects cuts. To settle: how holes and whole-premise cuts are represented in M_G.

# Part 2. Ideas for the proof theory paper (24 December 2026)

Nothing here belongs in the Concurrent Dissection paper, whose conclusion only says that grafting in a sequent calculus is partial and
typed. Labels: PROVED (short, by hand, not reviewed), CONJECTURED, IDEA (not yet a precise statement). No novelty is claimed and no
literature search on the proof theory side has been done.

Hope: a combinatorial, order-theoretic treatment of rules, and perhaps of normalisation or cut elimination, in which each rule is a
grafting, and cutting a derivation is compatible with applying rules.

## 1. Cografting, exactly
Their Definition 3.1: a grafting is a map B : E∘q → q (a set of trees to a tree); a cografting is a map back, q → E∘q. On rooted
trees (their 3.2.5) it deletes the root ∗ if the new point is the root, and is 0 otherwise. Extended to forests it acts on one
tree at a time and is a derivation for the product (Prop 4.3). In our terms it deletes one maximal event, and it undoes B+.
Grafting and cografting can form a "balanced" pair of up and down operators, under conditions that are hard to meet (Prop 4.6).

For derivations there is one pair per rule a : (G1,…,Gn) → G.
- B_a applies the rule to derivations of its premises, in order. It is defined only when the sequents match.
- γ_a removes the last rule and returns the ordered tuple of premise derivations, or 0 if the last rule is not a.
- γ_a B_a = id, and Σ_a B_a γ_a = id on derivations that end in a rule. PROVED (each derivation has one last rule).

IDEA: compare γ_a with inversion. An invertible rule gives a map from every derivation of the conclusion to derivations of the premises,
whatever its last rule. It extends γ_a from "0 otherwise" to a total map, still with B_a on the right cancelling. Which rules admit
such an extension that also respects cuts?

## 2. Each rule obeys the grafting law
ΔB_a(v) = B_a(v)⊗1 + (id⊗B_a)λ(v), with λ cutting the ordered tuple of premises.
Already in potkin: `docs/hopf-recurrence-v56.md` ("Typed grafting cocycles"), CODE-CHECKED there on finite instances.
What the preprint adds is initiality. The typed form is the candidate theorem at the end of Part 1. CONJECTURED.

## 3. Where may a hole or a rule go? Placements
Removed from the Concurrent Dissection paper on 24 December, and kept here because logic makes it useful.

Definition. A placement κ chooses κ(P) ⊆ E_P for each finite order P. It is preserved by isomorphisms, and if z ∈ κ(P) and
z ∈ I∖D for cuts D ⊆ I, then z ∈ κ(P|_{I∖D}). So cutting never makes an allowed place illegal.
Let M_κ be spanned by pairs (P,z) with z ∈ κ(P); ∂_κ P = Σ_{z∈κ(P)} (P,z); ∫_κ (P,z) = P. With δ_p, δ_f the cuts that have the mark in the
past or in the future:
- Δ∫_κ = (∫_κ⊗id)δ_p + (id⊗∫_κ)δ_f. For the greatest event this is the law for ΔB+. PROVED.
- ∫_κ∂_κ P = |κ(P)| P, and ∂_κ∫_κ (P,z) sums over all moves of the mark. PROVED.
The proof is in git: `git show efd631a:paper/P17-final-draft-20261712/sections/moving.tex`.

For derivations the rules determine κ. Which placements survive cutting?
- Stable: any condition on the rule at z alone, such as "z is a logical Cut". Also any condition that forbids something elsewhere, such as
  "no logical Cut above z" (topmost Cuts) or "none below z". Pieces have fewer rules, so what was absent stays absent. PROVED.
- Not stable: conditions that need a neighbour, such as "the Cut formula is principal in both premises". A CK cut can detach the
  premise that shows it. The piece must then record what was detached, as a typed hole. This is a concrete form of the open question
  in the candidate theorem: what the comodule M_G has to remember.

## 4. Moving the hole, and permuting rules
For types, if moves of the hole compose and can be undone, identifying contexts that differ by a move gives a type whose one-hole contexts
are the given ones (MECHANIZED, `MovingHole.lean`). In logic the natural moves are rule permutations.
- IDEA: where permutations are reversible they form a groupoid, and the quotient is derivations up to permutation. Compare proof nets.
- Reductions in cut elimination cannot in general be undone, and contraction copies a subderivation. So the groupoid does not apply
  to them, and copying changes the grading by number of rules. They need a directed notion of move and a different measure.
- IDEA, normalisation: topmost Cuts are a stable placement, so the usual "reduce a topmost Cut" strategy is at least well posed on
  pieces. The question is whether a reduction step commutes with cutting the derivation away from the redex. If it does, local steps
  could be glued, and termination measured by an order on the pieces. Nothing is proved here. This is the possible "distinctly
  order-theoretic" cut elimination, set aside until the present paper is finished.

## 5. Integration by parts: derivations against their sequentialisations
In the bialgebra of orders B+ does not satisfy B(x)∥B(y) = B(x∥B(y)) + B(B(x)∥y): at x = y = 1 it would say A2 = 2C2. Logs do satisfy it.
Both sides have the same derivative; the difference is a constant of integration, and it is the independence of the two events.
- IDEA: two independent rule applications are like A2, and the two orders in which a sequent derivation can write them are like the two
  copies of C2. Then integration by parts holds exactly for the presentations that keep only a sequential order of rules. That would
  make precise what a calculus forgets when it forces an order, and what proof nets or hypersequent components keep.
- To be made precise: which order on rule occurrences? In a derivation tree, rules in different branches are already incomparable.
  The interesting independence is between permutable rules on one branch.

## 6. The product
- The algebra product puts derivations side by side. It is not Mix and not a hypersequent bar.
- With HCP (CP with Mix), the causal order of a Mix is the ∥ of the two orders. That is a fact about orders, not about the calculus.
- CP causal orders need not be series-parallel: four Cuts along a path give the order N
  (`research/leverage/run-2/cards/06-cp-causal-orders.md`). So a proof theory of causality needs general finite orders.
- IDEA: the left-merge or half-shuffle law of dendriform algebras resembles a choice of which component acts first, and may say
  something about external structural rules. Not examined.

## Keep apart
CK admissible cut and logical Cut; forest product and Mix; proof trees and formula trees; the antipode and any inverse or normalised proof.

## What to do first
1. Settle M_G: derivations with typed holes, and the rule for detaching a whole premise. Potkin's "pointed coaction" is the model.
2. Prove the candidate theorem for one small calculus, with unary and binary rules, before stating it in general.
3. Test Section 4 on one permutation and one principal reduction, both without contraction: does the step commute with CK cuts?
4. Search the literature before claiming anything: coloured or typed Hopf algebras of trees, operads of derivations, combinatorial proofs,
   deep inference, and Hopf-algebraic accounts of cut elimination.
