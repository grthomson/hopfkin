# Clavier–Vargas, "Graftings and cograftings for species" (arXiv 2610.38996, 28 Oct 2026)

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
