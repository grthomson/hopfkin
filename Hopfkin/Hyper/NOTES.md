# Hypersequent layer: design note (keep aligned with the λ-core)

Purpose: Thm 6 (cut elimination for the graded hypersequent calculus with holes) must be able
to start without redesign. Update this note whenever a core design choice affects it.

## Judgements

A hypersequent is a multiset of components Γᵢ ⊢ Δᵢ; holes appear as hypotheses u :: τ[Γ]
with an effect bound (footprint), optionally graded (@ r: the static layer, not required). A
concurrent completion state is a trunk (shared multi-hole context) plus a hypersequent of open
components.

## Rules

- **Internal rules**: the λ-core with holes (simple types; grades optional), one component at a
  time.
- **External structural rules on components**: external weakening (no correlated resource
  created), external contraction (only for copyable / group-like components), Split (grades
  conserved across the parts: Γ = Γ₁ + … + Γₖ).
- **Mix**: juxtapose independent components (internalises the meta-level forest product;
  they correspond but are not identified).
- **Communication** (logic track only): for components with overlapping effect footprints.
- **Gen**: the only way to create linked resources across two instances.
- **Distribute** prunes (Δ): sends an antichain of sub-tasks out as components.
  **Assemble**: plug results back in (GL / grafting). Status below ("Distribute and Assemble").

## Cut-reduction cases that are new because of grades and holes

- box vs contraction: Lemma 1 (binomial / divided-power split of the grade; Vandermonde).
- box vs box: Lemma 2 (nest δ; residue (2^r + 1)^s − 2^{sr}).
- linear steps: Lemma 4 (input preserved plus residue).
- **Cut against a hole = fill.** Uniform fill is parallel substitution (Tait–Martin-Löf);
  per-instance fill its indexed form, keyed by site. Fillers are transported to the instance
  (`transport` in `Core/Fill.lean`: the instance's sites extend every name inside the filler).

## Instance splits across components

Distributing one hole's copies across components is the instance-side split of I(u):
I(u) = I₁ ⊔ … ⊔ Iₖ, each part keyed by site sets. Per-instance families restrict along the
split. Disjoint splits commute (species split Δ); nesting is associative (`cross_cross`).

## Effects

Events carry labels; independence is a symmetric relation on labels (`Core/Trace.lean`,
Mazurkiewicz traces). Components with independent footprints commute (Mix). Overlapping
footprints need the communication rule. In the λ-core this is the running-ahead rule of
`eval` (`pend`, `mayRunAhead`).

## Two tracks

- **PL track: Mix only** (no communication). Deadlock freedom trivial; Cuts never cross
  components, so cut elimination reduces to the single-component fragment (T0) plus Mix
  commuting conversions.
- **Logic track: communication.** Full cut elimination (Thm 6), starting from
  Kokke–Montesi–Peressotti's proof for HCP and Marshall–Orchard graded sessions.

## Strategy and measure (intended)

Lexicographic: (multiset of Cut degrees, grade-weighted size, number of pending holes). Grades
are exact naturals or size polynomials evaluated at a fixed assignment, so box-vs-box and
box-vs-contraction reductions decrease the first component after Taylor expansion (finite).
Cut against a hole is not reduced until filled (holes are postponed Cuts); after filling it is
an ordinary Cut. To check: interaction of the measure with external contraction of copyable
components.

## Residual forms (from the λ-core; T0 types exactly these)

Values: `const`, `pair`, `box t`, `lam x t`, holes, `fam`. Residuals: `letbox b x r u`
(indeterminate scrutinee with nonempty footprint), `opn r`, `pair ra b` (blocked), `app rf ra`,
`app rf a`, `beta x s ra`. In the hypersequent reading a blocked or residual subterm is an open
component whose pending footprint is its interface; a stuck let-box is a Cut whose left premise
is an open hole (a postponed Cut).

## Functions

Linear λ (no copy, no site) plus graded functions as λs over boxes. Copies arise only at boxes
and `rep`, i.e. only at promotion / external contraction of copyable components. Known vs
unknown callees affects static name prediction (Thm 1) but not counts (types) and not the
runtime naming that Thm 6's instance splits use.

## Open design points

- Typing of `rep` (size-indexed promotion) and of residual / blocked terms (T0 first).
- Whether the communication rule needs grades on channels (Marshall–Orchard) or only on
  footprints.
- Representation of the trunk/forest pruning in Lean (decorated trees vs `Tm` with holes).

## Rigour note

We use HCP's parallel reading of "|", not Avron's disjunctive one. Distribute/Assemble's shadow is a cross-component cut, which is sound only under the parallel reading.
"Mix" means HCP's H-Mix. Girard's mix = Avron's Mingle (internal); Avron's (MX) is a shuffle rule.
Candidate rule: modalized splitting. Only boxed (!) hypotheses are split across components; this is the instance-side Δ (cf. Avron's (MS), "in the spirit of LL exponentials"). Graded refinement (optional): r = r₁ + r₂.
External contraction identifies components and is Avron's sole synchronisation point. Its cut elimination needs the multi-component cut (Avron p. 25), which is our uniform fill / parallel plug. Not in the core; possible later extension for replicated components.
Nesting δ has no flat-hypersequent counterpart; look at nested sequents/hypersequents if delegation nesting is internalised.
Avron's (Com) is the cut-free surrogate for cuts across split components (pp. 11–12). Conjecture: cuts crossing Distribute-created components need a (Com)-like rule for cut elimination. Don't conflate this with HCP's channel communication.

Base framework: HCP (Kokke–Montesi–Peressotti): parallel reading of "|", propositions-as-processes, cross-component cut = communication. Exponentials: HCP's ungraded !. Grades are an optional refinement, mirroring the PL track (Marshall–Orchard if adopted). The λ-core embeds via the standard λ→CP translation.

Borrowed from Avron:

(i) modalized splitting: only boxed hypotheses are split across components (the instance Δ); optional graded form r = r₁ + r₂; check soundness under the parallel reading;
(ii) the multi-component cut technique, for anything that identifies/replicates components; it equals uniform fill;
(iii) (Com) as the cut-free surrogate for cuts across split components, which predicts the rule cut elimination will need.

Contraction: internal, on boxes (!) only. No external contraction in the core. External contraction for replicated components is a later extension, with cut elimination via the multi-component cut.

Commutativity:
- Components form a multiset (external permutation), so the product (Mix / forest of trees) is commutative for pure components and partially commutative with effects: independent components commute; the independence relation = the run-ahead criterion = the trace monoid already used in Thm 2. Possible formal home: Hopf structures on trace monoids (Cartier–Foata; Duchamp–Krob).
- The CK coproduct is not cocommutative (trunk ≠ pruned).
- The instance split is cocommutative as species (interchangeable copies); per-instance fill uses the labels (cost measured by Prop B).
- Nesting δ is not cocommutative (outer ≠ inner).
- No current proof assumes commutativity: plug/prune use ordered lists (at least as strong), pieces go into distinct punctures, and Thms 2–3 already compare up to trace equivalence.

Open choice, noted: classical HCP (chosen) vs an intuitionistic hypersequent variant (closer to single-result holes).

## Distribute and Assemble (status, 2026-12-07)

- Δ is neither a connective nor a rule. Terminology: "prune/prunings", never "split".
- Assemble is a derived rule (a macro: cuts against holes + H-Mix).
- Distribute is an admissible, invertible proof transformation: cut-expansion, then separation
  into components. Its sequent shadow is a cross-component cut, sound only under the parallel
  reading of "|". It is cut-like (non-analytic in proof search); its analytic fragment prunes
  only at existing holes or box boundaries.
- **Soundness (a), target**: for every pruning, a piece's free variables become holes bounded
  by the trunk's pending footprint; components run under the run-ahead discipline; Assemble =
  fill + resume; ≡ sequential up to trace equivalence. Expected from Thms 2a/3.
- **Safe prunings (b), target**: no component blocks; efficiency (critical path), not
  correctness. Lean groundwork in `Hyper/MixLemmas.lean`: `Active` (holes only at positions
  evaluated exactly once), continuation lemmas (`cont_*`: a step depends on a sub-evaluation
  only through its result), and ownership (`own_plugV`: Mix as a distributed alphabet, labels
  owned by the trunk or by one component, independence across owners). Intended next lemma:
  evaluating the assembled program = evaluating the trunk on the components' results, with the
  components' logs moved to the front (trace-equivalent).
- **Conjecture (c)** for Thm 6: cuts crossing Distribute-created components need an
  Avron-(Com)-like rule.
- The triad: Δ(π) = Σ_c Pᶜ ⊗ Rᶜ sums all Distribute instances; CK's product is Mix;
  Assemble (plug = fill) is grafting, dual to Δ (coefficient of a ⊗ b in Δ(π) = number of ways
  π arises by grafting a into b). **Completeness/duality (target):** every factorisation
  π = Assemble(R, P) arises as some Distribute_c(π), up to canonical puncture naming.
- Design option (logic paper): with formal sums (DiLL / resource calculus) Δ becomes a derived
  rule ("nondeterministic distribution"), justified by soundness of every pruning.
- Mix-only cut elimination: prove the bialgebra law Δ(F·G) = Δ(F)·Δ(G) (pruning compatible with
  Mix) as the key step, then reduce to T0 normalisation (`Core/Normalise.lean`, MECHANISED).

## Literature checks (logic track; notes only for now)

- Ciabattoni–Galatos–Terui: analytic rules (disjunctive reading; check transfer to the parallel
  reading).
- Ciabattoni–Lang–Ramanayake: bounded analyticity (fits Distribute restricted to holes).
- Does a graded HCP exist?
- Nested sequents (Brünnler, Poggiolesi), if delegation nesting is internalised.
- Hopf structures on trace monoids (Cartier–Foata; Duchamp–Krob).

## Key-ordered synchronisation (paper only; all CONJECTURE unless marked)

Copies of a piece whose labels do not commute (two copies that print) may *compute* in parallel,
but their dependent events must be *committed* in the rerun's order. Free interleaving is wrong.
- *Already fixed (MECHANISED):* `distribute_sound` puts the piece logs in a fixed order,
  `(holeNames rT).flatMap logs`: left to right over the punctures of the trunk's partial result,
  which is the rerun's order of the copies. Its piece-vs-piece independence comes from
  `eval_replace`'s uniform hypothesis. It is needed when piece values carry suspended effects
  that the trunk fires later. CONJECTURE: with effect-free values, piece ⊥ trunk suffices.
- *(a) Order from keys.* Positions in `rT` give the order, but `rT` is a term, not a name. Can
  it be computed from names? Within one binder, the occurrence index (letbox) or iteration
  (rep) orders copies. Across nested binders, CONJECTURE: rerun order = lexicographic order on
  sites sorted by binder nesting (outer first), for active positions. Tension with N2: names
  stay sets (order-free in *when* sites were met); the order is a separate relation on names,
  derived from program structure, not stored in them. Conditionals and unknown callees need
  checking.
- *(b) Target.* For any interleaving σ of the per-copy logs (lₖ in key order k₁ < … < kₙ),
  let commit(σ) release dependent events in key order. Then
  `lT ++ commit(σ) ++ L' ≡ lT ++ (l_{k₁} ++ … ++ l_{kₙ}) ++ L' ≡ rerun` (TraceEq), assuming only
  piece ⊥ trunk. This is Cilk-reducer-like: a serial result from ordering on the spawn tree.
- *(c) Logic.* Components then carry an order for dependent events only: a partially
  commutative "|" between plain hypersequents (fully commutative) and linear nested sequents /
  non-commutative hypersequents (Indrzejczak; Lellmann–Poggiolesi survey §5.3). Commit is the
  first unforced cross-component interaction (Avron: hypersequent rules need one).