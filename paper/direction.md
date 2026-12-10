# Hopfkin: concurrent, effectful completion of partial programs

Working draft and research direction (supersedes the earlier Claude Doc). Labels:
**MECHANISED** (Lean), **[proved]** on paper, **[checked]** tested, **[target]**,
**[conjecture]**. Proof style: **[op]** operational, **[alg]** the algebra does the work.

**Three layers (positioning; not Granule-specific).**
- **Dynamic** (no grades needed): instance identities, key transport, effect bounds, Thms 2–3,
  N1–N8. These use runtime names only.
- **Static** (optional): copy counts predict instances and costs (Thm 1, Thm 4, N7), via the
  syntactic `grade`/`scount`. Graded types (graded T0) are off the critical path: the modular
  route for unknown callees (N7), future work in the paper.
- **Logic**: HCP-based hypersequent calculus; Distribute/Assemble; cut elimination modulo holes
  (Thm 6).

Hosts: Hazel, CYOA-style completion, LACUNA-style agents. Graded languages (Granule) are natural
hosts for the static layer, not the target. One grade only: the copy count (ℕ, or size
polynomials); products with other semirings (e.g. per-instance security levels) are an
extension remark.

**What is necessary** is the set-level duplication structure: instance sets with identities and
their split and nest laws. Evidence: N2, N6, N7, N8 all have the right *counts* and the wrong
*identities*. Grades are its numeric shadow and are optional.

| Result | Statement | Status | Lean | Style |
|---|---|---|---|---|
| T0 (safety) | Preservation for every partial result (with a typed family); canonical forms for □ and →; progress modulo fuel (`evalG (n+1) t = none` only via a failed fuel-`n` evaluation of a closed well-typed term: never an unbound variable, non-box scrutinee or non-function callee); indeterminate or pending results contain a hole or placeholder | MECHANISED (simple types `base`/×/□/→ with a hole context Δ, no grades; closed terms; family fillers closed and of the hole's type) | `Core/Types.lean` (`HasType.substG`), `Core/TypeSafety.lean`: `preservation`, `canonical_box`, `canonical_arr`; `Core/Progress.lean`: `no_wrong`, `stuck_on_holes` | [op] |
| T0 (graded; static layer, optional, off the critical path) | Grades in the types: `□_q A` (opened q times), `A →_r B` (argument used r times), exact usage accounting, hole grade per hole. Graded substitution (linear); graded preservation: the hole grade never grows under evaluation and is preserved exactly without conditionals; on known callees the grade is Thm 1's static count and variable usage is the syntactic `grade`; **grade soundness**: for first-order results, runtime instances ≤ typing grade, = without conditionals, unknown callees included. Witness: through an unknown callee the static set counts 1, type and runtime 2 | MECHANISED (closed programs, `eval` without a family; grades paid at box elimination and argument passing, since boxes are suspensions; conditionals sum branches like the static set) | `Core/Graded.lean`, `Core/GradedSubst.lean`, `Core/GradedThm.lean`: `graded_result`, `GHasType.static`, `grade_sound`, `counts_from_types` | [op]+[alg] |
| T0 (normalisation) | Some fuel suffices for every closed well-typed term (Tait reducibility over closing substitutions; boxes reducible when their suspended contents are, functions under every site tag; holes and residuals vacuously). Supporting: results are normal (re-evaluate to themselves, empty log), evaluation is equivariant under adding a site (`Finset.insert_comm`). Consequence: the rerun-terminates hypotheses of Thm 2a (parallel) and the diamond are discharged for typed programs and typed fillers | MECHANISED (simple types; `eval` without a family; fillers closed, hole-free, of the hole's type) | `Core/Idem.lean`: `eval_idem`; `Core/Equivariance.lean`: `eval_tag`; `Core/Close.lean`, `Core/Reducible.lean`, `Core/Normalise.lean`: `fundamental`, `normalise`; `Core/TypedRuns.lean`: `resume_plug_typed`, `diamond_typed` | [op]+[alg] |
| Thm 1 | Static instance set invariant under evaluation (exact w/o conditionals), closed programs with known callees; runtime instances ⊆/= static for first-order results | MECHANISED | `Core/InstancesThm.lean`, `Core/InstancesExact.lean` | [alg] |
| N7 | Grades fix counts; names depend on the callee's body | MECHANISED | `Core/NegativeThm.lean` | — |
| Thm 1(a) sym | Same at every size assignment; counts are size polynomials | MECHANISED | `Core/SymbolicThm.lean` | [alg] |
| Thm 1(b) | Equivariance under permuting iteration indices | target | — | [alg] |
| Thm 2a | Effect-correct fill-and-resume, effectful holes: resume = rerun value, partial log a downset of the rerun trace | MECHANISED (complete fill, closed hole-free filler) | `Core/ResumeThm.lean`: `resume_effectful` | [op]+[alg] |
| Thm 2a (parallel) | Same for any good parallel fill `plug G` completing the program | MECHANISED | `Core/PlugResumeThm.lean`: `resume_plug` | [op]+[alg] |
| Thm 3 (first form) | Diamond: fill F₁ and resume then F₂, or F₂ then F₁, ends in the rerun's value, logs trace-equivalent to the rerun; via "resume after a partial fill is a correct partial run" (`resumeOK_fill`, algebra: `plug_plug`) | MECHANISED (effectful holes, closed hole-free fillers, disjoint fills that together complete the program, uniform by name) | `Core/PlugDiamond.lean`: `diamond`, `resumeOK_fill` | [op]+[alg] |
| Thm 3 (states, nested) | Observational equivalence `ObsEq` of partial states (equivalence relation); fill F₁ then F₂ ≈ combined F₁ ⊕ F₂ at once (F₂ may fill holes in F₁'s fillers, named by transport); independent fills: both orders give ≈ intermediate states, no completeness assumed | MECHANISED (effectful holes; partial fills may be nested; the completing fill quantified in `ObsEq` is hole-free; uniform by name; symmetric independence) | `Core/Nested.lean`: `resumeOK_fill_nested`; `Core/ObsEq.lean`: `fill_fill_obsEq`, `diamond_state` | [op]+[alg] |
| Thm 2a (per-instance) | Resume with an in-place family (each copy of `?u` runs `F key` when reached) = in-place rerun: same value, trace-equivalent logs. Reference is an ordinary rerun with the family applied in place (`evalG (famOf u F)` on `defer u t`), not defer-run-force | MECHANISED (effectful hole, closed hole-free family fillers within bound, `u` the only hole) | `Core/PerInstanceThm.lean`: `resume_family` | [op]+[alg] |
| N8 | With positional keys, per-instance families are applied to the wrong copies (inner-first vs outer-first meeting of duplication sites); site keys agree | MECHANISED | `Core/NegativeFam.lean` | — |
| N9 | With pure holes, resume and rerun agree only up to a simulation ≈ relating silently-evaluating closed code to its value: liveness (`letbox x = ?u in box x`, fill `box 5`: resume `box (opn (box 5))`, rerun `box 5`) and β with an indeterminate argument (N9b: `(λx. box x) ?u`, fill `(λy.y) 5`: resume `box ((λy.y) 5)`, rerun `box 5`). Design of ≈ in `NOTES.md` | MECHANISED | `Core/NegativePure.lean` | — |
| Thm 2/3 remaining | Per-instance with nested fillers and composition (state-level, as for uniform); pure holes, **stated up to ≈** (N9: syntactic equality is false), needing eval to respect ≈ (conservativity over Hazel likewise up to ≈); defer-run-force equivalent to in-place only under an independence hypothesis (not adopted) | target | — | [op] |
| Thm 3 | Strong diamond (uniform/per-instance, partial, nested, interleaved) | target | — | [op] |
| Thm 4 | Cost: uniform 1 + \|I(u)\| executions, per-instance \|I(u)\| generations | target (checked) | — | [alg] |
| Thm 5 | Recursive completion: every filler reintroduces holes, each copied by a discipline f = Σ aₖhᵏ (a₀ = 1); the plan sum solves X = B₊(f(X)). Cut formula: ΔX = X⊗1 + Σ_t σ(t)⁻¹ Π_{v∈t} f^(c_t(v))(X) ⊗ t (a computed node leaves its c-hole context, the c-th derivative). Uniform resumption (pending work after a trunk of k fills depends only on k) ⇔ the size-graded plans span a Hopf subalgebra ⇔ aₖ/aₖ₋₁ = A + B/k: affine slots, Taylor bags, lists. Then P_k = f(X)ᵏ(1−αβX)^−(k−1) | [proved] single discipline; [checked] 27 disciplines, size ≤ 6 | — | [alg] |
| Thm 5 (systems) | Several hole kinds X_i = B_i(F_i(X)). Cut formula with mixed partials ∂^μF_i. Under per-worker grading (fills counted per kind): closed iff every caller leaves the same per-hole factor h_j for kind j (separable case: each kind is consumed with one discipline parameter everywhere). Total-size grading is much stricter (5/14 vs 11/14 closed) | [proved] sufficiency; [checked] 14 two-kind systems, size ≤ 5; [conjecture] necessity | — | [alg] |
| Bridge | Discipline = grade distribution of site-keyed instances, f(h) = P(1+h); forgetting identities fails for grade ≥ 2. The Polynomial version (`shift_panjer`) covers fixed and binomial grades only; Poisson and negative-binomial grades (bags, lists) wait for Theorem 4 (PowerSeries) | [proved; checked] | `Hopf/Discipline.lean` | [alg] |
| Systems necessity | Necessity of the per-worker criterion under the branching hypothesis | [proved; checked 9 systems] | — | [alg] |
| Thm 6 | Cut elimination, graded hypersequent calculus with holes | target (logic track) | `Hyper/NOTES.md` | [alg] |
| N1 | Syntactic use-counting unsound under nested let-box | MECHANISED | `Core/NegativeThm.lean` | — |
| N2 | Positional names not order-invariant; site keys are | MECHANISED | `Core/NegativeThm.lean` | — |
| N3 | Naive extension of Hazel's commutativity to effects (memoised resume) is false | MECHANISED | `Core/NegativeEff.lean` | — |
| N4 | With conditionals the static set strictly over-approximates | MECHANISED | `Core/NegativeThm.lean` | — |
| N5 | Unrestricted evaluation around holes reorders dependent effects | MECHANISED | `Core/NegativeEff.lean` (via `TraceEq.proj`) | — |
| N6 | Fill-and-resume without key transport misnames nested holes | MECHANISED | `Core/NegativeEff.lean` | — |
| Δ | Distribute/Assemble: Assemble∘Distribute = id (by predicate and by address); Assemble associative (operadic composition = associativity of Cut; dual of coassociativity); fill commutes with pruning | MECHANISED (infrastructure lemmas, not results) | `Hyper/Prune.lean`, `Hyper/DistributeSound.lean` (`plug_pruneA`) | [alg] |
| Instance laws | Nest associative (`cross_cross`, used by Thm 1); nest distributes over split (`cross_join`: proved, unused) | MECHANISED | `Core/InstancesLemmas.lean` | [alg] |
| **Parallel evaluation by distribution** (headline) | (1) *Copy sites*: the trunk runs ahead of a pruned piece, copying its puncture with keys; one component per copy; assemble + resume = sequential value, log ≡ trunk ++ one piece run per copy ++ resumed trunk (distribute-then-copy = copy-then-distribute: pruning cointeracts with nest δ). (2) *Open pieces*: free variable x ↦ hole ?x per occurrence (keyed by occurrence site), bounded by what x's value may fire; component runs ahead only across independent events; fill with transport *is* the trunk's substitution; ≡ sequential. (3) *Nested*: staged = flat, syntactically (`plug_plug`) and observationally (composition lemma). Base case: replacement lemma (components at active positions, Mix) | MECHANISED ((1): commuting piece effects only (every piece label independent of every piece label, itself included, and of trunk labels; not general effectful pieces), symmetric independence, copies active in the trunk's partial result; (2): complete piece, value closed, complete, within the hole's nonempty bound; (3): `NestedGood` fills) | `Hyper/Distribute.lean`: `eval_replace` (lemma); `Hyper/DistributeThm.lean`: `distribute_copies`, `distribute_open`, `distribute_nested` | [op]+[alg] |
| Distribution soundness, every independent pruning | `IndepPruning` (piece footprints independent of all piece footprints and of the trunk's footprint, punctures at their bounds): trunk runs ahead, each piece runs once per copy of its puncture, assemble + resume = sequential value, log ≡ sequential. State form, by predicate (`distribute_copies`, now stated via `distribute`/`assemble`), by address; every canonical factorisation is an address pruning (`prune_complete`, coverage only) | MECHANISED (complete program; pieces closed, complete, within nonempty puncture bounds; punctures active in the trunk's partial result; **commuting piece effects only**: every piece label independent of every piece label, itself included. `EffCtx.indep` is unconstrained (only symmetry assumed; all concrete contexts reflexive), so this is satisfiable but excludes non-commuting effects such as two prints; under an irreflexive relation it would be vacuous for effectful pieces. Commit order of piece logs is fixed (left to right over the punctures of the trunk's partial result); see `Hyper/NOTES.md`, "Key-ordered synchronisation") | `Hyper/DistributeSound.lean`: `distribute_sound_gen`, `distribute_sound`, `distributeA_sound`, `factorisation_is_pruning` | [op]+[alg] |
| N10 | Distributing once and sharing the result fires an effectful piece once; a rerun fires it once per copy ([5] vs [5, 5]); per-copy distribution names the copies {(0,0)}, {(0,1)} | MECHANISED | `Hyper/DistributeThm.lean` | — |
| N11 | Distributing an open piece without bounding its free variables reorders dependent effects ([3, 2] vs [2, 3]); bounded, the component waits | MECHANISED | `Hyper/DistributeThm.lean` | — |
| Safe prunings | Prunings where no component blocks: an efficiency (critical-path) notion, not correctness | target | — | [op] |
| Simple effect typing | Label-set effects (not graded) in the types, discharging "filler within bound" in Thms 2–3 | target | — | [op] |
| Completeness/duality | Every canonical factorisation π = Assemble(R, Ps) (punctures named left to right, empty instance) is recovered by pruning π at R's puncture addresses; with Assemble ∘ Distribute = id, Distribute and Assemble are inverse between canonical factorisations and prunings. Prunings are by address (occurrences), not by predicate | MECHANISED | `Hyper/Address.lean`: `pruneA`, `prune_complete` | [alg] |
| Prune–Mix bialgebra law | Δ(F·G) = Δ(F)·Δ(G) per term: distributing a juxtaposition of forests is the Mix of their distributions (second forest's punctures numbered after the first's), and prunings of a juxtaposition are exactly pairs of prunings (split and join inverse) | MECHANISED per term (Δ as a formal sum not defined); unused downstream | `Hyper/Address.lean`: `pruneF_mix`, `leftA_join` | [alg] |
| Mix-only cut elimination | Cut elimination for independent components (no communication), via T0 normalisation | target | — | [alg] |

Re-proof pending under the new semantics: Thm 2 copyable case and Thm 4(b) fresh = resume
(both proved under the old eager semantics; they return with Thm 2).

---

## 1. The project (see the three layers above)

**Problem.** Holes are filled incrementally, possibly in parallel, by people, synthesisers or
AI agents, while the program is partly evaluated.

**Contribution.** Graded holes whose runtime copies have statically predicted,
evaluation-order-invariant identities, with fill operations (uniform and per-instance) that
stay correct under effects, nesting and concurrency. The algebra is the design method: its
laws predicted where the obvious designs fail (N1–N6) and supply the correctness criteria.

**Anchors.** *CYOA calculus* (Petricek–Verter–Fromm, Onward! 2026): sessions are sequences,
uniqueness (Def. 7) a unique sequence; §7 limitations "Sequentialisation of Completion" and
"Revisiting Earlier Choices". *LACUNA* (arXiv:2605.28617): agent calls as runtime typed holes,
nested, with no identity across copies (`par.map(agent)`), no dedup, replay/resume or
concurrency semantics. *Hazel* (Omar et al., POPL 2019): fill-and-resume proved for pure code,
uniform fill by name, effects future work.

**Proof-theoretic reading (central).** Holes are postponed logical Cuts. Fill introduces a Cut
late; resume continues cut elimination. Thms 2–3 are confluence of cut elimination under
late-introduced Cuts, with effects and duplication. T0 is cut elimination for the
single-component fragment (Curry–Howard).

**Terminology.** CK "cuts" are **prunings**; **Cut** is the logical rule and **Split** the
hypersequent structural rule.

---

## 2. Objects and algebra

- **Terms.** Graded boxes (`box`, `letbox`), `rep` (size-indexed replication with an index),
  conditionals, effects, holes with an effect bound.
- **Typing.** Simple types with holes (CMTT-style metavariables) for safety and normalisation.
  Graded types (Granule-style) only in the optional static layer. No novelty is claimed for
  the typing rules.
- **Grades.** One grade: the copy count (ℕ), computed by promotion; symbolic grades
  (polynomials in size variables) in a separate layer. Optional: the numeric shadow of the
  instance structure.
- **Instance sets I(u).** Grades with finite sets for numbers: a species. Each copy is named by
  its set of duplication sites. A site is (node id, index): for a let-box binder the index is
  the occurrence, for a `rep` node the iteration, so a name carries the
  (binder, occurrence, iteration) information. Identities, not just counts.
- **Instance-side laws.** Split (copies divided between subterms; disjoint splits commute) and
  nest δ (`cross_cross`: associativity of nesting, used by Thm 1); nest distributes over split
  (`cross_join`: proved, unused). See "Algebra: terminology and status" below.
- **Completion structure.** Graded decorated trees/forests: vertices by hole, instance, filler;
  edges by grades; composition only where types match (decorated, typed CK = CK of a coloured
  operad). Each pruning P ⊗ R is a multi-hole zipper: R the trunk (shared context, done), P the
  pruned forest (remaining independent pieces). Filling is operadic composition (Cut); GL
  grafting is only the pre-Lie product Σᵢ a ∘ᵢ b. Nesting and composition follow graded Faà di
  Bruno.
- **Effect order.** A run's events carry a precedence order. A partial run followed by fill and
  resume is consistent with a rerun iff the fired events are a downset of the rerun's order:
  the left factor of a pruning; on trees exactly the CK pruning (trunk = downset). Replicated
  copies compose in parallel for map-like `rep`, in series for fold: counts cannot distinguish
  them, the order structure can.
- **Taylor bridge.** Instances of a term are its rigid approximants. Props A/B and the bridge
  are known (Tsukada–Asada–Ong; Olimpieri–Vaux): cite, don't claim.
- **Hypersequents.** The pruned forest of a pruning is a hypersequent of independent components
  (given the trunk's context is divided with grades conserved). Distribute prunes; Assemble =
  cuts against holes + H-Mix (status below). Forest product is meta-level juxtaposition, H-Mix
  internalises it. Distributing a hole's copies across components is the instance-side split of
  I(u). The λ-core is the single-component fragment. Terminology: "prune/prunings" for Δ, never
  "split" (a standard hypersequent rule).

**When each algebraic tool enters.**

| Tool | Where |
|---|---|
| Species relabelling (permutation action) | Thm 1(b), via `Finset` |
| Downset / pruning criterion | Thm 2, strong Thm 3 |
| Nest δ / transport of site keys | strong Thm 3 (and the fill definition, N6) |
| Graded Faà di Bruno | Thm 4 cost and plan counts; nested composition |
| BHZ decoration splitting | symbolic Lemma 1; structural rules as decoration operations (contraction = binomial split, promotion = rescaling under δ, weakening = zero decoration; only contraction proved on paper) |
| κ admissibility (Prop E) | hypersequent layer |
| B₊ cocycle, Dyson–Schwinger | Thm 5: recursive completion, uniform resumption |
| Not used | BHZ renormalisation / twisted antipode, antipode |

**Algebra doing work (recorded as it happens).**
- `Finset.insert_comm` (names are sets) makes `staticInst_tag` hold for arbitrary code, which
  is what lets Thm 1 survive suspensions (a hole meets the outer site before the inner one).
- `cross_cross` (nesting associative) closes the let-box and `rep` cases of Thm 1.
- Downset closure (`TraceEq.append`, `TraceEq.of_perm`): the trace layer reduces to multisets
  when all effects commute.
- Associativity of `plug` (`plug_plug`) turns Thm 2a into the composition lemma
  (`resumeOK_fill`, `resumeOK_fill_nested`): resume after a partial fill is a correct partial run
  of the filled program. Two applications of Thm 2a, glued by associativity; Thm 3 follows.
- Independent blocks commute (`TraceEq.comm_blocks`): the running-ahead cases of Thm 2a.

**Infrastructure vs results (for the paper).** Assemble ∘ Distribute = id, associativity of
`plug`, fill commuting with pruning, and CK coassociativity are standard substitution facts:
brief lemmas, not results (laborious to mechanise, but not contributions). The results sit
where this algebra meets effectful evaluation with duplication: Thm 2a and the composition
lemma (the trace reasoning: running ahead is safe exactly when events are independent of the
hole's bound), key transport (N6), the negative results N1–N7, the intensional/extensional
distinction (instance sets invariant under reduction, Δ not: Lemma 4's residue), and the
combinatorial counts (Lemma 2 residue, graded Faà di Bruno). Effort goes to the nested,
per-instance and pure-hole versions of Thms 2–3 and to T0, not to polishing infrastructure
(pruning-side coassociativity stays deferred unless a headline proof needs it).

**Where the algebra does work (audit, 2026-12-07).** Load-bearing: `plug_plug` (associativity
of operadic composition = associativity of Cut; Thm 3, `distribute_nested`), `cross_cross`
(Thm 1), names as sets (`eval_tag`, `normalise`). Proved but unused: `cross_join`,
`pruneF_mix`, `leftA_join`; `prune_complete` is used only for coverage
(`factorisation_is_pruning`). `distribute_copies` does not substantiate a double bialgebra: its
proof is Thm 2a plus `eval_replace` and uses neither `cross` nor any instance-side law. It is
now stated via `distribute`/`assemble` as a corollary of `distribute_sound_gen`. N10 and N11
show the copy and open cases fail without per-copy components and bounded free variables.

**Algebra: terminology and status.**
- *Instance side: a semiring action, not a double bialgebra.* Split is additive (contraction,
  r = r₁ + r₂); nest δ is multiplicative (promotion, r·s). Copy chains under `++` and `join`
  form a semiring acting on instance sets; `cross_cross` (associativity of the action) is
  load-bearing for Thm 1; `cross_join` (nest distributes over split) is proved and unused. The
  double bialgebra would only be the dual of this semiring and is not claimed. Paper form of
  Thm 1: a hole's instance structure is homogeneous of degree equal to its grade, and
  evaluation preserves it.
- *Program side: an operad and its decomposition.* Terms with typed holes form a coloured
  operad (Lambek multicategory) of contexts; `plug` is its composition (Cut), and associativity
  of `plug` is load-bearing (`resumeOK_fill`, `diamond`). The CK pruning Δ is the dual
  decomposition (CK with punctures) and is intensional: defined on derivations before
  quotienting by reduction (Lemma 4 says how it transforms). The bialgebra law
  Δ(F·G) = Δ(F)·Δ(G) is MECHANISED per term (`pruneF_mix`) and unused. The CK grading is
  called **size**, not grading. GL grafting enters only as the pre-Lie product
  a ◁ b = Σᵢ a ∘ᵢ b.
- *Faà di Bruno and characters*: counting and cost only. *Antipode*: unused (say so).
  "Bialgebra" where correctness is concerned; "Hopf" for the CK/FdB counting layer.
- *(Co)commutativity.* The product of components is commutative when pure, partially
  commutative with effects (trace monoid = the run-ahead criterion). CK Δ and nest δ are not
  cocommutative. The instance split is cocommutative as species; per-instance fill uses the
  labels (Prop B). No current proof assumes commutativity.

**Curry–Howard–Lambek status.**
- Standard: typing, holes (CMTT metavariables), effects (trace monoid).
- Instance sets are *extensional*: invariant under reduction (Thm 1); positional names are not
  (N2).
- Δ is *intensional*. Each term of Δ is a metavariable β-expansion, typed in CMTT.
- Hypersequent precedents: HCP (Kokke–Montesi–Peressotti); Aschieri–Ciabattoni–Genco (Gödel
  logic ↔ parallel λ-calculus).

**Δ, Distribute, Assemble (the triad).**
- Δ(π) = Σ_c Pᶜ ⊗ Rᶜ is the sum of all Distribute instances: Distribute_c selects the c-th term.
- CK's product m is Mix (juxtaposition).
- Assemble (plug = fill) is operadic composition (Cut), the operation dual to Δ: the
  coefficient of a ⊗ b in Δ(π) is the number of ways π arises by composing a into b (0 or 1
  for canonical puncture names). GL grafting is the pre-Lie product Σᵢ a ∘ᵢ b only.
- Assemble ∘ Distribute_c = id is the per-term form (MECHANISED, by predicate and by address).
  Completeness/duality: every factorisation π = Assemble(R, P) arises as some Distribute_c(π),
  up to canonical puncture naming (MECHANISED, `prune_complete`).
- Bialgebra law: Distribute compatible with Mix (MECHANISED per term, `pruneF_mix`).
- Design option for the logic paper: in a calculus with formal sums (DiLL / resource-calculus
  style), Δ itself becomes a derived rule ("nondeterministic distribution"), justified by
  soundness of every pruning.

**Distribute and Assemble: status.**
- Δ is neither a connective nor a rule.
- Assemble is a derived rule (a macro: cuts against holes + H-Mix).
- Distribute is an admissible, invertible proof transformation (cut-expansion, then separation
  into components). Its sequent shadow is a cross-component cut, sound only under HCP's parallel
  reading of "|".
- Distribute is cut-like (non-analytic in proof search); its analytic fragment prunes only at
  existing holes or box boundaries.
- Distribute soundness: (a) for every independent pruning (`IndepPruning`), closed complete
  pieces at punctures active in the trunk's partial result: assemble + resume ≡ sequential up
  to trace equivalence (MECHANISED, `distribute_sound`, `distributeA_sound`); open pieces in
  the general theorem (free variables as holes bounded by the trunk's pending footprint) and
  pure pieces remain targets;
  (b) *safe* prunings (no component blocks) are an efficiency notion (critical path), not
  correctness; (c) conjecture for Thm 6: cuts crossing Distribute-created components need an
  Avron-(Com)-like rule for cut elimination.

---

## 3. Semantics decisions (Lean: `Core/Syntax.lean`, `Core/Eval.lean`)

`eval` is a fuelled big-step interpreter, written independently of the static analysis.

1. **Boxes are suspensions.** `box t` is a value; `letbox` substitutes the suspended code, so
   contents run once per copy, where the copy is used (graded modal / CMTT semantics). Grade 0
   means no copies: weakening fires nothing, in rerun or resume, with no special convention.
2. **`rep b k x t`** binds an index `x` usable in the body; copy i runs `t[x := i]` tagged with
   iteration site (b, i), separately. It evaluates as the tuple of its copies, so it inherits
   the pair rule (running ahead between copies). The "evaluate once, replicate the log" shortcut
   is an optimisation, valid when the body ignores the index (lemma: target).
3. **Binders are node ids** (`number`), not variable names (shadowing would collapse names).
4. **Effect-bounded holes.** `EffCtx` gives each hole name a footprint bound and an
   independence relation on labels. The *pending footprint* of a partial result is the bounds
   of holes in active positions plus every label in stuck or blocked code (a box fires nothing
   where it stands). In `(a, b)`, if `a` stays incomplete, `b`'s events may fire only if each is
   independent of every pending label; otherwise `b` is left unevaluated (blocks). A let-box
   whose scrutinee is stuck stays residual (its body depends on the hole). Without holes
   nothing is pending and evaluation is ordinary.
   **Liveness vs Hazelnut Live.** On effect-free code the running-ahead check never blocks
   (no events fire), so the only place we are less live than Hazel is a let-box with a stuck
   scrutinee: `letbox x = ?u in (1, x)` is left whole, where Hazel binds an indeterminate and
   continues. Fix (next): bind `x` to copies of a neutral `open r` ("the contents of r once it
   is a box"; `open (box w)` runs `w`, once per copy), and continue. Target conservativity
   statement: on effect-free programs evaluation never blocks, and its result is final (a value
   or an indeterminate built from holes and `open`), i.e. it proceeds as far as Hazel's
   evaluate-around-holes. The trace (Mazurkiewicz) criterion still suffices after this
   relaxation: effect labels are constants, and anything depending on a hole's value sits
   inside a stuck subterm, which blocks; the general pomset criterion is needed only once
   effect labels can depend on values.
   *Implemented with an effect condition.* Continuing past a stuck scrutinee binds `x` to copies
   of `open r`, which would duplicate any effect still pending in `r` (a filler `eff A (box c)` for
   `letbox x = ?u in (x, x)` fires A once in a rerun but once per copy if we ran ahead). So we
   continue only when `r`'s footprint is empty, else the let-box stays residual. On effect-free
   programs (no `eff`, empty bounds) this is Hazel's liveness; the conservativity lemma is a
   target.
   *β follows the same rule (found while proving Thm 2a):* a function is applied only to an
   argument with an empty pending footprint. Substituting an argument whose holes may still fire
   would move those effects to the use sites (and duplicate or drop them if the parameter is
   used more or less than once), unlike a rerun, which runs them once at argument time. With
   pure holes β proceeds as in Hazel.
4b. **Functions.** Linear `lam`, unknown-callee `app f a`, and known-callee `beta x s a`
   (`(λx. s) a`). Graded functions are λs over boxes (Granule); `rep` stays the map primitive.
   Linear substitution adds no site (no copy); copies happen only at boxes and `rep`, so a
   boxed argument's instances acquire the callee's internal sites. Consequence (**dichotomy,
   N7**): grades (types) determine instance *counts* compositionally; site-keyed *identities*
   depend on the callee's body. Thm 1's exact static prediction of names therefore assumes known
   callees (`Known`: no `app`); for unknown callees counts remain exact from types (graded T0,
   MECHANISED: `grade_sound`, witness `counts_from_types`), so Thm 4's cost bounds survive. Flow analysis for unknown callees is future work (with no recursion,
   static prediction is computable in principle). Thms 2–3 use runtime names and key transport
   only, never static prediction, so they should hold without the known-callee restriction: to be
   confirmed as they are proved (a `#guard` shows an unknown callee computes the same runtime names).
5. **Recorded fillers.** Nondeterministic fillers (agents) are recorded in a map keyed by site
   key; resume and rerun both read it. A per-instance family `F : Inst → Tm` *is* such a
   recording. All theorems are relative to a fixed recording.
6. **Key transport.** A filler placed at instance `i` has `i`'s sites added to every name inside
   it (`transport`), so holes in fillers are named as a rerun names them (N6 otherwise).
7. **Event order: Mazurkiewicz traces** over the label independence relation (`Core/Trace.lean`).
   Chosen over pomsets because data-flow precedence is already enforced by blocking (a stuck
   let-box never runs its body), so only sibling events can reorder, and for those label
   independence is the exact criterion. Downset = prefix of a linearisation
   (`IsDownset I p l := ∃ s, p ++ s ≡ l`). With total independence ≡ is permutation
   (`TraceEq.of_perm`), so the earlier multiset formulation is the special case.

**Residual forms (fixed so far; T0 must type exactly these).** A partial result is built from
values (`const`, `pair`, `box t`, `lam x t`, holes, `fam`) and:
`letbox b x r u` (indeterminate scrutinee `r` with nonempty footprint); `opn r` (contents of an
indeterminate `r`); `pair ra b` (right component blocked); `app rf ra` / `app rf a` (body or
argument blocked, or indeterminate callee); `beta x s ra` (body blocked). Indeterminate:
holes, `fam`, `opn`, `app`, `beta`, residual `letbox`.

**Hand examples** (A, B, P labels; `u`'s bound {A} unless stated).

- **E1, running ahead vs blocking.** `(?u, eff B 0)`, filler `eff A 1`. If A ⫫ B: the partial run
  fires B and leaves `(?u, 0)`; resume fires A; rerun fires A, B; [B]·[A] ≡ [A, B]. If A, B
  dependent: the partial run blocks, leaving `(?u, eff B 0)` with log []; resume fires A, B,
  equal to the rerun.
- **E2, stuck continuation (N5).** `(letbox x = ?u in eff P x, eff B 0)`, filler `box 0`. The
  let-box is stuck; its pending footprint contains P. If P, B dependent it blocks. Unrestricted
  running ahead fires B before P: partial [B], resume [P], rerun [P, B], not trace-equivalent.
- **E3, uniform vs per-instance.** `letbox x = box ?u in (x, x)`: instances {(0,0)}, {(0,1)}.
  Uniform `eff A 1` fires A twice in both resume and rerun (`#guard`). Per-instance
  F{(0,0)} = `eff A₁`, F{(0,1)} = `eff A₂` fires each once, same in rerun and resume (`#guard`).
  Memoising by hole name fires A once, unlike the rerun (N3 witness, `#guard`).
- **E4, inside `rep`.** `rep[3] i. (?u, eff C i)`: instances {(r,0)}, {(r,1)}, {(r,2)}; C fires three
  times; a family keyed by iteration site gives per-element fillers (LACUNA's
  `par.map(agent)`).
- **E5, nested hole.** E3 with filler `(?v, 1)`: with transport ?v's copies are {(0,0)}, {(0,1)} in
  both resume and rerun (`#guard`); without it both are ∅ (N6).
- **E6, suspended instance.** A result `box(?u)`: the instance is predicted (static set) but
  suspended; neither resume nor rerun fires its filler.

---

## 4. Theorems

**T0, type safety (first among theorems).** Progress and preservation for the graded λ-core
with holes, Hazelnut Live style: well-typed terms evaluate to a value or an indeterminate result
(stuck only on holes); `eval` returns `none` only for lack of fuel. Effect bounds and suspensions
stated within it. Then normalisation (no general recursion, finite `rep` counts): Tait-style
reducibility, or the Taylor/resource route. Under Curry–Howard these are cut elimination for the
single-component fragment.
*Status:* safety MECHANISED for simple box types (grades refine counts, Thm 1, and are not
needed to exclude wrong results); the typing covers exactly the residual forms above (`isRedex`
is false of every result). "Stuck only on holes" holds untyped (`stuck_on_holes`: indeterminate
or pending ⇒ not `Complete`). Normalisation MECHANISED (`normalise`), discharging the
rerun-terminates hypotheses of Thms 2a–3 for typed programs (`resume_plug_typed`,
`diamond_typed`). Graded T0 (grade soundness) MECHANISED separately (`grade_sound`); the graded
and simple systems are not yet connected by an erasure lemma.

**Thm 1, instances.** (a) MECHANISED in invariant form: for closed programs, the static set of
the result (values, suspended and residual code) is contained in that of the source, equal as a
multiset without conditionals. For first-order results this is the original statement (runtime
instances = static I(u)). Lifted to symbolic grades by substitution. *Restated:* stronger
(invariant over residuals), with the added hypothesis `Closed t` (programs are closed; suspended
code could otherwise capture). (b) Equivariance under permutation of iteration indices:
supporting, not a headline.

**Thm 2, effect-correct fill-and-resume (headline).** If fillers respect the hole's bound, every
partial run is a downset of the rerun order, so resume ≡ rerun up to commuting independent
events; site keys match events between the two logs (NOT MECHANISED, 2026-12-07: logs are bare
labels `List Nat`, so TraceEq cannot tell copies apart; needs keyed logs). Uniform fill fires exactly |I(u)| copies
(evaluated instances; suspended ones fire in neither). Elementary in parts; the simulation
invariant is the real work. Criterion and trace layer are in place.
*Hypotheses found while planning:* the fill completes the program (`u` is its only hole;
partial fills are Thm 3), the filler is closed and hole-free (nested holes are Thm 3), and
independence is symmetric. *Hard case:* a let-box that continued with `open ?u` copies
(liveness) must be shown equivalent to running the copies of the filler's box; this needs a
simulation relation (`open e` with `e ⇓ box w` silently ≈ `w`), using eval commuting with
tagging. Available: `TraceEq.comm_blocks` (independent blocks commute) for the running-ahead
case.
*Plan (staged).*
- **Thm 2a** (current hypotheses): fill completes the program, filler closed and hole-free.
  Stated rerun-driven: if the partial run gives `(r, lp)` and the rerun `eval (fill t)` gives
  `(v, lf)`, then resume `eval (fill r)` gives `(v, lr)` with `lp ++ lr ≡ lf`. (Rerun-driven, so
  no typing is needed: without T0 an ill-typed filler can make the rerun fail where resume
  succeeds; T0 then supplies termination.) Two cases, flagged as a restatement:
  - *effectful holes* (bound nonempty): the liveness branch cannot fire (a stuck scrutinee
    containing `?u` has a nonempty footprint), so no simulation relation is needed. This is the
    Hazel open problem.
  - *pure holes* (bound empty): liveness fires; needs the let-box simulation relation
    (`open e`, with `e ⇓ box W` silently, simulates `W`). This is Hazel's own (pure) case.
- **Relax "fill completes the program"** (partial fills: other holes remain, so resume and rerun
  may block at different places): the statement becomes a relation between partial states, and
  leads into Thm 3.
- **Relax "filler hole-free"** (nested holes): `fill (tag p w) = tag p (fill w)` then needs
  transport; key transport is exactly what makes it hold (N6). Also leads into Thm 3.
- **Pruning coassociativity** (the real Δ law) is deferred to Thm 3, with punctures named
  canonically by the site of the pruned subterm, so the puncture renaming disappears.

*Proof plan (2a).* For closed filler `d` with `footAll d ⊆ bound u`, induction on the partial
run, with:
(i) footprint lemma: events of `eval (fill r)` lie in `pend r`, so events fired ahead
(independent of `pend`) commute past them (`TraceEq`); (ii) fill commutes with substitution and
tagging, given transport (`fill (tag p w) = tag p (fill w)` needs `transport`); (iii)
re-evaluating values is silent. The statement mentions no static set and no `Known`.

**Thm 3, strong diamond (headline).** For any state σ and fills F₁, F₂ (uniform or
per-instance, possibly partial, possibly on nested holes, interleaved with resume):
`resume(F₂(resume(F₁ σ))) ≡ resume((F₁ ⊕ F₂) σ) ≡ resume(F₁(resume(F₂ σ)))`, where F₁ ⊕ F₂
transports F₂ along the copies F₁ creates (nest δ; `transport`). Per-instance fillers are lazy
families keyed by site. The one-step diamond fails under duplication: use Tait–Martin-Löf
parallel substitution (uniform fill = parallel substitution; families its indexed form). Transport
lemma first; the non-nested case is only a preliminary lemma.

**Thm 4, cost.** Uniform: 1 generation + |I(u)| executions; per-instance: |I(u)| generations. Call
counts are polynomial in sizes (finite agreement at d + 1 sizes proves identities once a degree
bound d is proved); plan counts are exponential (k^z), so graded FdB identities are identities
of exponential expressions / generating functions, where finite agreement does not apply. The
uniform/per-instance crossover is a cost trade-off only when both are semantically acceptable;
often per-instance is required for correctness.

**Thm 5, recursive completion.** When every filler reintroduces holes, each copied by a
discipline f = Σ aₖhᵏ (a₀ = 1), the plan sum solves the Dyson–Schwinger equation X = B₊(f(X)).
Pruning X: a computed node leaves its c-hole context, the c-th derivative f^(c)(X), giving the
cut formula. Uniform resumption (pending work after k fills depends only on k) holds iff the
size-graded plans span a Hopf subalgebra iff aₖ/aₖ₋₁ = A + B/k (affine slots, Taylor bags,
lists); then P_k = f(X)ᵏ(1−αβX)^−(k−1). [proved] for a single discipline; [checked] 27
disciplines, size ≤ 6. Systems X_i = B_i(F_i(X)) with several hole kinds: under per-worker
grading, closed iff every caller leaves the same per-hole factor h_j for kind j ([proved]
sufficiency; [checked] 14 two-kind systems, size ≤ 5; [conjecture] necessity); total-size
grading is much stricter (5/14 vs 11/14 closed). Branching disciplines give Faà di Bruno
algebras (Foissy), recovering the graded FdB counts. Bags vs lists/affine slots is
interchangeable vs distinguishable copies (Props A/B).

**Thm 6, cut elimination for the graded hypersequent calculus with holes.** Main logic track,
deepest proof (§5). Starting point Kokke–Montesi–Peressotti (HCP), Marshall–Orchard (graded
sessions). Check whether graded HCP exists before claiming novelty.

**Negative results (headline evidence of non-obviousness).** N1–N6 as in the table. N5 witness:
`print A; let x = ?u in print x; print B` (E2).

**Corollaries.** Sessions as traces, |F|!/F! sequentialisations; revision keeps the trunk; the
Lemma 2 residue (2^r + 1)^s − 2^{sr}.

**Normalisation status.** Lemmas 1, 2, 4 hold (Lemma 4 corrected: input preserved plus
residue). A Taylor-expansion route via resource-calculus normalisation. The λ-core evaluator
uses fuel: termination not proved (T0). Hypersequent cut elimination: Thm 6.

**Scope limits.** General recursion (unbounded grades: soundness, not exactness). Edits other
than fills (site keys shift: Grove's territory, and the CYOA replay problem).

---

## 5. Concurrency: two tracks

- **PL track: independent components only (Mix, no communication).** Deadlock freedom is then
  trivial, and cut elimination for this fragment is easy since Cuts never cross components.
- **Logic track: interacting components** (communication for shared footprints) need full
  hypersequent cut elimination (Thm 6).
- Both share the cut-reduction lemmas (1, 2, 4) and "Cut against a hole = fill".
- `Hyper/NOTES.md` is kept aligned so Thm 6 can start without redesign.

---

## 6. Work plan

*Done:* semantics fixes; effect design and traces; Thm 1 (+ symbolic); Thm 2a (effectful,
parallel, per-instance in place); Thm 3 (diamond, states, nested); N1–N8; T0 safety; graded T0
(off the critical path); normalisation; paper restructure (first pass).

*Order from here (2026-12-07, revised):*
1. ~~Paper restructure~~ (done: framework and algebra in full, results as proved, open items
   marked; `paper/paper.md` is the single source of truth).
2. Pure holes via the liveness simulation (full Thm 2a up to ≈, N9; conservativity over Hazel).
3. Per-instance composition / nested families.
4. ~~Normalisation~~ (done).
5. Distribute: ~~soundness for every independent pruning~~ and ~~completeness/duality~~ (done);
   open and pure pieces in the general theorem; a static condition for active punctures; safe
   prunings.
6. Simple effect typing (label sets, not graded).
7. Mix-only hypersequent layer: ~~bialgebra law per term~~ (done), then Mix-only cut
   elimination.
8. Thm 6 with communication ((Com)-like rule expected); optionally Δ as a derived rule with
   sums. Later: Thm 1(b); `Bench/`.

Infrastructure lemmas (Assemble∘Distribute, plug associativity, fill/prune commutation) stay
lemmas, not results; polish them only when a headline proof needs them.

---

## 7. Related work (one line each, with the distinction)

- **Hazel** instance paths: dynamic and positional; ours static and order-invariant (N2).
- **Grove** (POPL 2025): syntactic edits commute (CmRDT); ours fill-and-resume.
- **Blinn et al.** (OOPSLA 2024): LLMs with typed holes; no runtime instance semantics.
- **CYOA**; **LACUNA**: anchors (§1).
- **Taxi/Driver** (PEPM 2026): example propagation; conjecture-level application.
- **Fungi, Nominal Adapton**: programmer-chosen names with typed uniqueness; ours derived
  automatically. Revision overlaps with incremental computation.
- **Granule** (our typing core); **Hughes–Orchard** (static grade-directed hole synthesis; ours
  runtime); **Marshall–Orchard** graded session types (replication with grades).
- **Choudhury et al.** (POPL 2021): usage soundness.
- **dℓPCF; Doré** (ICFP 2025): symbolic grades.
- **Das–Hoffmann–Pfenning**: resource-aware session types.
- **Tsukada–Asada–Ong; Olimpieri–Vaux**: rigid species, Taylor (cite, don't claim).
- **Lemay–Vienney** (graded DiLL); **Katsumata** (graded exponential comonads).
- **Kock–Weber; Gálvez–Kock–Tonks** (FdB for operads); **Cockett–Seely**.
- **Bergbauer–Kreimer** (hep-th/0506190, Thm 3: Δ(cₙ) = Σ Pₖⁿ ⊗ cₖ): the uniform-resumption form
  is theirs.
- **Foissy 2008** (Dyson–Schwinger equations: classification of single equations giving Hopf
  subalgebras; closed form of P_k for α = 1); **Foissy 2010** (systems, total grading);
  **Foissy 2020** (multigraded systems; the sufficiency shape, his Thm 27, is his; read before
  claiming the per-worker criterion). Ours: the derivative cut formula, the operational equivalence
  (uniform resumption ⇔ Hopf subalgebra), the per-worker criterion.
- **BHZ**; **Schmitt**-style poset/incidence Hopf algebras (downset coproduct; CK as its
  restriction to trees; confirm the reference).
- **Pratt** (pomsets); **Mazurkiewicz** traces (our event-order equivalence).
- **HCP, HCP⁻** (Kokke–Montesi–Peressotti).
- **LLMCompiler, LLM-Tool Compiler**: empirical parallel/fused calls, no correctness conditions.
- **λA, Concordat**: agent calculi.
- **Effect systems with holes** (Koka, algebraic effects): check before claiming novelty for
  effect-bounded holes.

---

## 8. Evaluation (later, `Bench/`)

No speedup claim for CPU-bound pure evaluation. Speedup arises when filling dominates:
sequential completion costs the sum of fill latencies, concurrent completion the critical path.
Metrics: simulated latency via a mock oracle; filler calls; duplicated or missing effects;
re-executed steps; static vs observed counts. Baselines: full rerun; sequential first-hole;
Hazel-style uniform resume; LACUNA-style per-evaluation calls.
