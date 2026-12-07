# Graded Holes: Effect-Correct, Concurrent Completion of Partial Programs

Dec 7, 2026 · @Botkin Proton

This document is the single source of truth for the project's claims. Status labels:
**MECHANISED** (Lean 4, no `sorry`, standard axioms only), **proved** (on paper), **checked**
(tested or exhaustively enumerated), **target**, **conjecture**. Every MECHANISED claim names
its Lean theorem; §10 maps names to files. Open items are marked where they arise and collected
in §9.

## Abstract

Programs are increasingly completed while they run: holes are filled by people, synthesisers
or AI agents, incrementally and in parallel, and the partial run is resumed rather than
restarted. Live programming with typed holes (Hazelnut Live) proves that resuming after a fill
agrees with rerunning, for pure code and for fills that give every copy of a hole the same
filler. We extend fill-and-resume to effects, to per-copy fillers and to concurrent, nested
fills. The framework has three layers. A *dynamic* layer names each runtime copy of a hole by
the set of duplication sites it passed through, bounds each hole's effects, and lets
evaluation run ahead of an unfilled hole only across independent effects. An optional *static*
layer predicts the copies from copy counts. A *logic* layer reads concurrent completion in a
hypersequent calculus, where pruning a derivation distributes it across components and filling
assembles it back. We prove in Lean 4: type safety and normalisation of the core calculus with
holes; effect-correct fill-and-resume (resume reaches the rerun's value with a trace-equivalent
log) for uniform, parallel and per-instance fills; order-independence of fills, including
nested fills; static prediction of instance names; and grade soundness through unknown callees.
Nine mechanised negative results show where the obvious designs fail.

## 1. Introduction

**Problem.** A partial program is run before it is finished. Its holes are filled later,
possibly concurrently, possibly by fillers that themselves contain holes, and the run is
resumed. The resumed run should behave like a rerun of the completed program. Three features
make this hard.

- *Effects.* A filler may print, call an API or consume a one-time resource. Resuming must fire
  what a rerun fires, in an order a rerun could produce.
- *Copies.* Evaluation duplicates code: a hole under a box used twice has two runtime
  instances. Uniform filling gives every instance the same filler; an agent applied per list
  element needs a different filler per instance, and so a stable name for each instance.
- *Concurrency.* Fills arrive in any order, and a filler may contain new holes.

Hazelnut Live (Omar et al., POPL 2019) proves resume equals rerun for pure code with uniform
fills by name and leaves effects to future work. Agent calculi such as LACUNA treat agent calls
as runtime holes but give copies no identity and no resume semantics. The CYOA calculus
(Petricek–Verter–Fromm) lists sequentialisation of completion and revisiting earlier choices as
open limitations.

**Contributions**, by layer (§2).

- *Dynamic layer.*
  1. A calculus with boxes, iteration, effects, first-class functions and effect-bounded holes,
     evaluated around holes with a running-ahead discipline (§2.4).
  2. Type safety and normalisation for it (§4.1, MECHANISED).
  3. Effect-correct fill-and-resume, Thm 2a (§4.2, MECHANISED): uniform, parallel and
     per-instance fills, with effectful holes.
  4. Order-independence of fills, Thm 3 (§4.3, MECHANISED): a diamond for complete fills and
     observational equivalence of partial states for partial and nested fills.
- *Static layer.* Static instance prediction, Thm 1 (§5, MECHANISED), and grade soundness
  through unknown callees (§5.3, MECHANISED; optional).
- *Logic layer.* A hypersequent reading in which pruning (Δ), Mix and grafting form a triad
  (§3.2, §6); the pruning identities are MECHANISED as infrastructure; soundness of
  distribution and Mix-only cut elimination are targets.
- *Negative results* N1–N9 (MECHANISED, kernel-checked `decide`): naive counting, positional
  names, memoised resume, unrestricted running ahead, fills without transport, positional
  per-instance keys, and syntactic equality for pure holes all fail.

## 2. Framework

### 2.1 Three layers

- **Dynamic** (no grades needed). Instance identities, key transport, effect bounds,
  fill-and-resume (Thm 2a), order-independence (Thm 3), N1–N9. These use runtime names only.
- **Static** (optional). Copy counts predict instances and costs (Thm 1, Thm 4, N7), computed
  syntactically. Graded types are the static layer's modular form for unknown callees.
- **Logic.** An HCP-based hypersequent calculus (Kokke–Montesi–Peressotti) with Distribute and
  Assemble; cut elimination modulo holes (Thm 6).

Hosts are Hazel, CYOA-style completion sessions and LACUNA-style agents. Graded languages
(Granule) are natural hosts for the static layer, not the target. There is one grade, the copy
count (ℕ, or polynomials in size variables); products with other semirings (for example a
security level per instance) are an extension.

### 2.2 What is necessary

The set-level duplication structure is necessary: instance sets with identities and their
split and nest laws (§3.1). Grades are its numeric shadow and are optional. The evidence is
that four of the negative results have the right *counts* and the wrong *identities*: N2
(positional names change with evaluation order), N6 (fills without transport misname nested
holes), N7 (two callees of the same type name copies differently), N8 (positional keys send
per-instance fillers to the wrong copies).

### 2.3 Instance names

A site is (node id, index): for a let-box binder the index is the occurrence of the bound
variable, for `rep` the iteration. Binders carry node ids assigned by a numbering pass, so names
survive shadowing. An instance name is a finite *set* of sites (`Inst := Finset Site`).
Substituting bound code at occurrence j of binder b adds site (b, j) to every hole inside it
(`tag`); a filler placed at instance i has i's sites added to every name inside it
(`transport`). Because names are sets, the order in which a copy meets its sites does not
matter.

### 2.4 The calculus

**Syntax.** `const k`, `var x`, `pair a b`, `box t` (a suspension), `letbox b x = t in u`,
`ite c t u`, `hole u i`, `fam u i` (per-instance placeholder), `eff k t` (fire k, continue),
`rep b k x t` (k copies of t with index x), `lam x t`, `app f a` (unknown callee),
`beta x s a` (known callee `(λx.s) a`), `opn t` (the contents of t once it is a box).

**Evaluation.** `eval E n t` is a fuelled big-step evaluator returning a partial result and the
log of fired effects. `E` gives each hole name a footprint bound and an independence relation
on effect labels.

- *Boxes are suspensions:* `letbox` substitutes the suspended code, which runs once per copy,
  where the copy is used. Grade 0 fires nothing.
- *Running ahead:* in `(a, b)`, if `a`'s result has pending footprint f, `b`'s events are kept
  only if each is independent of all of f; otherwise `b` is left unevaluated. The same rule
  governs `app`.
- *Liveness:* a let-box whose scrutinee is indeterminate continues with copies of `opn r` when
  nothing in `r` can fire (Hazel's behaviour on pure holes); otherwise it stays residual, since
  continuing would duplicate pending effects.
- *β:* a function is applied only to an argument with an empty pending footprint.
- *rep* evaluates the tuple of its copies; a placeholder `fam u i` runs a family's filler
  `Φ u i`, transported to i, when reached, or stays inert.

**Residual forms.** Partial results are built from values (`const`, `pair`, `box t`, `lam`,
holes, placeholders) and the residuals `letbox b x r u`, `opn r`, `pair ra b`, `app rf ra`,
`app rf a`, `beta x s ra`.

**Event order.** Logs are compared as Mazurkiewicz traces over the independence relation
(`TraceEq`): equal up to swapping adjacent independent events. A partial log is consistent with
a rerun when it is a prefix of a linearisation of the rerun's trace (a downset). With total
independence, trace equivalence is permutation.

### 2.5 Examples

Labels A, B, P are effects; `?u` has bound {A} unless stated.

- **Running ahead vs blocking.** `(?u, eff B 0)`, filler `eff A 1`. If A and B are independent,
  the partial run fires B and leaves `(?u, 0)`; resume fires A; the rerun fires A, B; and
  [B]·[A] ≡ [A, B]. If they are dependent, the partial run blocks and resume fires A, B.
- **Blocking is needed (N5).** `(letbox x = ?u in eff P x, eff B 0)`: running ahead past the
  stuck let-box fires B before P, the rerun P before B; with P, B dependent no reordering of
  independent events reconciles them.
- **Uniform vs per-instance.** `letbox x = box ?u in (x, x)` has instances {(0,0)}, {(0,1)}. A
  uniform filler `eff A 1` fires A twice in resume and rerun alike; memoising the filler by hole
  name fires it once (N3); a family with `eff A₁` at {(0,0)} and `eff A₂` at {(0,1)} fires each
  once.
- **Nested holes need transport (N6).** Filler `(?v, 1)`: with transport `?v`'s copies are named
  {(0,0)}, {(0,1)} in resume and rerun; without it both are ∅.

## 3. Algebra

The vocabulary is fixed here. "Bialgebra" is used where correctness is concerned, "Hopf" for
the Connes–Kreimer (CK) and Faà di Bruno counting layer.

### 3.1 Instance side: a double bialgebra

Two operations act on instance sets.

- **Split** (additive; contraction, r = r₁ + r₂): the copies of a hole divide between
  subterms. Disjoint splits commute.
- **Nest δ** (multiplicative; promotion, r · s): copies inside a box are copied again at each
  of the box's sites (`cross`). Nest is associative (`cross_cross`, MECHANISED).

Their cointeraction is the distributive law: nest distributes over split (`cross_join`,
MECHANISED). Both laws are load-bearing for Thm 1 and for transport. For ℕ grades the Hopf
grading is the modality grade (!ₙA = Symⁿ A, cf. Lemay–Vienney), and Thm 1 reads: *a hole's
instance structure is homogeneous of degree equal to its grade, and evaluation preserves it*
(§5).

### 3.2 Program side: the Δ / Mix / grafting triad

- **Δ (pruning).** For a derivation π, Δ(π) = Σ_c Pᶜ ⊗ Rᶜ sums over the admissible prunings
  c (antichains of subterms): Pᶜ is the pruned forest of pieces, Rᶜ the trunk with punctures.
  Distribute_c selects the c-th term: it sends the pieces out as components.
- **Mix (product).** CK's product m is juxtaposition: Mix of independent components.
- **Grafting (Assemble).** Assemble plugs pieces into punctures (`plug`, the same operation as
  fill). It is the operation dual to Δ on the Grossman–Larson (insertion) side: the coefficient
  of a ⊗ b in Δ(π) counts the ways π arises by grafting a into b.

Status of the laws:

| Law | Status |
|---|---|
| Assemble ∘ Distribute_c = id (per-term form) | MECHANISED (`plug_prune`, `assemble_distribute`) |
| Assemble is associative (GL dual of coassociativity) | MECHANISED (`plug_plug`) |
| Fill commutes with pruning | MECHANISED (`fill_assemble`) |
| Completeness/duality: every factorisation π = Assemble(R, P) arises as some Distribute_c(π), up to canonical puncture naming | target |
| Bialgebra law: Distribute compatible with Mix, Δ(F·G) = Δ(F)·Δ(G) | target (key step of Mix-only cut elimination) |
| Pruning-side coassociativity | deferred |

These identities are substitution facts and are presented as lemmas, not results. Associativity
of `plug` is the one that carries weight: it turns Thm 2a into the composition lemma behind
Thm 3. Δ is *intensional*: it is defined on derivations before quotienting by reduction, and
Lemma 4 (§6) says how it transforms under a reduction step. The CK grading is called **size**.
Faà di Bruno and characters are used for counting and cost only. The antipode is not used.

### 3.3 Commutativity

The product of components is commutative for pure components and partially commutative with
effects: independent components commute, and the independence relation is exactly the
running-ahead criterion, so the relevant structure is the trace monoid of §2.4. CK's Δ (trunk
≠ pieces) and nest δ (outer ≠ inner) are not cocommutative. The instance split is cocommutative
as a species (interchangeable copies); per-instance fill uses the labels (Prop. B, §6). No
current proof assumes commutativity: fill and pruning use ordered lists, pieces go into distinct
punctures, and Thms 2–3 compare logs up to trace equivalence.

### 3.4 Curry–Howard–Lambek status

- Standard: the typing, holes as CMTT metavariables, effects as a trace monoid.
- Instance sets are *extensional*: invariant under reduction (Thm 1). Positional names are not
  (N2).
- Δ is *intensional*. Each term of Δ is a metavariable β-expansion, typed in CMTT.
- Hypersequent precedents: HCP (Kokke–Montesi–Peressotti); Aschieri–Ciabattoni–Genco (Gödel
  logic and a parallel λ-calculus).

### 3.5 Distribute and Assemble in the logic

Δ is neither a connective nor a rule. In the current sum-free calculus, each Distribute_c is
an admissible, invertible proof transformation (cut-expansion, then separation into
components). Its sequent shadow is a cross-component cut, sound only under HCP's parallel
reading of "|" (not Avron's disjunctive one). Assemble is a derived rule: cuts against holes
followed by H-Mix. Distribute is cut-like, so non-analytic in proof search; its analytic
fragment prunes only at existing holes or box boundaries. *Design option for the logic paper:*
in a calculus with formal sums (differential linear logic or the resource calculus), Δ itself
becomes a derived rule ("nondeterministic distribution"), justified by soundness of every
pruning. Terminology: "prune" and "pruning" for Δ, never "split", which is a standard
hypersequent rule.

## 4. Dynamic layer: results

### 4.1 Type safety and normalisation (T0, MECHANISED)

Simple types `base`, `A × B`, `□A`, `A → B`; a hole context Δ types each hole name; holes and
placeholders have their hole's type. The substitution lemma holds for any per-occurrence site
tagging (`HasType.substG`).

- **Preservation** (`preservation`): for every partial result, not only values, and with a
  family whose fillers have their holes' types.
- **Canonical forms** (`canonical_box`, `canonical_arr`): a closed result of box type is a box or
  indeterminate; of arrow type, a λ or indeterminate.
- **Progress modulo fuel** (`no_wrong`): every failure of a closed well-typed term bottoms out
  at fuel 0; none comes from an unbound variable, a let-box or `open` of a non-box, or applying
  a non-function.
- **Stuck only on holes** (`stuck_on_holes`, untyped): an indeterminate result, or one with
  pending effects, contains a hole or an unfilled placeholder.
- **Normalisation** (`normalise`): every closed well-typed term evaluates with enough fuel.
  Tait reducibility, with closing substitutions given as sequences of single site-tagged
  substitutions. Two lemmas carry it: results re-evaluate to themselves with the empty log
  (`eval_idem`), and evaluation is equivariant under adding a site to every name (`eval_tag`,
  which holds because names are sets).

Consequence: Thms 2a and 3 are stated rerun-driven (they assume the rerun returns); for typed
programs and fillers that hypothesis is discharged (`resume_plug_typed`, `diamond_typed`).

### 4.2 Effect-correct fill-and-resume (Thm 2a, MECHANISED)

**Theorem** (`resume_effectful`). Let `?u` be the only hole of t, with nonempty bound, and let
the filler d be closed, hole-free and within u's bound. If the partial run gives
`eval t = (r, lp)` and the rerun gives `eval (fill u d t) = (v, lf)`, then resuming gives
`eval (fill u d r) = (v, lr)` with `lp ++ lr ≡ lf`.

*Proof idea.* Induction on the partial run. Events of the resumed part lie in the pending
footprint of the partial result, so events fired ahead (independent of that footprint) commute
past them (`TraceEq.comm_blocks`). Fill commutes with substitution and tagging given transport.
With a nonempty bound, the liveness branch cannot fire on a scrutinee containing the hole, so no
simulation relation is needed: this is the effectful case Hazelnut Live leaves open.

- **Parallel fills** (`resume_plug`): the same for any good fill G completing the program
  (fillers closed, hole-free, within their holes' bounds).
- **Per-instance fills** (`resume_family`): each copy of `?u` runs its own filler F(i), keyed by
  its instance name. The reference is an ordinary rerun in which each copy runs F at its
  instance when reached; resume from the partial run agrees with it. "Defer, run, then force the
  family" is not the reference: it reorders effects unless an independence hypothesis holds.
- **Pure holes** (target). With an empty bound, liveness and β proceed past the hole, leaving
  filler code under a suspension where the rerun has its value. Syntactic equality fails
  (N9: `letbox x = ?u in box x` filled with `box 5` resumes to `box (opn (box 5))`, reruns to
  `box 5`; N9b: `(λx. box x) ?u` filled with `(λy.y) 5` resumes to `box ((λy.y) 5)`, reruns to
  `box 5`). The theorem, and conservativity over Hazelnut Live, are stated up to a simulation
  ≈ that relates closed code evaluating silently to its value.

Negative results: **N3** (memoised resume fires an effectful filler once, a rerun once per
instance), **N5** (unrestricted running ahead reorders dependent effects), **N6** (fill without
transport misnames nested holes), **N8** (positional per-instance keys reach the wrong copies),
**N9** (pure holes need ≈).

### 4.3 Order-independence of fills (Thm 3, MECHANISED)

A partial state (r, lp) is a *correct partial run* of t (`ResumeOK`) when every good fill that
completes t can be resumed from r to the rerun's value with a trace-equivalent log.

- **Composition** (`resumeOK_fill`, `resumeOK_fill_nested`): resuming after a partial fill is a
  correct partial run of the filled program, also when the fillers contain holes. Two
  applications of Thm 2a, glued by associativity of fill (`plug_plug`).
- **Diamond** (`diamond`): for disjoint fills that together complete the program, both orders
  reach the rerun's value with logs trace-equivalent to the rerun's.
- **States** (`ObsEq`, `fill_fill_obsEq`, `diamond_state`): two partial states are
  observationally equivalent when every good completing fill resumes both to the same value
  with trace-equivalent total logs. Filling F₁ then F₂ is equivalent to filling the combined
  fill at once (F₂ transported into F₁'s fillers, so it may fill holes F₁ introduced);
  independent fills give equivalent states in both orders. No completeness is assumed.
- **Typed form** (`diamond_typed`): for typed programs and fillers all five runs exist.
- Open: per-instance fills with nested fillers and their composition; the strong form
  interleaving per-instance fills with resume.

## 5. Static layer: results (optional)

### 5.1 Static instances (Thm 1, MECHANISED)

The static instance set is defined on all terms: a let-box nests the instances of its bound
code along the copy chains of its variable; `rep` along its iterations; a conditional takes both
branches. Copy chains account for nesting: an occurrence inside the bound code of an inner
let-box is copied again at each of that binder's sites (N1 shows occurrence counting misses
this).

- **Soundness** (`instance_sound`): for closed programs with known callees, every name in the
  static set of the result is in the static set of the source.
- **Exactness** (`instance_exact`): without conditionals the two are equal as multisets.
- **First-order form** (`instance_sound_flat`, `instance_exact_flat`): for a first-order result,
  runtime instances are contained in (equal, without conditionals) the static set of the
  source.
- **Symbolic** (`instance_count_symbolic`): with iteration counts as size variables, the number
  of instances is a polynomial in the sizes, correct at every size assignment.

In the language of §3.1: the instance structure is homogeneous of degree equal to the grade,
and evaluation preserves it. Negative results: **N1** (occurrence counting is unsound),
**N2** (positional names are not order-invariant), **N4** (with conditionals the static set
strictly over-approximates), **N7** (same grade, different names: exact name prediction needs
the callee; counts need only its type).

### 5.2 Cost (Thm 4, checked)

Uniform fill costs one generation and |I(u)| executions; per-instance fill |I(u)| generations.
Checked on examples; re-proof under the current semantics is open.

### 5.3 Graded types and grade soundness (MECHANISED; optional)

Graded types `□_q A` (a suspension opened q times) and `A →_r B` (argument used r times). The
judgement records the exact usage of every variable and the *hole grade*: the number of
instances of a fixed hole the term accounts for. Because boxes are suspensions, grades are paid
where a box is opened and where an argument is passed, not at box introduction.

| Construct | usage | hole grade |
|---|---|---|
| `box t : □_q A` | γ_t | c_t |
| `letbox x = t in s`, t : □_q A, γ_s(x) = q | q·γ_t + γ_s∖x | q·c_t + c_s |
| `app f a`, f : A →_r B | γ_f + r·γ_a | c_f + r·c_a |
| `lam x t : A →_r B`, γ_t(x) = r | γ_t∖x | c_t |
| `rep b k x t` | k·(γ_t∖x) | k·c_t |
| `ite c t s` | γ_t + γ_s | c_t + c_s |

- **Graded substitution** (`GHasType.substG`) and **graded preservation** (`graded_result`): the
  hole grade never grows under evaluation, and is preserved exactly without conditionals.
- **Agreement with Thm 1** (`GHasType.static`): on callee-known code the hole grade is the size
  of the static instance set.
- **Grade soundness** (`grade_sound`): for a first-order result, runtime instances ≤ typing
  grade, with equality without conditionals; unknown callees allowed.
- **Witness** (`counts_from_types`): `(λx. letbox y = x in (y, y)) (box ?u)` with the callee
  unknown has static count 1, typing grade 2, runtime count 2.

The graded and simple systems are not yet connected by an erasure lemma (open).

## 6. Logic layer

Holes are postponed Cuts. Fill introduces a Cut late; resume continues cut elimination.
Thms 2–3 are confluence of cut elimination under late-introduced Cuts with effects and
duplication; T0 is cut elimination for the single-component fragment. The base is HCP with the
parallel reading of "|" and H-Mix; exponentials as in HCP, grades optional.

**Mix-only track (PL).** Components are independent: no communication. Deadlock freedom is
immediate and Cuts never cross components.

| Item | Status |
|---|---|
| Distribute soundness for every pruning: a piece's free variables become holes bounded by the trunk's pending footprint, components run under the running-ahead discipline, Assemble = fill + resume, ≡ sequential up to trace equivalence | target (expected from Thms 2a/3) |
| Safe prunings: no component blocks. An efficiency (critical-path) notion, not correctness | target; groundwork MECHANISED (`Hyper/MixLemmas.lean`: active positions, continuation lemmas, ownership of labels) |
| Completeness/duality: Δ enumerates exactly the Assemble factorisations | target |
| Bialgebra law: Distribute compatible with Mix | target |
| Mix-only cut elimination, via T0 normalisation | target |

**Communication track (logic).** Thm 6, cut elimination with communication. Conjecture: cuts
crossing Distribute-created components need an Avron-(Com)-like rule.

**Earlier programme results.** These came from the Hopf-algebraic account of distributing graded
derivations; none is mechanised.

| Result | Statement | Status |
|---|---|---|
| Prop. D | without grades, copying an input breaks the input coaction (degree argument) | proved |
| Lemma 1 | graded box against contraction: Δ(a·b) = Δ(a)Δ(b) in k[x] (Vandermonde) | proved for the grade algebra; tree-level lifting open |
| Lemma 2 | box against box realises nest; flat vs uniform plans related by cointeraction | proved for the grade algebra; tree-level lifting open |
| Lemma 3 | weakening against box: grade 0 is the counit | proved |
| Lemmas 4–5 | linear steps and permutations preserve inputs but not all prunings (principal ⊗: 2q + q² vs q) | proved by example |
| Prop. A | divided powers ≅ monomials over ℚ (interchangeable vs distinguishable uses) | proved |
| Prop. B | forgetting labels is a Hopf morphism with no section over ℤ | stated (standard); symmetry-breaking cost conjectured |
| Prop. C | caching a delegated result is sound exactly for group-like outputs | proof sketch; leakage checked on tiny groups |
| Prop. E | conservation and locality of external rules via component relations | proof sketch |
| Resource filters | edge-local restrictions on Δ keep coassociativity; budget cutoffs and depth-dependent rules break it | checked on 90 random coloured forests |
| Graded Faà di Bruno | nested graded holes: plan polynomial f(g(h)) with grades as exponents | checked for (n₁, n₂) = (2,3), (3,2), (2,2) |
| Schedule identities | strict/weak order polynomials under Δ, δ and reciprocity | checked on all 242 labelled posets with ≤ 4 elements |
| Main conjecture | graded input preservation and cointeraction under cut elimination | conjecture |

## 7. Hypotheses that remain

Closed programs; family fillers closed and of the hole's type; fillers within their hole's bound
(to be discharged by simple effect typing); symmetric independence for the state-level results;
known callees for exact name prediction (counts need only types); effectful holes for Thm 2a
(pure holes: target, up to ≈).

## 8. Out of scope

General recursion (grades would become bounds, not exact counts); edits other than fills (site
keys shift: Grove's territory and the CYOA replay problem).

## 9. Open items

| Item | Status |
|---|---|
| Pure holes: Thm 2a up to ≈; conservativity over Hazelnut Live | target |
| Per-instance fills with nested fillers, and their composition | target |
| Strong Thm 3 (per-instance, interleaved with resume) | target |
| Distribute soundness; safe prunings; completeness/duality | target |
| Simple effect typing (label sets), discharging "filler within bound" | target |
| Mix-only layer: bialgebra law, then cut elimination | target |
| Thm 6 with communication | target |
| Thm 1(b): equivariance under permuting iteration indices | target |
| Graded ↔ simple erasure | target |
| Thm 4 cost under the current semantics | checked; re-proof open |

## 10. Mechanisation

Lean 4 with Mathlib; about 8,800 lines in 42 files, no `sorry`. `#print axioms` on the
headline theorems reports only `propext`, `Quot.sound` and (via Mathlib's `Finset`)
`Classical.choice`. The negative results are concrete witnesses checked by kernel `decide`, not
`native_decide`.

| Area | Files (`Hopfkin/`) | Main names |
|---|---|---|
| Syntax, evaluator | `Core/Syntax`, `Core/Eval` | `evalG`, `eval` |
| Type safety | `Core/Types`, `Core/TypeSafety`, `Core/Progress` | `preservation`, `no_wrong`, `stuck_on_holes` |
| Normalisation | `Core/Idem`, `Core/Equivariance`, `Core/Close`, `Core/Reducible`, `Core/Normalise`, `Core/TypedRuns` | `normalise`, `resume_plug_typed`, `diamond_typed` |
| Thm 2a | `Core/ResumeLemmas`, `Core/EvalFacts`, `Core/ResumeThm`, `Core/Plug*`, `Core/EvalGFacts`, `Core/PerInstance*` | `resume_effectful`, `resume_plug`, `resume_family` |
| Thm 3 | `Core/PlugDiamond`, `Core/Nested`, `Core/ObsEq` | `diamond`, `fill_fill_obsEq`, `diamond_state` |
| Thm 1 | `Core/Instances*`, `Core/SubstLemmas`, `Core/Symbolic*` | `instance_sound`, `instance_exact`, `cross_cross`, `cross_join` |
| Graded types | `Core/Graded`, `Core/GradedSubst`, `Core/GradedThm` | `graded_result`, `grade_sound`, `counts_from_types` |
| Traces | `Core/Trace` | `TraceEq`, `comm_blocks` |
| Negative results | `Core/NegativeThm`, `Core/NegativeEff`, `Core/NegativeFam`, `Core/NegativePure` | N1–N9 |
| Pruning, Mix groundwork | `Hyper/Prune`, `Hyper/MixLemmas` | `plug_prune`, `assemble_distribute`, `fill_assemble`, `own_plugV` |

## 11. Related work

- **Hazelnut Live** (Omar et al., POPL 2019): fill-and-resume for pure code, uniform fill by
  name, positional instance paths. Ours: effects, per-instance fills, order-invariant set names.
- **Grove** (POPL 2025): syntactic edits commute; ours: fills commute with evaluation.
- **Blinn et al.** (OOPSLA 2024): LLMs with typed holes, no runtime instance semantics.
- **LACUNA**; **CYOA** (Petricek–Verter–Fromm): agent calls as holes; completion sessions.
- **CMTT** (Nanevski–Pfenning–Pientka): holes as metavariables.
- **Granule** (Orchard–Liepelt–Eades, ICFP 2019): a host for the static layer.
  **Hughes–Orchard**: static grade-directed hole synthesis. **Marshall–Orchard**: graded
  session types. **Choudhury et al.** (POPL 2021): usage soundness.
- **dℓPCF; Doré** (ICFP 2025): symbolic grades.
- **Fungi, Nominal Adapton**: programmer-chosen names with typed uniqueness; ours derived.
- **Mazurkiewicz traces; Pratt's pomsets**; **Cartier–Foata, Duchamp–Krob** (trace monoids).
- **HCP, HCP⁻** (Kokke–Montesi–Peressotti); **Avron** (hypersequents; (Com));
  **Aschieri–Ciabattoni–Genco**; **Ciabattoni–Galatos–Terui** (analytic rules);
  **Ciabattoni–Lang–Ramanayake** (bounded analyticity).
- **Connes–Kreimer; Bruned–Hairer–Zambotti; Calaque–Ebrahimi-Fard–Manchon; Kock–Weber;
  Gálvez–Kock–Tonks; Foissy; Lemay–Vienney**: the algebra of §3 and §6.
- **Ehrhard–Regnier** (differential linear logic, Taylor expansion); **Tsukada–Asada–Ong;
  Olimpieri–Vaux** (rigid species; cited, not claimed).
- **Effect systems** (Koka, algebraic effects): to be checked before any novelty claim for
  effect-bounded holes.

## 12. Next steps

1. Pure holes via the liveness simulation (Thm 2a up to ≈; conservativity over Hazelnut Live).
2. Per-instance composition and nested families.
3. Distribute: soundness for all prunings, safe prunings, the completeness/duality lemma.
4. Simple effect typing (label sets).
5. Mix-only layer: Distribute compatible with Mix (the bialgebra law), then Mix-only cut
   elimination.
6. Thm 6 with communication ((Com)-like rule expected); optionally Δ as a derived rule with
   sums.
7. Evaluation (`Bench/`): simulated latency with a mock oracle; filler calls; duplicated or
   missing effects; static vs observed counts; baselines full rerun, sequential first-hole,
   Hazel-style uniform resume, per-evaluation agent calls.
