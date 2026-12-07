# Graded Holes: Effect-Correct, Concurrent Completion of Partial Programs

Dec 7, 2026 · @Botkin Proton

Status labels used throughout: **MECHANISED** (Lean 4, no `sorry`, standard axioms only),
**proved** (on paper), **checked** (tested or exhaustively enumerated), **target**,
**conjecture**. Every MECHANISED claim names its Lean theorem; §11 maps names to files.

## Abstract

Programs are increasingly completed while they run: holes are filled by people, synthesisers
or AI agents, incrementally and in parallel, and the partial run is resumed rather than
restarted. Live programming with typed holes (Hazelnut Live) proves that resuming after a fill
agrees with rerunning, for pure code and for fills that give every copy of a hole the same
filler. We extend fill-and-resume to effects, to per-copy fillers and to concurrent, nested
fills. Holes carry an effect bound; evaluation runs ahead of an unfilled hole only across
effects independent of that bound; runtime copies of a hole are named by the set of
duplication sites they passed through. We prove, in Lean 4: type safety and normalisation for
the core calculus with holes; grade soundness (the typing grade of a hole counts its runtime
copies, also through unknown callees); static prediction of instance names; effect-correct
fill-and-resume (resume reaches the rerun's value with a trace-equivalent log) for uniform,
parallel and per-instance fills; and order-independence of fills, as a diamond and as
observational equivalence of partial states, with nested fills. Eight mechanised negative
results show where the obvious designs fail.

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
fills by name, and leaves effects to future work. Agent calculi such as LACUNA treat agent calls
as runtime holes but give copies no identity and no resume semantics; the CYOA calculus
(Petricek–Verter–Fromm) lists sequentialisation of completion and revisiting earlier choices as
open limitations.

**Approach.** (i) A hole's runtime copies are named by the *set* of duplication sites (binder
node and occurrence, or iteration) they passed through; names are evaluation-order invariant
because sets ignore order. (ii) Each hole has an *effect bound*; a partial run may run ahead of
incomplete work only across events independent of its pending footprint, and otherwise blocks.
(iii) Fills transport a filler's inner hole names along the instance it lands in.

**Three layers.** The *dynamic* layer (instance identities, key transport, effect bounds,
fill-and-resume, order-independence, N1–N8) uses runtime names only and needs no grades. The
*static* layer (optional) predicts instance counts and costs from copy counts; graded types
are its modular form for unknown callees. The *logic* layer is an HCP-based hypersequent
calculus with Distribute/Assemble (§10). What is necessary is the set-level duplication
structure: N2, N6, N7 and N8 all have the right counts and the wrong identities.

**Contributions.**

1. A calculus with graded boxes, iteration, effects, first-class functions and effect-bounded
   holes, with a fuelled evaluator around holes (§3).
2. **Type safety and normalisation** (§4, MECHANISED): preservation for every partial result,
   progress modulo fuel, results stuck only on holes, and termination of well-typed programs.
3. **Grade soundness** (§4.3, MECHANISED; static layer, optional): with grades in the types, the typing grade of a hole
   bounds its runtime instances (equals it without conditionals), including through unknown
   callees, where the syntactic static analysis undercounts.
4. **Static instance prediction** (§5, MECHANISED, Thm 1): the static instance set is invariant
   under evaluation; exact as a multiset without conditionals.
5. **Effect-correct fill-and-resume** (§6, MECHANISED, Thm 2a): resuming a partial run after a
   fill reaches the rerun's value with a log trace-equivalent to the rerun's, for uniform,
   parallel and per-instance fills.
6. **Order-independence of fills** (§7, MECHANISED, Thm 3): a diamond for complete fills, and
   observational equivalence of partial states for partial and nested fills.
7. **Negative results** N1–N8 (MECHANISED, by kernel-checked `decide`): naive counting,
   positional names, memoised resume, unrestricted running ahead, fills without transport and
   positional per-instance keys all fail.

## 2. Overview by example

Labels A, B, P are effects; `?u` has bound {A} unless stated.

- **Running ahead vs blocking.** `(?u, eff B 0)`, filler `eff A 1`. If A and B are independent
  the partial run fires B and leaves `(?u, 0)`; resume fires A; the rerun fires A, B; and
  [B]·[A] ≡ [A, B]. If they are dependent the partial run blocks, and resume fires A, B.
- **Why blocking is needed (N5).** `(letbox x = ?u in eff P x, eff B 0)`. Running ahead past
  the stuck let-box fires B before P; the rerun fires P before B; with P, B dependent no
  reordering of independent events reconciles them. Under the effect bound the run blocks.
- **Uniform vs per-instance.** `letbox x = box ?u in (x, x)` has instances {(0,0)} and {(0,1)}.
  A uniform filler `eff A 1` fires A twice, in resume and rerun alike. Memoising the filler by
  hole name fires it once, unlike the rerun (N3). A family F{(0,0)} = `eff A₁`,
  F{(0,1)} = `eff A₂` fires each once.
- **Nested holes need transport (N6).** The same program with filler `(?v, 1)`: with transport,
  `?v`'s copies are named {(0,0)}, {(0,1)} in resume and rerun; without it both are ∅.
- **Names must be sets (N2).** A hole duplicated inside a box that is itself copied meets the
  outer site before or after the inner one depending on evaluation order; positional names
  differ between the two orders, set-valued names do not.
- **Counts from types (N7).** Two callees of the same graded type `□₂A →₂ A × A` applied to
  `box ?u` produce two instances each, with different names. Types fix counts; names depend
  on the callee's body.

## 3. The calculus

**Syntax.** `const k`, `var x`, `pair a b`, `box t` (a suspension), `letbox b x = t in u`,
`ite c t u`, `hole u i`, `fam u i` (per-instance placeholder), `eff k t` (fire k, continue),
`rep b k x t` (k copies of t with index x), `lam x t`, `app f a` (unknown callee),
`beta x s a` (known callee `(λx.s) a`), `opn t` (contents of t once it is a box). Binders carry
node ids `b`, assigned by a numbering pass, so names survive shadowing.

**Instance names.** A site is (node id, index): for a let-box binder the index is the
occurrence of the bound variable, for `rep` the iteration. An instance name is a finite *set*
of sites (`Inst := Finset Site`). Substituting the bound code at occurrence j of a let-box
binder b adds site (b, j) to every hole inside it (`tag`). A filler placed at instance i has i's
sites added to every name inside it (`transport`).

**Evaluation.** `eval E n t` is a fuelled big-step evaluator returning a partial result and a
log of fired effects. `E` gives each hole name a footprint bound and an independence relation
on labels.

- *Boxes are suspensions:* `letbox` substitutes the suspended code, which runs once per copy,
  where the copy is used. Grade 0 fires nothing.
- *Running ahead:* in `(a, b)`, if `a`'s result has pending footprint f, `b`'s events are kept
  only if each is independent of all of f; otherwise `b` is left unevaluated. The same rule
  governs `app`.
- *Liveness:* a let-box whose scrutinee is indeterminate continues with copies of `opn r` when
  nothing in `r` can fire (Hazel's behaviour on pure holes); otherwise it stays residual, since
  continuing would duplicate pending effects.
- *β:* a function is applied only to an argument with an empty pending footprint (substituting
  an argument whose holes may still fire would move or duplicate those effects).
- *rep* evaluates the tuple of its copies; *placeholders* `fam u i` run a family's filler
  `Φ u i` (transported to i) when reached, or stay inert.

**Residual forms.** Partial results are built from values (`const`, `pair`, `box t`, `lam`,
holes, placeholders) and the residuals `letbox b x r u`, `opn r`, `pair ra b`, `app rf ra`,
`app rf a`, `beta x s ra`. The typing of §4 covers exactly these (`isRedex` is false of every
result).

**Event order.** Logs are compared as Mazurkiewicz traces over the independence relation
(`TraceEq`): equal up to swapping adjacent independent events. A partial log is consistent with
a rerun when it is a prefix of a linearisation of the rerun's trace (a downset). With total
independence trace equivalence is permutation.

## 4. Types

### 4.1 Type safety (T0, MECHANISED)

Simple types `base`, `A × B`, `□A`, `A → B`; a hole context Δ assigns each hole name a type;
holes and placeholders have their hole's type. The substitution lemma holds for any
per-occurrence site tagging (`HasType.substG`).

- **Preservation** (`preservation`). Evaluating a closed well-typed term, with a family whose
  fillers have their holes' types, returns a result of the same type. This holds for every
  partial result, not only values.
- **Canonical forms** (`canonical_box`, `canonical_arr`). A closed result of box type is a box
  or indeterminate; of arrow type, a λ or indeterminate.
- **Progress modulo fuel** (`no_wrong`). If evaluation of a closed well-typed term fails with
  fuel n+1, some recursive evaluation of a closed well-typed term failed with fuel n. Every
  failure therefore bottoms out at fuel 0: none comes from an unbound variable, a let-box or
  `open` of a non-box, or an application of a non-function.
- **Stuck only on holes** (`stuck_on_holes`, untyped). A result that is indeterminate or has
  pending effects contains a hole or an unfilled placeholder.

### 4.2 Normalisation (T0, MECHANISED)

**Theorem** (`normalise`). Every closed well-typed term evaluates to a result with enough fuel.

*Proof.* Tait reducibility. A result of box type is reducible when its suspended contents are
reducible as a term; a result of arrow type when, under every site tagging of its body, it maps
reducible arguments to reducible bodies; holes and residuals are vacuously reducible; products
have no eliminator. The fundamental lemma (`fundamental`) is stated for closing substitutions
given as sequences of single, site-tagged substitutions, so the evaluator's own let-box and β
steps are the next step of the sequence. Two lemmas carry the argument: results are normal,
re-evaluating to themselves with the empty log (`eval_idem`); and evaluation is equivariant
under adding a site to every instance name (`eval_tag`), which holds because names are sets
(`Finset.insert_comm`). ∎

**Consequence.** Theorems 2a and 3 were stated rerun-driven: they assume the rerun of the
filled program returns. For typed programs and typed fillers that hypothesis is now a
consequence (`resume_plug_typed`, `diamond_typed`).

### 4.3 Graded types and grade soundness (MECHANISED)

Graded types `□_q A` (a suspension opened q times) and `A →_r B` (a function using its argument
r times, Granule's `A^r → B`). The judgement Γ ⊢ t : A ▷ γ; c records the exact usage γ(y) of
every variable and the *hole grade* c: the number of instances of a fixed hole `?u` that t
accounts for. Because boxes are suspensions, grades are paid where a box is opened and where an
argument is passed, not at box introduction:

| Construct | usage | hole grade |
|---|---|---|
| `box t : □_q A` | γ_t | c_t |
| `letbox x = t in s`, t : □_q A, γ_s(x) = q | q·γ_t + γ_s∖x | q·c_t + c_s |
| `app f a`, f : A →_r B | γ_f + r·γ_a | c_f + r·c_a |
| `lam x t : A →_r B`, γ_t(x) = r | γ_t∖x | c_t |
| `rep b k x t` | k·(γ_t∖x) | k·c_t |
| `ite c t s` | γ_t + γ_s | c_t + c_s |
| `?u` / other hole | 0 | 1 / 0 |

- **Graded substitution** (`GHasType.substG`): substituting closed code of grade c_w for a
  variable used n times adds n·c_w.
- **Graded preservation** (`graded_result`): evaluation preserves graded types; the hole grade
  never grows, and without conditionals it is preserved exactly.
- **Agreement with Thm 1** (`GHasType.static`): on callee-known code the hole grade is the size
  of the static instance set, and variable usage is the syntactic grade.
- **Grade soundness** (`grade_sound`): for a closed graded-typed program whose result is
  first-order data, the number of runtime instances of `?u` is at most the typing grade, and
  equal without conditionals. Unknown callees are allowed.
- **Witness** (`counts_from_types`): `(λx. letbox y = x in (y, y)) (box ?u)` with the callee
  unknown has static count 1, typing grade 2 and runtime count 2.

The simple and graded systems are proved separately; an erasure lemma connecting them is a
target.

## 5. Static instances (Thm 1, MECHANISED)

The static instance set `staticInst u t` is defined on all terms, following the rules: a
let-box crosses the instances of its bound code with the copy chains of its variable; `rep`
with its iterations; a conditional takes both branches. Copy chains account for nesting: an
occurrence inside the bound code of an inner let-box is copied again at each of that binder's
sites (N1 shows occurrence counting misses this).

- **Soundness** (`instance_sound`). For closed programs with known callees, every name in the
  static set of the result is in the static set of the source.
- **Exactness** (`instance_exact`). Without conditionals the two are equal as multisets.
- **First-order form** (`instance_sound_flat`, `instance_exact_flat`). For a first-order result,
  runtime instances are contained in (equal, without conditionals) the static set of the source.
- **Symbolic grades** (`instance_count_symbolic`). With iteration counts as size variables, the
  number of instances is a polynomial in the sizes, correct at every size assignment.

Negative results: **N1** (occurrence counting is unsound under nested let-box),
**N2** (positional names are not order-invariant; set names are), **N4** (with conditionals the
static set strictly over-approximates), **N7** (same grade, different names: exact name
prediction needs the callee).

## 6. Effect-correct fill-and-resume (Thm 2a, MECHANISED)

**Theorem** (`resume_effectful`). Let `?u` be the only hole of t, with nonempty bound; let the
filler d be closed, hole-free and within u's bound. If the partial run gives
`eval t = (r, lp)` and the rerun gives `eval (fill u d t) = (v, lf)`, then resuming gives
`eval (fill u d r) = (v, lr)` with `lp ++ lr ≡ lf`.

*Proof idea.* Induction on the partial run. Events of the resumed part lie in the pending
footprint of the partial result, so events fired ahead (independent of that footprint) commute
past them (`TraceEq.comm_blocks`). Fill commutes with substitution and tagging, given transport.
With a nonempty bound the liveness branch cannot fire on a scrutinee containing the hole, so no
simulation relation is needed: this is the effectful case Hazelnut Live leaves open.

- **Parallel fills** (`resume_plug`). The same for any good parallel fill G completing the
  program (every filler closed, hole-free, within its hole's bound).
- **Per-instance fills** (`resume_family`). Each copy of `?u` runs its own filler F(i), keyed by
  its instance name. The reference semantics is an ordinary rerun in which each copy runs F at
  its instance when reached (placeholders `fam u i`); resume from the partial run agrees with
  it, with trace-equivalent logs. We do not take "defer, run, then force the family" as the
  reference: it reorders effects unless an independence hypothesis holds.
- **Typed form** (`resume_plug_typed`). For typed programs and fillers the rerun exists.

Negative results: **N3** (memoised resume fires an effectful filler once, a rerun once per
instance), **N5** (unrestricted running ahead reorders dependent effects; the effect bound
prevents it), **N6** (fill without transport misnames nested holes), **N8** (with positional
keys a per-instance family is applied to the wrong copies when duplication sites are met in a
different order; site keys agree).

## 7. Order-independence of fills (Thm 3, MECHANISED)

A partial state (r, lp) is a *correct partial run* of t (`ResumeOK`) when every good fill that
completes t can be resumed from r to the rerun's value with a trace-equivalent log.

- **Composition** (`resumeOK_fill`, `resumeOK_fill_nested`). Resuming after a partial fill F is
  a correct partial run of the filled program, also when F's fillers contain holes. The proof
  is two applications of Thm 2a glued by associativity of parallel fill (`plug_plug`).
- **Diamond** (`diamond`). For disjoint fills F₁, F₂ that together complete the program, both
  orders (fill, resume, fill, resume) reach the rerun's value with logs trace-equivalent to the
  rerun's.
- **States** (`ObsEq`, `fill_fill_obsEq`, `diamond_state`). Two partial states are
  observationally equivalent when every good completing fill resumes both to the same value
  with trace-equivalent total logs. Filling F₁ then F₂ is equivalent to filling the combined
  F₁ ⊕ F₂ at once (F₂ transported into F₁'s fillers, so it may fill holes F₁ introduced);
  independent fills give equivalent states in both orders. No completeness is assumed.
- **Typed form** (`diamond_typed`). For typed programs and fillers all five runs exist.

## 8. Where the algebra does work

- **Names are sets** (`Finset.insert_comm`): static prediction survives suspensions (a copy meets
  the outer site before the inner one), and evaluation is equivariant under tagging (used by
  normalisation).
- **Nesting is associative** (`cross_cross`): closes the let-box and `rep` cases of Thm 1.
- **Downsets** (`TraceEq.append`, `TraceEq.of_perm`): the trace layer reduces to multisets when
  all effects commute.
- **Associativity of fill** (`plug_plug`): turns Thm 2a into the composition lemma, and Thm 3
  follows.
- **Independent blocks commute** (`TraceEq.comm_blocks`): the running-ahead cases of Thm 2a.
- **Grades multiply under nesting and add under contraction**: the graded typing rules of §4.3,
  and the symbolic counts of Thm 1.

The Connes–Kreimer reading guides the design. A pruning of a derivation (an admissible cut in
the CK sense, distinct from logical Cut) splits it into a pruned forest of independent pieces
and a trunk with punctures; filling the punctures is grafting, the Grossman–Larson side. The
basic identities are MECHANISED as infrastructure (`Hyper/Prune.lean`): filling a pruning's
punctures with its pieces restores the derivation, assembly is associative, and fill commutes
with pruning. They are substitution facts, not contributions. A downset of the event order is
the trunk of a pruning. No theorem above depends on Hopf structure beyond these identities.

## 9. Scope and open problems

| Item | Status |
|---|---|
| Thm 2a for pure holes (liveness: `opn r` copies simulate the filler's box); conservativity over Hazelnut Live | target |
| Per-instance fills with nested fillers, and their composition | target |
| Strong Thm 3 (per-instance, interleaved with resume) | target |
| Thm 1(b): equivariance under permuting iteration indices | target |
| Erasure from graded to simple typing; effect bounds in the types (discharging "filler within bound") | target |
| Thm 4, cost: uniform 1 + \|I(u)\| executions, per-instance \|I(u)\| generations | checked |
| Hypersequent layer: independent components (Mix only), its cut elimination, then communication (Thm 6) | target |
| General recursion (grades become bounds, not exact); edits other than fills | out of scope |

Hypotheses that remain on the mechanised results: closed programs; family fillers closed and of
the hole's type; fillers within their hole's bound; symmetric independence for the state-level
results; known callees for exact name prediction (counts need only types).

## 10. The hypersequent and Hopf-algebraic programme

The project began as a Hopf-algebraic account of distributing graded derivations across
parties. Its results feed the concurrency layer, which is next; none is mechanised yet.

**Distribute and Assemble.** For a derivation T and an admissible pruning c with pruned pieces
π₁…πₙ and trunk Rᶜ,

```latex
\Delta(T) = \sum_{c} \pi_1 \cdots \pi_n \otimes R^{c}
```

Distribute deploys one term: the pieces run as independent components of a hypersequent, the
trunk keeps typed punctures. Assemble fills the punctures (Cut + Mix). The pieces are
independent exactly because the pruning is an antichain; the forest product is juxtaposition,
not a rule, and is distinct from external Mix, which internalises it.

| Result | Statement | Status |
|---|---|---|
| Prop. D | without grades, copying an input breaks the input coaction (degree argument) | proved |
| Lemma 1 | graded box against contraction: Δ(a·b) = Δ(a)Δ(b) in k[x] (Vandermonde) | proved for the grade algebra; tree-level lifting open |
| Lemma 2 | box against box realises the nesting coproduct; flat vs uniform plans related by cointeraction | proved for the grade algebra; tree-level lifting open |
| Lemma 3 | weakening against box: grade 0 is the counit | proved |
| Lemmas 4–5 | linear steps and permutations preserve inputs but not all plans (principal ⊗: 2q + q² vs q) | proved by example |
| Prop. A | divided powers ≅ monomials over ℚ (interchangeable vs distinguishable uses) | proved |
| Prop. B | forgetting labels is a Hopf morphism without a section over ℤ | stated (standard); symmetry-breaking cost conjectured |
| Prop. C | caching a delegated result is sound exactly for group-like outputs | proof sketch; leakage checked on tiny groups |
| Prop. E | conservation and locality of external rules via component relations | proof sketch |
| Resource filters | edge-local restrictions on Δ keep coassociativity; budget cutoffs and depth-dependent rules break it | checked on 90 random coloured forests |
| Graded Faà di Bruno | nested graded holes: plan polynomial f(g(h)) with grades as exponents | checked for (n₁, n₂) = (2,3), (3,2), (2,2) |
| Schedule identities | strict/weak order polynomials under Δ, δ and reciprocity | checked on all 242 labelled posets with ≤ 4 elements |
| Main conjecture | graded input preservation and cointeraction under cut elimination | conjecture |

Proof-theoretic reading: holes are postponed Cuts. Fill introduces a Cut late; resume continues
cut elimination. Theorems 2–3 are confluence of cut elimination under late-introduced Cuts with
effects and duplication; T0 is cut elimination for the single-component fragment. The next
step keeps components independent (Mix only, no communication): deadlock freedom is then
immediate and Cuts never cross components, so cut elimination for that fragment should reduce
to T0 normalisation, reusing pruning and fill. Communication between components (Thm 6) is the
logic track.

## 11. Mechanisation

Lean 4 with Mathlib; about 8,500 lines in 40 files, 332 theorems, no `sorry`. `#print axioms`
on every headline theorem reports only `propext`, `Quot.sound` and (via Mathlib's `Finset`)
`Classical.choice`. The negative results are concrete witnesses checked by kernel `decide`, not
`native_decide`. Executable definitions are kept apart from theorems.

| Area | Files (`Hopfkin/`) | Main names |
|---|---|---|
| Syntax, evaluator | `Core/Syntax`, `Core/Eval` | `evalG`, `eval` |
| Type safety | `Core/Types`, `Core/TypeSafety`, `Core/Progress` | `preservation`, `no_wrong`, `stuck_on_holes` |
| Normalisation | `Core/Idem`, `Core/Equivariance`, `Core/Close`, `Core/Reducible`, `Core/Normalise`, `Core/TypedRuns` | `normalise`, `resume_plug_typed`, `diamond_typed` |
| Graded types | `Core/Graded`, `Core/GradedSubst`, `Core/GradedThm` | `graded_result`, `grade_sound`, `counts_from_types` |
| Thm 1 | `Core/Instances*`, `Core/SubstLemmas`, `Core/Symbolic*` | `instance_sound`, `instance_exact`, `instance_count_symbolic` |
| Thm 2a | `Core/ResumeLemmas`, `Core/EvalFacts`, `Core/ResumeThm`, `Core/Plug*`, `Core/EvalGFacts`, `Core/PerInstance*` | `resume_effectful`, `resume_plug`, `resume_family` |
| Thm 3 | `Core/PlugDiamond`, `Core/Nested`, `Core/ObsEq` | `diamond`, `fill_fill_obsEq`, `diamond_state` |
| Traces | `Core/Trace` | `TraceEq`, `comm_blocks` |
| Negative results | `Core/NegativeThm`, `Core/NegativeEff`, `Core/NegativeFam` | N1–N8 |
| Pruning infrastructure | `Hyper/Prune` | `plug_prune`, `assemble_distribute` |

## 12. Related work

- **Hazelnut Live** (Omar et al., POPL 2019): fill-and-resume for pure code, uniform fill by
  name, positional instance paths. Ours: effects, per-instance fills, order-invariant set names.
- **Grove** (POPL 2025): syntactic edits commute; ours: fills commute with evaluation.
- **Blinn et al.** (OOPSLA 2024): LLMs with typed holes, no runtime instance semantics.
- **LACUNA**; **CYOA** (Petricek–Verter–Fromm): agent calls as holes; completion sessions.
- **Granule** (Orchard–Liepelt–Eades, ICFP 2019): our graded typing follows it, paying grades at
  elimination because boxes are suspensions. **Hughes–Orchard**: static grade-directed hole
  synthesis. **Marshall–Orchard**: graded session types. **Choudhury et al.** (POPL 2021):
  usage soundness.
- **dℓPCF; Doré** (ICFP 2025): symbolic grades.
- **Fungi, Nominal Adapton**: programmer-chosen names with typed uniqueness; ours derived.
- **Mazurkiewicz traces; Pratt's pomsets**: our event-order equivalence.
- **HCP, HCP⁻** (Kokke–Montesi–Peressotti); **Ciabattoni–Galatos–Terui** (analytic hypersequent
  rules): the base for §10.
- **Connes–Kreimer; Bruned–Hairer–Zambotti; Calaque–Ebrahimi-Fard–Manchon; Kock–Weber;
  Gálvez–Kock–Tonks; Foissy**: the algebra of §8 and §10.
- **Tsukada–Asada–Ong; Olimpieri–Vaux**: rigid species and Taylor expansion (cited, not
  claimed).
- **Effect systems** (Koka, algebraic effects): to be checked before any novelty claim for
  effect-bounded holes.

## 13. Next steps

1. Hypersequent layer with independent components (Mix only), reusing pruning and fill; its cut
   elimination via T0 normalisation.
2. Effect bounds in the types, discharging the "filler within bound" hypothesis of Thms 2–3.
3. Pure holes (full Thm 2a, conservativity over Hazelnut Live); per-instance nested fills.
4. Evaluation (`Bench/`): simulated latency with a mock oracle; filler calls; duplicated or
   missing effects; static vs observed counts; baselines full rerun, sequential first-hole,
   Hazel-style uniform resume, per-evaluation agent calls.
