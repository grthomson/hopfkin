# Hopfkin: graded holes, effect-correct fill-and-resume, and per-instance filling

Working draft and research direction. Supersedes the earlier Claude Doc
("Graded Delegation in Hypersequent Processes"), whose framing has changed.
Status labels: **[proved]** argument written, **[checked]** tested in a model,
**[target]** to prove, **[conjecture]**, **[dropped]**. Proof style: **[op]** operational
(induction on evaluation), **[alg]** the algebra does the work.

| Thm | Statement | Lean location | Status | Style |
|---|---|---|---|---|
| 1 | Instance soundness / exactness | `Core/InstancesThm.lean`: `instance_sound`, `instance_exact` | MECHANISED | [alg] |
| 2 | Effect-correct fill-and-resume | — | target | [op] |
| 3 | Diamond for fill-and-resume | — | target (checked in model) | [op] |
| 4 | Uniform vs per-instance fill, cost accounting | — | target (checked in model) | [alg] |
| 5 | Graded Faà di Bruno | — | checked | [alg] |
| 6 | Hypersequent layer | — | target | [alg] |
| 7 | Sessions are traces | — | target | [alg] |
| 8 | Revision keeps the trunk | — | target (paper first) | [alg] |

---

## 1. The problem: concurrent, effectful completion of partial programs

**Primary anchor: the Choose-Your-Own-Adventure calculus** (Petricek, Verter, Fromm,
Onward! 2026). It models editors, provers, synthesis and AI assistants as sequential choice
sessions: complete the first hole; uniqueness (Def. 7) means a unique choice *sequence*.
Its §7 names two limitations we address: **Sequentialisation of Completion** and
**Revisiting Earlier Choices** (the replay problem).

**Second anchor: LACUNA** (Zhao, Xu, Bračevac, Pham, Wu, Odersky, arXiv:2605.28617, 2026).
Agent calls are typed holes filled at runtime, and they nest. It has no hole identity across
runtime copies (e.g. inside `par.map`), no deduplication or caching, no replay or
resumption, and no concurrency semantics.

**Formal case study: Hazel** (Omar et al., POPL 2019). Evaluation around holes; beta
reduction duplicates instances; fill-and-resume commutes only where evaluation order does
not matter, filling is uniform by hole name, and effects are left to future work.
Effect-correct fill-and-resume is our answer to that open problem.

**To distinguish: Grove** (Adams et al., POPL 2025). There *syntactic edits* commute (a
CmRDT); we make *fill-and-resume* commute under runtime duplication and effects.
Also cite Blinn et al. (LLMs with typed holes, OOPSLA 2024). Taxi/Driver (Mulleners,
Jeuring, Swierstra, PEPM 2026) stays a conjecture-level application (§6.3): nested instances
under `foldr` turn example constraints into traces.

**Our gap.** No existing work combines evaluation around holes with graded
(resource-counting) types and runtime instance identity. We give effect-correct
fill-and-resume, a diamond property for concurrent fills, per-instance filling with static
cost bounds, and sessions-as-traces with revision.

---

## 2. Framework: two bialgebras and a bridge

The key framing: there are **two** algebraic structures, each with a definite job.

### 2.1 Instance side (correctness)

Each hole u has a set I(u) of runtime instances. Instance sets form a labelled
structure (a species). Two operations act on them:

- **Split** Δ: an instance set divides between two uses (contraction r + s) or two
  branches (conditionals): I ↦ I₁ ⊔ I₂.
- **Nest** δ: a box used n times multiplies instances: I ↦ I × [n].

These make instance sets a cocommutative Hopf monoid in species (Aguiar–Mahajan), with
split and nest in cointeraction (Foissy's double bialgebras). The numerical shadow is
k[x] with binomial splitting (counts instead of names). The antipode plays no role.

### 2.2 Program side (distribution and counting)

Partial programs (terms with holes) form a Connes–Kreimer-style bialgebra: the coproduct
cuts subterms out (making holes); the product juxtaposes independent pieces. Filling is
substitution, on the dual (Grossman–Larson / operadic) side; the coproduct reads it
backwards as a Faà di Bruno identity. This governs which holes and filling plans exist
and how work can be distributed. It is **not** needed for the correctness theorems.

### 2.3 Bridge

Finite Taylor expansion maps a graded term to its expanded form; its instances are
given by the instance side. Grades are exact naturals, so the expansion is finite.

### 2.4 Zippers and the two bialgebras

Sequential completion uses a single-hole zipper (CYOA's first hole, Hazelnut's cursor).
Concurrent completion uses multi-hole contexts (higher derivatives). Each CK coproduct term
P^c ⊗ R^c is one multi-hole zipper: R^c is the context with holes at the cut, P^c the
subterms. So Δ enumerates the ways to split work into done and remaining
(suspend / checkpoint / distribute), and the dual GL product plugs fillers into contexts:
it *is* filling. The instance-side species bialgebra (split Δ, nest δ) tracks runtime
copies. The hypersequent layer is the logic of concurrent completion: components are
independent open holes/goals, Mix/splitting expresses independence, communication is
overlapping effect footprints, and CYOA sessions are the single-component fragment.

### 2.5 Why the structure is forced, not chosen

Filling is associative with identities, so contexts form a coloured operad with finite
decompositions. For such operads the decompositions form an incidence bialgebra whose
coproduct is the Faà di Bruno law (Kock–Weber; Gálvez-Carrillo–Kock–Tonks). The
instance-side laws are shown necessary by Theorem 3.

---

## 3. The calculus

Graded contextual-modal judgements Δ; Γ ⊢ e : τ, where Δ holds holes u :: τ[Γ] with a
grade. Core: constants, variables, pairs, boxes, `letbox x = t in u` (grade = usage of
x), conditionals, holes, effects (`eff k t` logs k).

### 3.1 Static instance sets

| Construct | I(u) |
|---|---|
| source hole ?u | {∅}: one instance |
| promotion / letbox with usage n | I × [n] |
| contraction r + s | I_r ⊔ I_s |
| weakening (usage 0) | ∅ |
| conditional | I_then ⊔ I_else (branch-tagged) |

**Grades must be computed as graded typing does** (promotion scales context grades): a
variable's grade is the sum, over its occurrences, of the product of the multiplicities
of the boxes enclosing that occurrence. Counting syntactic occurrences is wrong:
`letbox x = box(?u) in letbox y = box(x) in (y, y)` gives ?u two instances although x
occurs once.

**Instances are named by duplication site**: a set of (binder, source occurrence)
pairs, not a positional path. Positional paths make results depend on evaluation order.
Binders are identified by syntactic position (node id), not variable name: with names,
shadowing collapses distinct instances.

### 3.2 Filling

- **Uniform fill** [[d/u]]: one filler for all instances (Hazel's operation).
- **Per-instance fill** [[F/u]]: F is a lazy family indexed by I(u); each component is
  forced once, at its instance.

### 3.3 Hypersequent layer (parallel filling)

A hole with n instances expands Δ into a hypersequent of n fill obligations, one
component per instance. Per-instance fill proves components independently (parallel).
Uniform fill proves one and copies it: external contraction, allowed only for copyable
(group-like) fillers. External rules with side conditions:

| Rule | Side condition |
|---|---|
| Split | grades conserved across the parts |
| Mix | none (combines obligations of different holes) |
| External contraction | component copyable (group-like) |
| External weakening | creates no correlated resource |
| Gen | the only way to create linked resources across two instances |
| Distribute / Assemble | antichain cut; holes inside boxes need graded fillers |

---

## 4. Theorems

1. **Instance soundness [MECHANISED] [alg: species/grading].** After evaluation, instances
   of u lie in the static I(u); equality (as multisets) without conditionals. No side
   condition; grades are typing-derived and binders keyed by node id.
   *Lean:* `instance_sound`, `instance_exact`. *Checked earlier:* 400/400 random programs.

2. **Effect-correct fill-and-resume [target] [op].** The Hazel open problem: fill-and-resume
   agrees with fresh evaluation, values and effects, for resource-like effects. Uniform
   fill-and-resume with an effectful filler runs the effect |I(u)| times while fresh
   evaluation runs it once, so effect-correctness needs |I(u)| statically, i.e. grades.
   Hazelnut Live's theorem is the special case of copyable fillers.
   *Checked:* agreement in 109/400 (exactly the single-instance cases).

3. **Diamond for fill-and-resume [target; checked] [op].** Headline. For distinct non-nested
   site-keyed holes h, h′: `resume(fill_h(resume(fill_h′ σ))) ≡ resume(fill_{h,h′} σ)`, where
   ≡ is value equality plus effect traces equal up to commuting independent events
   (Mazurkiewicz equivalence). Side condition: independent effect footprints; when
   footprints interfere, the non-commutation is stated explicitly. Answers CYOA
   limitation 1 (sequentialisation).
   *Checked:* order independence 300/300 with site-keyed names vs 95/300 with positional
   names, across inner-first, outer-first and right-to-left strategies.

4. **Uniform vs per-instance fill [target; checked] [alg].**
   (a) Uniform fill fires a filler's effect exactly |I(u)| times (*checked:* 400/400).
   (b) Per-instance lazy families commute for linear fillers: values agree, effect multisets
       agree, each filler runs once (*checked:* 400/400, with and without conditionals).
   Cost accounting: uniform = 1 generation + |I(u)| executions; per-instance = |I(u)|
   generations; both known statically from grades (a static bound on agent calls in
   LACUNA-style programs). *Algebra:* forgetting instance labels is a Hopf morphism
   (Prop B); counts follow graded Faà di Bruno.

5. **Graded Faà di Bruno [checked] [alg].** For a hole of grade n₁ filled by a context whose
   hole has grade n₂, the filling-plan polynomial is f(g(h)), f(x)=x^{n₁}, g(x)=q+x^{n₂},
   h=1+q. Grades are exponents: filling becomes composition of series.
   *Checked:* exhaustive enumeration for (2,3), (3,2), (2,2).

6. **Hypersequent layer [target] [alg].** Uniform fill is derivable by external contraction
   iff the filler is copyable. Reading as in §2.4: components are independent open goals.

7. **Sessions are traces [target] [alg].** Sequential sessions modulo Thm 3 correspond
   bijectively to labelled completion forests. Intermediate states are admissible-cut terms
   (trunk = done, downward closed; pruned = remaining). Each forest has |F|!/F!
   sequentialisations (the hook-length / tree-factorial character). Generalises CYOA
   reconstructibility (Def. 3) to decoding a forest, and uniqueness (Def. 7) to uniqueness
   up to commutation.

8. **Revision [target, paper first] [alg].** Revising choices at an antichain S keeps exactly
   the trunk of the corresponding cut: those choices stay valid and their partial evaluation
   can be resumed. Staged revisions compose by coassociativity. Limit: no guarantee that
   pruned choices are re-offered, only that they can be re-requested at the same site keys
   with a local re-typecheck. Partially answers CYOA limitation 2 (replay).

Supporting results from the earlier programme (keep as lemmas or appendix):
- Copying obstruction: without grades, duplication breaks the input coaction.
- Box against contraction is invisible under expansion; box against box has a residue
  (group delegation) counted by (2^r + 1)^s − 2^{sr}.
- Residues add up along reduction sequences.

---

## 5. Desiderata

- Effects: resource-like (used once, order-independent). Ordered effects (state) out of scope.
- No new runtime symmetry breaking: canonical names come from source syntax.
- Hazel's theorem recovered exactly as a special case.
- Mechanised in Lean, implementation first (executable core, then proofs).

---

## 6. Applications and motivation

1. **Effectful live programming / notebooks:** fill-and-resume that does not duplicate
   API calls, nonces or messages.
2. **Parallel and multi-agent filling:** independent holes filled concurrently, answering
   the choose-your-own-adventure calculus's sequentialisation limitation; antichain cuts
   are exactly the sets of independent holes.
3. **Example propagation in synthesis:** the instance structure distinguishes independent
   instances (`map`: conjunctions of examples) from nested ones (`fold`: traces). A uniform
   filler must satisfy all per-instance constraints. [conjecture: useful bookkeeping for
   Taxi/Driver-style synthesis; not a replacement for their solver]
4. **Caching:** graded freshness says when a result may be shared (copyable) and when it
   must be recomputed (effectful, charged per use). Compare: self-adjusting computation,
   build systems à la carte.

---

## 7. Related work

Hazelnut Live and Hazel (Omar et al.); contextual modal type theory (Nanevski, Pfenning,
Pientka); Granule and graded modal types (Orchard et al.), including graded program
synthesis with holes (Hughes, Orchard); differential linear logic and Taylor expansion
(Ehrhard, Regnier); Connes–Kreimer, Bruned–Hairer–Zambotti, Calaque–Ebrahimi-Fard–Manchon;
Hopf monoids in species (Aguiar, Mahajan); decomposition spaces and Faà di Bruno for
operads (Gálvez-Carrillo, Kock, Tonks; Kock, Weber); choose-your-own-adventure calculus
(Petricek et al.); Taxi/Driver (Mulleners et al.); HCP (Kokke, Montesi, Peressotti) for
the hypersequent layer.

---

## 8. Future work

- Ordered (non-commutative) effects: needs effect ordering in the instance structure.
- Interval grades and data-dependent instance sets beyond conditionals; recursion.
- Symbolic grades (unknown census): plan counts as binomial-type sequences (umbral calculus).
- Changing an earlier fill and replaying (the choose-your-own-adventure replay problem):
  residues should say which later fills survive.
- Uniqueness of choice paths up to commutation of independent fills (traces).
- Peer-to-peer distribution beyond tree-shaped cuts: graph / quiver coproducts.
- Separate papers: Merkleization as lazy identity expansion of commitment types;
  masks and multiparty computation; zero-knowledge proof aggregation.

**Dropped as ornament:** antipode, Takeuchi logarithm, Dyson–Schwinger (except possibly
for recursive fillers), choreography placement claims, Functor/Monad safety claims,
schedule-polynomial results as headline material.

---

## 9. Next steps for the implementation (Claude Code)

Done: executable core (site-keyed names, binders by node id, typing-derived grades,
naive-count counterexample as `#guard`) and Theorem 1. Definitions live in `Core/*.lean`,
theorems in separate `Core/*Thm.lean` files.

1. `Fill.lean` (uniform + per-instance), with `#eval`/`#guard` tests.
2. Thm 2, 4(a), 4(b).
3. Add Mathlib (pinned like potkin3, `lake exe cache get`, narrow imports), switch `Inst`
   to `Finset (Nat × Nat)`, prove Thm 3.
4. `Session.lean`: executable concurrent-session model (completion forests, cuts,
   revision) with tests.
5. Thm 7, then Thm 8 (Thm 8 on paper first).
6. Hyper layer (Thm 6).
7. `Hopf/` (Thm 5) last.

---

## 10. Evaluation (HoleBench)

**Claim.** No speedup for CPU-bound pure evaluation. Speedup arises when filling dominates
(LLM, solver, human, remote service): sequential completion costs the *sum* of fill
latencies; concurrent completion, licensed by Thm 3, costs the *critical path* of the
completion forest (bounded by its width and depth).

**Metrics.**
- Simulated wall-clock, from a mock oracle with configurable latency distribution and
  deterministic answers (no API cost; one small real-LLM run as a sanity check).
- Number of filler calls (uniform fill: one generation per hole; per-instance: |I(u)|).
- Duplicated or missing effects (should be 0 for ours).
- Re-executed evaluation steps.
- Work retained after a random revision (Thm 8).
- Static vs observed counts of calls and effects (Thm 1, 4a): exact without conditionals,
  an upper bound with them.

**Baselines.** (a) full rerun after each fill; (b) sequential first-hole (CYOA);
(c) Hazel-style uniform resume ignoring effects; (d) LACUNA-style per-evaluation calls;
(e) ours, uniform and per-instance modes.

**Programs.** A generated suite (random graded programs with holes under map/fold, nested
boxes, conditionals) plus about 10 realistic scripts: data cleaning, batch email/report,
effectful notebook, LACUNA-style research agent, a multi-goal proof.

**Expected shape.** Latency gains grow with forest width; call savings grow with grade
(copies in loops); effect errors appear in (a), (c), (d) once effects sit in duplicated code.
Call savings from uniform fill apply to copyable fillers; an effectful filler still
executes |I(u)| times (Thm 4a), and that count is what we predict.

**Settings to name.** Agentic programs (LACUNA, DSPy-like pipelines; strongest case);
live and effectful notebooks (Hazel, Jupyter-like); proof assistants (independent goals
sent to tactic search or LLM provers in parallel, work kept after revising one tactic; Lean
already has incremental elaboration, so we claim the semantics, not engineering speed);
example-driven synthesis (Taxi; conjecture).

**Implementation.** A Lean `Bench/` harness on the executable core, latency computed
analytically from the forest. Scheduled after Thm 3 and `Session.lean`.
