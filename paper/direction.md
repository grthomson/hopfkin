# Hopfkin: graded holes, effect-correct fill-and-resume, and per-instance filling

Working draft and research direction. Supersedes the earlier Claude Doc
("Graded Delegation in Hypersequent Processes"), whose framing has changed.
Status labels: **MECHANISED** (Lean), **[proved]** argument written, **[checked]** tested in a
model, **[target]**, **[conjecture]**, **[dropped]**. Proof style: **[op]** operational
(induction on evaluation), **[alg]** the algebra does the work.

| Result | Statement | Status | Lean location | Style |
|---|---|---|---|---|
| Thm 1 | Instance soundness / exactness | MECHANISED | `Core/InstancesThm.lean`: `instance_sound`, `instance_exact` | [alg] |
| Thm 1(a) sym | Symbolic grades: pointwise soundness; instance count = size polynomial | MECHANISED | `Core/SymbolicThm.lean`: `instance_sound_symbolic`, `instance_count_symbolic`, `grade_symbolic` | [alg] |
| Thm 1(b) sym | Equivariance under permuting an index set | target (after `Inst` → `Finset`) | — | [alg] |
| Thm 2 | Effect-correct fill-and-resume | copyable case MECHANISED; effectful case target | `Core/FillThm.lean`: `fill_commutes_copyable` | [op] |
| Thm 3 | Diamond with effects (Mazurkiewicz), stated in the hypersequent layer | target (checked in model) | — (needs Mathlib, `Hyper/`) | [op] |
| Thm 4 | Uniform vs per-instance; static cost bounds | 4(b) fresh = resume MECHANISED; cost bounds target | `Core/FillThm.lean`: `perInstance_fresh_eq_resume` | [alg] |
| Thm 5 | Hopf layer: graded Faà di Bruno | checked | — | [alg] |
| Thm 6 | Graded hypersequent cut elimination with holes | target (raised priority) | — | [alg] |
| N1 | Syntactic use-counting unsound under nested let-box | MECHANISED | `Core/NegativeThm.lean` | — |
| N2 | Positional names not invariant under evaluation order | MECHANISED | `Core/NegativeThm.lean` | — |
| N3 | Effectful uniform fill-and-resume ≠ fresh run | MECHANISED | `Core/NegativeThm.lean` | — |
| N4 | With conditionals, static set strictly over-approximates | MECHANISED | `Core/NegativeThm.lean` | — |

---

## 1. The problem: concurrent, effectful completion of partial programs

Holes are **postponed logical cuts**. Filling introduces a Cut late; resuming continues cut
elimination from where it stopped. Thms 2–3 are confluence of cut elimination under
late-introduced cuts, in the presence of effects and duplication.

**Anchors.**
- **Choose-Your-Own-Adventure calculus** (Petricek, Verter, Fromm, Onward! 2026): editors,
  provers, synthesis and AI assistants as sequential choice sessions (complete the first
  hole; uniqueness, Def. 7, is a unique choice *sequence*). Its §7 names two limitations we
  address: **Sequentialisation of Completion** and **Revisiting Earlier Choices**.
- **LACUNA** (Zhao, Xu, Bračevac, Pham, Wu, Odersky, arXiv:2605.28617, 2026): agent calls as
  typed holes filled at runtime, nested; no hole identity across runtime copies (e.g. inside
  `par.map`), no deduplication or caching, no replay or resumption, no concurrency semantics.
- **Hazel** (Omar et al., POPL 2019), the formal case study: evaluation around holes,
  duplicated instances, uniform fill by name, and fill-and-resume that commutes only where
  evaluation order does not matter, with effects left open. N3 shows the naive effectful
  extension is false; Thm 2 is the repair.

**Method: the algebra is the design method.** Its laws predicted each failure of the obvious
design, and Lean confirmed it. The coaction (promotion scales grades) predicts N1;
coassociativity / order-invariance predicts N2; divided powers versus monomials make
per-instance fill a distinct operation from uniform fill.

**Terminology.** CK cuts are called **splits** (or prunings); **Cut** is reserved for the
logical rule. A split marks where a proof can be pulled apart; Cut (the GL / grafting
product) plugs pieces together.

---

## 2. Algebra

### 2.1 Instance side (correctness)

Each hole u has a set I(u) of runtime instances, a species. **Split** Δ divides an instance
set between two uses or two branches (I ↦ I₁ ⊔ I₂); **nest** δ multiplies it when a box is
used n times (I ↦ I × [n]). Together a cocommutative Hopf monoid in species
(Aguiar–Mahajan) with split and nest in cointeraction (Foissy's double bialgebras). Numerical
shadow: k[x] with binomial splitting. The antipode plays no role.

### 2.2 Derivation and completion structure: decorated, typed CK

The structure is the CK bialgebra of a **coloured operad**: vertices decorated by hole,
instance and filler; edges by grades; grafting only where types match. Each split term
P^c ⊗ R^c is one multi-hole zipper: R^c is the context with typed punctures at the split,
P^c the pieces. Sequential completion uses a single-hole zipper (CYOA's first hole, Hazel's
cursor); concurrent completion uses multi-hole contexts (higher derivatives). So Δ
enumerates the ways to divide work into done and remaining (suspend / checkpoint /
distribute), and the dual GL product plugs fillers in: it *is* filling. Plain CK forgets
where pieces were split off; the punctures (colours on the cut leaves) restore that.

- **Taylor expansion:** the instances of one term are its rigid approximants.
- **Graded Faà di Bruno:** expansions compose under fill and nesting; the CK → FdB morphism
  gives nested plan and call counts.
- **Structural rules are BHZ-style decoration operations** (lemma to prove; only the
  contraction case is proved): contraction splits a grade binomially (divided-power
  coproduct; Vandermonde = Lemma 1); promotion rescales under δ; weakening is the zero
  decoration. In Lean the site keys (binder node id, occurrence) are the extended
  decoration that records what nesting contracted.

**Why forced, not chosen.** Filling is associative with identities, so contexts form a
coloured operad with finite decompositions; its decompositions form an incidence bialgebra
whose coproduct is the Faà di Bruno law (Kock–Weber; Gálvez-Carrillo–Kock–Tonks).

### 2.3 Normalisation status

Lemmas 1, 2 and 4 (corrected: input preserved plus residue) hold. The Taylor-expansion proof
route works via resource-calculus normalisation. The λ-core evaluator in Lean uses fuel, so
termination is not proved. Hypersequent cut elimination is the Thm 6 target, starting from
Kokke–Montesi–Peressotti's proof for HCP. The Lemma 2 residue (2^r + 1)^s − 2^{sr} stays as
a result.

### 2.4 Hypersequents are the concurrency layer (not an extension)

They arise directly from the split. In each term P^c ⊗ R^c of Δ, the trunk R^c is the shared
multi-hole context and the pruned part P^c is a forest of independent sub-derivations, i.e.
a hypersequent of components. A concurrent completion state is a **trunk plus a hypersequent
of open components**.

- **Distribute** is a split (Δ): send an antichain of sub-tasks out as components.
- **Assemble** is Cut + Mix: plug the results back in (the GL / grafting side).
- The forest product is meta-level juxtaposition; H-Mix is the rule that internalises it.
  They correspond, but are not the same thing.
- **Side condition:** pruned subterms may share free variables through the trunk
  (contraction). The forest is a hypersequent of *independent* components only when the
  trunk's context is split among them with grades conserved, Γ = Γ₁ + … + Γₖ (the Split rule).
- **Where the two bialgebras meet:** distributing a hole's instances across components is
  the instance-side split of I(u).
- The λ-core in Lean is the **single-component fragment**; CYOA sessions likewise.
  Independent effect footprints commute (Mix); shared footprints need the communication
  rule. Thm 3 is therefore stated in the hypersequent layer.

---

## 3. The calculus

**What we take from Granule.** The core typing is the standard graded modal λ-calculus
(Orchard–Liepelt–Eades, ICFP 2019): semiring grades, graded box, promotion scaling grades,
grade 0 for weakening. No novelty is claimed there. The novelty is the runtime semantics of
holes: instance identity and its static prediction, effect-correct and order-invariant
fill-and-resume, per-instance filling, and N1–N4.

Graded contextual-modal judgements Δ; Γ ⊢ e : τ, with holes u :: τ[Γ] graded. Core:
constants, variables, pairs, boxes, `letbox x = t in u`, conditionals, holes, effects
(`eff k t` logs k). `box` evaluates its contents once, before copying (so effects inside a
box run once). Lean: `Core/Syntax.lean`, `Core/Eval.lean`; `eval` is a fuelled big-step
call-by-value interpreter, written independently of the static analysis.

### 3.1 Static instance sets

| Construct | I(u) |
|---|---|
| source hole ?u | {∅}: one instance |
| promotion / letbox with grade n | I × [n] |
| contraction r + s | I_r ⊔ I_s |
| weakening (grade 0) | ∅ |
| conditional | I_then ⊔ I_else (branch-tagged) |

**Grades are computed as graded typing does** (promotion scales context grades): the sum over
occurrences of the product of the multiplicities of the enclosing boxes. Counting syntactic
occurrences is unsound (N1).

**Instances are named by duplication site**: a set of (binder node id, occurrence) pairs.
Positional paths depend on evaluation order (N2); binders keyed by variable name collapse
under shadowing (`#guard` in `Core/Instances.lean`).

### 3.2 Filling (`Core/Fill.lean`)

- **Uniform fill** [[d/u]]: one filler for all instances (Hazel's operation).
- **Per-instance fill** [[F/u]]: F is a lazy family indexed by I(u), forced once at its
  instance. Fresh per-instance evaluation defers the hole to a placeholder copied exactly
  like the hole, and forces at the end.

### 3.3 Hypersequent layer

A hole with n instances expands Δ into a hypersequent of n fill obligations. Per-instance
fill proves components independently; uniform fill proves one and copies it (external
contraction, allowed only for copyable fillers).

| Rule | Side condition |
|---|---|
| Split | grades conserved across the parts |
| Mix | none (combines obligations of different holes) |
| External contraction | component copyable (group-like) |
| External weakening | creates no correlated resource |
| Gen | the only way to create linked resources across two instances |
| Distribute / Assemble | antichain split; holes inside boxes need graded fillers |

---

## 4. Theorems

1. **Instance soundness [MECHANISED] [alg].** After evaluation, instances of u lie in the
   static I(u); equality as multisets without conditionals. No side condition.

2. **Effect-correct fill-and-resume [op].** Fill-and-resume agrees with a fresh run, values
   and effects, for resource-like effects.
   *Copyable case MECHANISED* (`fill_commutes_copyable`): for a hole-free value filler,
   fill-then-evaluate and evaluate-then-fill give the same value and log; Hazel's theorem
   in the graded calculus. *Effectful case target:* resume must run the filler once per
   source hole and share its value (`resumeShared`, `#guard`-checked). Found in Lean: under
   weakening a fresh run fires the filler though its value is discarded, while resume never
   reaches it, so the statement needs the hole to have a nonempty instance set (or an
   explicit convention for discarded holes).

3. **Diamond with effects [target; checked] [op].** Headline. For distinct non-nested
   site-keyed holes h, h′: `resume(fill_h(resume(fill_h′ σ))) ≡ resume(fill_{h,h′} σ)`, ≡ being
   value equality plus effect traces equal up to commuting independent events (Mazurkiewicz
   equivalence), under independent effect footprints; interfering footprints are stated as
   explicit non-commutation. Answers CYOA limitation 1.
   *Checked:* 300/300 with site-keyed names vs 95/300 positional, three strategies.

4. **Uniform vs per-instance, with static cost bounds [alg].**
   (b) Per-instance fresh = resume, values and logs exactly *MECHANISED*
   (`perInstance_fresh_eq_resume`). The content is that placeholders are named and copied
   exactly like holes (`eval_defer`). "Each filler runs once" still needs distinctness of
   instance names (target). Cost: uniform = 1 generation + |I(u)| executions,
   per-instance = |I(u)| generations, both static from grades via graded FdB. The
   uniform/per-instance crossover is a cost trade-off only when both are semantically
   acceptable; often per-instance is required for correctness.

5. **Hopf layer: graded Faà di Bruno [checked] [alg].** For a hole of grade n₁ filled by a
   context whose hole has grade n₂, the plan polynomial is f(g(h)), f(x)=x^{n₁},
   g(x)=q+x^{n₂}, h=1+q. *Checked:* exhaustive for (2,3), (3,2), (2,2).

6. **Graded hypersequent cut elimination with holes [target, raised priority] [alg].**
   Builds on Kokke–Montesi–Peressotti (HCP) and Marshall–Orchard (graded sessions); novelty
   unchecked. Includes: uniform fill derivable by external contraction iff the filler is
   copyable.

**Negative results (headline evidence of non-obviousness), all MECHANISED with minimal
counterexamples:** N1 syntactic use-counting unsound under nested let-box; N2 positional
names depend on evaluation order, site-keyed names do not; N3 effectful uniform
fill-and-resume ≠ fresh run; N4 with conditionals the static set strictly over-approximates.

**Corollaries (demoted).** Uniform fill fires an effectful filler |I(u)| times (`#guard`).
Sessions are traces: sequential sessions modulo Thm 3 ↔ labelled completion forests, with
|F|!/F! sequentialisations (hook length). Revision at an antichain keeps exactly the trunk
of the split; staged revisions compose by coassociativity (no guarantee pruned choices are
re-offered).

---

## 5. Desiderata

- Effects: resource-like (used once, order-independent). Ordered effects out of scope.
- No new runtime symmetry breaking: canonical names come from source syntax.
- Hazel's theorem recovered exactly as a special case.
- Mechanised in Lean; definitions and theorems in separate files.

## 6. Applications

1. **Agentic programs** (LACUNA, DSPy-like pipelines): no duplicated agent calls; call counts
   known statically.
2. **Effectful live programming / notebooks:** fill-and-resume without duplicated API calls,
   nonces or messages.
3. **Proof assistants:** independent goals sent to provers in parallel; work kept after
   revising one tactic (we claim semantics, not engineering speed).
4. **Example propagation in synthesis** [conjecture]: `map` gives conjunctions of examples,
   `fold` gives traces (Taxi/Driver).
5. **Caching:** graded freshness says when a result may be shared (copyable).

## 7. Related work (cite and state the difference)

- **Hazel** instance paths: dynamic and positional; ours static and order-invariant (N2).
- **Fungi, Nominal Adapton** (Hammer et al.): programmer-chosen names with typed uniqueness;
  ours derived automatically. Revision overlaps with incremental computation.
- **Grove** (Adams et al., POPL 2025): syntactic edits commute (CmRDT); ours fill-and-resume.
- **Blinn et al.** (LLMs with typed holes, OOPSLA 2024).
- **Granule core** (Orchard–Liepelt–Eades, ICFP 2019): our core typing; no claim.
- **Hughes–Orchard** (ESOP 2024; LOPSTR 2020): *static* grade-directed hole synthesis, holes
  filled before running; ours is runtime. Their synthesis is a natural consumer of
  per-instance families (a per-copy target): collaboration angle, not a claim.
- **Marshall–Orchard**, graded session types ("Replicate, Reuse, Repeat"): replication with
  grades; close to "uniform fill = one agent serving r sessions".
- **Graded HCP**: check whether it exists before claiming Thm 6 is new.
- **Usage soundness in graded types** (Choudhury et al., POPL 2021).
- **dℓPCF; Doré (ICFP 2025)**: symbolic grades.
- **Rigid resource calculus / generalised species** (Tsukada–Asada–Ong; Olimpieri–Vaux): our
  Props A/B and the Taylor bridge are known there; cite, don't claim.
- **Graded DiLL** (Lemay–Vienney); **graded linear exponential comonads** (Katsumata);
  **Faà di Bruno for operads** (Kock–Weber; Gálvez-Carrillo–Kock–Tonks); **Cockett–Seely**
  Faà di Bruno construction; **BHZ**.
- **LLMCompiler, LLM-Tool Compiler**: parallel and fused calls, empirically, without
  correctness conditions.
- **λA, Concordat** (agent calculi); **Das–Hoffmann–Pfenning** resource-aware session types.
- Contextual modal type theory (Nanevski, Pfenning, Pientka); Granule (Orchard et al.);
  DiLL and Taylor expansion (Ehrhard, Regnier); Connes–Kreimer; Calaque–Ebrahimi-Fard–Manchon;
  Aguiar–Mahajan; HCP (Kokke, Montesi, Peressotti); CYOA; LACUNA; Taxi/Driver.

## 8. Future work

- Ordered (non-commutative) effects.
- Interval grades and data-dependent instance sets beyond conditionals; recursion.
- Peer-to-peer distribution beyond tree-shaped splits: graph / quiver coproducts.
- Separate papers: Merkleization; masks and MPC; zero-knowledge proof aggregation.

**Dropped as ornament:** antipode, Takeuchi logarithm, Dyson–Schwinger (except possibly for
recursive fillers), choreography placement claims, Functor/Monad safety claims,
schedule-polynomial results as headline material.

---

## 9. Order of work (Lean)

Done: executable core; Thm 1; `Fill.lean`; N1–N4; Thm 2 copyable case; Thm 4(b) fresh = resume.

1. Thm 2 effectful case (`resumeShared` vs fresh); Thm 4(a) count; 4(b) "each filler runs
   once" via distinct instance names.
2. **Hypersequent layer** (`Hyper/Seq.lean`, `Hyper/External.lean`): trunk plus components,
   Split with grade conservation, Mix, Distribute / Assemble; the λ-core embeds as the
   single-component fragment. State Thm 3 there.
3. Add Mathlib (pinned like potkin3, `lake exe cache get`, narrow imports), switch `Inst` to
   `Finset (Nat × Nat)`, prove Thm 3.
4. Thm 6 (graded hypersequent cut elimination with holes), after a literature check for
   graded HCP.
0. **Symbolic grades.** *Done:* `rep`, symbolic layer, Thm 1(a). *Next:* Thm 1(b), which
   needs order-invariance of instance names (`Inst.add` commuting), i.e. the `Finset` switch;
   so Mathlib moves forward to here. A size-indexed construct `rep b k t` (run the body k times)
   with a concrete count in the core; size polynomials in a separate layer mapping each
   `rep` node to a polynomial in size variables (cf. dℓPCF, Doré). The iteration index
   enters instance names as its own site (rep node id, i), next to (binder, occurrence):
   the information of a (binder, occurrence, i) key, with `Site` unchanged.
   - **Lifted Thm 1** has two parts: (a) pointwise correctness by substituting sizes,
     reducing to Thm 1; (b) equivariance: permuting the index set permutes the instances
     accordingly. (b) is what justifies "species".
   - **Dependency relation.** `map` yields a discrete set of z independent instances,
     `fold` a chain (linear order). Grades cannot distinguish them; the species with its
     dependency relation can, and it is the same structure as the session forest
     (`Session.lean` design). It drives latency (§10) and conjunctions vs traces (§6.4).
   - **Contraction splits grades (r = r₁ + r₂), not sizes.** The binomial structure comes
     from splitting instance sets between subterms. Sizes split only with an explicit
     list-partition construct (not added).
   - **Finite agreement.** Instance and call counts are polynomial in sizes, so agreement at
     d + 1 sizes proves an identity once a degree bound d is proved. Per-instance plan counts
     are exponential (k^z): the graded FdB identity is an identity of exponential
     expressions / generating functions, and finite agreement does not apply.
6. `Session.lean` (completion forests, splits, revision); corollaries on sessions/revision.
7. `Hopf/` (Thm 5).
8. `Bench/` (§10).

---

## 10. Evaluation (HoleBench)

**Claim.** No speedup for CPU-bound pure evaluation. Speedup arises when filling dominates
(LLM, solver, human, remote service): sequential completion costs the *sum* of fill
latencies; concurrent completion, licensed by Thm 3, costs the *critical path* of the
completion forest.

**Metrics.** Simulated latency via a mock oracle (configurable latency, deterministic
answers; one small real-LLM sanity run); filler calls; duplicated or missing effects (0 for
ours); re-executed evaluation steps; work retained after revision; static vs observed
counts (exact without conditionals, upper bound with them).

**Baselines.** Full rerun; sequential first-hole (CYOA); Hazel-style uniform resume;
LACUNA-style per-evaluation calls; ours, uniform and per-instance.

**Programs.** A generated suite (holes under map/fold, nested boxes, conditionals) plus
about 10 realistic scripts (data cleaning, batch email/report, effectful notebook,
LACUNA-style agent, multi-goal proof). Call savings from uniform fill apply to copyable
fillers; an effectful filler still executes |I(u)| times, and that count is predicted.

**Implementation.** `Bench/` on the executable core, latency computed analytically from the
forest. After Thm 3.
