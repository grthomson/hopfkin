# Hopfkin: graded holes, effect-correct fill-and-resume, and per-instance filling

Working draft and research direction. Supersedes the earlier Claude Doc
("Graded Delegation in Hypersequent Processes"), whose framing has changed.
Status labels: **[proved]** argument written, **[checked]** tested in a model,
**[target]** to prove, **[conjecture]**, **[dropped]**.

---

## 1. The problem

Live programming environments evaluate programs that still contain holes.
Hazelnut Live (Omar et al., POPL 2019) evaluates around holes, recording a closure
for each hole instance; beta reduction can duplicate instances. Its fill-and-resume
operation fills a hole and continues evaluation without restarting, justified by a
commutativity theorem. Its own limits:

- Filling is uniform by hole name: every instance receives the same filler.
- Fill-and-resume commutes with reduction only where evaluation order does not matter;
  languages with non-commutative effects do not enjoy the property. Effects are left to
  future work, with a type-and-effect system suggested.
- Instance numbers are presentation only, not part of the core calculus.

Two further sources ask for what our framework provides:

- **Choose-your-own-adventure calculus** (Petricek, Verter, Fromm, Onward! 2026) models
  interactive construction by repeated completion of holes. Its stated limitation:
  holes are completed sequentially, and "it may be desirable to define a variant of
  expression completion where multiple independent recommendations are available for
  different parts of the program." It also notes uniqueness of choice paths fails in
  general, and that changing an earlier choice and replaying later ones has no guarantee.
- **Hole refinements / Taxi and Driver** (Mulleners, Jeuring, Swierstra, PEPM 2026).
  Example propagation (inferring input-output examples for holes) is not well defined for
  all sketches. Through `foldr f []`, a single hole `f` is used at nested instances, and
  its constraints become input-output *traces* (`f 1 (f 2 (f 3 [])) ≡ [3,2,1]`), which Taxi
  cannot handle: it reasons only about conjunctions of input-output pairs.

**Our gap.** No existing work combines live evaluation around holes with graded
(resource-counting) types. We give: effect-correct fill-and-resume for resource-like
effects; order independence of fill-and-resume; per-instance filling; and a uniform
account of how hole instances are created, split and nested, which also classifies
example propagation (independent instances under `map` give conjunctions; nested
instances under `fold` give traces).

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

### 2.4 Why the structure is forced, not chosen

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

1. **Instance soundness [target; checked].** After evaluation, instances of u lie in the
   static I(u); equality without conditionals.
   *Sketch:* induction on evaluation; each letbox step realises I ↦ I × [n] at its
   duplication site; conditionals select one disjoint summand.
   *Checked:* 400/400 random programs (with branch-tagged names; naive numbering failed 43).

2. **Necessity of grades [proved].** Uniform fill-and-resume with an effectful filler runs
   the effect |I(u)| times; fresh evaluation runs it once. So effect-correct uniform fill
   requires knowing whether |I(u)| ≤ 1, which only grades provide statically.
   *Checked:* agreement in 109/400 (exactly the single-instance cases); resume count equals
   |I(u)| in 400/400.

3. **Order independence [target; checked].** Per-instance fill-and-resume gives the same
   values and effect multisets under every evaluation strategy iff instance transport is a
   morphism for the split/nest structure (instances named canonically by duplication site).
   *Sketch:* reorderings of evaluation induce the associativity and symmetry isomorphisms
   of ×, ⊔ on index sets; site-keyed names are invariant under them; positional names are not.
   *Checked:* 300/300 with site-keyed names vs 95/300 with positional names, across
   inner-first, outer-first and right-to-left strategies.

4. **Graded fill-and-resume [target; checked].**
   (a) Uniform fill commutes with reduction iff the filler is copyable or charged at grade |I(u)|.
   (b) Per-instance lazy fill commutes for linear fillers: values agree, effect multisets
       agree, each filler runs once.
   (c) Hazelnut Live's theorem is the special case of copyable fillers.
   *Checked:* (b) 400/400, with and without conditionals (partial families under conditionals).

5. **Graded Faà di Bruno [checked].** For a hole of grade n₁ filled by a context whose hole
   has grade n₂, the filling-plan polynomial is f(g(h)), f(x)=x^{n₁}, g(x)=q+x^{n₂}, h=1+q.
   Grades are exponents: filling becomes composition of series.
   *Checked:* exhaustive enumeration for (2,3), (3,2), (2,2).

6. **Hypersequent target [target].** Uniform fill is derivable by external contraction iff
   the filler is copyable.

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

1. Executable core per HANDOFF.md, with site-keyed instance names and typing-derived
   grades (not syntactic counts). Keep the `letbox … box(x) … (y, y)` counterexample as a
   checked `#eval` against the naive count.
2. `#eval` tests mirroring Theorems 1–4 and the three-strategy order test.
3. Prove Theorem 1, then 2, 4(a), 4(b), 3.
4. Hypersequent layer and Theorem 6.
5. Only then `Hopf/`: Faà di Bruno counting (Theorem 5) and plan structure.
