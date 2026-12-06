# Graded Delegation in Hypersequent Processes: a Hopf-Algebraic Programme

Dec 6, 2026 · @Botkin Proton

## Summary

We propose a graded hypersequent process calculus in which the Connes–Kreimer cut coproduct is an inference rule, Distribute, and filling its punctures is Assemble. The main theorem is that grades are exactly what make proof decomposition stable under cut elimination: without them duplication breaks decomposition (Proposition D); with them, worker-side plans survive every reduction and the coordinator's change is a computable residue. The proof route is a finite Taylor expansion of graded boxes into the cut-coproduct Hopf algebra.

The main application is graded holes with fill-and-resume: live evaluation around typed holes, extended to resource-like effects and to filling different instances of a hole differently, which existing fill-and-resume does not cover. Grades turn the Faà di Bruno law for filling into composition of power series, with each grade as an exponent; this is verified on small cases. Supporting results: an admissibility criterion for external rules via component relations, graded freshness, and a precise account of interchangeable versus distinguishable instances.

| Item | Status |
| --- | --- |
| Proposition D: copying breaks delegation without grades | proved (degree argument) |
| Lemma 1: graded box vs contraction repairs it | proved for the grade algebra (bialgebra law); tree-level lifting open |
| Lemma 2: box vs box realises the nesting coproduct | proved for the grade algebra (cointeraction of k\[x\]); tree-level lifting open |
| Lemmas 4–5: linear steps and permutations preserve inputs, not all plans | proved by example (⊗-reduction: 2q + q² vs q) |
| Admissibility via component relations | stated; checked on random forests |
| Graded freshness | proof sketch |
| Interchangeable vs distinguishable uses | isomorphism over ℚ proved; symmetry-breaking cost conjectured |
| Schedule identities | checked on all 242 labelled posets with ≤ 4 elements; likely known |
| Graded input preservation and cointeraction (main conjecture) | open |

## The fragment

The base is Hypersequent Classical Processes (HCP; Kokke, Montesi, Peressotti) extended with graded exponentials over a semiring R. The first target fragment is graded MLL with R = ℕ (number of uses); a security lattice is added later as a second grade.

**Types.** Atoms, ⊗, ⅋, 1, ⊥ as in CP; □ᵣA with r ∈ R; a correlated pair K / K⊥ standing for any linked resource (a key, a preprocessed triple, a session token).

**Judgment.** P ⊢ Γ₁ | … | Γₙ, each component located at one party.

| Rule or operation | Shape | Hopf reading |
| --- | --- | --- |
| Forest product (not a rule) | independent proof blocks t₁ ⊔ t₂ | algebra product; no vertex |
| Bar-assembly | Asm: (G, H) → G ∣ H, one connected proof | a rule vertex, with bijective component transport |
| Cut | G ∣ Γ, x:A ∣ Δ, y:A⊥ gives (νxy)P ⊢ G ∣ Γ, Δ | a binary rule vertex; filling its two punctures is grafting |
| Graded contraction | x:□ᵣ₊ₛA splits into □ᵣA, □ₛA | additive coproduct on grades |
| Graded promotion | □ᵣ·ₛA relates to □ᵣ□ₛA | nesting coproduct δ on grades |
| Weakening, dereliction | □₀A, □₁A ⊢ A | counit; grade-1 unit |
| Gen | ⊢ x:□ₙK ∣ y:□ₙK⊥ | correlated primitive elements, one leg per component |
| Distribute, Assemble | next section | cut coproduct; context filling |

A connected proof of S ∣ T and the forest of a proof of S with a proof of T have the same flattened root but are different objects. Identifying them breaks the coproduct: the forest has the two extra terms x ⊗ y and y ⊗ x, the connected one-vertex proof has none.

Global side condition: across the whole hypersequent each correlated resource is conserved, its grade split exactly between its two legs.

## Distribute and Assemble

Distribute turns one term of the cut coproduct into a deployment of a derivation across components. For a derivation T and an admissible (antichain) cut c, with pruned closed subderivations π₁…πₙ and trunk Rᶜ:

```latex
\Delta(T) = \sum_{c} \pi_1 \cdots \pi_n \otimes R^{c}
```

```
   T : Γ ⊢ C                                    one party
 ──────────────────────────────────────────  Distribute_c
   workers  π₁ : Δ₁ ⊢ A₁  ⊔ … ⊔  πₙ : Δₙ ⊢ Aₙ      (independent blocks)
   coordinator  Rᶜ with punctures □:A₁, …, □:Aₙ   (one connected context)
```

The workers form a forest of independent blocks; the coordinator holds one connected punctured context. Each puncture is typed by the boundary its parent rule requires, and only that boundary crosses between parties (as a plain, masked or committed interface). The antichain condition is what makes the blocks independent, so they run in parallel. A puncture records an obligation, not the proof that was removed: any proof of the required boundary is a valid worker result.

Assemble is the dual: cut each πᵢ back into its hole. Its coefficients are the Grossman–Larson product, so the pairing ⟨ΔT, A⊗B⟩ = ⟨T, A⋆B⟩ says the ways to cut T into (A, B) equal the ways to assemble T from them. Symmetry factors count identical workers.

Refine is Distribute applied inside a worker. Coassociativity makes Refine followed by Distribute equal to one Distribute along the refined cut.

**Zippers.** The one-piece terms of Δ are Σᵥ Tᵥ ⊗ T/Tᵥ: a subtree and its one-hole context, McBride's derivative. Terms with n pieces are n-hole contexts, the Taylor terms ∂ⁿ/n!. Grafting at one vertex (the pre-Lie product) is dual to the one-hole terms.

## Hopf-algebraic structure

The derivation algebra is connected graded by number of rule instances, with resource grades as a second grading. The standard theorems therefore apply.

- **Characters.** A character is an algebra map φ from derivations to a number system ((min,+) for costs), multiplicative on parallel composition. Plan costs compose by convolution φ⋆ψ = m∘(φ⊗ψ)∘Δ.
- **Takeuchi, exp and log.** Every character is the exponential of an infinitesimal one. The log of a cost character isolates interaction cost, a principled definition of communication overhead.
- **Milnor–Moore and Guin–Oudom.** The dual is cocommutative and connected, so it is the enveloping algebra of pre-Lie grafting of single trees. Every multi-hole Assemble is generated by one-hole zipper insertions.
- **Antipode.** It gives Stanley reciprocity between strict and pipelined schedule counts (below).
- **Grade algebra k\[R\].** Connected for R = ℕ; for an idempotent semiring such as a security lattice, use a filtration (the fix Bruned–Hairer–Zambotti use for decorations).

**Two schedule identities.** Let Ω̄\_P(k) count strict maps from the dependency poset P to {1,…,k} (parallel rounds) and Ω\_P(k) the weak ones (pipelined rounds). Both were checked on all 242 labelled posets with at most 4 elements; the nesting identity has a bijective proof.

```latex
\bar\Omega_P(k+l) = \sum_{U \text{ downset}} \bar\Omega_U(k)\,\bar\Omega_{P\setminus U}(l)
```

```latex
\bar\Omega_P(xy) = \sum_{\sim \text{ connected convex classes}} \bar\Omega_{P/\sim}(x)\,\bar\Omega_{P|_\sim}(y)
```

```latex
\bar\Omega_P(-k) = (-1)^{|P|}\,\Omega_P(k)
```

The first is the cut coproduct Δ (phases in time). The second is the nesting coproduct δ (super-rounds subdivided into rounds: cluster, node, core). Together they make a double bialgebra, matching the + and · of the grade semiring. Foissy's uniqueness results for double bialgebras (to be confirmed) would make these counts canonical.

### Interchangeable and distinguishable uses

The grade algebra for R = ℕ has two natural bases, and they model two different deployments.

- **Interchangeable uses** (the standard reading of □ₙA: a multiset of uses; one process on several threads; a replicated server). Basis: divided powers x⁽ⁿ⁾, with Δx⁽ⁿ⁾ = Σₖ x⁽ᵏ⁾ ⊗ x⁽ⁿ⁻ᵏ⁾ and x⁽ⁱ⁾x⁽ʲ⁾ = C(i+j, i) x⁽ⁱ⁺ʲ⁾. One plan per share.
- **Distinguishable uses** (each use has a request ID, session channel or nonce). Basis: monomials xⁿ, with Δxⁿ = Σₖ C(n,k) xᵏ ⊗ xⁿ⁻ᵏ and xⁱxʲ = xⁱ⁺ʲ. C(n,k) plans per share.

**Proposition A.** Over ℚ the map L(x⁽ⁿ⁾) = xⁿ/n! is an isomorphism of bialgebras between the two.

*Proof.* Both bases span k\[x\]. With xⁿ = n! x⁽ⁿ⁾, Δxⁿ = n! Σₖ x⁽ᵏ⁾ ⊗ x⁽ⁿ⁻ᵏ⁾ = Σₖ C(n,k) xᵏ ⊗ xⁿ⁻ᵏ, and xⁱxʲ = i! j! x⁽ⁱ⁾x⁽ʲ⁾ = (i+j)! x⁽ⁱ⁺ʲ⁾. So L preserves product, coproduct, unit and counit. ∎

Consequence: every identity proved for one deployment transfers to the other, and optimal plans under (min,+) costs coincide, since coefficients vanish tropically. The bases differ only where counts or probabilities matter.

**Proposition B (forgetting identities).** Forgetting labels, from labelled sets of uses to multisets, is a Hopf morphism. Joyal's exponential generating series is the standard instance. Over ℤ it has no section compatible with the structure: one would need division by n!.

*Interpretation (conjecture).* Moving from interchangeable to distinguishable uses is symmetry breaking. Anonymous deterministic processes cannot do it (Angluin's impossibility results for anonymous networks). Fresh names (ν in the process calculus) or randomness supply the section, at a cost of about log₂ n! ≈ n log₂ n bits for n uses.

## Cut-elimination lemmas

Each exponential cut-elimination step reduces to one axiom of the grade bialgebra (k\[x\], Δ, δ). That is the proof strategy for the main conjecture: show the tree-level coproduct is a comodule map over the grade bialgebra, as Bruned–Hairer–Zambotti do for decorated trees.

**Graded delegation.** Decorate each box node with its grade in k\[x\]. When an admissible cut passes above a box, the decoration is split by the grade coproduct: the pruned piece takes one tensor leg, the box left in the trunk keeps the other. Write Δ\_g for this coproduct on decorated derivations.

**Input coaction and residue.** For a context s with labelled inputs x₁…xₙ, let λ\_Δ record the CK openings lying wholly inside the input proofs, including detaching a whole input. For the filled proof s⟨t⟩, the residue

```latex
\Omega_s = \Delta \circ e_s - (\mathrm{id}\otimes e_s)\circ\lambda_\Delta
```

collects exactly the openings that select a vertex of s. Worker-side plans live in λ\_Δ; coordinator-side plans live in Ω\_s.

**Proposition D (copying obstruction without grades).** Independent copying of an input, \[u\] ↦ \[u\] ⊗ \[u\], is not compatible with the input coaction.

*Proof.* For a filler t with |t| > 0, the copied side has a term \[t\]² ⊗ (x₁ ⊗ x₂) whose detached factor has degree 2|t|. Every term on the source side has detached degree at most |t|, so nothing cancels it. ∎

So any reduction that duplicates an input, such as box against contraction, cannot preserve delegation in the ungraded calculus. Lemma 1 is the graded repair: the grade is split, never the filler copied.

**Lemma 1 (box against contraction).** Let T be a box of grade n cut against a contraction splitting n = r + s, and T′ its reduct, with two boxes graded r and s. Let M be the map that re-merges the two copies by multiplying their decorations. Then

```latex
\Delta_g \circ M = (M \otimes M) \circ \Delta_g \quad \text{on decorated reducts } T'.
```

*Proof.* The two sides differ only in the box decorations. On the left, the merged decoration a·b is split by Δ. On the right, a and b are split separately and the pieces multiplied pairwise. Equality is Δ(a·b) = Δ(a)Δ(b), the bialgebra axiom of k\[x\]. In the distinguishable basis it reads as Vandermonde's identity, Σ\_{i+j=k} C(r,i)C(s,j) = C(r+s,k). Ungraded delegation (whole box or nothing) fails, since the reduct then has plans delegating one copy but not the other, with no source in T. ∎ (grade level; the tree-level step assumes the cut does not separate the two copies' contexts, see Challenge 1.)

**Lemma 2 (box against box).** Pushing a box of grade r inside one of grade s turns □ₛ·ᵣ into □ₛ□ᵣ, the nesting coproduct δ(x) = x ⊗ x. Before reduction any k of the s·r uses can be delegated. After it, a choice inside the inner box applies to all s replicas (uniform, SPMD-style). Per-copy (MIMD-style) plans return once the outer box is opened.

*Proof.* Opening the outer box gives s copies of a grade-r box, and per-copy delegation counts multiply:

```latex
\binom{sr}{k} = \sum_{i_1+\cdots+i_s=k} \prod_{b=1}^{s} \binom{r}{i_b}
```

This is Δ applied to x^{sr} = (x^r)^s, so again the bialgebra axiom. The relation between the flat plans and the uniform ones is the cointeraction law of (k\[x\], Δ, δ), which holds for polynomials. ∎ (grade level.)

**Lemma 3 (weakening against box).** Grade 0 is the counit: C(0,k) = 1 only for k = 0, so delegated plans vanish with the erased box.

### Main theorem: proof route by finite Taylor expansion

With exact ℕ grades, a box of grade n can be expanded into a bag of n copies of its content. This is the Ehrhard–Regnier Taylor expansion, but finite: the grade fixes n, so no infinite sums arise. In divided powers, boxₙ(π) expands to a bag vertex over π⁽ⁿ⁾.

**Theorem 1 (graded decomposition; target).** Define the graded coproduct of a derivation as the cut coproduct of its expansion. Then:

1. **Box against contraction.** The redex and reduct have the same expansion, since a bag of r + s copies is the product of bags of r and s. Distribution therefore commutes exactly. Lemma 1 is the shadow of Δ being an algebra map: Δ(πʳ⁺ˢ) = Δ(πʳ)Δ(πˢ).
2. **Box against box.** The expansions agree up to the factor (sr)! / ((r!)ˢ s!), the number of ways to split sr uses into s unordered blocks of r. Plans of the unexpanded box are the diagonal (uniform) terms; the remaining terms are per-copy plans. This is Lemma 2 at tree level.
3. **All other steps** act on expansions as linear steps, so Lemma 4 applies: worker-side plans are preserved and the coordinator's change is the residue.
4. **Necessity.** Without grades, duplication is unbounded copying and Proposition D applies. Grades are therefore exactly what makes decomposition stable under cut elimination.

*Proof route.* Parts 1 and 2 follow from multiplicativity of the coproduct and the grafting identity for the bag vertex. Part 3 needs Taylor expansion to commute with cut elimination (Ehrhard–Regnier), re-proved for finite graded expansions of derivations with punctures. Part 4 is Proposition D.

**What is easy and what is not.** Once expansion is in place, parts 1 and 2 are short. The substance lies in three places: expansion acting on punctured derivations, not only on normal forms or proof nets; the residue classification for each linear schema; and plan stability along a whole reduction sequence. Those carry the paper.

**Lemma 4 (linear steps preserve inputs, not plans).** A linear reduction s⟨t⟩ → s′⟨t⟩, using each input once, preserves every opening inside the inputs t, at the same relative address. Worker-side plans therefore survive exactly. Coordinator-side plans change, by the residue Ω\_{s′} − Ω\_s.

*Example (principal ⊗-reduction).* The redex context Cut\_{A⊗B}(⊗R(x, y), ⊗L(z)) has three proper context cuts, {⊗R}, {⊗L} and both, so its cut-size polynomial is 2q + q². The reduct Cut\_B(y, Cut\_A(x, z)) has one, the inner cut, giving q. So the coproduct does not commute with linear steps; input preservation plus a residue is the correct statement.

**Lemma 5 (rule permutations).** Permuting two independent rules changes ancestry. In the ⊗/⅋ permutation the single proper cut detaches a different subproof on each side, so the coproduct does not descend to permutation classes. Two remedies avoid proof nets: test descent relative to a background ideal of accepted permutation equations, or use an incidence observer that glues passively transported formula occurrences into wires and so forgets the order of independent rules. Plans whose pieces lie inside inputs are unaffected either way.

Lemmas 1 and 2 are proved at the level of the grade algebra; Lemma 3 is a single-step argument; Lemmas 4 and 5 are obstructions that fix the form of the main conjecture. Lifting the positive lemmas to arbitrary derivations is Challenge 1.

## Admissibility of external structural rules

A single rule application is always compatible with the cut coproduct: every rule vertex satisfies the grafting identity, so that condition is automatic and says nothing. The real questions are conservation (does the rule keep each correlated resource split across exactly its two legs?) and locality (can one worker apply the rule to its own components, or does it need coordination?).

| Rule | Hopf reading | Compatible with Distribute |
| --- | --- | --- |
| External weakening | multiply by a new component | yes, if the new component carries no correlated resource; Gen is the only way to create linked resources |
| Merge (mix) | multiplication m, forgetting the partition | yes; it discards independence (fewer antichain cuts) |
| Split | primitive part of Δ | yes, exactly when grades are conserved |
| External contraction | diagonal read backwards: deduplicate identical workers | only for group-like (public, copyable) components |
| Communication (Avron) | the interchange in the bialgebra law | not in general (adds prelinearity to linear logic); sound when restricted to redistributing linked key halves |

The bialgebra law is what allows `|` to mean both parallel composition and the target of delegation:

```latex
\Delta \circ m = (m \otimes m)\circ(\mathrm{id}\otimes\tau\otimes\mathrm{id})\circ(\Delta\otimes\Delta)
```

Ciabattoni, Galatos and Terui characterise which hypersequent rules preserve cut elimination (analytic rules). Δ-compatibility is a second, independent filter; requiring both appears new.

Evidence: on 90 random coloured forests, edge-local colour restrictions on Δ kept coassociativity in every case, while budget cutoffs broke it in 41–61 cases and depth-dependent rules in 22. Resources must be tracked as gradings, never enforced as filters: truncation to grade ≤ B is an ideal but not a coideal.

**Proposition E (conservation and locality via component relations).** Give each rule occurrence its component relation κ (which premise components feed which conclusion components). (a) A rule preserves conservation of correlated resources exactly when κ, restricted to components carrying such resources, is a bijection; on group-like components merging and splitting are also allowed. (b) A rule is worker-local exactly when all its active premise components are held by one worker; otherwise its application across workers is a communication step.

*Proof sketch.* Conservation means each resource leg sits in exactly one component. Relational composition preserves bijectivity, while a non-functional relation copies a leg and a non-inverse-functional one merges two legs into one component. Part (b) is immediate from the definition of a distribution plan. Status: short proof; its value is the classification it yields (splitting one-to-many, external contraction many-to-one, Communication crossed on two components, bar-assembly bijective), complementing Ciabattoni–Galatos–Terui's analyticity criterion.

## Main application: graded holes and fill-and-resume

Graded holes extend live evaluation around typed holes to resource-like effects and to filling different instances of a hole differently, two cases the existing fill-and-resume theorem does not cover.

**Background (Hazelnut Live, Omar et al., POPL 2019).** Evaluation continues around holes; each hole instance carries a closure recording the substitutions made around it; beta reduction can duplicate instances. Filling is by hole name, so every instance gets the same filler. The commutativity theorem says that if d₁ ↦\* d₂ then filling u with d′ in d₁ reduces to filling u with d′ in d₂. The authors note it holds only where evaluation order does not matter, and leave effectful languages to future work, suggesting a type-and-effect system.

**Filling in Hopf terms.** The Connes–Kreimer product juxtaposes independent fillers; it does not fill. Filling is substitution of a context into a hole, on the Grossman–Larson (operadic) side, and the cut coproduct reads it backwards as a Faà di Bruno identity. Fillers that contain holes of their own are composition of contexts, governed by the extraction–contraction coproduct δ together with Δ (a double bialgebra, or cointeraction).

**Grades turn the Faà di Bruno law into composition of series.** Without grades each hole is used once and composition is linear. A hole of grade n is used n times, so a context substituted into it contributes its n-th power. Check: for a context with a hole of grade n₁, filled by a context with a hole of grade n₂, filled by a leaf, the plan polynomial (cuts counted by number of pieces q) is

```latex
P(q) = f(g(h)), \quad f(x) = x^{n_1}, \quad g(x) = q + x^{n_2}, \quad h = 1 + q.
```

This matched exhaustive enumeration of all cuts for (n₁, n₂) = (2, 3), (3, 2) and (2, 2).

| (n₁, n₂) | Per-instance plans | Uniform plans (same choice in every copy) | Extra freedom of per-instance filling |
| --- | --- | --- | --- |
| (2, 3) | 81 | 9 | 72 |
| (3, 2) | 125 | 5 | 120 |
| (2, 2) | 25 | 5 | 20 |

**Graded hole closures.** A hole u :: τ\[Γ\] @ n carries a grade n bounding its instances. Reduction transports instances: contraction splits r + s instances binomially (Lemma 1); a box of grade s around a hole of grade r yields s·r instances in s blocks (Lemma 2); linear steps leave instances unchanged. Uniform fill gives one filler to all instances; per-instance fill gives one filler per instance, which needs distinguishable instances (Proposition B: identities cost fresh names).

**Theorem 2 (graded fill-and-resume; target).** Let d₁ ↦\* d₂ with instance transport T.

1. Uniform fill commutes with reduction exactly when the filler is copyable (group-like) or carries grade n. A linear, effectful filler (a one-time key, nonce or API call) would be duplicated across instances; Proposition D shows this breaks.
2. Per-instance fill commutes for linear fillers: filling d₁ with a family f and d₂ with T(f) gives agreeing reductions, and each filler's effect runs exactly once.
3. The difference between the two is the residue: uniform fills are the diagonal terms, and per-instance fills add the extra terms counted in the table above. Residues add up along the reduction.

**Scope.** This covers resource-like effects (used once, order-independent). Ordered effects such as mutable state remain out of scope, as in Hazelnut Live.

### The graded hole calculus: rules

Grades determine, statically, the index set I(u) of instances that evaluation will create for a hole u. Each construct transforms that index set; the rules below say how, and each is one structure map of the grade algebra.

| Construct | Effect on the instance index set | Structure map |
| --- | --- | --- |
| Source hole ?u | I = {•} (one instance) | unit |
| Promotion / let-box with usage n | I ↦ I × \[n\] | nesting coproduct δ |
| Contraction r + s | I splits as Iᵣ ⊔ Iₛ | additive coproduct Δ |
| Weakening (usage 0) | I = ∅, family empty | counit |
| Conditional | I = Iₜₕₑₙ ⊔ Iₑₗₛₑ, count in the interval \[min, max\] | additive alternatives |
| Uniform fill \[\[d/u\]\] | allowed iff d is copyable, or its effect is charged at grade \|I(u)\| | group-like condition |
| Per-instance fill \[\[F/u\]\] | F : Πᵢ∈I(u) τ, a lazy family, each component forced once at its instance | product over I(u) |

**Theorem 2, status.**

1. *Uniform fill (proved by the counting argument, checked on 400 random programs).* Resume runs an effectful filler once per instance; a fresh run executes it once before duplication. They agree exactly when the hole has one instance, or the filler is copyable. This is the case Hazelnut Live leaves open.
2. *Per-instance fill (checked on 400 random programs, with and without conditionals).* With a lazy family typed over the static index set, resume and fresh evaluation give the same values and the same multiset of effects, each filler running once. With conditionals the family is partial: the actual instances always fell inside the static set (400 of 400), counts always fell in the interval grade, and in 142 of 400 programs some components went unused.
3. *Residue.* Per-instance minus uniform plans is the residue counted in the table above.

*Caveats.* The model is branch-light and first-order; effect order agreed only because forcing happens at the end, so the claim is about multisets (commutative, resource-like effects). Instance names must be tagged by branch: with naive numbering across branches, 43 of 400 programs escaped the static set.

### Why a Hopf algebra is always present

The Hopf structure is forced, not chosen. Filling contexts into holes is associative and has identities, so contexts form a coloured operad; every element has finitely many decompositions. For any such finitary operad, its decompositions form an incidence bialgebra whose coproduct is the Faà di Bruno law (Kock–Weber, Faa di Bruno for operads; Gálvez-Carrillo–Kock–Tonks, decomposition spaces). Grading by size makes it connected, so the antipode exists. Any associative, finitary filling discipline therefore carries this Hopf algebra canonically. Separately, the Connes–Kreimer algebra is initial among commutative algebras with a grafting cocycle: any invariant of fills that is multiplicative on independent fills and compatible with grafting factors uniquely through it.

That licenses importing standard tools:

- **Characters** for costs and resource counts of filling plans, composed by convolution.
- **The antipode (Möbius inversion)** for inclusion–exclusion over filling schedules, for example counting plans that avoid forbidden simultaneous fills.
- **Faà di Bruno and Bell polynomials** for how instances distribute through nested graded holes.
- **Species and generating functions** for labelled versus unlabelled instances (Proposition A/B) and for interval grades.
- **Combinatorial Dyson–Schwinger equations and Lagrange inversion** for recursive fillers that refer to their own hole, where X = 1 + B⁺(Xⁿ) describes all unfoldings; Foissy's classification says when these stay closed.

## Application: graded freshness

Caching a delegated result is sound exactly when the result is copyable. Linked secret resources (keys, preprocessed triples, nonces) are primitive elements, Δp = p ⊗ 1 + 1 ⊗ p: they are split, never copied. Public data is group-like, Δg = g ⊗ g.

**Proposition C.** A worker holding share k of a box may serve its k uses from one shared computation, without breaking the coproduct, exactly when the worker's output π is group-like.

*Proof sketch.* Serving k uses from one computation means each use receives the same output, so the output is passed through the diagonal π ↦ π ⊗ π (iterated). The diagonal commutes with Δ\_g only on group-like elements. For a primitive π, Δ(π ⊗ π) contains π ⊗ π, a term that uses π on both legs of one cut. That breaks the conservation side condition, and is exactly a reused key or triple. ∎

*Evidence.* In exhaustive checks on tiny groups, reusing a one-time key leaked 1.76–2.14 bits and reusing a Beaver triple leaked 3.09 bits, while fresh resources leaked 0. Two components each linear on its own but sharing a key leaked about 1 bit, which is why conservation must be a global hypersequent condition.

Uses: when an MPC runtime or incremental prover may cache, deduplicate identical workers (external contraction), or must recompute with fresh randomness.

## Main conjecture and next steps

**Conjecture (graded input preservation and cointeraction).** For every cut-elimination step s⟨t⟩ → s′⟨t′⟩ of the graded fragment: (a) worker-side plans, the openings inside the inputs, are preserved exactly, where duplicated inputs are matched by binomial grade splitting and re-merging; (b) the change in coordinator-side plans is the residue Ω\_{s′} − Ω\_s, which vanishes modulo a background ideal of accepted permutation equations; (c) the grade coproducts (additive split, nesting δ) and the cut coproduct satisfy the cointeraction law throughout. Consequently a deployment that places workers on input subproofs stays valid through execution (plan stability), and its cost character is invariant up to the residue.

Corollaries if it holds: coherent hierarchical delegation with no master; graded freshness; the admissibility criterion for external rules; canonical counts of hierarchical schedules and resource allocations.

**Challenges.**

1. **Lifting to trees.** Lemmas 1 and 2 hold for grades. On derivations, an admissible cut may separate a box's contexts □ᵣΓ and □ₛΓ from the box after reduction, so new cut points appear. Show the graded coproduct is a comodule map over the grade bialgebra, with BHZ-style extended decorations as the template.
2. **Computing the residue.** Classify Ω\_{s′} − Ω\_s for each reduction schema of the fragment (principal ⊗/⅋, axiom, box/contraction, box/box, commuting cases), and identify the background ideal in which it vanishes.
3. **Choice of observer for permutations.** Background ideal or incidence observer (Lemma 5); check the chosen one is compatible with grades.
4. **Confluence** of graded cut elimination, needed for the parallel normalisation theorem; known only modulo permutations once exponentials are present.
5. **Symmetry-breaking cost.** Make Proposition B's interpretation a theorem: fresh names (ν) as the section of the forgetful map, with a lower bound of about log₂ n! bits.
6. **H4 via component relations**, as stated in the admissibility section.
7. **Deadlock freedom** for the calculus with graded boxes, Gen, Distribute and Assemble.

**Literature to check before claiming novelty.**

- Bruned–Hairer–Zambotti: cointeraction and decoration splitting.
- Foissy: double bialgebras, uniqueness of order and chromatic polynomials.
- Calaque–Ebrahimi-Fard–Manchon: extraction–contraction and admissible cuts.
- Coeffect and graded modal calculi (Granule and related).
- Kokke–Montesi–Peressotti (HCP) and Kokke on lazy forwarders.
- Ciabattoni–Galatos–Terui: analytic hypersequent rules.
- Miller et al.: authenticated data structures, generically.
- MPC languages with type systems (Wysteria, Viaduct).

## Related work and positioning

The contribution is an algebra of decompositions of graded derivations and its behaviour under cut elimination. None of the frameworks below has that; each supplies a part.

| Area | What it already has | What this paper adds |
| --- | --- | --- |
| Graded modal types (Granule; Orchard, Liepelt, Eades, ICFP 2019) | Grades from a resource semiring; graded comonads | Grades as the condition for decomposition to survive cut elimination |
| Graded session types (Marshall, Orchard, Information & Computation 2024) | Controlled non-linear communication (replication, reuse) | Distribution plans and their stability; freshness of correlated resources |
| HCP and HCP⁻ (Kokke, Montesi, Peressotti, POPL 2019; Taking Linear Logic Apart) | Hypersequent parallelism; derivative-based semantics | Distribute and Assemble as rules; HCP⁻ as the base calculus |
| Differential linear logic and Taylor expansion (Ehrhard, Regnier) | !A as a bialgebra; Taylor expansion commutes with cut elimination | Finite graded expansion as the proof tool for Theorem 1 |
| Decorated-tree Hopf algebras (Connes–Kreimer; Bruned–Hairer–Zambotti; Calaque–Ebrahimi-Fard–Manchon) | Admissible-cut coproduct; decoration splitting; cointeraction | Their first use on graded proof decompositions under reduction |
| Resource management (Hodas–Miller; Cervesato–Hodas–Pfenning; Harland–Pym) | Lazy and algebraic context splitting | Not claimed as new; count splitting is a remark |
| Analytic hypersequent rules (Ciabattoni, Galatos, Terui) | Which rules preserve cut elimination | Conservation and locality criterion (Proposition E) |

Naming: "delegation" already means channel passing in session types, so the rule is called Distribute.

## Future work

These directions came out of the same picture but are separate papers.

- **Commitments and Merkle trees.** Identity expansion of a commitment type #(A⊗B) gives H(#A, #B), so full expansion is Merkleization. Lazy expansion, in the style of Kokke's lazy forwarders, yields Merkle proofs along zippers and multiproofs from antichain contexts. Sums need hiding commitments.
- **Masks and multiparty computation.** The uniform mask is the integral of the group algebra; additions on shares are local; multiplication consumes a Beaver triple and is the only communicating step, so rounds equal multiplicative depth.
- **Security lattice grades,** via a filtration, and a computational-soundness theorem (Abadi–Rogaway style, using efficient stochastic maps).
- **Canonical counts.** If Foissy's uniqueness results apply, schedule and allocation counts are forced by the double bialgebra.
- **Parallel zero-knowledge proof aggregation.** Interface statements derived from types; the aggregation tree chosen by convolution of cost characters, compared against a fixed binary tree.
