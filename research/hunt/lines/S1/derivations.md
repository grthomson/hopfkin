# S1 — Characters as semantics; the A7 cointeraction as a substitution action

Outcome in one line: the convex-class extraction–contraction δ makes posets a double bialgebra
with the checkpoint coproduct Δ (full paper proof below, closing the gap left by spec Δ9 C4).
So atomic coarsening acts on the character group of Δ by group endomorphisms that commute with
inversion. The structural part is an instance of the CEFM / Foissy double-bialgebra framework.
The one P17-specific addition is a sharpness result: coarsening that cointeracts with Δ cannot
also make in-flight checkpoints into cells, while P17's inlining (`compCell`) needs exactly that.
One card (`card-1.md`).

Status words: PROVED = written proof here; CHECKED = `s1_check.py`, exact, on all 88 unlabelled
posets with ≤ 5 elements (1, 1, 2, 5, 16, 63), plus the named controls; nothing is mechanised.

## 0. Definitions

- **H**: k-span (char 0) of isomorphism classes of finite posets. Product: disjoint union `∥`,
  with unit ∅. **Checkpoint coproduct** `Δ(P) = Σ_{D ∈ Config P} P|D ⊗ P|Dᶜ`, with counit
  `ε(P) = [P = ∅]`. This is the bialgebra of `configParT` (Yeats–Zalel 2024 §2.3; FMP 2016).
  It is graded connected, hence Hopf, with antipode S.
- **Characters** G = {φ : H → k multiplicative for ∥, φ(∅) = 1}. Convolution
  `(φ ⋆ ψ)(P) = Σ_D φ(P|D) ψ(P|Dᶜ)`: run a phase weighted by φ, take a consistent checkpoint D,
  then run a phase weighted by ψ. Inverse: `φ⁻¹ = φ ∘ S`.
- **Admissible grouping** of P: an equivalence ∼ on P such that
  - each class K induces a connected suborder P|K, and
  - the quotient P/∼ is acyclic. P/∼ is the set of classes, ordered by the transitive closure of
    "x < y for some x ∈ K, y ∈ L, K ≠ L".

  Acyclicity forces convexity: if x < y < z with x, z ∈ K and y ∉ K, then K < [y] < K. The
  script asserts this. `P|∼` is the disjoint union of the P|K.
- **Coarsening coproduct** `δ(P) = Σ_{∼ admissible} P/∼ ⊗ P|∼`. Its counit is
  `ε_δ(P) = [P is an antichain]`.
- **Granularity weights**: λ : H → k multiplicative for ∥. They form a monoid under
  `λ ⊛ μ = (λ ⊗ μ)δ`, with unit ε_δ.
- **Coarsening action**: `(φ ◁ λ)(P) = Σ_∼ φ(P/∼) λ(P|∼)`. Group P into atomic chunks, weight
  each chunk by λ, then run the coarse program under φ.
- Named characters:
  - ζ ≡ 1;
  - μ(P) = (−1)^{|P|}·[P antichain];
  - sign character χ(P) = (−1)^{|P|}.

## 1. δ is a coassociative counital ∥-multiplicative coproduct — PROVED, CHECKED

- **Multiplicativity.** Classes are connected, so each lies in P or in Q. Then
  (P∥Q)/∼ = P/∼₁ ∥ Q/∼₂, which is acyclic iff both factors are.
- **Counits.**
  - (ε_δ ⊗ id)δ(P): we need P/∼ to be an antichain. Connected classes force ∼ = the components
    of P. A component split into ≥ 2 classes has a comparability between two of them; a class
    cannot span two components. So the result is P.
  - (id ⊗ ε_δ)δ(P): we need P|∼ to be an antichain. Connected antichain classes are
    singletons, so the result is P.
- **Coassociativity.** The bijection is (∼, ≈ adm. on P/∼) ↔ (∼′ adm. on P, ∼″ adm. on P|∼′),
  with ∼′ = pullback of ≈ and ∼″ = ∼.
  - Key fact: a ≈-class B is convex in P/∼, since (P/∼)/≈ is acyclic. So paths between classes
    of B stay in B. Hence:
    - ∪B is connected in P;
    - (P|∪B)/∼ = (P/∼)|B;
    - P/∼′ = (P/∼)/≈.
  - Conversely, given (∼′, ∼″), a cycle in P/∼″ projects to a closed walk in the acyclic P/∼′,
    so it lies inside one ∼′-block U. It would then be a cycle of (P|U)/∼″. Convexity of each
    block in P/∼″ follows in the same way.
  - Third factors: (P/∼)|≈ = ∥_U (P|U)/∼ = (P|∼′)/∼″, and (P|∼′)|∼″ = P|∼.
- Checked: counits (0 failures) and coassociativity as multisets of iso-class triples
  (0 failures), on all posets ≤ 5.

## 2. Cointeraction (Δ ⊗ id)δ = m^{1,3}(δ ⊗ δ)Δ — PROVED, CHECKED

- **Bijection.** (∼, D′ ∈ Config(P/∼)) ↔ (D ∈ Config P, ∼₁ adm. on P|D, ∼₂ adm. on P|Dᶜ),
  with D = ∪D′, ∼₁ = ∼|D and ∼₂ = ∼|Dᶜ.
  - D is down-closed: y < x ∈ D gives [y] ≤ [x] ∈ D′.
  - Paths of P/∼ between classes in D′ stay in D′, since D′ is down-closed, and likewise for the
    up-closed complement. So (P|D)/∼₁ = (P/∼)|D′ and (P|Dᶜ)/∼₂ = (P/∼)|D′ᶜ.
  - Inverse: ∼ = ∼₁ ∪ ∼₂. A cycle of P/∼ cannot cross from Dᶜ to D, since D is down-closed, so
    it would lie on one side. Third factor: P|∼ = P|D|∼₁ ∥ P|Dᶜ|∼₂.
- Checked: 0 failures on all posets ≤ 5. This also re-confirms spec Δ9 C4, which checked this
  identity but not coassociativity, and left the bijection as a sketch.

## 3. The action on characters — PROVED from §§1–2; CHECKED

Each identity below is one line from §1–2:
- `(φ⋆ψ) ◁ λ = (φ◁λ) ⋆ (ψ◁λ)`. Apply φ⊗ψ⊗λ to the cointeraction; λ is multiplicative.
- `ε ◁ λ = ε`. P/∼ = ∅ iff P = ∅.
- `φ ◁ ε_δ = φ`.
- `(φ◁λ)◁μ = φ◁(λ⊛μ)`. Coassociativity.
- Hence `φ⁻¹ ◁ λ = (φ◁λ)⁻¹`, i.e. `(φ∘S)◁λ = (φ◁λ)∘S`. Inverses in a group are preserved by
  any monoid endomorphism.

Checked: the first and fourth identities, with φ, ψ, λ, μ generic characters (one formal
variable per connected iso class, exact polynomial arithmetic), on all posets ≤ 4: 0 failures.

## 4. Corollaries that use the antipode — PROVED, CHECKED

- **(c1) Antipode by grouping:** `S(P) = Σ_{∼ admissible} (−1)^{#classes(∼)} · P|∼`.
  - Set Φ_φ = (φ ⊗ id)δ : H → H. By §2, Φ_{φ⋆ψ} = Φ_φ ∗ Φ_ψ (convolution in End H). Also
    Φ_ε = ηε and Φ_{ε_δ} = id.
  - So S = Φ_{ε_δ⁻¹}.
  - ε_δ⁻¹ = χ: (ε_δ⋆χ)(P) = Σ_{D ⊆ min P} (−1)^{|P∖D|}, which is 0 for P ≠ ∅. A down-closed
    antichain is a subset of min P.
  - This is Foissy's general formula S = (ε_δ∘S ⊗ id)δ for double bialgebras, specialised here.
  - Checked against the recursive antipode on all posets ≤ 5: 0 failures. Example, N
    (a<c, b<c, b<d): S(N) = •••• − 3·(C₂∥••) + (fork∥•) + (join∥•) + C₂∥C₂ − N. These are 8
    groupings; Takeuchi's formula sums over chains in J(N) instead.
- **(c2) Inverse of the grouping partition function.**
  - Let Z_λ = ζ◁λ, so Z_λ(P) = Σ_∼ λ(P|∼), the λ-weighted count of atomic groupings. Then
    `Z_λ⁻¹(P) = ∏_{components K of P} (−λ(K))`.
  - Proof: ζ⁻¹ = μ, since (ζ⋆μ)(P) = Σ_{U ⊆ max P} (−1)^{|U|} = 0. So Z_λ⁻¹ = μ◁λ by §3.
  - μ(P/∼) ≠ 0 needs P/∼ to be an antichain, i.e. ∼ = components (§1, counit argument).
  - Checked with generic λ, both sides of the convolution, all posets ≤ 5: 0 failures.
  - A direct sign-reversing involution also exists: fix ∼ and a maximal class K, then toggle K
    in the up-set. So the identity does not *need* the cointeraction, but it is signed, so it
    has no set-level shadow.
  - On rooted forests this is the B-series fact that implicit Euler (character ≡ 1) applied to a
    modified field is inverted by explicit Euler with step −h applied to the same field. See
    refuted.md R7: not new.

## 5. Sharpness against P17's inlining — PROVED, CHECKED

- **(d1) In-flight states of a convex coarsening are not cells.**
  - Take P the fork 0<1, 0<2, with ∼ = {01 | 2} and D = {0, 2}.
  - Class {0,1} is straddled (active), class {2} is done, and [01] < [2] in P/∼. That is not a
    cell.
  - Checked: this is the smallest failure (`check_straddle_cells("conv")`).
- **(d2) Connected-module groupings do give cells.** The classification is always a cell
  (checked ≤ 5, no failure); this is `compCell`'s situation, since P = (P/∼)[P|K]
  lexicographically. But their δ fails the cointeraction:
  - 69 of the 88 posets ≤ 5 fail; the smallest is the fork, with #LHS 7 vs #RHS 9.
  - The RHS term from D = {0,1}, one block on P|D = C₂, is (•, •, C₂∥•).
  - On the LHS this needs a 2-chain class, but {0,1} is not a module of the fork (2 is above 0,
    not above 1).
- **(d3) No-go.** Let 𝒜 be any iso-invariant choice of groupings for every poset, with:
  - the δ_𝒜 built from it satisfying the cointeraction at the linear level;
  - 𝒜(•) the single grouping;
  - 𝒜(C₂) containing the one-block grouping.

  Then 𝒜(fork) contains a grouping with an in-flight classification that is not a cell.

  Proof:
  - All coefficients are counts, so linear equality is multiset equality. The RHS triple
    (•, •, C₂∥•) from D = {0,1} must therefore appear on the LHS.
  - That forces a 2-class grouping of the fork whose classes are a 2-chain and a point, i.e.
    {01|2} or {02|1}.
  - Each has a non-cell in-flight state, by (d1) and the automorphism of the fork.

  So "atomic chunks commute with checkpoints" and "chunks can be resumed mid-way as cells of the
  coarse program" exclude each other for any grouping notion that can fuse a 2-chain.

  Hypotheses, made explicit on review (resumed session):
  - 𝒜(P) is a *set* of equivalences with acyclic quotient, so coefficients are 0/1.
  - Class connectivity is *not* needed. The only groupings of the fork with P|∼ ≅ C₂∥• are
    {01|2} and {02|1}: three singletons give •••, and the one-block grouping gives the fork.
  - In (c1), ε_δ⋆χ = ε gives χ⋆ε_δ = ε because inverses in a group are two-sided. G is not
    commutative, since Δ is not cocommutative.
- **(d4) Price of atomicity.** For admissible ∼, let P^∼ = (P/∼)[P|K] (lexicographic). Then:
  - P ⊆ P^∼ as relations;
  - Config(P^∼) ⊆ Config(P);
  - equality holds iff every class is a module.

  Proof:
  - If x <_{P^∼} y but not x <_P y, then x ∥_P y, and ↓_P y separates them.
  - By `compConfig`, Config(P^∼) is exactly the in-flight checkpoints of the coarse program.
  - So the fine checkpoints lost by atomicity are Config P ∖ Config P^∼. This is the analogue of
    `rows_conservative`.

  Checked ≤ 5: 0 failures.

## 6. Other lemmas (not carded)

- **Seq straddle law** — PROVED, CHECKED (|P| + |Q| ≤ 5, 0 failures).
  - In P;Q, at most one class meets both sides. Two straddlers K₁, K₂ give K₁ < K₂ < K₁.
  - It is (up-set U of P);(down-set D′ of Q), both nonempty.
  - So `δ(P;Q) = Σ (P/∼₁ ; Q/∼₂) ⊗ (P|∼₁ ∥ Q|∼₂)` plus `Σ_{D≠P, D′≠∅} (P|D/∼₁ ; • ; Q|D′ᶜ/∼₂) ⊗ (P|D|∼₁ ∥ (P|Dᶜ ; Q|D′) ∥ Q|D′ᶜ|∼₂)`.
  - The straddler is a Δ-term of P glued to a Δ-term of Q. It is a set-level decomposition, so
    by C-shadow it is not bialgebraic, and it is not carded.
- **SP closure** — CONJECTURED (checked ≤ 5): admissible quotients of N-free posets are N-free.
  - A natural attempt at an N in a quotient of a 6-element order is itself non-N-free. The
    attempt: B = {b < e > b′} realises B < C and B < D via b < c and b′ < d. But then
    {b, b′, e, d} is already an N in P.
  - Size was not pushed past 5.
- **Exact flow** — PROVED, set-level. Let `Vol_s(P) = s^{|P|} e(P)/|P|!`, the continuous-time
  interleaving semantics, with e = number of linear extensions; it equals exp⋆(s α_•).
  - Then Vol_s ◁ λ = exp⋆(s · λ_conn), where λ_conn is λ on connected posets and 0 elsewhere.
  - This is because α_• ◁ λ = λ_conn and ◁λ is a group endomorphism. It is the poset form of
    CHV's "the exact flow of the modified field is exp(b)".
  - Its content is a bijection (groupings plus a linear extension of the quotient ↔ chains of
    configurations with connected layers). Not carded (C-shadow, C-prior Stanley).

## 7. Controls (computed)

- **C-lin.** The chain C_n has 2^{n−1} groupings, one per composition, and every quotient is a
  chain. The span of products of chains is a sub-double-bialgebra:
  - Δ C_n = Σ C_k ⊗ C_{n−k};
  - δ C_n = Σ_{n₁+…+n_k=n} C_k ⊗ C_{n₁}⋯C_{n_k}.

  Under φ ↦ f = 1 + Σ φ(C_n)xⁿ and λ ↦ g = Σ λ(C_n)xⁿ:
  - ⋆ is the product of series;
  - ◁ is the substitution f ∘ g;
  - ⊛ is composition.

  §3 reads (fh)∘g = (f∘g)(h∘g) and (1/f)∘g = 1/(f∘g). This is the Faà di Bruno bialgebra for
  ordinary series (Joni–Rota / Doubilet–Rota–Stanley reduced incidence). Further readings:
  - (c1) is S(h_n) = Σ_{compositions} (−1)^k h_{n₁}⋯h_{n_k} in Sym.
  - (c2) says 1/(1−g) has inverse 1−g.
  - McBride: chains are lists, and Δ is the deconcatenation behind σ(p;q).
- **C-anti.** Antichains have only the discrete grouping (#adm = 1 for n ≤ 5). So
  δ(•) = •⊗•, and k[•] is the polynomial double bialgebra k[X]: X primitive for Δ, X ↦ X⊗X for
  δ (Foissy's terminal double bialgebra).
  - Characters: t = φ(•), the additive group. Weights: c = λ(•), the multiplicative monoid.
    The action is t ↦ ct.
  - Inside CK these are the forests of one-vertex trees (the sub-Hopf algebra k[•]), with δ the
    diagonal on •. (Earlier wording "degree-1 part of the CK core image" withdrawn: not checked
    against Kock 2017.)
- **C-N.** N (a<c, b<c, b<d) has 8 groupings: discrete, {bc}, {bcd}, {bd}, {abc}, all, {ac},
  {ac|bd}. The quotients are N, V/Λ/fork shapes, 2-chains and •, so N coarsens onto
  series-parallel orders. S(N) is in §4.
- **C-auto.** A = (a;a)∥(a;a)∥(a;a), B = (a;a)∥((a∥a);(a∥a)). With λ ≡ 1:
  - Z(C₂) = 2, Z(K₂,₂) = 10;
  - Z(A) = 8, Z(B) = 20.

  Separated (step logs merge them). Characters are iso-invariant and separate posets in
  general (H is free commutative on connected posets).
- **C-root.** On rooted forests (roots maximal), admissible classes are exactly subtrees. A
  connected non-convex set creates a cycle. So δ restricts to CEFM 2011's extraction–contraction
  on CK, and §3 is Chartier–Hairer–Vilmart's substitution law. B-series composition is ⋆, and
  substitution b⋆a is ◁.
  - Proof that admissible = Hasse-connected (resumed session): a convex comparability-connected
    class contains the whole chain between any two comparable members, hence the Hasse path;
    conversely a Hasse-connected subset of a rooted tree contains the unique path between any
    two comparable members, so it is convex, and contracting a tree along subtrees gives a tree,
    so the quotient is acyclic.
  - Directed containers (Ahman–Uustalu): the comonad structure gives the subshape at a position,
    i.e. the single-cut terms of CK Δ. It has no counterpart of δ, so it gives no comparison
    for the coarsening action.
- **C-shadow.** At set level (ℕ-valued characters, no signs):
  - §§1–2 and the endomorphism half of §3 survive as bijections;
  - inverse compatibility, (c1) and (c2) do not exist there;
  - (d3) is set-level.

## 8. Script and output

`s1_check.py` (this directory). Run: `python s1_check.py` (≈ 8 s). Output (`s1_check.out`):

```
posets <= 5: Counter({5: 63, 4: 16, 3: 5, 2: 2, 0: 1, 1: 1})
counit failures: 0
coassociativity failures: []
cointeraction (connected classes, acyclic quotient) failures: []
cointeraction (connected MODULES, acyclic quotient) failures: 69 first: [((3, ((0, 1), (0, 2))), 7, 9)]
antipode formula failures: []
action is a group endomorphism, generic chars, n<=4, failures: []
right monoid action, generic chars, n<=4, failures: []
(zeta|>lam)^{-1} = (-1)^comp lam, generic lam, failures: []
SP (N-free) closed under admissible quotient, failures: 0 first: []
straddle classification is a cell (conv): ((3, ((0, 1), (0, 2))), [[0, 1], [2]], [0, 2], ['a', 'd'])
straddle classification is a cell (cmod): None
seq straddle law, |P|+|Q| <= 5, failures: []
Config(lex expansion) <= Config P, equality iff modules, failures: []
Z(C2) : {(): 2}
Z(K22) : {(): 10}
Z((a;a)||(a;a)||(a;a)) : {(): 8}
Z((a;a)||((a||a);(a||a))) : {(): 20}
N admissible quotients : 8 groupings (listed in s1_check.out)
S(N) formula : (((4, ()), 1), ((4, ((0, 1),)), -3), ((4, ((0, 1), (0, 2))), 1), ((4, ((0, 1), (0, 2), (3, 1))), -1), ((4, ((0, 1), (2, 1))), 1), ((4, ((0, 1), (2, 3))), 1))
#adm(C1..C5) = 1, 2, 4, 8, 16; chain quotients all chains: True
#adm(A1..A5) = 1, 1, 1, 1, 1
```

What is not done:
- Nothing is in Lean.
- FFM 2017's exact definition of admissible equivalences on quasi-posets was not checked against
  the paper. The claim that the poset δ here is FFM's δ modulo the span of non-posets is
  argued, not verified. That span is a bi-ideal: an equivalent pair either shares a class, making
  P|∼ non-poset, or not, making P/∼ non-poset; and it lies wholly in D or in Dᶜ.
