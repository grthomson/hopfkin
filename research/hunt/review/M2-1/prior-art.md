weakened to: items 1, 2 and 5b are known results or easy corollaries. Items 3-4 are an elementary new remark: e(V) = e(Λ), and a sum of pure tensors does not determine its summands. The project has not stated this before. Item 5a is bounded evidence only.

# M2-1 prior-art review

Mode: prior-art. No web access. Citations are from memory. [exact] means the author, title and statement are recalled with confidence. [general] means the attribution is to the right body of work, but the location and wording are not verified. No theorem numbers are given.

## Item by item

**Item 1 (Lin is a bimonoid morphism 𝐏_Σ → 𝐋*_Σ, and its Fock images are bialgebra morphisms): an instance of known results.**
- The poset Hopf monoid has disjoint-union product and down-set coproduct. 𝐋* has shuffle product and deconcatenation. Both are standard in Aguiar–Mahajan, *Monoidal functors, species and Hopf algebras* (2010), and in Aguiar–Ardila, *Hopf monoids and generalized permutahedra* [general]. The map p ↦ Σ linear extensions is a morphism, by a two-line check:
  - linear extensions of p ⊔ q are the shuffles;
  - S is initial in a linear extension ℓ of p iff S is a down-set of p and ℓ|S, ℓ|T are linear extensions.
- Fock functors K and K̄ are bilax monoidal, so they send bimonoids and their morphisms to bialgebras and bialgebra morphisms (AM Part III) [general]. "Both Fock images are bialgebra morphisms" therefore follows from functoriality alone. Decorating by Σ changes nothing.
- The same map at the Hopf-algebra level is classical:
  - Malvenuto–Reutenauer, *A self paired Hopf algebra on double posets and a Littlewood–Richardson rule* (JCTA 2011): double posets → FQSym, P ↦ Σ linear extensions, is a Hopf morphism [general].
  - Foissy–Malvenuto–Patras, *Infinitesimal and B∞-algebras, finite spaces, and quasi-symmetric functions* (JPAA 2016): finite topologies/posets → permutations/(W)QSym via linear extensions [general].
  - Stanley, P-partitions ("fundamental lemma": P-partitions split over linear extensions), and Gessel's K_P = Σ_{ℓ∈L(P)} F_{Des ℓ} [exact as a statement; the source is Stanley's memoir and EC1 ch. 3, location general].
- Φ_ℕ: pomsets → (ℕΣ*, ⧢, deconcatenation) is the word-level version of these maps.
- One label: P ↦ e(P)·aⁿ is the statement e(P) = Σ_{|D|=k} e(P|D)·e(P|Dᶜ) for each k (cut a linear extension at position k). Up to the divided-power normalisation, this is the leading coefficient of the order-polynomial invariant attached to the poset Hopf monoid (Aguiar–Ardila; ABS-style character invariants) [general].

**Item 2 (separation of the two mechanised pairs): routine computation, not prior art in content.**
- e((a;a)^∥3) = 6!/2³ = 90.
- e((a;a)∥((a∥a);(a∥a))) = C(6,2)·4 = 60.
- a∥(a;b) ↦ 2aab + aba and a;(a∥b) ↦ aab + aba both re-derived here.
- These are hand computations. They have not been mechanised.

**Item 3 (Φ_ℕ is not resumable; witness V = a;(a∥a), Λ = (a∥a);a): new to the project, mathematically elementary.**
- e(V) = e(Λ) = 2 is trivial.
- ΔΦ(V) = ΔΦ(Λ), but the term families differ:
  - V gives 1⊗2aaa + a⊗2aa + aa⊗a + aa⊗a + 2aaa⊗1;
  - Λ gives 1⊗2aaa + a⊗aa + a⊗aa + 2aa⊗a + 2aaa⊗1.
- This is the standard fact that a tensor of rank > 1 has no unique decomposition into pure tensors. A coalgebra morphism preserves the sum, not the summands.
- Known refinements separate the pair. Gessel's K_V = F_∅ + F_{2} and K_Λ = F_∅ + F_{1} (natural labellings) differ, consistent with Hasebe–Tsujie, *Order quasisymmetric functions distinguish rooted trees* [general]. Recording descents, which is a weak form of keying, is enough here.
- Related literature on when counted or quasisymmetric linearisation data fail to determine a poset: McNamara–Ward, *Equality of P-partition generating functions* [general]. None of these is phrased as resumability.

**Item 4 (keyed vs autoconcurrent is not full vs bosonic Fock): an interpretation.**
- "K keeps the S ⊔ T indexing of Δ_{S,T}, K̄ takes coinvariants and loses it" is the AM description of the two functors [general].
- The "not monotone under refinement" clause rests on a degenerate case. With one label, Φ_𝔹(P) = {aⁿ} records only the size. Size is trivially resumable, because every n-element poset has a down-set of each size k. The clause is true, but it should be labelled as this trivial case.

**Item 5b (without autoconcurrency Φ_ℕ has no collisions, 2 labels, n ≤ 4): an easy corollary, proved here for all n.**
- Without autoconcurrency, equal-label events form a chain. A word therefore determines its linear extension (index the k-th occurrence of each letter), so every coefficient of Φ_ℕ(P) is 1.
- The set of these keyed linear orders determines P by Szpilrajn / Dushnik–Miller (a strict order is the intersection of its linear extensions) [exact]. This is the Mazurkiewicz-trace correspondence between dependence graphs and word classes (Diekert–Rozenberg, *The Book of Traces*) [general]. The project's `lin_determines` is the same fact.
- Against an autoconcurrent Q: take incomparable x, y in Q with equal labels. List the down-set (↓x ∪ ↓y)∖{x, y} first, then x, y, then the rest. Swapping x and y gives a second extension with the same word, so some coefficient of Φ_ℕ(Q) is ≥ 2. Hence Φ_ℕ(P) ≠ Φ_ℕ(Q).
- So item 5b holds for all n and every label set (PROVED above). The bounded check is not needed.
- The set-level statement "pomsets without autoconcurrency are determined by their linearisations" is folklore in the pomset literature: Grabowski, *On partial languages* (Fund. Inform. 1981); Pratt, *Modeling concurrency with partial orders* (IJPP 1986); Gischer, *The equational theory of pomsets* (TCS 1988) [titles exact; location of the statement general].

**Item 5a (every collision is a resumability failure, 24/24 and 23/23): no prior art found from memory.**
- It is not an obvious corollary.
- It remains BOUNDED-EVIDENCE.

## Does the project already state that counted logs are not resumable?

No. Grep of paper/ and specs/ for counted/multiset/bosonic/resumab/multiplicit found only set-level statements:
- `paper/P17-theorems.md` §3 rows: `logs_not_resumable`, `steps_not_resumable`, `lin_determines`.
- `specs/P17-dissection.md`, A6b″(b): "Sets of label sequences forget autoconcurrency … The pomset target (a) is the repair."
- `LogsFail.lean` and `StepLogs.lean` define `logAlg` and `stepAlg` on `Finset`.

The observation "counts do not repair it; keys are needed" is absent from the repo. That is the card's genuine increment.

## Range checked

- Grep of `paper/` and `specs/` with the patterns above.
- `LogsFail.lean` and `StepLogs.lean` definitions (lines 25-33 and 39-46).
- No enumeration was run.
- The literature was not re-verified.
