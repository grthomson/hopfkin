# M1-1 prior-art review

**Verdict: weakened.** Parts 0, 1, 3 and 4 die as new mathematics. Part 2 stands only as a reading plus two kernels (semiorder and interval) that I do not know in print.
- 0 dies. It is a specialisation of the Malvenuto–Reutenauer picture pairing on double posets, plus elementary triangularity.
- 1 dies. It is the standard annihilator duality (subcoalgebra⊥ = ideal, subalgebra⊥ = coideal) applied to Schmitt-type hereditary sub-bialgebras of the restriction bialgebra V′, plus Gallai's series decomposition.
- 3 dies. Its content is ABS and Féray, and the rank bound is dim QSym_n.
- 4 dies as mathematics. Its instances follow immediately from 1. For SP the quotient is just the known sub-Hopf algebra span(SP) ⊂ (V,∥,Δ_↓).
- 2 is weakened to "the quotient tower is new as a reading". R_{2+2} and R_{2+2}+R_{3+1} as ext-kernels have no prior art I know of; see S2S8 §4. R_{1+1} is folklore and R_{1+2} is Féray.

No web access. Citations are from memory. [exact] means I am sure of the paper and its statement, and [general] means I am sure only of its content. No theorem numbers are given except the spec's own.

## 0. The ext pairing is MR pictures

- **Malvenuto–Reutenauer, "A self-dual Hopf algebra on double posets", Order (c. 2011). [general]**
  - A double poset is (E, <₁, <₂).
  - The product is composition: <₁ is the disjoint union, and <₂ puts the first factor below the second.
  - The coproduct is Σ over <₁-downsets with the induced orders.
  - The Hopf pairing ⟨·,·⟩ counts Zelevinsky *pictures*: bijections φ with x<₁y ⇒ φx<₂φy and φx<₁φy ⇒ x<₂y.
- **Specialisation (my reconstruction, elementary).**
  - Q ↦ (Q, triv, ≤_Q) embeds (V′, ;, Δ_res) as a sub-bialgebra of MR. Composition of (triv, Q₁) and (triv, Q₂) gives (triv, Q₁;Q₂). The <₁-downsets of triv are all subsets.
  - (P,X) ↦ P, which forgets <₂, is a bialgebra map from MR onto (V, ∥, Δ_↓).
  - A picture from (P, X) to (triv, Q) is exactly an order-preserving bijection P → Q. The second condition is vacuous, so X is invisible.
  - Both of the card's key identities are therefore MR's ⟨xy,z⟩ = ⟨x⊗y,Δz⟩ and ⟨x,yz⟩ = ⟨Δx,y⊗z⟩ with these substitutions.
- **Perfectness.** ext(P,Q) ≠ 0 implies |<_P| ≤ |<_Q|, with equality only when P ≅ Q, and ext(Q,Q) = |Aut Q|. The matrix is triangular. This is the Lovász-style triangularity of counting bijective homomorphisms [general]. MR's pairing on all double posets is, I believe, degenerate; Foissy studies where it is not ("Algebraic structures on double and plane posets", J. Algebraic Combin. 2013, and "Plane posets, special posets, and permutations", Adv. Math. 2013) [general]. The card's restriction to the (P,triv) × (triv,Q) block is nondegenerate by the triangularity above.
- **Context.**
  - FMP give the (∥, Δ_↓) bialgebra and the infinitesimal structure of ; on finite topologies. That is "Infinitesimal and B∞-algebras, finite spaces, and quasi-symmetric functions", JPAA 2016 [general]; Thm 19 is as cited in `specs/P17-dissection.md:36`, not rechecked.
  - Aguiar–Mahajan's Hopf monoid of posets (lower-set coproduct), with its linear-extension morphism to linear orders, is the chain rung at species level [general].
- The card's C-prior says "plausibly in this literature (not verified)". It should say **known: MR pictures**.

## 1. The bi-ideal criterion is standard duality

- Under a perfect graded pairing, K_C = span(C)^⊥, and V = span(C) ⊕ K_C by triangularity restricted to C.
  - K_C is an ideal ⟺ span(C) ⊂ V′ is a Δ_res-subcoalgebra. Since Δ_res has positive coefficients and no cancellation, that holds ⟺ C is hereditary.
  - K_C is a coideal ⟺ span(C) is a ;-subalgebra ⟺ C is ;-closed.
  - This is textbook annihilator duality (Sweedler; Montgomery 1993, §1–§9 generally) [general].
- Hereditary families give sub-Hopf algebras of restriction-coproduct Hopf algebras. That is Schmitt, "Hopf algebras of combinatorial structures", Canad. J. Math. 1993 [general], and Joni–Rota.
- "Hereditary and ;-closed ⟺ Forb(;-irreducible minimal obstructions)" is a two-line argument: a minimal obstruction F₁;F₂ has F₁, F₂ ∈ C. ";-irreducible ⟺ incomparability graph connected" is Gallai 1967 (modular / series decomposition) [general].
- span(C) is free associative on the ;-irreducibles of C, by unique ordinal-sum factorisation [general, folklore]. With S2S8's Loday–Ronco note, this is T(Prim) restricted to the generators in C.
- I know **no published statement** of the form "a pattern-closed class gives a bi-ideal as its ext-kernel".
  - The nearest neighbours are pattern Hopf algebras (Vargas 2014 on permutations; Penaguião, "Pattern Hopf algebras", c. 2020) [general]. They count *induced* copies, which is the dual of Δ_res, not bijective extensions.
  - Hopf ideals from avoidance classes in FQSym/permutation algebras are also nearby [general].
  - So the specific packaging is unpublished as far as I know, but it is a corollary once 0 is known.

## 2. Tower

- The containments are trivial.
- The pattern characterisations are classical:
  - weak orders = Forb(1+2) [folklore; Fishburn 1985 book, general];
  - semiorders = Forb(2+2, 3+1), Scott–Suppes, J. Symbolic Logic 1958 [exact];
  - interval orders = Forb(2+2), Fishburn, J. Math. Psych. 1970 [exact];
  - unlabelled counts are Catalan for semiorders and Fishburn numbers for interval orders [general].
- Kernels:
  - R_{1+1} is folklore.
  - R_{1+2} is Féray (DMTCS / arXiv 1410.1772) [general], via ext(P, A_{a₁};…;A_{a_k}) = ∏aᵢ! · [M_a] St(P).
  - R_{2+2}+R_{3+1} and R_{2+2}: no prior art known (S2S8 §4).
  - A n=4 sanity check from the counts: dim K_semi,4 = 16 − 14 = 2 and dim K_IO,4 = 16 − 15 = 1.
- **"Ladder of semantics as a tower of quotients"** is not known to me as a *linear* tower. The set-level ladder is classical:
  - van Glabbeek–Vaandrager, interleaving / step / split / ST [general];
  - Janicki–Koutny, observations as total, stratified or interval extensions, with Szpilrajn-type theorems, TCS 1993 [general].
  - The card's novelty is reading that hierarchy as nested ext-kernels.

## 3. ABS

- ABS, Compositio 2006 [exact as to the terminality of QSym]. The ABS map of ζ = [antichain] on (V,∥,Δ_↓) is Stanley's strict P-partition enumerator [general].
- rank ≤ dim QSym_n = 2^{n−1} = #weak orders_n is immediate, and so is "no character reaches the semiorder rung".
- Ext_weak ≅ NSym: A_n generates freely under ;, and Δ_res(A_n/n!) = Σ h_k ⊗ h_{n−k}. Elementary.

## 4. New rungs

- SP = Forb(N) is Valdes–Tarjan–Lawler, SIAM J. Comput. 1982 [exact as to statement]. SP is ∥-closed and hereditary, so span(SP) is a sub-bialgebra of (V,∥,Δ_↓), and V/K_SP ≅ span(SP) with **no straightening**. The card's "∥ then straightening" is vacuous there.
- Width ≤ k = Forb(A_{k+1}). A_{k+1} is ;-irreducible, so this is an instance of 1 and is not ∥-closed.
- The forests and antichains failures are immediate from 1.

## Range checked

- Repo: Grep of `specs/` and `Hopfkin/` for MR, Foissy, Féray, Schmitt and Penaguião. Only the FMP attribution was found, at `specs/P17-dissection.md:36` and `Hopfkin/Dissect/GlueCheck.lean:9`. I also read `review/S2S8/prior-art.md`.
- No computation. The MR specialisation is checked by hand against the definitions as I recall them.
- Not checked: theorem numbers and exact venues and years for MR, FMP, Foissy and Penaguião; whether MR or Foissy state the (P,triv) / (triv,Q) restriction explicitly; whether ABS lists the poset example.
