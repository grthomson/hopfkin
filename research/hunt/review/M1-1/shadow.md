Verdict: stands. The card is not set-level, but only parts of it are linear. The pairing identities, the "C closed ⇒ K closed" halves of the criteria, the Forb characterisation and tower monotonicity all survive over 𝔹. The converses, the complement and dimension count, the strictness of the ladder and the QSym bound need ℚ-linearity. The C-shadow control overstates the gap and gives the wrong reason for it (see §3).

# M1-1 shadow review

## Shadow used
- E(P,Q) = [ext(P,Q) > 0], i.e. Q is an extension of P.
- Up_C(P) = {Q ∈ C_n : E(P,Q)}.
- The shadow of K_C is taken two ways:
  - (i) the kernel pair: P ~_C P′ iff Up_C(P) = Up_C(P′);
  - (ii) the zero set: Z_C = {P : Up_C(P) = ∅}.
- Ideal means that ~_C is a ∥-congruence, or that Z_C is closed under ∥R.
- Coideal means one of these:
  - Δ_↓ descends tested against C×C: the set {(Q₁,Q₂) ∈ C×C : ∃D, E(P|D,Q₁) ∧ E(P|Dᶜ,Q₂)} depends only on the class of P;
  - the stronger class-pair version;
  - for Z_C: every split of P ∈ Z_C has a factor in Z_C.
- A Boolean ABS map is Ψ_ζ(P) = {α : some downset chain with layer sizes α has every layer ζ-true}, where ζ is a 𝔹-valued ∥-character.

## Evidence (BOUNDED-EVIDENCE: unlabelled posets n ≤ 5)
Scripts: `shadow_check.py`, `shadow_check2.py`, `shadow_check3.py` (this directory).

| part | survives over 𝔹? | evidence |
|---|---|---|
| 0. Identities Σ_D ext·ext = ext(P,Q₁;Q₂) and ext(P∥P′,Q) = Σ_S … | **yes, verbatim** (OR/AND) | 0 failures, all n ≤ 5. Both identities are bijections of witnesses, so they hold over any commutative semiring. |
| 0. "Perfect pairing / V ≅ (V′)^gr-dual" | injectivity yes, isomorphism no | P ↦ {Q : E(P,Q)} is injective on iso classes for n ≤ 5 (P is the minimum of its up-set). A unitriangular 𝔹-matrix is not invertible. |
| 1. V = span C ⊕ K_C, dim K = #posets − #C | **no** | The number of Boolean classes is not #C_n: weak 15 vs 8 (n=4) and 53 vs 16 (n=5); interval 56 vs 53 (n=5); SP 16 vs 15 (n=4), 63 vs 48 (n=5). Classes need not contain a member of C. |
| 1. hereditary ⇒ ideal; ;-closed ⇒ coideal | **yes** | Holds for every named class and in every sampled class, under both shadows. Short set-level proofs: for ∥, take Q∈C extending P∥R, so Q|S∈C extends P; for ;, glue Q₁;Q₂. |
| 1. converses (ideal ⇒ hereditary, coideal ⇒ ;-closed) | **no** | Over all 256 classes on sizes ≤ 3, the congruence shadow has 154 classes that are ∥-congruent but not hereditary (e.g. C = {∅, 1+1}) and 60 that are Δ-compatible but not ;-closed (e.g. C = {∅, pt}), vacuously, at every size. The zero-set shadow gives 42/256 mismatches (and 949/3000 random classes on sizes ≤ 4). Rooted forests: Z = ∅ because every poset has a chain extension, so the zero-set "coideal" holds vacuously. The linear criteria on the same 256 classes: 0 mismatches, and the dimension formula holds. |
| 1. hereditary ∧ ;-closed ⟺ Forb(;-irreducibles) | **yes, it is pure set theory** | No algebra is involved. An induced copy of an irreducible F in Q₁;Q₂ lies in one summand. |
| 1. dual span(C) free on the ;-irreducibles of C | monoid part yes | Ordinal-sum factorisation is unique (set-level). The "basis C / straightening" part is linear (see row 3). |
| 2. C ⊆ C′ ⇒ K_{C′} ⊆ K_C | **yes** | ~_{C′} refines ~_C (intersect Up with C). |
| 2. Ladder strictness / R_F relations | **no** | The Boolean ladder collapses. ~_weak = ~_semi as partitions for all n ≤ 5. At n=4 the weak, semi and interval rungs each have exactly one nontrivial block, {N, 2+2}; this is the shadow of 2+2 ≡ 2N − bowtie. ~_SP is the identity for n ≤ 5. The linear kernels at n=4 have dimension 8 (weak), 1 (semi) and 1 (IO). The bottom rung (chains) does merge the C-auto pair at the Boolean level; the linear rung separates it (90 vs 60). |
| 3. ABS rank ≤ 2^{n−1}; "no character reaches semi/IO" | **no** | For ζ = antichain, the Boolean ABS has 15 distinct images at n=4 (> 8) and its fibres refine ~_semi. Exhaustive over all 2^15 = 32768 Boolean characters at n=4: the maximum is 16 images; 2048 characters refine ~_semi and ~_IO; 1024 are injective. The bound is a dimension argument and is purely linear. |
| 4. SP / width ≤ k bi-ideals; forests ideal not coideal | forward halves yes; "not coideal" no | SP and width ≤ 2 pass the shadow tests. Forests: as a kernel pair they fail Δ-compatibility; as a zero set they pass vacuously. Only the linear form separates them reliably. |

## 3. Which parts need linearity, and why
- What needs linearity is subtraction (cancellation), not inverting |Aut Q|. Over 𝔹 the diagonal E(Q,Q) = 1 is already a unit, and E restricted to C is unitriangular. The step that fails is eliminating a non-C poset into a combination of C posets. In linear algebra this is the straightening that gives V = span C ⊕ K_C. The C-shadow row's reason ("needs ext(Q,Q) = |Aut Q| invertible") is therefore wrong. Its claim that the 𝔹 shadow has "no kernel" is overstated: the kernel pair exists, and the forward criteria hold for it.
- The linear-only content is:
  - the converse directions of both criteria (they need some k ∈ K with ext(k, Q|S) ≠ 0, which is independence);
  - the complement and dimension formula;
  - the basis-C quotient with straightened ∥;
  - the strictness of the ladder;
  - the QSym rank bound and the separation of ABS from the semi/IO rungs.
- The set-level content is part 0's identities, the forward halves of part 1, the Forb characterisation and part 2's monotonicity. It should be credited as set-level, or as Fishburn/Scott–Suppes for the classes. It should not be counted as bialgebraic novelty.

## Range checked
- Named classes: chains, antichains, weak, semi, interval, SP, width ≤ 2, forests, all. All unlabelled posets with n ≤ 5.
- All 256 iso-closed classes on sizes ≤ 3.
- Random classes on sizes ≤ 4: 2000 for the kernel pair and 3000 for the zero set.
- All Boolean characters on connected posets with ≤ 4 elements, at n = 4.
- Not checked: n ≥ 6, where both C-auto posets live (the chain-rung merge holds trivially for every n), and labelled posets.
