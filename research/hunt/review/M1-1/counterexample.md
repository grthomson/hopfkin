stands (no counterexample at n <= 5; one wording gap in item 2, see "Caveat")

# M1-1 counterexample review

Script: `research/hunt/review/M1-1/cx_check.py`, using `research/hunt/lib/posets.py`. It is exhaustive over all
unlabelled posets with n <= 5 (counts 1, 1, 2, 5, 16, 63). No random sampling. Run once, about 64 s, exact
rational arithmetic. Status: CODE-CHECKED / BOUNDED-EVIDENCE for n <= 5. The proof arguments below are short and
hand-checked here. They are PROVED in that sense, not MECHANIZED.

## Attack order and results

**(0) The ext pairing is perfect.**
- Identity A, Σ_D ext(P|D,Q1)·ext(P|Dᶜ,Q2) = ext(P,Q1;Q2), counting downsets with multiplicity: 0 failures over
  all P, Q1, Q2 with |P| = |Q1|+|Q2| <= 5.
- Identity B, ext(P∥P′,Q) = Σ_{S⊆Q} ext(P,Q|S)·ext(P′,Q|Sᶜ): 0 failures over all P, P′, Q of total size <= 5.
- Nondegeneracy: the ext matrix has full rank in every degree n <= 5. For all n there is a proof. ext(P,Q) ≠ 0
  forces rel(P) ↪ rel(Q), so ext(P,Q) = 0 when |rel P| > |rel Q|, and for |rel P| = |rel Q| it is nonzero only if
  P ≅ Q. Ordering by number of relations makes the matrix block-triangular with diagonal ext(Q,Q) = |Aut Q| ≠ 0.
- Proof of A: the preimage of Q1 under an order-preserving bijection is a downset. Proof of B: the image of P is
  some S, and Q|S is induced.
- The pairing matches these structures exactly: ∥ with Δ_res, and Δ_↓ with ;. Units and counits: ∅ ↔ ε.

**(1) The "exactly when" criteria.** The duality argument is the following. K_C = span(C)^⊥, and the pairing is
perfect in each degree. So K_C is an ideal ⟺ span(C) is a Δ_res-subcoalgebra. The terms Q|S ⊗ Q|Sᶜ have positive
coefficients and do not cancel, so this holds ⟺ C is hereditary. Likewise K_C is a coideal ⟺ span(C) is a
;-subalgebra ⟺ C is ;-closed (; sends basis to basis). I then tested the criteria directly by computing K_C and
evaluating (K_C ∥ V) and Δ_↓(K_C) against C ⊗ C.
- Battery, n <= 5. In this table "hered" means hereditary and "coid" means coideal.

  | class | hered | ;-closed | ideal | coid |
  |---|---|---|---|---|
  | all, chains, weak, semi, interval, SP, Forb(3+1), width <= 1, 2, 3 | T | T | T | T |
  | antichains, rooted forests, SP∪{N} | T | F | T | F |
  | words(pt, 1+2), connected∪{∅,pt} | F | T | F | T |
  | antichains∪{1+2} (neither) | F | F | F | F |

  There are 0 mismatches. dim K_{C,n} = #posets_n − #C_n holds in every case.
- Exhaustive check: all 256 iso-closed classes C ∋ ∅ truncated at degree 3. The degree-wise criteria
  (hereditary ⟺ ideal, ;-closed ⟺ coideal) have 0 mismatches.
- Hereditary ⟹ (;-closed ⟺ all minimal forbidden patterns are ;-irreducible). This holds on every hereditary class
  in the battery. The negative cases are antichains (the minimal non-member is chain₂ = pt;pt, which is reducible), forests (pt;A2) and SP∪{N} (fifteen size-5 minimal non-members, including
  pt;N). Proof: a minimal non-member F = F1;F2 has F1, F2 ∈ C. Conversely, an induced copy of an irreducible F
  inside Q1;Q2 lies in one factor.
- ";-irreducible ⟺ incomparability graph connected": 0 mismatches over all posets with n <= 5.

**(2) Ladder kernels.** The statement does not define the generator families R_F, and specs/ has no definition. I
tested the natural inclusion–exclusion family for each pattern's disjunctive axiom. It is in K by the argument
"Σ_S(−1)^{|S|}ext(P∪S,Q) counts φ that violate the axiom, and there are none for Q ∈ C". The families, each taken
at every induced copy in every P:
- R_{1+1}: P − P[x<y] − P[y<x].
- R_{1+2} (x ∥ y<z): P − P[x<z] − P[y<x] + P[y<x<z].
- R_{2+2} (a<b ∥ c<d): P − P[a<d] − P[c<b] + P[a<d, c<b].
- R_{3+1} (a<b<c ∥ d): P − P[a<d] − P[d<c] + P[a<d<c].

Results:
- Every generator lies in K_C.
- The spans equal the kernels for every n <= 5:

  | kernel | n = 2 | n = 3 | n = 4 | n = 5 |
  |---|---|---|---|---|
  | chains | 1 | 4 | 15 | 62 |
  | weak | 0 | 1 | 8 | 47 |
  | semi = R_{2+2}+R_{3+1} | 0 | 0 | 2 | 21 |
  | interval | 0 | 0 | 1 | 10 |
  | Forb(3+1) | 0 | 0 | 1 | 14 |

- K_int + K_Forb(3+1) = K_semi in every degree. This holds in general because span(C1) ∩ span(C2) = span(C1∩C2).
- The R_{2+2} generator on 2+2 itself is 2+2 − 2N + bowtie. That is the C-N relation, and it lies in K_IO.

**(3) ABS.** For the ABS map of ζ = [antichain], the rank equals 2^{n−1} = #weak_n for n <= 5, and its kernel is
K_weak (identical subspaces). The rank bound holds for every ABS map because dim QSym_n = 2^{n−1}. At n = 4 the
counts are #semi = 14 and #interval = 15, against 8 for QSym, so no ABS kernel can equal K_semi (dim 2) or K_int
(dim 1). Confirmed.

**(4) New rungs.**
- SP = Forb(N) and width <= k = Forb(A_{k+1}): hereditary, ;-closed, ideal and coideal at n <= 5.
- #SP_5 = 48.
- Rooted forests: ideal yes, coideal no.

## Controls tested directly
- **C-N:** N is ;-irreducible and interval. dim K_SP,4 = 1, spanned by a single relation with exactly 8 terms, N
  among them (N ≡ 7 SP posets). 2+2 ≡ 2N − bowtie mod K_IO holds.
- **C-auto:** e((a;a)^∥3) = 90 and e((a;a)∥bowtie) = 60, confirmed. Every rung contains the chains, so K_C ⊆
  K_chain and every rung separates the pair. As the card itself says, this is no evidence for the card.

## Caveat
Item 2 names its generators (Log, St/Féray, G2, S2S8) without defining them, and specs/ has no definition. What
holds at n <= 5 is the kernel equality for the inclusion–exclusion families above. Whether those families are
literally the cited Log/St/G2/S2S8 relations was not checked; that would require reading research/hunt/lines/,
which this review is not allowed to do. Everything else on the card is either proved by the short duality and
triangularity arguments above or checked exhaustively at n <= 5. No counterexample.

Range checked: all unlabelled posets with n <= 5 (and C-auto at n = 6); 16 named classes; all 256 classes
truncated at degree 3.
