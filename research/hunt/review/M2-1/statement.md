# M2 card 1 (DRAFT): Fock images of the keyed-log morphism are bialgebra morphisms but need not be resumable

Statement and controls only, copied from the source card.

## Statement
"Bialgebra" means the Hopf-algebraic notion (product + coproduct), not Turi–Plotkin. No antipode is used.

Let 𝐏_Σ be the species of Σ-labelled strict orders. Its product is disjoint union and
Δ_{S,T}(p) = p|S ⊗ p|T when S is a down-set of p, else 0 (Aguiar–Mahajan's poset bimonoid).
Let 𝐋*_Σ be labelled linear orders, with shuffle product and Δ_{S,T}(ℓ) = ℓ|S ⊗ ℓ|T when S is
initial in ℓ, else 0. Let Lin(p) = Σ_{ℓ linear extension of p} ℓ.
1. Lin: 𝐏_Σ → 𝐋*_Σ is a morphism of bimonoids in species. Its components are `keyed_split`
   (coproduct) and the shuffle law (product). Under the full Fock functor K it is the P17
   keyed-log fold. Under the bosonic Fock functor K̄ it is
   Φ_ℕ : (pomsets, ∥, Δ_C) → (ℕΣ*, shuffle, deconcatenation), P ↦ Σ_ℓ word(ℓ),
   a bialgebra morphism out of the P17 Config bialgebra.
2. Φ_ℕ separates both mechanised counterexample pairs: a∥(a;b) vs a;(a∥b) (2aab+aba vs aab+aba),
   and (a;a)^∥3 vs (a;a)∥((a∥a);(a∥a)) (90a⁶ vs 60a⁶).
3. Φ_ℕ is not resumable in the P17 sense, where Φ(P) must determine {(Φ(P|D), Φ(P|Dᶜ)) : D down-set}.
   Witness: a;(a∥a) and (a∥a);a both have Φ_ℕ = 2aaa. The split (a, 2aa) occurs only in the first.
4. So the answer to M2's question is no: keyed vs autoconcurrent is not full vs bosonic Fock. Both Fock
   images are bialgebra morphisms. Resumability is a pure-tensor property that a coalgebra morphism
   does not give, and it is not monotone under refinement. With one label, set logs (Φ_𝔹 = supp Φ_ℕ)
   are resumable, while the finer Φ_ℕ is not.
5. (Bounded) Every Φ_ℕ collision is a resumability failure: 24/24 for one label n ≤ 5, 23/23 for two
   labels n ≤ 4. Without autoconcurrency, Φ_ℕ has no collisions (2 labels, n ≤ 4).

## Controls
| control | object | what the claim says there |
|---|---|---|
| C-lin | chain | Φ_ℕ(chain_n) = word, and Δ is deconcatenation: McBride list dissection / Joni–Rota incidence coalgebra of a chain. Chains have e(P)=1, so they have no collision partner and are resumable. |
| C-anti | antichain | One label: aⁿ ↦ n!·aⁿ = a^{⧢n}. The CK root-forest image k[x] (binomial Δ, Kock 2017) maps onto the one-letter shuffle (divided-power) bialgebra, an iso over ℚ but not over ℕ. a∥a ↦ 2aa. |
| C-N | N-poset | Φ_ℕ(N) = 5a⁴, with no collision among 4-element orders, so it is resumable there. 2+2 (6a⁴) collides with a;(a∥a∥a) and its dual, with different splits. Non-SP orders are covered by the species statement. |
| C-auto | (a;a)^∥3 vs (a;a)∥((a∥a);(a∥a)) | Separated by Φ_ℕ (90 vs 60), merged by Φ_𝔹. Counting fixes this pair but not V/Λ. |
| C-root | rooted order | V = a;(a∥a) is rooted, and its partner Λ is co-rooted. Counted logs cannot tell a root (the directed-container shape of Ahman–Uustalu) from a co-root. The failure is not about containers. |
| C-shadow | set level | The claim lives in the gap between linear and set level. Item 3 depends on multiplicities: the 𝔹 shadow with one label is resumable. Item 2 also depends on them: the 𝔹 shadow merges both pairs. So the claim does not survive the shadow unchanged and is bialgebraic in that weak sense. |
| C-prior | known results | **Weak.** The poset Hopf monoid and Lin: 𝐏 → 𝐋* are standard (Aguiar–Mahajan; Aguiar–Ardila, cited, not re-verified). Counted linearisations into the shuffle algebra are classical, close to Gessel/Stanley P-partitions and Malvenuto–Reutenauer. That pomsets without autoconcurrency are determined by their linearisations is attributed to Grabowski/Pratt (not verified). New: only the separation in items 3–4 and its reading for P17. |
| C-code | existing framework | `keyed_split`, `lin_restrict`, `lin_restrict_compl`, `osum_log`, `lin_determines` (KeyedLogs.lean); `logs_not_resumable`, `logAlg` (LogsFail.lean); `steps_not_resumable` (StepLogs.lean); `fold_split` (Fold.lean); `configParT` and the P17-theorems §3 rows; G5 card-1 (its Φ is the trace class, not the counted log). |
| C-trivial | generalisation | No generalisation is claimed. The new instance is V/Λ: a resumability failure for counted logs, with the smallest size (3 events, one label). Whether it is of independent interest is for the reviewer to judge. |
| C-reading | programmer | Recording how many runs produced each log (a profiler-style multiset of traces) separates the two mechanised counterexamples, but still cannot resume: from "2 runs of aaa" you cannot tell whether one finished `a` leaves `a∥a` or `a` pending. Keys (or start/finish events) are needed, not counts. Before this card, the reading was "sets lose information". The card sharpens it to "any unkeyed log count loses the pure-tensor structure of checkpoints". |

