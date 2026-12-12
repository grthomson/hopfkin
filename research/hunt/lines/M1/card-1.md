# M1 card 1: Observation semantics are classes of target shapes closed under ; and sub-runs. The ext pairing is the one universal map. QSym is only the step rung.

## Statement
"Bialgebra" here is the Hopf-algebraic notion (product and coproduct on a vector space). It is not
Turi–Plotkin. No antipode is used.

V = Q{iso classes of finite posets, one label}, with product ∥ (disjoint union) and the P17
checkpoint coproduct Δ_↓P = Σ_{D downset} P|D ⊗ P|Dᶜ. V′ is the same space with product ; (ordinal
sum) and coproduct Δ_res Q = Σ_{S ⊆ Q} Q|S ⊗ Q|Sᶜ over all subsets. ext(P,Q) is the number of
order-preserving bijections P → Q.

0. **Universal map.** ⟨P,Q⟩ = ext(P,Q) is a perfect bialgebra pairing of (V,∥,Δ_↓) with (V′,;,Δ_res).
   That is, P ↦ ext(P,·) is a bialgebra isomorphism V ≅ (V′)^{graded dual}. The key identities are
   Σ_D ext(P|D,Q₁)ext(P|Dᶜ,Q₂) = ext(P,Q₁;Q₂) and ext(P∥P′,Q) = Σ_S ext(P,Q|S)ext(P′,Q|Sᶜ).
1. **Rungs.** For an iso-closed class C ∋ ∅ of "target shapes", let K_C = ∩_{Q∈C} ker ext(·,Q). Then:
   - V = span(C) ⊕ K_C, so dim K_{C,n} = #posets_n − #C_n.
   - K_C is a ∥-ideal ⟺ C is hereditary (closed under induced subposets).
   - K_C is a Δ_↓-coideal ⟺ C is closed under ;.
   - For hereditary C, being ;-closed ⟺ C = Forb(F) with every F ∈ F ;-irreducible (its incomparability
     graph is connected).
   - In that case V/K_C is a bialgebra with basis C. Its coproduct is Δ_↓, unchanged. Its product is ∥
     followed by straightening. Its graded dual is span(C) ⊂ V′, free associative on the ;-irreducibles of C.
2. **Tower.** C ⊆ C′ ⇒ K_{C′} ⊆ K_C. The hunt's ladder is the chain of classes
   chains ⊂ weak orders ⊂ semiorders ⊂ interval orders ⊂ all, i.e. Forb(1+1) ⊂ Forb(1+2) ⊂ Forb(2+2, 3+1)
   ⊂ Forb(2+2) ⊂ Forb(∅). Each kernel is read off from its forbidden patterns:
   K = R_{1+1} (Log), R_{1+2} (St, Féray), R_{2+2}+R_{3+1} (good status series, G2), R_{2+2} (pointer ST, S2S8).
3. **Where ABS sits.** On the weak rung, h_n := ext(·,A_n)/n! gives Ext_weak ≅ NSym and V/K_weak ≅ QSym.
   The quotient map is the ABS map of the antichain character ζ(P) = [P antichain], i.e. St. Every ABS map
   V → QSym has rank ≤ 2^{n−1} = #weak orders_n in degree n, so no character reaches the semiorder or
   interval rung: at n = 4 the kernel has dimension ≥ 8, against 1 for R_{2+2}.
4. **New rungs.** Series-parallel = Forb(N), width ≤ k = Forb(A_{k+1}). Both give bi-ideals with quotient
   bases SP posets and width-≤k posets. Rooted forests (CK shapes) are hereditary but not ;-closed. Their
   K is an ideal and not a coideal.

## Kind
(d) Abstraction: a characterisation (hereditary + ;-closed ⟺ bi-ideal of this form) that makes each
rung of the ladder canonical, and that names the universal map (the ext duality, not QSym). Secondary (a):
the four kernel results become instances of one statement. Secondary (c): the SP and width-k rungs.

## Structure used
Product ∥: ideal half, via the dual coproduct Δ_res. Coproduct Δ_↓: coideal half, via the dual product ;.
Ordinal sum ;: the dual product, and the characterisation. Linearity: kernels, triangularity, duality.
No antipode, no cointeraction.

## Controls
| control | object | what the claim says there |
|---|---|---|
| C-lin | chains | Chains = Forb(1+1) form the bottom rung. Ext_chain = Q[c] with c primitive. Its dual V/K_chain is the divided-power bialgebra, and P ↦ e(P)·chain is the linear-extension count. On chains, Δ_↓ is Joni–Rota/McBride list splitting. No new content. |
| C-anti | antichains | ext(P,A_n) = n![P antichain]. These functionals generate the weak rung (NSym), and on antichains V restricts to Kock's Q[x]. The class of antichains is hereditary but not ;-closed, so its K is an ideal and not a coideal (Δ chain₂ ∋ pt⊗pt). This control separates (2) from (3). |
| C-N | N | N is ;-irreducible, and Forb(N) = SP is a new rung. Its n=4 kernel is one 8-term relation, N ≡ (7 SP posets). In the IO rung N is a basis element, and 2+2 ≡ 2N − bowtie. N separates the SP and IO rungs. |
| C-auto | (a;a)^∥3 vs (a;a)∥((a∥a);(a∥a)) | Every rung contains the chains, so K_C ⊆ K_chain. The pair has 90 vs 60 linear extensions, so every rung separates it. This is not evidence for the card, and the set-level merge (`steps_not_resumable`) is outside this linear framework. |
| C-root | rooted forests | Hereditary but not ;-closed (pt;(pt∥pt) is not a forest). So "count embeddings into forests" is a ∥-congruence that is not checkpoint-compatible (checked: ideal True, coideal False). No directed-container content. |
| C-shadow | Boolean semiring | Over 𝔹, ext becomes "P has an extension in C". That map is not linear and has no kernel, complement or dimension count. The triangularity step needs ext(Q,Q) = |Aut Q| to be invertible. The card is linear content. |
| C-prior | known results | ABS (QSym terminal; the weak rung is its image). Féray (cyclic inclusion–exclusion, R_{1+2}). Fishburn, Scott–Suppes (pattern characterisations). Malvenuto–Reutenauer, Foissy, FMP (double-poset and finite-topology pairings): the ext pairing between ∥/Δ_↓ and ;/Δ_res is plausibly in this literature (not verified). Not found as far as checked: the bi-ideal criterion (hereditary ⟺ ideal, ;-closed ⟺ coideal) and the reading of the semantics ladder as a lattice of Forb(;-irreducible) classes. |
| C-code | existing framework | Covers `configParT` (∥ bialgebra structure on V), P17-theorems §1 Möbius rows (`mobius_*`: ζ₁ has inverse Σ(−1)^n h_n, inside the weak rung), §3 `logs_not_resumable` / `steps_not_resumable` (set-level, outside), S2S8 Part I(3) and Part II(B), and G2 card item 4. Mobius.lean is the C = weak instance on small posets. |
| C-trivial | generalisation | New instances: Forb(N) (SP: the fork-join rung, 48 shapes at n=5) and width ≤ k (bounded-parallelism rung). Both are bi-ideals by the theorem, checked n ≤ 5. The criterion also explains the failures: forests and antichains. |
| C-reading | programmer | An observation semantics is "count the ways the program's dependency order can be scheduled as a shape from C". It is compositional for ∥ exactly when sub-schedules of allowed shapes are allowed. It is compatible with checkpoints exactly when allowed shapes can be run one after another. The ladder (interleavings, steps, FIFO windows, ST) is one choice of C at each rung, and QSym only reaches the step rung. Before this, each rung needed its own kernel proof. |

## Status
- 0, 1, 2 (the tower/inclusion part) and 4: **proved** (written, derivations.md). The proof uses triangularity, the
  two ext identities and finite-dimensional graded duality.
- The kernel identifications in 2 cite S2S8 reproof (R_{2+2}), G2 item 4 (semi), and prior-art (Féray, R_{1+2}). They are
  **checked** n ≤ 5 (generator spans = K_C).
- 3: **proved** (written). The rank bound is dimension counting.
- **Checked** (`python research/hunt/lines/M1/check.py`): the pairing identity for all P ≤ 5, and (1)–(3) for 7 positive
  and 4 negative classes at n ≤ 5.
- Nothing is mechanised.

## Kill test
- A hereditary ;-closed C and P, |P| ≤ 6, with Δ_↓(K_C) ⊄ K_C⊗V + V⊗K_C.
- A failure of Σ_D ext(P|D,Q₁)ext(P|Dᶜ,Q₂) = ext(P,Q₁;Q₂).
- A character ζ with rank Ψ_ζ,n > 2^{n−1} (impossible by dimension; would indicate a definitional error).
- Prior art stating the hereditary/;-closed bi-ideal criterion for ext kernels would demote (d) to known.

## Why a PL person would care
It replaces four separate kernel proofs (interleaving, step, FIFO window, ST) by one rule for choosing
an observation: pick the shapes your observer can see. Closing them under sub-schedules gives
compositionality, and closing them under sequencing gives checkpoint compatibility. The equational
theory is then "forbid the ;-irreducible shapes you cannot see". This gives new principled observers
at once: fork-join (SP) and k-processor (width ≤ k). It also shows that QSym, the textbook universal
target, only sees step semantics.
