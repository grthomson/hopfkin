# G2 card 1: status structures are time-window schedules. Good R = FIFO (non-nested) windows, which see semiorders. The ST kernel needs nested windows.

## Statement
A *window family* W is a finite set of time windows [l_s, r_s) with l_s ≤ r_s. Its allowed-pairs relation is
R(s,t) ⟺ r_s ≤ l_t ("s finishes before t starts"). A window with l = r is instantaneous, and only those
are self-allowed. A *state* of a finite order P is f: P → W with x<y ⇒ R(fx, fy), i.e. a schedule
of P in which every dependence finishes before its dependent starts. χ_W(P) = Σ_states Π_x y_{f(x)} is the
state series, weighted by the status of each position.
1. **Good = FIFO.** A relation on a status chain is good (StatusGood.lean: R ⊆ ≤, closed under enlarging
   intervals) iff it is the R of a *proper* window family: no window strictly inside another, so a position
   that starts earlier finishes no later. Configurations {instant, instant}, cells {instant, window,
   instant}, n-stage plans and strict step schedules are instances.
2. **Convolution = running one schedule after another.** (χ_{W₁} ⊗ χ_{W₂})∘Δ = χ_{W₁·W₂}, where W₁·W₂
   places W₂ strictly after W₁. So |Config| = ζ*ζ, the graded cell series = ζ * α_x * ζ (ζ = one
   instant, α_x = one window weighted x), and grade 1 = McBride's dissections.
3. **One matrix law for all window families.** Index states by (first start, last finish). Then
   M_{P;Q} = M_P · [U ≤ L′] · M_Q, and M_{P∥Q} is the min–max convolution. For proper families this is
   `Mx_seq` / `Mx_par` / `glue_good`.
4. **Kernels.** The common kernel of all good state series is R_{2+2} + R_{3+1}: a bi-ideal whose
   quotient bialgebra has basis the semiorders. The common kernel of all window state series is R_{2+2},
   the ST kernel of S2S8 Part II. Φ (the pointer-ST run series) is the squarefree part of χ_{Int_{2n}},
   all integer windows in [0, 2n). So the ST kernel does **not** follow from the matrix law for any good
   R. It follows from the same law once nested windows are allowed, i.e. once completion order is not
   FIFO. That is exactly when ST words need slot pointers.

## Kind
(a) Unification: good R, the cell/config/dissection series, the matrix laws and the ST kernel are one
statement about window schedules. Secondary (c) Extension: nested-window families and the semiorder
quotient.

## Structure used
Product ∥ (characters multiplicative; kernels are ideals). Coproduct Δ (convolution = concatenation;
coideal half of both bi-ideals). Linearity: the weighted coefficients and the kernel statements. Ordinal
sum ; for the matrix law. No antipode, no cointeraction.

## Controls
| control | object | what the claim says there |
|---|---|---|
| C-lin | chain n | Chains are semiorders, so they are basis elements of both quotients. ζ*ζ(chain n) = n+1 is McBride's list splits. ζ*α₁*ζ(chain n) = n is McBride's dissections (one focus). Δ on chains is Joni–Rota deconcatenation. |
| C-anti | antichain n | χ_W(A_n) = (Σ_s y_s)^n. On antichains, χ_W is the algebra map of Q[x] (x primitive; Kock 2017 core image) sending x to Σ_s y_s, and concatenation adds the status sums. No relations: antichains are semiorders. |
| C-N | N (a<c, b<c, b<d) | N has height 2, so it is a semiorder and a basis vector of both quotients. 2+2 ≡ N + N′ − bowtie in both. The quotients first differ at 3+1, not at N. |
| C-auto | (a;a)^∥3 vs (a;a)∥((a∥a);(a∥a)) | Separated already by a good structure: the strict 6-chain (R = <) gives ext = 90 vs 60. Not new evidence; both contain 2+2 and are straightened in both quotients. |
| C-root | rooted orders | No directed-container (Ahman–Uustalu) content. Rooted r;Q gives M_{r;Q} = M_r·[U ≤ L′]·M_Q: the root's window precedes all of Q's. |
| C-shadow | set level | Item 2 is a bijection of states, so it survives at set level (ornament there). Items 1 and 3 are also set-level. Item 4 is not: the kernels, the bi-ideals, the semiorder/IO quotients and "Φ = squarefree part" are linear statements, and R4 shows the weights matter (unweighted hom counts have a larger kernel). The bialgebraic content is item 4. |
| C-prior | known results | ζ^{*m} = order polynomial and α^{*m} = strict order polynomial (Stanley P-partitions; ABS characters). "Convolution of hom-count characters = ordinal sum of targets" is likely folklore. Fishburn (2+2), Scott–Suppes (unit intervals), Wine–Freund (Catalan semiorders) are classical. Not checked: whether the semiorder quotient bialgebra V/(R_{2+2}+R_{3+1}) or the FIFO/pointer reading is in the literature. Not Joni–Rota/Schmitt/Takeuchi (no antipode); not Lodaya–Weil (set level). |
| C-code | existing framework | Unifies `Good`, `glue_good`, `good_of_glue` (StatusGood.lean), `Mx_seq`, `Mx_par` (StatusMatrix.lean), `hom_par`, `hom_seq`, `glue_iff`, `configHom`, `cellHom` (Classifier.lean), P17-theorems §5 rows (including the Catalan(m+1) count, `haskell/explore/Status.hs`), and S2S8 Part II (B) ker Φ = R_{2+2}. Explains the Δ9 C2 note that "at most one active" is not a status structure. |
| C-trivial | generalisation | New instances: (i) nested-window families (e.g. Int_{2n}), outside the good class, whose squarefree states are exactly the pointer ST runs; (ii) the semiorder quotient bialgebra, the image of all good structures. Both are of independent interest. |
| C-reading | programmer | A status structure is a scheduling discipline: each status is a time window, and a state is a schedule in which every dependency finishes before its dependent starts. Good structures are exactly FIFO disciplines, where whatever started first finishes first. FIFO observations cannot distinguish posets beyond semiorders. To see interval orders (the full ST observation), tasks must be allowed to finish out of order, which is why ST logs need slot pointers. Before this, "good" was a technical gluing condition and the ST kernel came from a separate argument. |

## Status
- Item 1: proved (written), checked m ≤ 5.
- Item 2: proved (bijection), checked on all posets n ≤ 4 for 16 pairs of families.
- Item 3: proved (written), checked |P|, |Q| ≤ 3 on three families.
- Item 4: proved (written). This relies on the S2S8 reproof steps (ii)–(iv) and on Scott–Suppes (cited, not
  reproved). Kernel dimensions were checked: good kernel 2 and 21 at n = 4, 5 (= #posets − #semiorders);
  window kernel 1 at n = 4 (Int_k, k ≤ 6). n = 5 was not run for windows.
- Nothing is mechanised. Lean covers only the proper case (`glue_good`, `Mx_seq`) and not the window
  generalisation.

## Kill test
Any of the following would refute the card:
- a good R whose weighted state series does not kill some 3+1 generator;
- a good-kernel dimension ≠ #posets − #semiorders at n = 6 (318 − 132);
- a window family whose state series does not kill a 2+2 generator;
- a failure of (χ_{W₁}⊗χ_{W₂})Δ = χ_{W₁·W₂} for gapped concatenation.

## Why a PL person would care
It turns the "allowed pairs" parameter of the cell machine into an operational choice: how long a step
occupies its slot, and whether steps may finish out of order. The choice determines exactly which
concurrency observations are possible: FIFO sees semiorders, non-FIFO with pointers sees interval orders.
Sequencing two schedulers is convolution in the checkpoint bialgebra.
