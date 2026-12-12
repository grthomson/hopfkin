# Card S2-1: the Cell machine's run series is a bialgebra map whose kernel is exactly the 2+2 relations

## Statement
Posets: finite strict orders (one label, up to isomorphism; the labelled version is the same).
V = Q{posets} with the P17 bialgebra structure: product ∥ (disjoint union), coproduct
Δ P = Σ_{D down-closed} P|D ⊗ P|Dᶜ.
A complete run of the Cell machine of P (Machine.lean: start a pending x whose predecessors are
done, or terminate an active x) is recorded as a pointer ST word: '+' per start, k per
termination of the k-th started slot. W = Q{pointer words}, with shuffle product (slots renumbered
in start order) and coproduct = deconcatenation at balanced prefixes (no slot left open).
Φ(P) = Σ_{complete runs r} word(r).

(A) Φ: V → W is a bialgebra morphism (∥ ↦ shuffle, Δ ↦ balanced deconcatenation); also
Φ(P;Q) = Φ(P)·Φ(Q) (concatenation). The coefficient of w in Φ(P) is ext(P, I_w), the number of
order-preserving bijections from P onto the interval order I_w read off w.
(B) ker Φ = R_{2+2}, the span of P − P[a<d] − P[c<b] + P[a<d, c<b] over induced 2+2's
(a<b, c<d) of posets P (P[..] = transitive closure with the pairs added). R_{2+2} is a bi-ideal.
The quotient V/R_{2+2} is a bialgebra with basis the interval orders. Its coproduct is the P17
configuration coproduct unchanged, its product is ∥ followed by 2+2 straightening, and Φ
embeds it in W.
(C, conjectured) Φ is injective on span(series-parallel posets): span(SP) ∩ R_{2+2} = 0.

Ladder (same proof as B): the letter observation (linear orders) has kernel R_{1+1}. The step
observation (weak orders, the P-partition/QSym level) has kernel R_{1+2}. The ST/Cell observation
(interval orders) has kernel R_{2+2}. Only the ST level is conjecturally faithful on SP.

## Structure used
Product ∥ and coproduct Δ (Config): Φ is a morphism for both, and the coideal half of "R is a
bi-ideal" comes from Δ. Sequencing ; is used for the concatenation law. Antipode: not used. Cointeraction: not used.

## Controls
| control | object | what the claim says there |
|---|---|---|
| C-lin | chain n | Φ(chain) = the single word (+0)(+1)…: one run. Restricted to chains, Δ and balanced deconcatenation are both the deconcatenation of a chain into a down-set and an up-set, i.e. Joni–Rota's incidence coalgebra of the chain. Chains are interval orders, so they are basis elements of V/R. No McBride (list dissection) content. |
| C-anti | antichain n | Φ(Aₙ) = (+0)^{⧢n}, the shuffle power. Antichains span the image of the CK core on forests of single vertices, i.e. Q[x] with x primitive (Kock 2017). Φ embeds this Q[x] into W via x ↦ "+0". Antichains are interval orders, so no relations. |
| C-N | N (a<b, c<d, a<d) | N is an interval order, so Φ(N) is a basis vector of the image. N is the term that makes the smallest kernel vector non-SP: (2+2) − 2N + bowtie ∈ ker Φ (n=4), where 2+2 and bowtie are SP. Meaningful, and it is why (C) is not trivial: span(SP) ∩ R = 0 needs the N terms never to cancel. |
| C-auto | (a;a)∥(a;a)∥(a;a) vs (a;a)∥((a∥a);(a∥a)) | Separated: the ST multisets differ (478 words occur only in the first). This is weak evidence, because the linear-extension counts (90 vs 60) already separate the pair. Both are SP, so this is an instance of (C). |
| C-root | rooted forests | Forests are SP, so this is (C) restricted. Injective, checked n ≤ 5 (20/20). The step level is not injective on forests (n=4 relation). No directed-container (Ahman–Uustalu) content is claimed. |
| C-shadow | set level: supp Φ(P) = set of ST traces | On labelled posets the set level is trivially injective on all posets, since P is the intersection of its interval extensions, and it has no kernel, quotient or straightening. Statement (B) is an exact linear relation (2+2 ≡ N + N′ − bowtie) with no set-level counterpart, and (A)'s coideal property needs linearity. The claim does not survive the shadow unchanged, so it is bialgebraic. Aceto's set-level separation of SP by ST traces is the shadow of (C), and (C) is strictly stronger. |
| C-prior | known results | The poset bialgebra and its map to QSym are Schmitt / ABS (terminality). The step-level kernel R_{1+2} is the QSym/P-partition level and may overlap Féray's cyclic inclusion–exclusion (kernel of P-partition maps). That literature was not checked; no novelty is claimed there. Interval-order counting and Fishburn's 2+2 characterisation are classical. ST traces: Aceto 1991 (set level). Lodaya–Weil: set-level rational SP languages, not linear. Not checked: whether the interval-order quotient bialgebra V/R_{2+2} or the ST-word target W appears in the literature (e.g. ascent-sequence or Fishburn Hopf algebras). Joni–Rota, Takeuchi, Cartier–Foata and Kock appear only as the C-lin/C-anti reductions. |

## Status
- (A): proved (written, derivations.md Lemma 1, Theorem A). Checked: coefficient law, coalgebra
  law and shuffle law for all posets n ≤ 4 (runs.py 1–3, 0 failures). Not in Lean. It uses the
  mechanised `cellParT` / `reach_iff_cell` facts only informally.
- (B): proved (written, Theorem B). The inclusion–exclusion core is mechanised as
  `S2.straighten22` (Straighten.lean, `lake env lean` exit 0, no sorry; axioms propext, choice, Quot.sound). The following steps are
  written only, not in Lean: transitive closure (preserving into a transitive K), acyclicity of
  the added relations, termination of straightening, Fishburn (2+2-free = interval), existence of
  an interval representation, and triangularity. Checked: dim ker = #posets − #interval orders
  (1 at n=4, 10 at n=5), and the 28 2+2 relations at n=5 span the kernel.
- (C): conjectured. Checked: unlabelled n ≤ 5, labelled n ≤ 4, two labels n ≤ 4, forests n ≤ 5.
  No proof. Heyneman–Radford reduces it to injectivity on primitives of span(SP), which has full
  ST rank for n ≤ 5, but that is still a check.

## Kill test
(B) dies if some 2+2 relation has nonzero Φ, or if some kernel vector at n = 6 is not in R_{2+2}.
The written triangularity argument rules this out, so the test is really of that proof.
(C) dies on an SP linear combination in R_{2+2}: compute rank of ext(SP_n, interval_n) at n = 6
(not run, per the size budget).
(A) dies on any poset whose run words fail the balanced-cut bijection.

## Why a PL person would care
Read as an observational semantics of pomset programs, the result is as follows. Interleaving
(letter) derivatives and step derivatives cannot tell series-parallel programs apart linearly.
The Cell machine, whose states are the P17 cells and whose moves are start and terminate with
the identity of the terminating thread, gives a weighted ST-trace semantics. That semantics is a
bialgebra map (a parallel program's traces are the shuffle of its components' traces, and
checkpointing a program is cutting its traces at quiescent points). Its exact equational kernel
is one local rewrite: 2+2 ≡ N + N′ − bowtie. So the quotient by "observationally equal as
weighted ST-trace sets" has a basis of interval orders, with an explicit normal-form
(straightening) procedure. This tells a tool builder what weighted ST-testing can and cannot
distinguish. If (C) holds, it is a fully abstract linear semantics for series-parallel programs.
