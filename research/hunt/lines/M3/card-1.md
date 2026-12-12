# M3 card 1: the Cell machine as a GSOS law, and the in-flight 2+2 kernel

## Statement
"Bialgebra" has two meanings here.
- **TP-bialgebra** (Turi–Plotkin): an algebra for a syntax functor Σ and a coalgebra for a behaviour B on the
  same carrier, compatible with a GSOS law ρ: Σ(X × BX) → B T X.
- **Hopf-sense bialgebra**: V = Q{posets} with product ∥ and the checkpoint coproduct Δ. No antipode is used.

Let Σ_M have constants a, a⁺, 0 (pending, active, done), a binary `;`, and a binary ∥_m for each
m ∈ {L,R}*. The word m records which side each currently active slot is on, in start order. Let
B X = P_f(Lab × X) × 2, where Lab = {+a} ∪ {−i}, −i ends the i-th currently active slot, and 2 is the done flag ✓.

1. **(GSOS)** The Cell machine is given by a positive GSOS specification over Σ_M (derivations D1). The
   complete-run series of an initial SP term, rewritten with absolute pointers, is the S2S8 pointer-ST map Φ.
   The annotation m is needed: over the plain syntax {atoms, ∥, ;} there is no labelled transition system
   on terms with pointer labels. Witness: the term a⁺ ∥ b⁺ is reached by two start orders, and "end slot 0"
   ends a different action in each.
2. **(In-flight kernel; extension of S2S8 (B))** A machine state is a cell plus the start order of its active
   positions. It is determined by a *marked poset*: the residual order R on the positions not yet done,
   together with its active positions o_1..o_k (minimal and pairwise incomparable, in start order).
   Its continuation series is
   Φ(R; o) = Σ_w ext_o(R, I_w) w.
   Here w ranges over pointer words in which slots 0..k−1 are already open, and ext_o counts the
   order-preserving bijections R → I_w with o_i ↦ slot i. Then:
   - ker Φ on marked posets is the span of the marked 2+2 relations R − R[a<d] − R[c<b] + R[a<d, c<b];
   - the marked interval orders form a basis of the quotient;
   - for k = 0 this is S2S8 (B).
3. **(Congruence)** Every rule is linear in each argument. So ker Φ on states is a congruence for ∥_m and ;.
   This is the linear (run-counting) form of the TP theorem. The TP theorem gives only this ideal half of S2S8's
   bi-ideal. The coideal half (resumability) holds because states reached after a balanced prefix are
   quiescent, and quiescent states are initial terms of P|Dᶜ (`cellConfig`, `reach_config`). The Hopf-sense
   Δ_W is the TP behaviour iterated along balanced prefixes.

## Kind
(c) extension (item 2: the S2S8 kernel theorem extended from initial terms to every in-flight machine state),
with an (a)-style reading (item 3: which half of the Hopf-sense bi-ideal comes from the TP-bialgebra).

## Structure used
Product ∥ (as ∥_m on states), sequential composition ;, coproduct Δ (item 3 only), linearity over Q. No antipode.

## Controls
| control | object | what the claim says there |
|---|---|---|
| C-lin | chain | One run per state. A chain state has at most one active position, so m is trivial. The series is a single word, and Δ_W on it is Joni–Rota deconcatenation of a chain (McBride's list splits). No new content. |
| C-anti | antichain Aₙ with k marked | Series (pre-opened k slots) ⧢ (+0)^{⧢(n−k)}. Marked antichains are interval orders, so there are no relations. For k = 0 this is the CK-core Q[x] image (Kock 2017), as in S2S8. |
| C-N | N (a<b, c<d, a<d) with marks | N is an interval order with every admissible marking, so it is a basis vector. The smallest marked kernel vectors occur at n = 4, one per k ∈ {0,1,2} (marking 2+2's minima). Checked: 2, 2, 2 generators for k = 0, 1, 2. |
| C-auto | (a;a)∥(a;a)∥(a;a) vs (a;a)∥((a∥a);(a∥a)) | Separated at k = 0, as in S2S8 (linear-extension counts 90 vs 60). The in-flight statement adds nothing for this pair. |
| C-root | rooted order r;Q | The state after starting r has one mark, r, with Q above it, so Φ(r;Q; r) = "0"·Φ(Q) shifted. Directed containers (Ahman–Uustalu) focus a single position with its up-set. Here the focus is an ordered antichain of active positions, which the m annotation records. That is not a directed container. |
| C-shadow | set level (supports, powerset GSOS) | Item 1 survives (an ST-trace GSOS exists at set level), and so does the congruence in item 3. That part is not bialgebraic in the Hopf sense, and the card says so. Item 2 dies at set level: there is no kernel or straightening there (S2S8 C-shadow), so item 2 needs linearity. |
| C-prior | known results | ST semantics and ST-bisimulation congruence: van Glabbeek–Vaandrager; Busi–van Glabbeek–Gorrieri; Aceto–Hennessy; Bravetti–Gorrieri (indexed ST labels). The GSOS format and its congruence theorem: Turi–Plotkin 1997, with the weighted/linear form from Klin 2009 and Rutten's behavioural differential equations. Fishburn for interval orders. Not checked: whether the ∥_m annotation already appears in those ST papers (likely close). The marked-interval-order kernel was not found in the literature checked; this is not a novelty claim. |
| C-code | existing framework | Rows: `reach_iff_cell`, `reach_config`, `fill_complete` (Machine.lean); `cellParT`, `cellSeqT`, `cellPar_face` (CellLaws.lean, read as one-step rules); `cellConfig` (Cell.lean); `inflight_split` (P17 §9, an in-flight checkpoint); S2S8 Part II (A), (B). |
| C-trivial | generalisation | The new instance is in-flight states (k ≥ 1). They are what a scheduler actually checkpoints mid-step. Counts at n = 5: k = 1: 101 marked posets, 84 classes; k = 2: 106, 87; k = 3: 63, 54. Weak: the proof is S2S8's proof with marks, and its interest stands or falls with in-flight checkpointing. |
| C-reading | programmer | A paused program, with some actions running in a known start order, can be replaced by any formal combination with the same continuation series, in any parallel or sequential context. Exactly the marked 2+2 swaps preserve that series. The current reading covers only programs that have not yet started (or are quiescent). The improvement is to snapshots taken mid-step. |

## Status
- Item 1. Checked: all 275 SP terms with ≤ 5 atoms, one label (`gsos.py` (1)). Proof sketch: rules = `cellParT`/`cellSeqT` plus start order; no Lean. The witness is proved.
- Item 2. Proved (written proof, derivations D2: S2S8 reproof steps (i)–(iv) with marks). Checked: all n ≤ 5 and all k, with rank = #marked IO and every marked 2+2 generator killed (`gsos.py` (2)).
- Item 3. Proved (standard: bilinear behavioural differential equations, plus S2S8 (A) and `reach_config`). Not mechanised.
- No Lean was written.

## Kill test
Find a marked poset (n ≤ 6) whose continuation series is not a combination of marked interval orders' series.
Or find a state pair related by a marked 2+2 swap whose series differ. Either kills item 2.
Separately, if a cited ST paper already gives the ∥_m-indexed GSOS, item 1 becomes prior art; the card then
rests on item 2 alone.

## Why a PL person would care
It answers "is ST/pointer-trace equivalence a bialgebraic (Turi–Plotkin) congruence?": yes, but only after
annotating ∥ with start order. It also separates the two "bialgebra" notions precisely: TP congruence gives
∥/;-compatibility, while resumability (the Hopf coideal) is a separate quiescence property. The in-flight kernel
extends the 2+2 characterisation from programs to running programs.
