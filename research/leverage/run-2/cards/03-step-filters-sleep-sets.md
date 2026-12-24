# Card 03 — What step-counting explorers can filter: the weak-order wall, and the cost of sleep sets

Seed 5. Status: Theorem A **proved** (and checked k ≤ 6); Theorem B **checked** (exhaustive n ≤ 4, partial
n = 5), proof sketch only; B is mostly set-level.

## Concurrency statement (one sentence)

An explorer that works with counts of k-step successors (sets of independent moves fired together) can
isolate the two-move paths on which the first move enables the second (cor:enabled), but no linear
combination of such step operators isolates causal chains of three or more moves; and the size of a
stateless sleep-set search tree on a lock-based fork-join program does not depend on the exploration
priority, while its number of sleep-blocked (wasted) leaves does.

## Imported theorems

- **Aguiar–Bergeron–Sottile 2006** (QSym is terminal; for a character φ, Ψ_φ(P) = Σ_α φ_α(P) M_α): the
  functionals p_α are the coefficients of Ψ_p for the antichain character p.
- **Hunt M1-1 item 3 / Féray** (cyclic inclusion–exclusion): ker Ψ_p = R_{1+2}, the weak-order kernel, whose
  quotient has basis the weak orders (2^{k−1} in degree k). Used in step 2 of the proof of A.
- **Godefroid 1996** (sleep sets) and **Abdulla–Aronis–Jonsson–Sagonas 2014** (optimal DPOR, sleep-set
  blocking) for the definitions in B; the conflicts note's thm:count for AO(P,G) = (−1)^n η(S(P,G)).

## Statement

Notation from s09-evaluation: on residual orders, L_j(P) = Σ over antichains S ⊆ min P with |S| = j of P∖S
(fire j independent moves), Cut_d(P) = Σ_{D∈J(P)} d(P|_D) P|_{D^c}, and Cut_e ∘ Cut_d = Cut_{d⋆e}. Put
p_j = indicator of the antichain A_j, and p_α = p_{α1} ⋆ … ⋆ p_{αr} for a composition α of k, so that
L_{αr}∘…∘L_{α1} = Cut_{p_α}. "The k-move paths on which each move enables the next" are selected by
Cut_{1_{C_k}}: such a path fires a down-set D of size k in which v_{i+1} has v_i as a predecessor, so D is a
chain, and each chain gives one path.

**Theorem A.** The operators of the form Σ c_α Cut_{p_α} (all linear combinations of compositions of step
operators, including Pref(h) = L(−h)^{-1} and L(h)) are exactly the Cut_d with d vanishing on the weak-order
kernel R_{1+2}. In degree k they form a space of dimension 2^{k−1}. For k = 2, Cut_{1_{C2}} = L² − 2L₂ is one of
them (cor:enabled). For every k ≥ 3, Cut_{1_{C_k}} is not.

**Theorem B (checked).** Let P be a causal order and G a conflict graph on incomparable tasks (dependent =
conflicting). Stateless DFS with sleep sets (Godefroid), exploring enabled tasks in a fixed priority order,
visits exactly the lexicographic normal forms of the trace prefixes. Hence

    nodes = Σ_{D∈J(P)} AO(P|_D, G|_D) = (AO ⋆ ζ)(P,G),     complete executions = AO(P,G) = (−1)^n η(S(P,G)),

both independent of the priority and multiplicative under ∥ (AO and ζ are characters of the conflicts
bialgebra). The number of sleep-blocked leaves depends on the priority. With η̃ the sign-twisted round
character, η̃ ⋆ (AO ⋆ ζ) = ζ gives the Cartier–Foata recursion Σ_{S} (−1)^{|S|} nodes(P∖S) = 1 over
nonempty-or-empty independent sets S ⊆ min P.

## Proof of A

1. Cut_d determines d: the coefficient of the empty order in Cut_d(Q) is d(Q). So operator identities are
   identities of functionals.
2. By ABS, Ψ_p(Q) = Σ_α p_α(Q) M_α, and the span of {p_α : α ⊨ k} is the dual of the degree-k image of Ψ_p.
   By M1-1 item 3 (Féray), ker Ψ_p = R_{1+2}, so the span is the annihilator of R_{1+2}_k, of dimension
   #weak orders of size k = 2^{k−1}.
3. The 1+2 straightening (a weak order has no induced 1+2) gives r = C2∥C1 − C1;A2 − A2;C1 + C3 ∈ R_{1+2}, and
   R_{1+2} is a ;-ideal, so r;C_{k−3} ∈ R_{1+2}. Among its four terms only C3;C_{k−3} = C_k is a chain, so
   1_{C_k}(r;C_{k−3}) = 1 ≠ 0. Hence 1_{C_k} is not in the span for k ≥ 3. For k = 2, 1_{C2} = p_{11} − 2p_2. ∎

Concurrency reading of step 3: modulo what step counts can see, the program "a two-step chain beside a lone
task" equals "fork then join" plus "join then fork" minus "three in a row". Any step-count filter that accepts
the three-chain must also accept something else in that combination.

## What it says on the concurrency side

cor:enabled is a two-step phenomenon. Filtering by "this move enabled the next" along longer paths needs
information that is not in any algebra of step counts: it needs happens-before itself (vector clocks, as in
DPOR race detection), or an operator for a shape of size 3. For sleep sets, Theorem B gives an exact,
priority-free cost model on lock-based fork-join programs: the number of explored nodes is the number of
Mazurkiewicz trace prefixes, computable as AO⋆ζ, and only the wasted (blocked) leaves depend on the
exploration order.

## Why it goes beyond the identification

The identification "step operators = ABS coefficients" is step zero; the content of A is the use of the kernel
R_{1+2} to rule out every three-step analogue of cor:enabled at once. Without the kernel one can only try and
fail coefficient by coefficient. B is mostly set-level (see shadow).

## Controls

| Control | A | B |
|---|---|---|
| C-lin C3 | the only 3-move path is the chain; 1_{C3} is still not in the step span (it fails on r, not on C3 itself) | nodes 4, complete 1, blocked 0 |
| C-anti A3 | no causal chains; step operators see antichains exactly | nodes 8, complete 1, blocked 3 for every priority |
| C-N | 1_{C4}(N) = 0; N is not weak, so its step image is a combination of weak orders | nodes 8, complete 1, blocked 2 or 3 depending on priority |
| C-V | V = A2;C1 is a weak order | nodes 5, complete 1, blocked 1 |
| Lock: A2 with one lock | — | nodes 5 = 1 + 2 + 2, complete 2, blocked 0; A3 with one global lock: nodes 16, complete 6 |
| C-shadow | survives: A is a statement about a linear span and a kernel | B dies: "sleep sets visit each trace prefix once" is a set bijection; the only algebra is AO = (−1)^n η∘S, already in the conflicts note |

## Status

- A: **proved** above; **checked** (`checks/check_sleep.py` (A)): rank of (p_α(Q)) = 2^{k−1} = #weak orders and
  1_{C_k} outside the span, all orders of size k = 3..6; inside for k = 2.
- B: **checked** (`checks/check_sleep.py` (B), 56 s): every order with n ≤ 4, every conflict graph on
  incomparable pairs, every priority order (216 programs, 0 failures); n = 5 with G ∈ {∅, all incomparable
  pairs, each single edge} and every priority (412 programs, 0 failures). Blocked counts depend on the
  priority in 131 and 307 of these programs. The lexicographic-normal-form claim has a proof sketch (induction
  on the word: t is in the sleep set at w exactly when w·t is not lex-minimal); not written out, and very
  likely known in the POR literature (Phase 4).
- Lean: A is ready to mechanise only after the ABS/Féray kernel statement exists; not proposed.

## Kill test

- A: none (proved). A weaker version would die if R_{1+2} were not the kernel of Ψ_p (contradicted by the
  rank check for k ≤ 6).
- B: a priority order with a different node count (none found), or a published statement of B (demotes it to
  known).

## Reverse pointer

Féray's cyclic inclusion–exclusion describes R_{1+2} by relations around cycles. Question on the concurrency
side: is there a "cyclic" reduction rule for explorers, a k-step de-duplication that removes exactly the paths
around Féray cycles, as L² − 2L₂ removes both paths around a square?

## Prior art

Searches 4 and 5 (numbering of the log in `IDEAS.md`).

**Mathematics: the kernel is known.** Féray, "Cyclic inclusion-exclusion" (SIAM J. Discrete Math. 2015,
arXiv:1410.1772; FPSAC 2016 / DMTCS "Cyclic inclusion-exclusion and the kernel of P-partitions") describes the
kernel of the map from posets to quasisymmetric functions. Theorem A is the following corollary of that kernel
together with ABS:
- the chain indicator is not a linear function of step counts for k ≥ 3;
- read for explorers, cor:enabled has no k-step analogue.

The corollary was not found stated.

**Concurrency: Theorem B is probably folklore.**
- Abdulla–Aronis–Jonsson–Sagonas (POPL 2014) describe sleep-set-blocked explorations and their dependence on
  the order of exploration.
- Herbreteau et al. (arXiv:2411.16921) combine lexicographic order with sleep sets.

No source states "nodes = number of trace prefixes = AO⋆ζ" outright. This is likely known in substance, so no
novelty is claimed for B.

**Not verified:** in step-sequence semantics, step sequences correspond to stratified (weak) orders
(Janicki–Koutny). This is cited from memory and gives the concurrency name of the weak rung that Theorem A
lives in.
