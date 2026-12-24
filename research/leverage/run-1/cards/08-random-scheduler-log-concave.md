# Card 08 — When does a task run under a random sequential scheduler? (Aleksandrov–Fenchel)

## Imported theorems
- **Stanley 1981** (J. Combin. Theory A 31), "Two combinatorial applications of the Aleksandrov–Fenchel
  inequalities": for x ∈ P, N_k(x) = #{linear extensions with x in position k} is log-concave in k.
- **Kahn–Saks 1984**: the two-element version (gaps between x and y), and the 3/11 balance theorem.

## Statement (definitions inline)
Mark x ∈ P. The one-hole pauses with x active are (D, D∪x) with x ∈ N_D. Then
N_k(x) = Σ_{|D|=k−1, x∈N_D} e(P|_D)·e(P|_{E∖D∖x}) = (δ^{⋆(k−1)} ⊗ 1_x ⊗ δ^{⋆(n−k)})Δ⁽²⁾(P, x),
i.e. one-hole dissections at x, weighted by sequential runs of the clowns and of the jokers.

**Claim 1 (imported, Stanley).** N_k(x) is log-concave in k, with no internal zeros.

**Claim 2 (PROVED, by contraction).** For an antichain A of size r, let N_k(A) count the runs in which A occupies
positions k,…,k+r−1 (r-hole pauses passed as a block). Then N_k(A) = r!·N_k(a*; P/A), where P/A
contracts A to one element a*. This is a poset, because A is an antichain so no cycle forms. So
N_k(A) is log-concave by Claim 1.

## Programming side
Under a uniformly random interleaving, the step at which a given task runs has a log-concave
(hence unimodal, gap-free) distribution. The same holds for the step at which a given set of independent
tasks is run as one batch. This rules out "bimodal" placement of a task under random linearisation,
whatever the dependency graph.

## Why this goes beyond an identification
Aleksandrov–Fenchel is genuinely needed: no elementary proof of Stanley's inequality was known for decades.
Chan–Pak–Panova recently gave a combinatorial-atlas proof; verify. The bialgebra contributes only the
expression through Δ⁽²⁾ and the contraction in Claim 2, which is δ-type batching from card 09.

## Controls
- **C-lin.** N_k(x) = [k = height(x)], trivially log-concave.
- **C-anti.** Uniform, N_k(x) = (n−1)!.
- **C-N** (checked by hand; a<c, b<c, b<d; runs abcd, abdc, bacd, badc, bdac). The position profile
  of a is (2,2,1,0), log-concave.
- **Shadow.** The content is a counting inequality. The theorem is imported; the bialgebra adds
  nothing linear.

## Status
Claim 1: imported. Claim 2: PROVED (by hand). The programming reading is new as far as known, but the
mathematics is Stanley's. **Survives weakly**: leverage is real, bialgebra centrality and novelty are low.

## Kill test
A published "task start time under random interleaving is log-concave" (kills novelty), or a dependence
of Claim 2 on A being consecutive in a fixed internal order (no: the r! factor handles all orders).

## Prior art
Not searched (outside the top five).
