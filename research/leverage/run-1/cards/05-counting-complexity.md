# Card 05 — Counting resumable states is #BIS-hard; signed counts are free

## Imported theorems
- **Provan–Ball 1983** (SIAM J. Comput. 12): counting antichains (equivalently down-sets) of a poset is #P-complete.
- **Dyer–Goldberg–Greenhill–Jerrum 2004** (Algorithmica 38), "The relative complexity of approximate
  counting problems": #BIS is AP-equivalent to counting down-sets of a poset (#DownSets).
  Stated from memory; verify.
- **Karzanov–Khachiyan 1991; Bubley–Dyer 1999**: the number of linear extensions has an FPRAS
  (rapidly mixing Markov chain).

## Statement (definitions inline)
For a finite order P (a task graph):
- the number of consistent checkpoints is |J(P)| = ζ^{⋆2}(P);
- the number of resumable fold states (thm:exact) is |J(K_t)|;
- the number of pauses is f_P(1,1,1) = Σ_{antichains B} 2^{|B|};
- the number of sequential runs is e(P) = δ^{⋆n}(P).

**Claim 1 (PROVED, given DGGJ).** Approximating |J(P)| within a factor 1 ± ε is #BIS-hard under AP-reductions.
It is therefore not believed to have an FPRAS, while e(P) has one.

**Claim 2 (PROVED for height-2 orders, given DGGJ and the hard-core #BIS results).** Approximating the
number of pauses is also #BIS-hard. For height-2 orders the pauses are weighted independent sets
(activity 2) of a bipartite graph. *Caveat:* the precise #BIS-hardness of the hard-core model at activity 2
on unbounded-degree bipartite graphs needs checking.

**Claim 3 (PROVED, trivial).** The signed counts are exact and free: f_P(a,−a,b) = b^n, and
Ω_P(−1) = (−1)^n [P antichain].

## Programming side
Estimating the size of the state space a resumable or checkpointing runtime may have to store (all
consistent snapshots, all pauses) is as hard as #BIS, i.e. believed to have no FPRAS. Estimating the
number of interleavings a model checker would explore without partial-order reduction is easy.
The antipode is what makes the paper's signed counts trivial: the same object is hard to count
unsigned and free to count with the fermionic sign.

## Why this goes beyond an identification
The complexity class is genuinely imported. The bialgebra contributes only the observation that the
hardness disappears under the antipode's signs.

## Controls
- **C-lin.** All counts are polynomial (n+1 cuts).
- **C-anti.** 2^n cuts and 3^n pauses, both closed form. Hardness needs mixed structure.
- **C-N.** 8 cuts; nothing nontrivial at a fixed size (complexity is asymptotic). The control is vacuous.
- **Shadow.** Claim 3 needs signs. Claims 1–2 are statements about counting, imported rather than
  bialgebraic.

## Status
Claim 1: PROVED from DGGJ, but the citation needs verifying. Claim 2: plausible, partly OPEN. Claim 3: PROVED.

## Kill test
An FPRAS for #DownSets (would collapse #BIS), or a published statement that already says "counting
consistent global states of a distributed computation is #BIS-hard". The latter kills novelty only.

## Prior art (Phase 4; 2 standard searches)
Searched:
- DGGJ ∧ #BIS ∧ downsets;
- counting consistent global states ∧ #P-complete.

Found:
- DGGJ, Algorithmica 38(3) 471–500 (2004; Warwick report 2000). #BIS is complete for #RHΠ₁, and
  #DownSets is AP-reducible to #BIS. The reverse reduction, which is what Claim 1 needs, is stated in later
  papers as interreducibility, but I did not see the theorem itself. Verify in the PDF.
- No source on the counting complexity of consistent global states as such.

**Verdict: the mathematics is classical, the programming reading was not found, and Claim 1's direction
needs checking.**
