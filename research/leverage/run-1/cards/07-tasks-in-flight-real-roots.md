# Card 07 — Tasks in flight: real roots for claw-free programs, and a log-concavity counterexample

## Imported theorems
- **Chudnovsky–Seymour 2007** (JCTB 97): the independence polynomial of a claw-free graph has only real roots.
- **Harper 1967 / Pitman 1997**: a probability generating function with only real roots is the law of a
  sum of independent Bernoulli variables. This gives a CLT and concentration.
- **Newton's inequalities**: real-rooted implies ultra-log-concave.

## Statement (definitions inline)
Let c_k(P) be the number of pauses with exactly k active positions, and c_P(z) = Σ_k c_k z^k = f_P(1,z,1).
Since D ↦ N_D = min(P∖D) is a bijection from cuts to antichains,
c_P(z) = Σ_{antichains B} (1+z)^{|B|} = I(Comp(P), 1+z),
where Comp(P) is the comparability graph. Call P **claw-free** if no position is comparable to three
pairwise independent positions. Equivalently, every strict up-set ↑x∖x and strict down-set ↓x∖x has
width ≤ 2 (three independent elements comparable to x cannot lie on both sides of x).

**Claim 1 (PROVED).** If P is claw-free, c_P has only real roots. So the number of tasks in flight in a
uniformly random concurrent dissection is a sum of independent Bernoulli variables, and is ultra-log-concave.

**Claim 2 (PROVED).** Log-concavity of (c_k) fails in general. For P = C_L ; A_m (a sequential prefix of L
tasks, then m independent tasks), c_0 = L+2^m, c_1 = L+m2^{m−1}, c_2 = C(m,2)2^{m−2}. Writing L = x·2^m,
c_1² − c_0c_2 = 4^m·g(x) with g(x) = (x+m/2)² − (x+1)m(m−1)/8, whose minimum is u(m−2−u) with
u = m(m−1)/16. This is negative iff m ≥ 15. Explicitly m = 15, L = 45·2^{12} = 184320 gives
c_1² − c_0c_2 = −4^{15}·105/64 < 0.

**Claim 3 (CODE-CHECKED n ≤ 5).** Every order with n ≤ 5 has log-concave (c_k). Every order with n ≤ 5
whose c_P is not real-rooted has a claw: 2 of 16 at n = 4, and 15 of 63 at n = 5 (19 have claws).
The smallest failure is the fork "one task enabling three", with c = 9 + 13z + 6z² + z³.

**Claim 4 (CONJECTURED).** (c_k) is always unimodal. Evidence: n ≤ 5, and in Claim 2's family the
sequence is still unimodal. The heuristic is that a large antichain forces the full binomial (2+z)^m.

**Remark (PROVED).** The trivariate f_P(a,z,b) is not Lorentzian even for C_2: its Hessian has
eigenvalues (3 ± √17)/2 and 1, two of them positive.

## Programming side
For claw-free task graphs (every task depends on at most two independent threads and feeds at most two),
the in-flight count of a random snapshot of a concurrent dissection behaves like a sum of independent
coin flips. A long sequential setup followed by a wide fan-out breaks even log-concavity: the
snapshots with exactly one task in flight are too few. Scheduler designers cannot assume log-concave
in-flight profiles.

## Why this goes beyond an identification
The identity c_P = I(Comp P, 1+z) is step zero. Chudnovsky–Seymour (Claim 1) and the counterexample
(Claim 2) are statements no project result gives. The bialgebra link is the product law c_{P∥Q} = c_P·c_Q
(real roots are closed under ∥). The ordinal-sum law c_{P;Q} = c_P + c_Q − 1 is what breaks
log-concavity; it is the sum formula of card 01 at a = b = 1.

## Controls
- **C-lin.** c = (n+1) + nz: real-rooted. The one-hole part is McBride's dissection count n.
- **C-anti.** (2+z)^n: real-rooted.
- **C-N.** N is claw-free (width 2): c_N = 8 + 10z + 3z² (antichain counts 1, 4, 3), real-rooted.
- **Shadow.** These are counting statements. They use no Hopf structure beyond the ∥ and ; product
  laws, so in the strict sense the bialgebra content is thin. The leverage is in the imported theorem.

## Status
Claims 1, 2 and the remark: PROVED. Claim 3: CODE-CHECKED (`checks/check_f.py`). Claim 4: CONJECTURED.

## Kill test
For Claim 4: a non-unimodal (c_k). For Claim 1: none (it is a theorem). For relevance: show that
"uniform random pause" is not a meaningful distribution for any scheduler.

## Prior art (Phase 4; 2 standard searches)
Searched:
- independence polynomial ∧ comparability graph ∧ real roots / antichain polynomial ∧ log-concave;
- distributive lattice ∧ Boolean intervals counted by rank ∧ real-rooted.

Found:
- Chudnovsky–Seymour, cited in secondary sources.
- Brown–Hickman–Nowakowski (J. Algebraic Combin. 19, 2004): real roots of independence polynomials are
  dense in (−∞,0] *even for comparability graphs*, consistent with real-rootedness failing in general.
- Levit–Mandrescu on unimodality of other classes.
- Nothing on counting Boolean intervals of J(P) (pauses) by rank, and nothing on the identity
  c_P = I(Comp P, 1+z).

Not searched: the median-graph cube-polynomial literature (Brešar–Klavžar–Škrekovski, "roots of cube
polynomials"). The cube polynomial of the median graph J(P) *is* c_P, so the prior art may sit there.
**Verdict: not found, with that caveat.**
