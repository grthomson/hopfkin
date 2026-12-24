# run-2 IDEAS: what the algebra of datatypes tells a concurrency researcher

Run 2, 2026-12-24. Brief: `research/leverage/PROMPT-run-2.md`, with `PROMPT.md` §2 and §4.

## Rules kept

- Writes were made only under `run-2/`.
- No Lean or Lake builds were run, nothing was committed, and no subagents were used.
- The runs used 13 web searches out of about 40 allowed: 2 in Phases 0–1 and 11 in Phase 4.
- Every script used exact enumeration and finished in under 10 minutes.

## Files

| File | Contents |
|---|---|
| `notes.md` | Setting, five operations with no law, and seven concurrency problems with the quantity practitioners need |
| `raw.md` | 49 ideas; 17 come from fields the brief does not name |
| `cards/01`–`10` | 10 cards: seed 8 ×2, seeds 5, 6, 9, 10, 3, 2, 7, and one own idea; 8 come from seeds 5–12 or own ideas |
| `refuted.md` | 28 kills, parks, warnings and refuted sub-claims |
| `checks/` | 8 scripts and their outputs; runtimes in the table at the end |

## Ranked survivors

Scores run from 1 to 5 on leverage (L), relevance (R), novelty (N), feasibility (F) and surprise (S). A card
survives only if it meets all six criteria of the brief's §5.

### 1. The pause law, card 01: PROVED and CODE-CHECKED

**Scores:** L 4, R 3, N 3, F 5, S 4.

**Concurrency statement.** Suppose tasks have equal duration, which is FIFO thread-pool observation. Then
the number of ways a job W can run beside a three-stage pipeline X;Y;Z equals a signed sum over W's saved
states (D, I). In each term, W's finished part may overlap the first stage, its active part runs during the
middle stage, and its pending part may overlap the last stage:

    (X;Y;Z)∥W ≡ Σ_{(D,I) pause of W} (−1)^{|I∖D|} P_{D,I}

The signs are forced. The same law fails for arbitrary durations (ST observation).

**Algebraic steps.**
- The remainder identity f_M(1,−1,1) = 1 collapses each interval of placements to weight 1.
- The antipode uniqueness argument forces the coefficients: ζ⋆c⋆ζ = ζ gives c = ζ∘S, through
  thm:status-antipode and lem:mark. So c is supported on antichains.
- The ∥ row of tab:rules makes the law for W∥W′ the product of the two laws.

**Imported theorems.** Scott–Suppes 1958 (semiorders are unit interval orders), used in step 1. Rota 1964
(Möbius function on distributive lattices).

**Checks.**
- 269 instances with |W| ≤ 4 and total size ≤ 7 give 0 failures.
- Replacing pauses by all nested pairs (D ⊆ I) fails 77 times.
- Taking the law modulo K_Int instead fails all 269 times.

**C-N.** For W = N the law has 21 terms.

**Prior art.**
- The one-task case has the same shape as Guay-Paquet's modular law for chromatic symmetric functions
  (2013), and Abreu–Nigro (2020) has a uniqueness result of the same kind. Both concern chromatic functions,
  not ext against semiorders.
- The one-task law is hunt G2.
- The block/pause version was not found.

**Next step.**
- Read Guay-Paquet and Abreu–Nigro in full.
- Test whether the law has an image under P ↦ X_{inc(P)}.
- Mechanise Theorems 1–2 in a later run that allows Lean. The toggle and the remainder identity already
  exist there.

### 2. Fork-join programs under counted observation, card 02: CODE-CHECKED n ≤ 7, CONJECTURED in general

**Scores:** L 3, R 3, N 3, F 3, S 3.

**Concurrency statement.** Counted start/finish (ST) observation satisfies no equation between fork-join
programs beyond the bimonoid laws, so even probabilistic mixtures of fork-join programs are told apart.
Counted FIFO observation does have fork-join equations. They cannot express every FIFO behaviour from five
tasks on, and they need new primitive laws at every size checked.

**Algebraic step.** The observation kernels K_Int and K_Semi are Hopf ideals (bi-ideals, from the M1-1
ladder), intersected with the subalgebra span(SP). Straightening in the quotient bases computes the
intersections.

**Imported theorems.** Fishburn 1970 and Scott–Suppes 1958 (the bases), Valdes–Tarjan–Lawler 1982 (SP is the
same as N-free), and Gischer 1988 / Bloom–Ésik (the set-level comparison).

**Numbers.**

| Quantity | n = 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| rank π_Int on span(SP_n) = \|SP_n\| | 1 | 2 | 5 | 15 | 48 | 167 | 602 |
| rank π_Semi on span(SP_n) | 1 | 2 | 5 | 14 | 40 | 122 | 378 |
| \|Semi_n\| | 1 | 2 | 5 | 14 | 42 | 132 | 429 |
| new primitive FIFO laws | 0 | 0 | 0 | 0 | 1 | 5 | 21 |

So rank π_Int equals |SP_n| for every n ≤ 7. π_Semi stops being onto at n = 5.

**C-N.** N is a basis element in both rungs, and N ≡ ½((a;b)∥(c;d) + (a∥c);(b∥d)).

**Prior art.**
- The set-level freeness is known (Gischer, Tschantz, Bloom–Ésik).
- Foissy's nondegenerate pairing on posets "without N" is a different pairing: picture pairing on plane
  posets.
- No counted version was found.

**Next step.**
- Run n = 8 for (A) and (C); it is feasible.
- Look for a unitriangular pairing between SP_n and chosen interval orders, which would prove Conjecture A.
- Read Foissy's pairing in full.

### 3. The weak-order wall for step-counting explorers, card 03 Theorem A: PROVED, CODE-CHECKED k ≤ 6

**Scores:** L 3, R 3, N 2, F 5, S 3.

**Concurrency statement.**
- No linear combination of k-step operators isolates causal chains of k ≥ 3 moves. Pref(h), L(h) and every
  composition of the L_j are step operators of this kind.
- So cor:enabled (L² − 2L₂ keeps the two-move paths in which the first move enables the second) has no
  k-step analogue.
- Longer enabling filters need happens-before information itself.

**Algebraic steps.**
- Cut_e∘Cut_d = Cut_{d⋆e}, which turns operator identities into identities of functionals.
- ABS terminality: the span of the step functionals p_α is the dual of the weak-order quotient, of dimension
  2^{k−1}.
- The kernel element r;C_{k−3}, with r = C2∥C1 − C1;A2 − A2;C1 + C3, has 1_{C_k}(r;C_{k−3}) = 1. The fact
  that r lies in the kernel was rechecked by hand for every α ⊨ 3.

**Imported theorems.** Aguiar–Bergeron–Sottile 2006, and Féray 2015 / hunt M1-1 for the kernel.

**C-N.** N is not weak, and its step image is a combination of weak orders.

**Part B is demoted** to probable folklore. It is set-level, and Godefroid 1996 / Abdulla et al. 2014 cover
it in substance. The claims, checked on 628 programs, are:
- sleep-set DFS nodes = trace prefixes = AO⋆ζ, independent of the priority;
- blocked leaves depend on the priority.

**Prior art.** The kernel is Féray's. The explorer corollary was not found stated.

**Next step.**
- Write it up as a short POR note together with cor:enabled.
- Identify the minimal shape-3 operator that DPOR race detection in effect supplies.

### 4. Type-directed dependency inference, card 07: known reduction, CODE-CHECKED lemma to n = 11

**Scores:** L 3, R 2, N 1, F 2, S 1.

**Concurrency statement.** The census of checkpoint states by (finished, running) counts determines a
fork-join program when every parallel branch has at most 11 tasks, or a single entry or exit task.

**Algebraic steps.** f_{P∥Q} = f_P f_Q and unique factorisation in ℚ[q,t]. These reduce injectivity to
irreducibility, and N shows the reduction is sharp.

**Known ground.**
- f is the greedoid Tutte polynomial of the down-set antimatroid.
- Injectivity on SP is the Gordon–McMahon conjecture. Gordon 1996 proved a subclass.
- Luo–Wu–Lai (arXiv:2609.27524) prove the irreducible-components case and call the general case open.
- George–Yeats (arXiv:2511.14924) give a finer polynomial that separates all SP posets.

**New in this run.** Only the certificate: all 83,950 connected SP orders with n = 11 are irreducible.

**Next step.**
- Check whether Luo–Wu–Lai's class H already covers the certified range.
- Attempt the two-valuation argument for bowtie-type series cuts.

### Not a survivor: semiorder census, card 08 (BOUNDED-EVIDENCE)

f separates all 16,796 semiorders at n = 10, and there are no collisions for any n ≤ 10. It fails criterion
2, because no proof is known and so no algebraic step does work.

**C-N.** N's f-partner C3∥C1 is excluded from the semiorders, which shows the claim is nontrivial.

## What the algebra bought

| Survivor | Step where the algebra did work | What fails without it |
|---|---|---|
| 01 pause law | (i) the remainder identity f_M(1,−1,1) = 1 sums each interval [L_φ, U_φ] of placements to 1; (ii) the convolution inverse forces the coefficients, since ζ⋆c⋆ζ = ζ gives c = ζ∘S; (iii) the ∥ row multiplies laws for independent parts | Inclusion–exclusion over "which tasks overlap which stage" has unknown coefficients, and the natural guess fails 77 of 269 times. Over 𝔹 the statement collapses to a union over cuts with no role for active tasks. There is no uniqueness statement without the antipode. |
| 02 fork-join fragment | Observation kernels are bi-ideals, so "a law" means a vector in a subspace closed under ∥ and ; contexts. The intersection with span(SP) is a rank computation in the quotient basis. | At set level, ST observation already identifies 2+2 with N (hunt), so counted freeness of ST and the FIFO deficit (2, 10, 51) have no set-level meaning. |
| 03 Theorem A | The composition law Cut_e∘Cut_d = Cut_{d⋆e}, ABS terminality (the step span is the dual of the weak quotient), and an explicit kernel element killing all k ≥ 3 at once | Without them one can only try coefficient vectors one by one, and there is no impossibility proof. Part B, which used no such step, is set-level and was demoted. |
| 07 dependency inference | The character property (∥ ↦ product) and unique factorisation | There is no reduction to components, and N shows that dropping irreducibility breaks injectivity. This is known (Luo–Wu–Lai). |

In the killed cards the algebra bought nothing beyond the set level:
- schedulers: clock independence (card 04);
- footprints: tropical set laws (card 05);
- linearizability: Fishburn (card 09);
- replay logs: |X×Y| = |X||Y| (card 10).

## Closing judgments

**Most productive lens.** The M1-1 observation ladder (Hopf quotients by ext kernels), read through the
antipode. Both top survivors come from asking how a quotient meets the fork-join subalgebra, or which
coefficients a law must have. In both, the remainder identity and thm:status-antipode did the decisive work.

**Least productive lens.** Probabilistic and tropical evaluations: independence and max-plus make them
set-level.

**Second run.**
1. Run card 02 at n = 8 (SP_8 = 2,256 orders), and attempt a proof of Conjecture A by unitriangularity.
2. Push the pause law through P ↦ X_{inc(P)} and compare it with the modular law (Guay-Paquet, Abreu–Nigro).
   This is the one place where a concurrency law might feed back into Stanley–Stembridge-type mathematics.
3. Pause laws for other rungs: is there a pause-indexed law for the interval rung with a different
   middle-stage condition?
4. Mechanise card 01 in Lean.
5. For Conjecture 7, compare with Luo–Wu–Lai before spending more computation.

**Blind-review candidates.**
- **Card 01, Theorems 1 and 2.** Check the unit-interval inequality in step 1, the equivalence in step 3,
  and the minimal-counterexample argument in Theorem 2.
- **Card 03, Theorem A.** Check the ;-ideal step and the identification of ext with weak orders as
  p_α·Πα_i!.
- **Card 02 numbers.** Recompute independently the ranks 602 and 378 and the new-law counts 1, 5, 21.

## Search log

Searches 1–2 were in Phases 0–1; searches 3–13 were in Phase 4.

| # | Query (short) | Finding | Verdict |
|---|---|---|---|
| 1 | sleep sets, lexicographic normal forms | Abdulla et al. POPL 2014; arXiv:2411.16921 | not decisive; verified by computation instead |
| 2 | Rust `join!` / `MaybeDone` | variants Future / Done / Taken (core/future/join.rs) | layout fact for card 05 |
| 3 | Guay-Paquet modular relation | arXiv:1306.2400; Prop. 3.1, read via ar5iv: CSF(P)+CSF(P₁₂) = CSF(P₁)+CSF(P₂) | same shape as the one-task 3+1 law, different invariant (card 01) |
| 4 | Féray cyclic inclusion–exclusion | arXiv:1410.1772 (SIAM J. DM 2015); DMTCS / FPSAC 2016 | kernel known (card 03) |
| 5 | sleep sets, one per trace, blocked | Abdulla et al. 2014 (sleep-set blocking); Herbreteau et al. 2024 | card 03 B probable folklore |
| 6 | FJSZ interval-order languages | Kleene theorem for HDAs (LMCS 2024); "Languages of HDAs" (2021) | set-level, different (card 02) |
| 7 | pairing counting order-preserving bijections | Malvenuto–Reutenauer double posets; Foissy arXiv:1101.5231 (abstract fetched) | related pairing, not the same (card 02) |
| 8 | shuffle and concatenation equational theory | Gischer 1988; Tschantz 1994; Bloom–Ésik 1996–98 | set-level analogue known (card 02) |
| 9 | unit interval orders, quotient basis, straightening | nothing relevant | not found (card 01) |
| 10 | Abreu–Nigro modular law | arXiv:2006.00657: modular law + values on unions of complete graphs determine the function | analogous uniqueness (card 01) |
| 11 | semiorder / interval concurrency semantics | Vogler 1991/92; Janicki–Koutny 1997; Janicki–Yin 2017 | interval semantics known; semiorder or counted version not found (cards 01, 02) |
| 12 | greedoid Tutte polynomial, SP posets | Luo–Wu–Lai arXiv:2609.27524 (abstract fetched); Gordon 1996; George–Yeats arXiv:2511.14924 (abstract fetched) | card 07 known ground confirmed |
| 13 | semiorders and Tutte / down-set polynomial | nothing; Scott–Suppes confirmed | not found (card 08) |

**Citations not verified.** These are flagged in the cards and none is relied on for a proof step:
- Kayaaslan et al. 2018;
- Wine–Freund 1957;
- Janicki–Koutny on step sequences;
- Hikita 2024.

## Checks

All scripts are in `checks/` and use exact arithmetic. They reuse run-1 `check_psi.py` and
`check_irreducible.py`.

| Script | Runtime | Exactly what it checked |
|---|---|---|
| `check_fifo_laws.py 7` | 6.8 s | Straightening against brute-force ext (n ≤ 5); π_Int injective on SP (n ≤ 7); π_Semi ranks; 147 block 3+1 instances; ideal gaps |
| `check_fifo_gap.py 6` | 1.5 s | Exact ranks and kernels; the n = 5 law; 53 pause-law instances |
| `check_fifo_newlaws.py 7` | 5.4 s | dim(K_Semi ∩ span SP_n), context closure, new laws per n |
| `check_pause_law.py` | 4.8 s | Pause law for \|W\| ≤ 4, total ≤ 7: 269 instances, in three modes |
| `check_sleep.py` | 56 s | (A) rank of p_α for k = 2..6, and 1_{C_k} in or out of the span; (B) sleep-set DFS on 628 programs |
| `check_newt_sched.py` | 5.6 s | Newton polygons for all orders n ≤ 7; RW / RP / U laws on the controls |
| `check_conj7_n11.py 11` | 5 min 26 s | Irreducibility certificate for all 83,950 connected SP orders, n = 11 |
| `check_semi_n10.py 10` | 65 s | f-collisions among the 16,796 semiorders at n = 10: none |

Not run: anything in Lean or Lake; Conjecture 7 at n = 12; card 02 at n = 8.
