# Card 08 — Equal-duration timetables are recovered from the state census (semiorders, n ≤ 10)

Seed 2. Status: **bounded evidence** (exhaustive n ≤ 10); no proof; the algebraic step is weak (see shadow).

## Concurrency statement (one sentence)

For a set of jobs of equal duration whose real-time order is fixed (a semiorder, Scott–Suppes), the census of
snapshot states by (finished, running) counts determines the real-time order up to renaming, for at most 10
jobs; for jobs of unequal durations (interval orders) this fails already at 4 jobs.

## Algebraic step

Only the polynomial f_P itself and, for disconnected semiorders, the product rule f_{P∥Q} = f_P f_Q. No step of
a proof is known. The hoped-for route: semiorders on [n] correspond to Dyck paths (Catalan many); the pause law
of card 01 is the semiorder straightening relation, so a proof might go through the pause expansion, but none
was found.

## Imported theorems

- Scott–Suppes 1958: semiorders are exactly the orders of unit intervals (equal-duration jobs). Used for the
  concurrency reading.
- Wine–Freund 1957: there are Catalan-many unlabelled semiorders (from memory, not re-verified); used only as
  a count check, which the enumeration confirms (16,796 = C_10 at n = 10).
- Guay-Paquet 2013 and Hikita 2024 (Stanley–Stembridge) were suggested by the brief; neither is used in any step.

## Evidence

- `checks/check_semi_n10.py 10` (reuses run-1 `check_psi.semiorders` and `fpoly`; 64.7 s): 16,796 semiorders
  at n = 10, 16,796 distinct f, 0 colliding classes.
- Run 1: no collisions for n ≤ 9. Interval orders collide from n = 4; (3+1)-free orders collide from n = 6,
  and every colliding pair found contains 2+2.

## Controls

| Control | Result |
|---|---|
| C-lin | a chain is a semiorder; f distinguishes it (unique pause polynomial with w_d = 1) |
| C-anti | an antichain is a semiorder; f = (a + z + b)^n, distinguished |
| C-N | **nontrivial**: N is a semiorder, and its f-partner C3∥C1 is not (it is 3+1). So excluding 3+1 is exactly what removes the first interval-order collision. |
| C-V = A2;C1 | a semiorder, distinguished |
| Lock | not applicable |

## Shadow test

Weak. Injectivity of a counting invariant is a set-level statement unless the proof uses the product or the
straightening relations. Without a proof the card has no algebraic step doing work; it survives only as
evidence and as a reading.

## Kill test

Two semiorders with the same f, at any n. None for n ≤ 10.

## Reverse pointer

Stanley–Stembridge: chromatic symmetric functions of unit interval orders are e-positive (Hikita 2024, per
the brief; not verified here). Is there a concurrency meaning for e-positivity of X_{inc(P)} for equal-duration
jobs, for instance as counts of colourings of the conflict graph inc(P) (jobs that overlap in time)?

## Prior art

f_P is the greedoid Tutte polynomial of the down-set antimatroid (known ground, see card 07), so the question
is whether that polynomial distinguishes semiorders. The Gordon–McMahon line (Gordon 1996; Luo–Wu–Lai 2026)
concerns series-parallel posets; semiorders are not SP in general (N is a semiorder). Search 13 found
nothing on Tutte or down-set polynomials of semiorders: **not found**, which is not a novelty claim.
