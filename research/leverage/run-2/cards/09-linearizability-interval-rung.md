# Card 09 — Linearizability and the interval rung

Seed 7. Status: **killed** (shadow: everything found reduces to Fishburn's characterisation and set-level
counting). One by-product, a reading, is used by cards 01 and 02.

## Concurrency statement tried (one sentence)

For a concurrent-object history whose real-time order is an interval order Q (Lamport 1986; Herlihy–Wing
1990), the number of ways a client program P can produce a history of shape Q is ext(P, Q), so the ST
observation kernel R_{2+2} (hunt M1-1) says which linear combinations of client programs no history-shape
census can tell apart; hoped-for consequences for counting linearizations, locality, P-compositionality, or
the complexity of checking.

## Algebraic step tried

The ext pairing and its kernel R_{2+2} (interval rung), and the counted exchange law
(a;b)∥(c;d) ≡ N + N′ − (a∥c);(b∥d) modulo R_{2+2}.

## Imported theorems

Fishburn 1970 (interval orders = (2+2)-free); Herlihy–Wing 1990 (locality); Gibbons–Korach 1997
(NP-completeness of checking); Horn–Kroening 2015 (P-compositionality).

## Pressure test

| Question | Finding |
|---|---|
| counting candidate linearizations of Q | e(Q) = ext(Q, C_n); no use of the kernel, no character |
| locality | a statement about restricting one history to each object: set-level (raw 7) |
| P-compositionality | partitioning by key: set-level |
| NP-completeness on semiorder histories | no algebra enters; parked (raw 8) |
| client programs vs history shapes | for SP client programs the census {ext(P,Q) : Q interval order} is injective (card 02 (A)); for thread programs (disjoint unions of chains) this is trivial set-level information |

## Controls

C-lin: one thread, one shape. C-anti: fully concurrent operations, the only shape is the antichain. C-N: N is a
legal real-time order (an interval order) and N ≡ ½((a;b)∥(c;d) + (a∥c);(b∥d)) mod R_{2+2}; but no
linearizability question changes because of it. C-V: A2;C1 is an interval order. Lock: not applicable.

## Shadow test (kills the card)

Every linearizability notion tested uses the set of real-time orders, not linear combinations of them; the
interval rung's kernel never enters a proof. The brief's kill ("everything reduces to Fishburn's
characterisation") is met.

## By-product (reading, used elsewhere)

The ladder rungs have history readings: interval orders are real-time orders of arbitrary-duration operations
(ST observation, card 02), semiorders those of equal-duration operations (FIFO observation, card 01, via
Scott–Suppes 1958).

## Kill test

Met.

## Reverse pointer

Fishburn's interval-order enumeration (the Fishburn numbers, ascent sequences: Bousquet-Mélou–Claesson–Dukes–
Kitaev 2010) has no linearizability counterpart: what does an ascent sequence encode about a history?

## Prior art

Not searched (killed).
