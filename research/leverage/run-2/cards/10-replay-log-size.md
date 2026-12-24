# Card 10 — Record-and-replay log size for lock-based fork-join programs

Own concurrency-first idea (raw 47; field not named in the brief: deterministic record-and-replay).
Status: **killed** (shadow, and the algebraic content is already in the conflicts note).

## Concurrency statement tried (one sentence)

To replay a lock-based fork-join program deterministically it suffices, and in the worst case is necessary,
to log log₂ AO(P, G) bits, where AO(P, G) = (−1)^n η(S(P, G)) is the number of Mazurkiewicz trace classes
(compatible acyclic orientations of the conflict graph), and this log size is additive over independent
components because AO is a character.

## Algebraic step tried

AO = (−1)^n η∘S (conflicts note thm:count): an antipode formula; multiplicativity of the character AO under ∥.

## Imported theorems

Stanley 1973 (acyclic orientations and the chromatic polynomial at −1); Cartier–Foata 1969 / Mazurkiewicz
1977 (trace classes); Kahn–Kim 1995 (graph entropy bounds for log e(P)), for the no-lock case.

## Controls

| Control | AO | log size |
|---|---|---|
| C-lin C3 | 1 | 0 bits |
| C-anti A3, no locks | 1 | 0 bits (only lock order is logged) |
| C-N, no locks | 1 | 0 bits; with the conflict edge G = {a–d} (a and d are incomparable in N), AO = 2 and the log is 1 bit |
| C-V, no locks | 1 | 0 bits |
| A2 with one shared lock | 2 | 1 bit |
| A3 with one global lock | 6 | log₂ 6 bits |

(AO values from `checks/check_sleep.py` (B) where listed there; the C-N row with G = {a–d} by hand: a and d
are incomparable in N, and the two orientations of a–d are both compatible.)

## Shadow test (kills the card)

"Log one bit pattern per trace class" is a set-level statement: the log needs log₂ of the number of classes,
whatever formula counts them, and additivity over independent components is |X × Y| = |X||Y|. The antipode
formula is a way to compute AO, already in the conflicts note; it does no new work here.

## Kill test

Met (shadow). Also: practical replay systems log more than lock order (inputs, scheduling of racy accesses),
so the bound is not the quantity practitioners need.

## Reverse pointer

Stanley's chromatic reciprocity counts acyclic orientations with a given unique sink (Greene–Zaslavsky 1983).
A replay reading would be: logs whose replay ends with a given task. Not pursued.

## Prior art

Not searched (killed).
