# Card 05 — Memory held by suspended computations: footprint laws and the Newton polygon of f_P

Seed 9. Status: footprint laws **killed on the shadow test**; Newton-polygon facts **checked** (all orders
n ≤ 7); the brief's kill test does not fire, but the polygon is too coarse to be useful.

## Concurrency statement (one sentence)

The largest live state of a paused fork-join computation (finished, active and pending positions holding β, ζ
and α bytes) is the tropicalisation of f_P, and it obeys Trop(P∥Q) = Trop P + Trop Q and
Trop(P;Q) = max(Trop P + α|Q|, β|P| + Trop Q); the Newton polygon of f_P, which governs all such
footprints, depends on more than (n, width, height) but does not determine the program.

## Algebraic step tried

The rules table (f_{P∥Q} = f_P f_Q, the f_{P;Q} formula) under the max-plus semiring, and Ostrowski's theorem
Newt(gh) = Newt(g) + Newt(h) for ∥.

## Imported theorems

Ostrowski 1921 (Newton polytope of a product is the Minkowski sum). Aguiar–Ardila 2017 (antipode of
generalised permutahedra), tested and found inapplicable.

## Results

- Newt(f_P) in coordinates (d, z) = (#finished, #active) is the region under the upper concave hull of
  w_d = max_{|D|=d} |N_D| (N_D = tasks enabled at D), above z = 0 and right of d = 0: every down-set D gives
  the pause (D, D) and the pause (D, D ∪ N_D).
- **Not determined by (width, height)** (`checks/check_newt_sched.py` section (9), 4.9 s): the number of
  (width, height) classes containing more than one polygon is 0, 0, 1, 2, 5, 7, 12 for n = 1..7. The kill
  test does not fire.
- **Does not determine P**: polygons shared by f-distinct SP orders: 0, 0, 0, 1, 10, 44, 132 for n = 1..7.
  C3∥C1, 2+2 and N share the hull ((0,2),(2,2),(4,0)); A2;C2 has ((0,2),(3,1),(4,0)).
- **Not a generalised permutahedron** (from the A2;C2 hull, by hand): the edge from (0,2) to (3,1) has
  direction (pending, active, finished) = (−2, −1, 3), which is not parallel to any e_i − e_j. So Aguiar–Ardila's
  face formula for the antipode does not apply to Newt(f_P).

## Controls

C-lin C_n: hull (0,1)…(n−1,1),(n,0), a trapezoid. C-anti A_n: triangle (0,n),(n,0). C-N: same polygon as 2+2
and C3∥C1 (so the polygon cannot see N). C-V A2;C1: hull ((0,2),(2,1),(3,0)). Shared lock: not applicable.

## Shadow test (kills the footprint part)

The tropical laws say "the largest state of P∥Q is a largest state of P beside a largest state of Q" and
"a largest state of P;Q has P finished or Q pending". Both are statements about the set of pauses, proved
without any algebra. Rust's `join!` (a struct of `MaybeDone` children with variants Future / Done / Taken)
lays out max(α, ζ, β) per child rather than the maximum over pauses, so the compiled footprint is not even
Trop f_P; the gap is again set-level.

## Kill test

Brief's: "Newt(f_P) determined by n, width and height alone" — not met (see above). Card dies on shadow and
for lack of resolving power, not on the brief's test.

## Reverse pointer

The toggle (prop:toggle) changes the active count by one, so it induces no symmetry of the polygon. Open on the
combinatorics side, with no concurrency counterpart yet: is w_d (largest enabled set after d completions)
unimodal for every order? Not checked.

## Prior art

Peak memory of SP task graphs as a scheduling problem: Kayaaslan–Lambert–Marchal–Uçar (TCS 2018), from memory,
citation not verified, and not relied on. No search spent (killed before Phase 4).
