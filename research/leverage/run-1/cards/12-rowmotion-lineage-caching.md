# Card 12 — Rowmotion as lineage-only caching (outside the bialgebra)

## Imported theorems
- **Cameron–Fon-Der-Flaass 1995**: rowmotion is the composite of toggles along a reversed linear extension.
- **Propp–Roby 2015**: on [a]×[b], the antichain cardinality is homomesic under rowmotion, with average ab/(a+b).
  Rowmotion on J([a]×[b]) has order a+b (Brouwer–Schrijver / Fon-Der-Flaass).

## Statement (definitions inline)
Row(A) = min(P ∖ ↓A) on antichains A. Read A as "the batch running this round". A **lineage-only
scheduler** keeps after each round exactly the causal past ↓A of the last batch: results needed by it.
It evicts every other finished result and launches every task enabled relative to ↓A. Its round map is
rowmotion.

**Claim 1 (PROVED, by definition).** Rowmotion orbits not containing ∅ are **livelocks**: the computation
never completes.
- Example: [2]×[2], i.e. the 0 < a, b < 1 square, has the orbit {a} ↔ {b}. Running b evicts a, and vice versa.
- C-N (a<c, b<c, b<d), computed by hand: orbits ∅ → {a,b} → {c,d} → ∅ (length 3, completes), and the livelock
  {a} → {b} → {a,d} → {c} → {d} → {a} (length 5).

**Claim 2 (imported).** On an a×b wavefront grid every orbit, livelocked or not, does on average
ab/(a+b) task-runs per round. A completing orbit runs exactly ab tasks in a+b rounds.

## Programming side
Eviction to lineage can livelock even with unlimited workers. Homomesy says the throughput is the same on
every orbit for grids, so a livelock wastes exactly as much work per round as a correct run.

## Bialgebraic hook
None found. Rowmotion respects ∥ (it is a product map) but not Δ or ;, and no character counts its
orbits. Label: **outside the bialgebra**.

## Controls
- **C-lin.** Orbit of length n+1; it always completes.
- **C-anti.** Orbit ∅ ↔ E; completes.
- **C-N.** Averages 4/3 and 6/5 on the two orbits, so homomesy fails and the livelock is present.
- **Shadow.** Set-level throughout.

## Status
Claim 1: PROVED (elementary). Claim 2: imported. Fails the leverage test on "not ornament" for the
bialgebra. **Recorded as outside the bialgebra**; see refuted.md.

## Prior art
Not searched.
