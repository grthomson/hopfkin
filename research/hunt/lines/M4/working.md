# M4 working (≤ 1 page)

Seed: (a) initiality of Cell/Config with B₊ cocycle; (b) Config as free commutative applicative.

- (a) as posed refuted (refuted.md #1, #2). Surviving form: split uniqueness (U) + existence iff
  kernel condition (E) → card-1.md.
- (b) refuted (refuted.md #3, #4).
- Check: `lake env lean research/hunt/lines/M4/Unique.lean` → exit 0, no errors/warnings (no sorry)
- Check: `python research/hunt/lines/M4/kercheck.py` → linear identity holds on 88 posets ≤5 +
  controls; multiset logs relational KerCond fails 24/40; set logs fail on a∥(a;b) vs a;(a∥b).
- Verdict risk: C-trivial (short corollary) and C-shadow (set-level).
