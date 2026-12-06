# hopfkin

Hopf + Kropotkin: a Lean 4 mechanisation of a graded hole calculus. Programs with typed
holes are evaluated around their holes; let-box duplication creates hole instances, named by
the duplication sites (binder, occurrence) they pass through. Grades are computed as graded
typing does (promotion scales context grades), and they predict the instance sets statically.
The goal is effect-correct fill-and-resume and per-instance filling. See `paper/direction.md`.

Build: `lake build` (no Mathlib dependency).

## Theorems

1. **Instance soundness.** Instances after evaluation ⊆ static I(u); equality (as multisets) without
   conditionals. *Mechanised:* `instance_sound`, `instance_exact` in `Hopfkin/Core/Instances.lean`.
2. **Necessity of grades / effectful uniform fill.** Resume runs the filler's effect |I(u)| times;
   fresh runs it once.
3. **Order independence** of per-instance fill-and-resume with site-keyed names.
4. **Graded fill-and-resume:** uniform fill commutes iff the filler is copyable; per-instance lazy
   fill commutes for linear fillers.
