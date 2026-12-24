# hopfkin

Hopf + Kropotkin: a Lean 4 mechanisation of a graded hole calculus. Programs with typed
holes are evaluated around their holes; let-box duplication creates hole instances, named by
the duplication sites (binder, occurrence) they pass through. Grades are computed as graded
typing does (promotion scales context grades), and they predict the instance sets statically.
The goal is effect-correct fill-and-resume and per-instance filling. See `paper/direction.md`.

Build: the project uses mathlib; run `lake exe cache get` first. `lake build` builds the default library, which does not include
every file for the paper on concurrent dissection. For its main theorems run `lake build Hopfkin.Dissect.MainTheorems`.

## Theorems

Status and Lean locations: see the table at the top of `paper/direction.md`.

1. **Instance soundness / exactness** (mechanised: `Core/InstancesThm.lean`).
2. **Effect-correct fill-and-resume** (copyable case mechanised: `Core/FillThm.lean`).
3. **Diamond for fill-and-resume with effects** (target; needs Mathlib).
4. **Uniform vs per-instance fill, static cost bounds** (4(b) fresh = resume mechanised).
5. **Graded Faà di Bruno** (checked). 6. **Graded hypersequent cut elimination** (target).

Negative results N1–N4 (mechanised: `Core/NegativeThm.lean`): syntactic use-counting is
unsound; positional names depend on evaluation order; effectful uniform resume differs from a
fresh run; with conditionals the static set strictly over-approximates.
