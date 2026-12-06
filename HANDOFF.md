# Hopfkin: graded holes, implementation handoff

*Hopf + Kropotkin: mutual aid for holes. Workers fill each other's holes; grades make sure nobody double-spends.*

## Setup (Claude Code: do this first)

1. Create a plain project, **without Mathlib** (implementation first; builds stay fast):
   ```
   lake new hopfkin
   cd hopfkin
   lake build
   ```
   Use `List` instead of `Multiset`/`Finset`; compare effect logs as sorted lists.
   Add Mathlib later only if a proof truly needs it, with narrow imports (never `import Mathlib`).
2. Create the folders `Hopfkin/Core`, `Hopfkin/Hyper`, `Hopfkin/Hopf`. Move `Syntax.lean` to
   `Hopfkin/Core/Syntax.lean`, change `namespace GradedHoles` to `namespace Hopfkin`, and import it
   from `Hopfkin.lean`. Put this file and `CLAUDE.md` at the repo root.
3. Add a short `README.md`: one-paragraph description, build command, and the theorem list below.
4. `lake new` already ran `git init`. Check `.gitignore` covers `.lake/`, then make the first commit.
5. Publish to GitHub (user `grthomson`) with the GitHub CLI:
   ```
   gh repo create grthomson/hopfkin --private --source=. --remote=origin --push
   ```
   Use `--public` instead if the user prefers. Ask before pushing if unsure.
6. Follow the build and token policy in `CLAUDE.md`.

## Plan: implementation first

1. Executable core: syntax, copy-tagging substitution, evaluation with effect log, `staticInst`,
   both fills. Test with `#eval` on small hand-written programs mirroring Theorems 1–4.
2. Only then prove Theorems 1–4, one at a time, starting with Theorem 1.
3. Hyper layer, then (much later) `Hopf/`.

Goal: mechanise in Lean 4 the graded hole calculus and Theorems 1–4 below.
Paper notes: the "Graded Delegation in Hypersequent Processes" doc (sections
"Main application" and "The graded hole calculus: rules").

## Layout

```
Hopfkin/
  Core/Syntax.lean        -- terms, grades, holes with instance paths
  Core/Eval.lean          -- evaluation around holes, copy-tagging substitution, effect log
  Core/Instances.lean     -- static instance sets I(u); Theorem 1
  Core/Fill.lean          -- uniform and per-instance fill; Theorems 2–4
  Hyper/Seq.lean          -- fill obligations as sequents; hypersequent := Multiset
  Hyper/External.lean     -- Split, Mix, ExtContraction, Gen, Distribute/Assemble with side conditions
  Hopf/                   -- LATER ONLY: plan counting, Faà di Bruno; may import the CK/GL library
```

## Borrowing rule (avoid red herrings)

- `Core/` and `Hyper/` must NOT import the existing Connes–Kreimer / Grossman–Larson code.
  Correctness rests on grades and instance index sets only.
- Only `Hopf/` may import the CK/GL library, and only once Theorems 1–4 are done.
- Reuse generic utilities freely (multisets, finite sets, tree traversals), copied
  or imported, as long as they carry no CK-specific conventions.

## Rules (instance index set transformations)

| Construct | I(u) |
|---|---|
| source hole | {[]} |
| let-box with usage n | I × [n] (append copy index) |
| contraction r + s | I_r ⊔ I_s |
| weakening | ∅ |
| conditional | I_then ⊔ I_else, branch-tagged names |

## Theorems, in order

1. **Instance soundness.** Instances after evaluation ⊆ static I(u); equality without conditionals.
2. **Pure uniform fill commutes.** fill(eval d) ≡ eval(fill d) for effect-free fillers (Hazel's theorem, graded).
3. **Effectful uniform fill.** Resume runs the filler's effect exactly |I(u)| times; fresh runs it once.
   Counterexample whenever |I(u)| > 1.
4. **Per-instance lazy fill commutes.** Values agree; effect logs agree as multisets; each filler runs once.

Hyper-layer target: uniform fill is derivable by external contraction iff the filler is copyable.

Reference behaviour: a Python model checked 1–4 on 400 random programs (with and without conditionals).
Note: instance names under conditionals must be branch-tagged; naive numbering breaks Theorem 1.
