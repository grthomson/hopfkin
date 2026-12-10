# Hopfkin: working rules for Claude Code

Read `HANDOFF.md` for the spec. These rules keep builds cheap and token use low.

Current task: specs/P17-dissection.md is the single source of truth; keep its Status section up to date.

## Builds
- Never run a full `lake build` routinely. Check one file with `lake env lean Hopfkin/Core/Eval.lean`
  or build one module with `lake build Hopfkin.Core.Eval`.
- Full `lake build` only before a commit.
- No Mathlib unless the user approves; if added, use narrow imports and `lake exe cache get`, never compile Mathlib.

## Token discipline
- Implementation before proofs. Prefer `#eval` tests to speculative proof attempts.
- One theorem at a time. If a proof fails after 3 attempts, stop, write the goal state and the
  blocker in `NOTES.md`, and ask the user. Do not generate long tactic scripts by trial and error.
- Leave `sorry` with a one-line comment rather than a half-finished proof.
- Keep files small (under ~300 lines); split by topic.
- Do not read large files whole; search with grep for the definition you need.

## Borrowing from the user's other repos (potkin, potkin3, nonmonlogics)
- Do not import them, and do not browse them wholesale.
- When a specific generic utility is needed (list or multiset lemmas, tree traversal), grep for it,
  copy the smallest piece that works, adapt names, and record it in `LIFTED.md` (source path, what, why).
- Never lift Connes–Kreimer / Grossman–Larson code into `Core/` or `Hyper/`. Only `Hopf/` may use it, later.

## Commits
- Small commits with clear messages; ask before pushing to GitHub.
