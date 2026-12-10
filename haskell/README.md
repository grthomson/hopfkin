# dissect: parallel dissections and resumable folds (hopfkin P17, Part B)

You need GHC and cabal (via GHCup). The only test dependency, leancheck-1.0.2 (BSD3), is
vendored in `vendor/leancheck-1.0.2`. `cabal.project` sets `active-repositories: :none`, so
no package index or `cabal update` is needed. In a fresh clone, run:

    cabal test --offline --test-show-details=direct

This builds the library and runs the exhaustive law checks in `test/` (`Laws.hs` and
`ResumableLaws.hs`).

Demo: `cabal run demo --offline` runs the in-process MVar hole demo and the fairness demo.
The checkpoint/resume demo uses two separate runs:

    cabal run demo --offline -- checkpoint ck.txt
    cabal run demo --offline -- resume ck.txt 6

## Modules

- `Dissect.Core`, `Cell`, `Config`, `Diss`, `Machine`, `Fold`: cells, configurations,
  dissections, the cell machine, and `pcata`/`tcata`.
- `Dissect.Resumable`: SP terms, the `Resumable` class, the law checks `factors` and
  `foldSplit`, and generic checkpoints (`load`, `moves`, `checkpoint`, `resume`).
  - Instances that pass: pomsets, CK forests, and keyed logs.
  - Instances that fail, as expected: plain logs, step logs, and sums.
- `Dissect.Refine`: substitution, with `coarsen`/`refine` as the two directions of the
  cell isomorphism.
