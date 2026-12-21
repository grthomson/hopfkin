# Concurrent Dissection and Resumable Parallel Folds

This local replication package contains the source closure of the manuscript's
Lean target, a Cabal project including its vendored LeanCheck dependency,
the two independent finite-order computations and the editable paper.
Run commands from the unpacked root unless a different directory is indicated.
Use a new writable directory. No other project checkout is required.

## Lean

Use elan and Git with the supplied lean-toolchain and lake-manifest.json.
Lean 4.29.0-rc1 (985f350), Lake 5.0.0-src and mathlib
378b908c009ef82cf9584cba7447c44a5a89e58a were used. The first Lake
invocation needs access to the pinned Git dependencies. Do not update the pins.

```
lean --version
lake exe cache get
lake build Hopfkin.Dissect.JLAMP
```

The named build checks the imported declarations and prints selected axiom
dependencies. The expected union is propext, Classical.choice and Quot.sound.
The finite count certificates use kernel reduction. No Haskell output is
trusted by Lean. Avoid an unqualified build in this reduced package, which
omits the unrelated repository umbrella module.

The declarations below are relative to Hopfkin.Dissect. See Appendix A for
the hypotheses of each result. A partial proof here means the rest of the
argument is in the paper.

| Result | Module and declarations | Scope |
| --- | --- | --- |
| Cuts and states | Poset, configPar, configSeq, Birkhoff, cellBirkhoff, rankLe_iff | Configuration and split-state equivalences. configRule in SP is the restricted grafting instance. |
| Middle layer | MiddleLayer, namespace Middle, mark_stable, reconstruct, multiplicative_iff, leibniz_iff, stitch_mark | Bialgebra identities on tests under Cuts hypotheses. |
| Composition | Comp, compCell. ChainRule, compPay. ChainDeriv, chainDeriv | Disjoint nonempty blocks. |
| Rigidity | Rigidity.ideals_iff, focus_iff, two_ready, single_test and TypedRight in namespace Rigidity, boundary_bij, right, typed, rigid | Fixed finite strict order. Both inverse laws in Equiv, labelled naturality in NatIso. Cardinal polynomial on paper. |
| Runs and migration | RecursiveResume, RecursiveMigration, RecursiveFuture in namespace OBif, resume_saved, result_hom_iff, Step.migrate, Fits.faithful, liftStep, future_lift | Pure PS and Step. Algebra morphism on stored results. Unique destinations from reachable states. Keyed cut correspondence and residual formula on paper. |
| Local criterion | CheckpointMaps.preserves_iff and LocalTests in CheckpointMaps, Distributed.exchange, Distributed.four, local_iff, directed_iff, row_iff | Arbitrary state sets with finite futures. Interval decomposition, directedness for covers alone. |
| Detection | Detection in CheckpointMaps, primitive, independent, detect, detectDirected, Examples.collapse_iff, Examples.all_defects, Examples.forget_iff | Rational degree projections and explicit rows. The general graded quotient reduction is on paper. |
| Coarsest observations | MiddleLayer and ProfileObservation in Middle, layers_iff_words, deconcat, descent, least, exists_profile, kernel_inclusion, moves_iff | Formal sums, tests closed under convolution, actions satisfying counit and convolution laws. Concrete Hopf quotient, schedules and history projection on paper. |
| Parallel context | ParallelObservation.coeff_alongside, parallel_iff | Tensor row formula and unit for idling. |
| Refinement | RefinementCounts and RefinementProfiles in Refinement, masks, paths_eq, sound, small, ordinary, separated, gamma_eq, no_recovery | Strict assignments on the seven occurrences, arbitrary postprocessing of the coefficient vector and checked mask recurrence. Paper identifies the representations and appends the root. |

## Haskell

GHC 9.10.3, cabal-install 3.16.1.0, base and containers shipped with
GHC, vendored LeanCheck 1.0.2. The project disables remote repositories.
If using ghcup make its bin directory visible on PATH.

```
cd haskell
cabal build --offline all
cabal test --offline laws --test-show-details=direct
cabal run --offline resume-fold
runghc -itest test/Certificate.hs
```

Expect 223/223 checks passed. Some laws deliberately exhibit failed converses
and print “fails, as expected”. The example returns 27, odd, g(*,*) and
g(f(*,b),f(*,b)). Dissect.Recursive stores a pure value. Its keyed test
readback requires the corresponding input tree. No process restart, external
effect replay or thunk reclamation is being tested.

EndpointLaws constructs the residual graph recursively from the snapshot,
reads the cut against the input and compares the keyed successor multiset
with all enabled moves at each ideal. It checks chains, repeated independent
branches and mixed dependencies, migration at starts and finishes, a quiet
busy sibling and simultaneous retargeting of two running applications.
OrderOracle is a general finite DAG model independent of the series-parallel
generic machine. The N order is exercised there. These are bounded checks.

Certificate.hs prints the five order checks, all 64 coefficients including
zeros, then tables for the two four-event and two seven-event orders.
Certificate.txt records the output. Each table is in increasing number of
remaining endpoints. Lean reads layers in the opposite order. Bits 0 to n−1
are starts and bits n to 2n−1 are finishes. Each entry gives the remaining
mask and its extension count. The reference computation compares minimal
subsets with breaks in linear extensions, dividing by the product of round
factorials with zero remainder. The split counts use dynamic programming on
ideals. The seven-event pair has 31 nonzero profiles, 66 extensions each
and 17430 versus 18214 split extensions. The four-event pair gives 6 each
and 70 versus 90.

## Paper

Use a full TeX Live installation (tested with 2023), pdfLaTeX, BibTeX and
latexmk. Start in the unpacked root.

```
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

The expected output is main.pdf. Source positions use small vector circles
with text alternatives for the three statuses. The bibliography and figures
are included. No shell escape or external image download is needed.
