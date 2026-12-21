# Concurrent Dissection and Resumable Parallel Folds — verification ledger

Working tree p17-dissection. Editable paper in paper/P17-final-draft-20261712.
Preserve untracked paper, ChainDeriv, GenStack and McBrideRight. Toolchain
Lean 4.29.0-rc1 (985f350), Lake 5.0.0-src, mathlib 378b908c009ef82cf9584cba7447c44a5a89e58a,
GHC 9.10.3, Cabal 3.16.1.0, TeX Live 2023.
Baseline latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=baseline-build main.tex produced 38 pages.

## Obligations

- 1A LocalTests imports CheckpointMaps. Derive Lifts from cover and square tests by induction on future length. Check row multiplicities.
- 1B Detection for all functions. Need graded coefficient extraction, degree-two independence, both countermodels and 1A.
- 1C Descent, profile convolution, image quotient, minimality and Hopf structure. 1D history and context.
- 1E RecursiveRun.Step versus keyed cuts, residual and migration. Keep separate from existing RecursiveResume.resume_saved.
- 2A Rigidity and typed right over McBrideRight. 2B strict profiles and split extension witnesses including a final root.
- Haskell laws and oracle, manuscript, references, clean export and final checks still to do.

## Evidence

- Baseline cabal build --offline all and cabal test --offline laws --test-show-details=direct passed 211/211.
- LocalTests.lean passed lean -DrelaxedAutoImplicit=false with local Lake paths. Distributed.exchange and Distributed.four derive bounded diamonds from interval join decomposition. local_iff (Distributed target), directed_iff (both Distributed and Directed), row_iff (relations land in the future) give 1A in CheckpointMaps.System via preserves_iff. No payload finiteness. The identification of distributive lattice intervals with the decomposition hypothesis uses w = (w ∧ a) ∨ (w ∧ b) on paper.

- Baseline lake build Hopfkin.Dissect.CheckpointMaps Hopfkin.Dissect.ParallelObservation Hopfkin.Dissect.Poset Hopfkin.Dissect.Birkhoff Hopfkin.Dissect.MiddleLayer Hopfkin.Dissect.Comp Hopfkin.Dissect.ChainRule Hopfkin.Dissect.ChainDeriv Hopfkin.Dissect.McBrideRight Hopfkin.Dissect.GenStack Hopfkin.Dissect.RecursiveStack Hopfkin.Dissect.RecursiveResume Hopfkin.Dissect.RecursiveMigration Hopfkin.Dissect.SP Hopfkin.Dissect.CellLaws completed 805 jobs. All seven new modules passed direct lean with -DrelaxedAutoImplicit=false and .lake paths. Audit target Hopfkin.Dissect.JLAMP.
- Detection.independent (namespace CheckpointMaps), detect and detectDirected use rational projections, Tests.cut and 1A. Examples.all_defects, forget_iff and collapse_iff check all rows. Missing full poset coalgebra projection and system class packaging.
- ProfileObservation imports MiddleLayer. Middle.deconcat, profiles, image_iff, exists_profile, least, descent, kernel_inclusion and moves_iff for test-generated observers, null spaces with tensor closure and predicate actions. Missing concrete Hopf image and history theorem.
- RecursiveFuture imports RecursiveMigration and RecursiveResume. OBif.Fits.faithful, liftStep, future_lift show unique lifts from reachable states under an algebra morphism. Need cut-to-PS bridge for exact runs and explicit keys.
- Rigidity.ideals_iff, focus_iff and single_test cover ideals, focus and converse Boolean/unit. Missing typed forward right.
- RefinementCounts.paths_eq, sound, small, ordinary, separated and RefinementProfiles.gamma_eq, no_recovery verified. List of masks vs inequalities and the identification of bitmask runs with extensions explained on paper. Haskell runghc -itest test/Certificate.hs passed all five checks. Liu and Weselcouch FPSAC 2018 Example 5.2.
