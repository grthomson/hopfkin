# Leverage run 3: using the bialgebra to speak to concurrency semantics and types

You are starting a fresh research session on this repository. You have no memory of earlier sessions.
Read this whole file first. Then read `PROMPT.md` §2 (setting), §4 (known ground) and §5 (tests), and
`PROMPT-run-2.md` §3 (more known ground). Then read `run-2/IDEAS.md` and `run-2/refuted.md`, and skim
`run-1/IDEAS.md`. Where files differ, this one wins.

## 0. The job

The paper (`paper/P17-final-draft-20261712/`) has two aims:

1. **Use the bialgebra of finite orders to generalise McBride's dissection** from one position in progress
   to several. This is done.
2. **Use the same structure to say something about concurrent programming.** This needs stronger results.

Your job is the second aim. Find and prove theorems about **the semantics of concurrent programs, or the
types of their states and continuations**, in which the coproduct, the coaction, convolution, the antipode
or a Hopf quotient does work that cannot be removed.

Run 1 drifted into combinatorics. Run 2 found correct facts about counting schedules, but signed counts
mean little to a programmer. So for run 3:

- **The object of study is a program, a type or a semantics.** Counts may appear inside a proof. They
  should not be the headline.
- **One proved theorem with a clear meaning beats ten cards.** Go deep on at most three targets.

A good result has one of these forms:
- **Compositionality or congruence:** an observation of programs is preserved by ∥, ; and refinement
  exactly when its kernel has a stated algebraic property.
- **Full abstraction or completeness:** two programs are indistinguishable in all contexts exactly when a
  bialgebraic invariant agrees.
- **A canonical type:** a universal property that singles out the type of paused states, continuations or
  schedulers.
- **A program derived from a law:** a resumption, migration, cancellation or replay function whose
  correctness is one of the laws, and which a programmer would otherwise have to prove separately.
- **An impossibility:** no type or operator of a given kind can do some task.

## 1. Permissions and budget

- Write only under `research/leverage/run-3/`. Do not edit `Hopfkin/`, `haskell/`, `specs/`, `paper/` or
  earlier runs. Commit nothing. Do not spawn subagents.
- **Web search:** about 40 searches. Up to 15 may be used early, to get exact statements of the semantics
  results you build on. Citations in this file are from memory and unverified. Check any you rely on.
  Never put the user's name, email or project name in a query.
- **Computation:** exact enumeration only, each script under 10 minutes, runtime and scope recorded. Reuse
  `run-1/checks/`, `run-2/checks/check_fifo_laws.py` (straightening, kernels) and
  `research/hunt/lib/posets.py`. If one targeted check would settle a claim, run it before writing a proof.
- **Lean:** you may write self-contained Lean files under `run-3/lean/` and check them one at a time with
  `lake env lean <file>` from the repository root. Do not run `lake build`. Use only imports the
  repository already has. Do this only for a top result whose written proof is finished.
- **Statuses:** conjectured, checked (say exactly what), proved (a written proof), mechanised. A pattern
  confirmed for small sizes is never stated as a theorem, including in summaries.
- **No novelty claim** without a recorded search.
- **Distinctions to keep:** the antipode is not an undo, repair or normalisation operation. The paper's
  cuts are not logical Cut. ∥ is not Mix without a proof.

## 2. Being handled elsewhere: do not work on these

- **Freeness of counted start/finish observation on fork-join programs** (run 2, card 02, Conjecture A).
  The main session is trying to prove it. You may state a result conditional on it, clearly marked.
- The pause law (run 2, card 01) and the step-filter limit (card 03) are done.
- Conjecture 7, semiorder censuses, Newton polygons and random schedulers are closed for this run.

## 3. Seeds

They are ordered by how promising they look. Add your own, especially if they start from a semantics or
language problem.

**1. Action refinement as cointeraction.** Refinement replaces an atomic action by a program. For orders it
is substitution P∘(Q_i), and the paper has a chain rule for it (`thm:substitution`). In the semantics
literature, interleaving and step semantics are not preserved by refinement, and ST semantics is (van
Glabbeek–Goltz; van Glabbeek–Vaandrager; Vogler).
- Each observation level is a Hopf quotient V/K (hunt M1-1: interleaving, step, semiorder, interval,
  full order). Which kernels K are closed under substitution?
- Target: a theorem that a Hopf quotient is a congruence for refinement exactly when a stated condition
  holds, and that the interval (ST) quotient is the coarsest such congruence contained in interleaving
  observation. The classical theorems are set-level, for bisimulation or traces. Say exactly what the
  counted, algebraic version adds.
- Labels matter: say whether you refine unlabelled orders or labelled ones.

**2. The pause as a multi-hole continuation.** McBride's dissection types the stack of a sequential fold,
which is a defunctionalised one-shot continuation. F_P types the state with several active fibres.
- What does the coaction (`eq:coaction`, resuming a saved state twice) say as a law for delimited or
  algebraic-effect continuations of structured concurrency (nurseries, `async`/`await`, scopes)?
- Is F_P the free, cofree or universal type among types of states with a compatible resumption? Look for a
  universal property over all orders: a comonoid, a comodule, a lax monoidal functor from orders with ∥
  and ;.

**3. Concurrent monads and duoidal structure.** ∥ and ; satisfy an exchange law. The literature has
concurrent monoids and Kleene algebra (Hoare–Möller–Struth–Wehrman), concurrent monads (Rivas–Jaskelioff;
Paquet–Saville) and duoidal categories (Aguiar–Mahajan; Garner–López Franco).
- P ↦ F_P is strong for ∥ and has a stated failure to be strong for ;. What kind of duoidal functor is it?
- The paper has bind in the free monad. Is there a free concurrent monad whose dissection the rules table
  computes, with bind and parallel composition both resumable?

**4. Schedulers as elements of the dual.** A scheduler reads a state and picks a set of moves. Convolution
composes them: run one up to a cut, then the other.
- Which schedulers are multiplicative (they act independently on independent components), and what does the
  convolution inverse say about them? Read `thm:status-antipode` in this light.
- Target: a typed statement, such as a scheduler transformer whose correctness for all programs follows
  from its values on single tasks because it is a character.

**5. Expressiveness: futures against fork-join.** Fork-join programs give the N-free orders; futures give N
too. The type of states of N equals that of C₃∥C₁, so the state type alone cannot see the difference.
- What is the smallest typed interface that separates them: the state type with its transition structure,
  with the coaction, or with refinement? Prove that it determines the program.
- Is there a theorem that no translation of futures into fork-join preserves a stated amount of structure?

**6. Cancellation, races and OR-joins.** `select`, `race` and `any` finish when one child finishes, so the
causal structure is an antimatroid or an event structure, not an order. Run 1 card 02 transfers part of
the theory.
- Give rules-table rows for a racing constructor and its cancellation states. Which laws survive (division,
  coaction, uniqueness of the weights) and which provably fail?

**7. Migration and upgrade of paused state.** Dynamic software update must turn a state of the old program
into a state of the new one. For a map of orders P → P′, when is there a natural map F_P → F_{P′}
compatible with resumption? Classify such maps through the coaction.

**8. Frame rule and ownership.** A cut splits the store into the part a finished computation owns and the
rest. Compare Δ with the resource splitting of concurrent separation logic (O'Hearn; Brookes). Pursue only
if it gives a theorem, such as a parallel rule for resumable folds derived from Δ(P∥Q) = Δ(P)Δ(Q).

**9. Games, strategies and event structures.** Composition of concurrent strategies is interaction followed
by hiding (Rideau–Winskel; Melliès). Hiding deletes events. How does deletion interact with Δ, and does
the state type of a composite follow from those of its parts?

**10. Observational equality of folds.** Two parallel folds with the same result can differ in their
pauses. Use the coaction to define a bisimulation on paused folds, and look for a fusion law (the paper has
one form of fusion) that is complete for it.

## 4. What counts as a result

A card survives only if all six hold.

1. **A statement a POPL, CONCUR, ICFP or JLAMP reader would care about**, in one sentence, with no
   Hopf-algebra vocabulary.
2. **An algebraic step that cannot be removed.** Name the law and the line of the proof. Then try to write
   the proof without it. If a proof of the same length exists by a direct set-level argument, the card dies.
3. **A type or a program.** Show the type, or give 5–20 lines of Haskell-style code, that the theorem is
   about.
4. **Controls:** a chain (it should specialise to McBride's setting, and say what it says there), an
   antichain, V (`ForkJoin`), and N.
5. **A kill test**, actually attempted.
6. **Fit:** the section of the paper it would strengthen, what it would replace, and its length in lines.

## 5. Method

- **Phase 0 (`notes.md`):** the setting in your own words, and exact statements of the five or six
  semantics theorems you may build on, with sources checked.
- **Phase 1 (`raw.md`):** about 25 ideas, each with a type or a program. At least 8 must not come from §3.
- **Phase 2 (`cards/`):** at most 6 cards. For each, look for a counterexample at n ≤ 4 before attempting a
  proof.
- **Phase 3:** choose at most three and try to prove them fully. This phase should take most of your effort.
- **Phase 4:** prior-art search for whatever is proved, in both literatures.
- **Phase 5:** reread each proof as a hostile referee. Record what you found.

## 6. Output, in `research/leverage/run-3/`

- `notes.md`, `raw.md`, `cards/`, `refuted.md`, `checks/`, and `lean/` if used.
- `IDEAS.md`, containing:
  - the ranked survivors, each with its one-sentence statement, status, algebraic step and fit;
  - **What the algebra bought**, with the attempted proof that avoids the algebra;
  - **Recommendation:** which single result, if any, should go in the paper, and a draft of it at the
    length it would have there.

"Nothing survived" is an acceptable outcome. Report it honestly.
