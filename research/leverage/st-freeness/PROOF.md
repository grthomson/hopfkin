# Counted start/finish observation is free on fork-join programs

This proves Conjecture A of `run-2/cards/02-forkjoin-fragment.md`, for every size.

**Status.** Theorem 1 and Corollaries 2 and 3 are MECHANISED in Lean (no `sorry`; axioms propext,
Classical.choice, Quot.sound), with labels, for programs and for concrete timetables:

| Here | Lean, `Hopfkin/Dissect/` |
|---|---|
| Splitting a test at a pause (Step 2, first half) | `PauseGlue.lean`: `E_conv` |
| Steps 2 and 3, Theorem 1' | `ForkJoinFree.lean`: `par_step`, `ser_step`, `free` |
| Isomorphic orders are equal by the laws | `ForkJoinLaws.lean`: `Prog.iso_eqv` |
| Interval orders come from timetables | `ForkJoinComplete.lean`: `exists_timetable` |
| Theorem 1, Corollary 2, Corollary 3 | `linear_independence`, `complete`, `mixtures` |

The Lean proof uses no polynomials. A test is a marked interval order, and gluing two tests at a pause gives
another. Not mechanised: that runs, as words of starts and finishes, are counted by timetables, and the
maximality half of Corollary 4. The selection claims below are also CODE-CHECKED for n <= 5
(`check_steps.py`), and run 2 computed the ranks for n <= 7.

## Statement

Orders are finite strict orders up to isomorphism. SP is the set of series-parallel orders: those built from
a point by ∥ and ;, equivalently those with no induced N. ext(P,Q) is the number of bijections φ: P → Q
with u < v ⇒ φ(u) < φ(v).

A *run* of P orders the 2|P| start and finish events so that each task starts before it finishes, and u
finishes before v starts whenever u < v. An *observed run* is a run with task names forgotten, keeping which
finish belongs to which start. N_w(P) is the number of runs of P observed as w. If I_w is the interval order
of w, then N_w(P) = ext(P, I_w). Every interval order is some I_w.

**Theorem 1.** The functions w ↦ N_w(P), for P ∈ SP, are linearly independent over ℚ.

**Corollary 2 (no further laws).** If two formal ℚ-combinations of fork-join programs have the same counted
runs, they are equal using only: ∥ is associative and commutative, ; is associative, and both have the empty
program as unit.

**Corollary 3 (random programs).** Pick a fork-join program from a finitely supported distribution p, then one
of its runs uniformly at random. The distribution of the observed run determines p.

*Proof.* The observed distribution is Σ_P p(P) N_w(P) / |runs(P)|. By Theorem 1 it determines each
p(P)/|runs(P)|, hence p(P). ∎

**Corollary 4 (sharpness).** SP is the largest class of orders that contains SP, is closed under induced
suborders, and satisfies Theorem 1.

*Proof.* A larger such class contains an order that is not N-free, hence contains N. But
C₂∥C₂ and 2N − A₂;A₂ have the same counted runs (the 2+2 relation), and C₂∥C₂ and A₂;A₂ are in SP. ∎

So the freeness is special to fork-join. Futures, which can express N, already satisfy an extra equation at
four tasks.

**Durations matter.** Under equal-duration observation (ext against semiorders only), Theorem 1 fails at four
tasks: (x;y;z)∥w ≡ x;((y;z)∥w) + ((x;y)∥w);z − x;(y∥w);z.

**Labels.** Theorem 1 also holds for tasks labelled by any alphabet, with labels visible in the run. Give each
label its own copy of the variables below; the proof does not change.

## Marked orders

The proof is an induction that needs programs caught mid-run. Fix an infinite set of colours.

A *marked order* is an order in which each minimal element may carry a left colour and each maximal element
may carry a right colour. A left-marked task had already started when the window opened. A right-marked task
is still active when it closes. These are the active positions of a pause.

A window is a finite chain E. Take independent variables

- x_{ij} (i < j in E), for a task that starts at i and finishes at j;
- z^c_j, for a task with left colour c that finishes at j;
- w^c_i, for a task with right colour c that starts at i;
- y^{c,c′}, for a task carrying both colours.

F_P(E) is the sum, over all ways to give each task of P an interval of its kind so that u finishes no later
than v starts whenever u < v, of the product of the variables. (A left mark counts as a start before E, and a
right mark as a finish after E.)

For unmarked P, the coefficient of a monomial is ext(P,I)/m, where I is the interval order of its multiset of
intervals and m > 0 depends only on the monomial. So Σ c_P N_w(P) = 0 for all w implies Σ c_P F_P(E) = 0 for
all E. Theorem 1 therefore follows from:

**Theorem 1′.** If Σ c_P F_P(E) = 0 for all E, over finitely many marked P ∈ SP, then every c_P = 0.

## Proof of Theorem 1′

F_P is homogeneous of degree |P|, so take all P of one size n and use induction on n. For n = 1 the functions
are Σx_{ij}, Σz^c_j, Σw^c_i and y^{c,c′}, which are independent. Let n ≥ 2.

**Step 1: doubly marked tasks.** A doubly marked task is both minimal and maximal, so it is isolated, and it
contributes a factor y^{c,c′}. The y-monomial of a term is exactly its multiset of doubly marked tasks.
Comparing y-monomials and using induction leaves only terms with no doubly marked task.

**Step 2: parallel programs.** Let T = A∥B be a term, with A and B nonempty. Take the window

    e₀ < E₁ < E₂ < e₃      (e₀ and e₃ single points)

and set to zero every variable except those of the following two families.

| | starts | finishes |
|---|---|---|
| Family 1 | in E₁, or at a left colour | in E₁, at e₃, or at a right colour |
| Family 2 | in E₂, at e₀, or at a left colour | in E₂, or at a right colour |

A task with both an original left and an original right colour does not occur, by Step 1. The
variables of the two families are then disjoint.

Let T′ be any term, and let A′ and B′ be the tasks of T′ given intervals of Family 1 and Family 2. Treat e₃ as
a fresh right colour r and e₀ as a fresh left colour l. Then:

- a Family 2 task never finishes before a Family 1 task starts, so T′ has no relation b < a;
- if a finishes in E₁ and b starts in E₂, then a finishes before b starts, so a relation a < b costs nothing;
  no other relation a < b is possible.

So F_{T′} becomes a sum of products F_{A′}(E₁) F_{B′}(E₂), over the splittings T′ = A′ ⊔ B′ and choices of
fresh marks in which no b is below an a. Fresh r marks go on maximal tasks of T′, and fresh l marks on
minimal ones.

By induction the functions F_{A′}, and likewise the F_{B′}, are independent. The two sets of variables are
disjoint, so the products are independent. Hence for each pair (A*,B*) the total coefficient vanishes:

    Σ_{T′} c_{T′} · n(T′) = 0,

where n(T′) counts the splittings of T′ that produce (A*,B*).

Choose A* to be A with r on every maximal task that had no right mark, and B* to be B with l on every minimal
task that had no left mark.

*Claim: n(T′) > 0 only for T′ = T.* Suppose T′ produces (A*,B*). Its underlying order is A ⊔ B plus some
relations a < b. If there are none, T′ = A∥B = T, with the same original marks. Otherwise take a relation
a < b. Every maximal task of A is right-marked, so it is maximal in T′. So a is not maximal in A, and there is
a′ > a with a′ maximal in A. In the same way there is b′ < b with b′ minimal in B and minimal in T′. Then

    a < a′,   a < b,   b′ < b,

and no other relation holds among the four: a′ is maximal, b′ is minimal, and nothing in B is below anything
in A. This is an induced N, and T′ is series-parallel. Contradiction.

Since n(T) ≥ 1, c_T = 0. So every parallel term vanishes.

**Step 3: sequential programs.** The remaining terms are T = F;R with R nonempty and F the first factor, which
is not itself a sequential composite. Suppose some c_T ≠ 0, and choose such a T with |F| largest. Take the
window E₁ < E₂ and keep only the tasks that start in E₁ or at a left colour and finish in E₁, and the tasks
that start in E₂ and finish in E₂ or at a right colour. As in Step 2, the coefficient of (F,R) vanishes.

Let T′ = F′;R′ be a remaining term with c_{T′} ≠ 0 that produces (F,R). The part D ≅ F is a down-set of T′, so
D ⊆ F′ or D ⊇ F′. Also |F′| ≤ |F| = |D|. In the first case D = F′. In the second D = F′;S with S a down-set
of R′, and since F is not a sequential composite, S is empty. Either way D = F′, so T′ = F;R = T, in exactly
one way. Hence c_T = 0, a contradiction. ∎

## What does the work

- **The coproduct, with marks.** Splitting the window splits T′ at a pause. The pair (A′,B′) is a cut of T′,
  and the fresh marks record tasks that are active across it. Step 3 uses the plain cut.
- **Compatibility of the coproduct with ∥ and ;.** Step 3 is the description of the cuts of F;R.
- **N-freeness.** It is used once, in the claim of Step 2, and Corollary 4 shows it cannot be dropped.
- **Not used:** the antipode and the convolution inverse. The proof could be written as a direct
  decomposition of runs without naming the bialgebra. The bialgebra supplies the decomposition and the
  statement (a kernel of a bialgebra map, `research/hunt` M1-1), but no deep theorem about it is applied.

## Checks

`check_steps.py 5` (about 3 seconds) enumerates every marked series-parallel order with n ≤ 5, with one
original colour on each side and no doubly marked task. For each split T = A∥B (3006 splits) it lists every
T′ producing (A*,B*): only T occurs. For each sequential T (326 orders) it checks the claim of Step 3. No
failures. Output: `check_steps_output.txt`.

## Prior art

Run 2 made three relevant searches (6, 7 and 8 in `run-2/IDEAS.md`) and found set-level analogues (Gischer;
Tschantz; Bloom–Ésik) but no counted version. The abstract says that Aceto (1991) identifies
ST-trace equivalence with equality on series-parallel pomsets. So `complete` is probably known in substance for
sets of traces. What may be new is linear independence, hence mixtures, with a single label. Read Aceto before
claiming anything.
