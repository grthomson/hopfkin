# Card 01 — The pause law: how any program interleaves with a pipeline under equal-duration observation

Seed 8 (with 7). Status summary: **proved** (written proof below), **checked** (269 instances), uniqueness
**proved**. Prior art: see the end.

## Concurrency statement (one sentence)

When a job W runs beside a three-stage pipeline X;Y;Z and tasks take equal time (unit-duration timetables,
equivalently FIFO thread-pool observation), the count of schedules of (X;Y;Z)∥W on every timetable equals a
signed sum, over the states (pauses) of W, of the counts for programs in which W's finished part may overlap
the first stage, its active part runs during the middle stage and its pending part may overlap the last stage.
The signs are forced: they are the antipode weights, so only states with an antichain of active tasks appear.

## Imported theorems

- **Scott–Suppes 1958** (semiorders are exactly the unit interval orders; verify the citation in Phase 4).
  Used in step 1 of the proof: a task of unit length cannot overlap two intervals separated by a third
  of unit length.
- **Hunt M1-1** (ext pairing; V = span(C) ⊕ K_C) and **G2** (the common kernel of FIFO status series is
  K_Semi = R_{2+2} + R_{3+1}). Used to read "equal for every unit timetable" as "equal in V/K_Semi", and
  for the FIFO reading.
- **The paper's remainder identity** f_M(a,−a,b) = b^{|M|} at a = b = 1 (prop:toggle / sec:inversion), and
  **thm:status-antipode** (with lem:mark) for uniqueness: the coefficients are ζ∘S = p_{−1}.
- Möbius function of a distributive lattice (Rota 1964; Stanley EC1 Ex. 3.9.6): supported on Boolean
  intervals. Used for "only antichain middles".

## Statement (self-contained)

Orders are finite strict partial orders. For orders P, Q of the same size, ext(P,Q) is the number of
bijections φ: P → Q with u <_P v ⇒ φ(u) <_Q φ(v). Read Q as a **timetable**: |Q| time slots, slot u before
slot v when u ends before v starts; ext(P,Q) counts the ways to run task graph P on the timetable. A
**unit timetable** is a semiorder: slots of equal length. Write P ≡ P′ (FIFO-equivalent) when
ext(P,Q) = ext(P′,Q) for every semiorder Q; extend ≡ linearly to ℚ-combinations.

A **pause** of an order W is a pair of down-sets D ⊆ I with I∖D an antichain. For nonempty orders X, Y, Z
and any order W put P = (X;Y;Z)∥W and, for a pause (D,I) of W,

    P_{D,I} = P together with x < w for x ∈ X, w ∈ W∖D, and w < z for w ∈ I, z ∈ Z.

**Theorem 1 (pause law).** (X;Y;Z)∥W ≡ Σ_{(D,I) pause of W} (−1)^{|I∖D|} P_{D,I}.

**Theorem 2 (uniqueness).** Suppose c is a function on isomorphism classes of finite orders such that, for
all X, Y, Z, W, (X;Y;Z)∥W ≡ Σ c(W|_{I∖D}) P_{D,I}, the sum running over **all** nested pairs of down-sets
D ⊆ I of W (the middle-weighted form of lem:mark). Then c(M) = (−1)^{|M|} if M is an antichain and 0
otherwise, that is c = ζ∘S. Already the chain timetables (sequential runs) force this.

The case W = one task is the hunt's 3+1 generator (G2): (x;y;z)∥w ≡ x;((y;z)∥w) + ((x;y)∥w);z − x;(y∥w);z,
with x, y, z allowed to be arbitrary programs. The law fails if w is replaced by two tasks with the
one-task coefficients (checked); Theorem 1 gives the correct law for every W.

## Proof

*Theorem 1.* Fix a semiorder Q with a unit-interval representation f (u <_Q v iff f(u) + 1 < f(v)), and an
order-preserving bijection φ: P → Q. Put L_φ = {w ∈ W : not (φ(x) <_Q φ(w) for all x ∈ X)} and
U_φ = {w ∈ W : φ(w) <_Q φ(z) for all z ∈ Z}.

1. *L_φ ⊆ U_φ.* If w ∈ L_φ there is x with f(w) ≤ f(x) + 1. For any z ∈ Z pick y ∈ Y (Y ≠ ∅); then
   f(x) + 1 < f(y) and f(y) + 1 < f(z), so f(w) + 1 ≤ f(x) + 2 < f(y) + 1 < f(z), i.e. w < z.
   (Unit length is used here: this is the only place the timetable class enters.)
2. L_φ and U_φ are down-sets of W (if w′ <_W w then φ(w′) < φ(w); being above all of X passes up, being
   below all of Z passes down).
3. φ preserves the extra relations of P_{D,I} iff W∖D ⊆ W∖L_φ and I ⊆ U_φ, i.e. iff L_φ ⊆ D ⊆ I ⊆ U_φ.
   So ext(P_{D,I},Q) counts exactly the φ whose interval [L_φ, U_φ] contains the pause (D,I).
4. The pauses (D,I) of W with L ⊆ D ⊆ I ⊆ U are the pauses of the order M = W|_{U∖L} (shift by L). Their
   signed count Σ(−1)^{|I∖D|} is f_M(1,−1,1) = 1, the paper's remainder identity (division at z = −a).
5. Summing over φ: Σ_{(D,I)} (−1)^{|I∖D|} ext(P_{D,I},Q) = Σ_φ 1 = ext(P,Q). ∎

*Theorem 2.* Let c, c′ both satisfy the hypothesis and put g = ζ ⋆ (c − c′) ⋆ ζ. Repeating steps 1–3 with
all nested pairs shows that φ is counted with weight (ζ ⋆ c ⋆ ζ)(W|_{U_φ∖L_φ}) (step 4 is now a sum over
all nested pairs in the interval, which is a double convolution with ζ). So Σ_φ g(W|_{U_φ∖L_φ}) = 0 for
every Q. Taking W = ∅ gives c(∅) = 1. Suppose g ≠ 0 and take W of least size with g(W) ≠ 0. Take
X = Y = Z = one task and Q a chain, so φ runs over the linear extensions of P. Only the φ that place all
of W between x and z have U_φ∖L_φ = W; every other φ sees a smaller order, where g vanishes. There are
e(W)·(|W| + 1) > 0 such φ, so g(W) = 0, a contradiction. Hence ζ ⋆ c ⋆ ζ = ζ for every valid c, and c =
ζ^{−1} = ζ∘S. By the Möbius function of a distributive lattice (or by thm:status-antipode at a = b = 1),
ζ∘S(M) = (−1)^{|M|}[M antichain]. ∎

## What it says on the concurrency side

Equal-duration tasks (or a FIFO pool whose observer sees anonymous starts and finishes, G2; or the segment
order of a sliding window, raw 10) cannot let one task straddle a whole pipeline stage. Theorem 1 is the exact
bookkeeping of that fact: the possible relative placements of W against the pipeline are its pauses, read as
"done early / running during the middle stage / started late". A tester or model counter that uses FIFO
counts can rewrite (X;Y;Z)∥W into f_W(1,1,1) programs in which W is more ordered against the pipeline,
with the number of terms given by the rules table (f_{W∥W′} = f_W f_{W′}: the laws for independent parts of
W multiply; the ; row gives the law for sequential parts). The law is false for ST observation (pointer logs,
tasks of arbitrary duration): it fails in all 269 checked instances modulo K_Int. So it is a law that
separates equal-duration observation from general real-time observation.

## Why it goes beyond the identification

The hunt had one generator (W = one task) and no law for W ≥ 2 tasks. Inclusion–exclusion over "which
tasks overlap which stage" a priori runs over all nested pairs of cuts with unknown coefficients. Two
algebraic facts do the work: the remainder identity collapses each interval [L_φ,U_φ] to 1 (step 4), and the
uniqueness theorem (thm:status-antipode, with lem:mark's middle-weighted form) forces the coefficients to be
the antipode ζ∘S, whose support is the antichains. Without the antipode step one only knows that *some*
signed sum works; the control computation shows the natural guess (all nested pairs, sign (−1)^{|I∖D|})
fails in 77 of 269 instances.

## Controls

| Control | W | Law |
|---|---|---|
| C-lin | chain C_k | 2k+1 terms (pauses of a chain: k+1 quiescent cuts, k one-active states); signs alternate along the chain. This is McBride's one-hole dissection of W indexing the law. |
| C-anti | antichain A_k | 3^k terms; the law is the product of k copies of the one-task 3+1 law (∥ row of tab:rules). |
| C-N | N | f_N(1,1,1) = 21 terms; nontrivial (N is not SP, so the law also covers non-fork-join W). |
| C-V | V (ForkJoin) | 11 terms, one per state of `Cel ForkJoin`. |
| Lock | n/a | No conflicts in this card. |
| C-shadow | Boolean | Over 𝔹 the statement becomes "P schedules on Q iff some P_{D,D} does": a union over cuts (quiescent pauses only), with overlapping terms. Active tasks appear only as inclusion–exclusion corrections in the counted law. The linear law has no set-level counterpart; the claim survives the shadow test. |

## Status

- Theorem 1: **proved** (above). **Checked** (`checks/check_pause_law.py`, 4.8 s): every W with |W| ≤ 4 and
  every X, Y, Z (arbitrary orders) with total size ≤ 7, 269 instances, 0 failures, by exact projection onto the
  semiorder basis (straightening; `check_fifo_laws.py` section (0) checks the projection against brute-force
  ext for all orders n ≤ 5).
- Controls: nested pairs instead of pauses fail 77/269; the law modulo K_Int fails 269/269.
- Theorem 2: **proved** (above). Not separately computed.
- Ready to mechanise: the statement needs ext, semiorders as unit interval orders and the remainder identity
  (already in Lean as the toggle). The unit-interval step 1 is three inequalities.

## Kill test

- A semiorder Q and orders X, Y, Z, W with ext((X;Y;Z)∥W, Q) ≠ Σ (−1)^{|I∖D|} ext(P_{D,I}, Q). (None for
  total size ≤ 7.)
- Prior art stating the pause law, or the 3+1 straightening for an arbitrary block W, would demote novelty.

## Reverse pointer

Guay-Paquet's modular relation reduces the Stanley–Stembridge conjecture from (3+1)-free posets to unit
interval orders by a linear relation among chromatic symmetric functions. The pause law is a different linear
reduction (ext against unit timetables) indexed by pauses. Question with no concurrency counterpart yet: is
there a pause-indexed modular relation for chromatic quasisymmetric functions, i.e. does Theorem 1 have an
image under the map P ↦ X_{inc(P)}?

## Prior art

Searches 3, 9, 10, 11 and 13 (numbering of the log in `IDEAS.md`).

- **Mathematics: partly known in shape.** Guay-Paquet (arXiv:1306.2400, 2013, Prop. 3.1) proves a *modular
  law* CSF(P) + CSF(P₁₂) = CSF(P₁) + CSF(P₂) for chromatic symmetric functions of (3+1)-free posets. Read via
  ar5iv, it has four terms, coefficients 1, and two relations that share a vertex. The one-task 3+1 law has
  exactly this shape: P + P[x<w<z] ≡ P[x<w] + P[w<z]. Abreu–Nigro (arXiv:2006.00657, 2020; abstract checked)
  show that a function on unit interval orders satisfying the modular law is determined by its values on
  disjoint unions of complete graphs, which is a uniqueness result of the same kind as Theorem 2. Both concern
  chromatic functions, not ext against semiorders. The one-task law is already hunt G2.
- **Not found:** the pause law for a block W, its pause indexing, and the antipode uniqueness. That is three
  targeted searches, not a proof of novelty.
- **Concurrency: not found.** Interval semantics is standard: Vogler 1991/1992 (interval orders and action
  refinement), Janicki–Koutny 1997 (interval order structures), Janicki–Yin 2017 (interval traces). No source
  was found that treats semiorder (equal-duration) observation as its own semantics, or counted observation.
- **Scott–Suppes 1958** (semiorders are the unit interval orders, excluding 2+2 and 1+3) was confirmed in the
  search results.
