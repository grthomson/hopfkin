# JLAMP referee report, round 11 (second round)

"Concurrent Dissection in the Bialgebra of Finite Orders"

Re-read for this round: `main.tex`, `s01-intro.tex`, `s04-states.tex`, `s03-calculus.tex`, `inversion.tex`, `s09-evaluation.tex`, `s10-related.tex`, `appendix.tex`. For `macros.tex`, `s05-bialgebra.tex` and the figures I rely on my round-10 reading. Line numbers refer to the current files.

---

## A. Second-round verdict

**Minor revision.** This is closer to acceptance than round 10.

The revision did real work:
- The bialgebra now has an operational job. There is a categorification table (`s10:51-83`), and the operators L, L_k and L² − 2L₂ are applied to the residual order.
- The missing formulas and restorations were added.
- A small Haskell interface was added.

What remains:
- related work;
- citing classical results that are now presented without attribution;
- a limitations paragraph;
- terminology (Part B). I would not delay acceptance over the terminology, but it is the main obstacle for readers from either community.

### Round-10 weaknesses

| Item | Status | One line |
|---|---|---|
| W1 bialgebra earns its place | **Partly addressed** | The table at `s10:51-83` and the batch and enabling operators (`s09:239-304`) give the bialgebra operational content. The new results are classical, though, and uncited (see N1). There is no labelled (species-level) formulation. The title is unchanged, which is now defensible. |
| W2 no code | **Addressed** | McBride's `right` signature (`s03:70-75`); the `Frame`/`State`/`step` interface (`s09:124-134`). |
| W3 motivation for P_s | **Not addressed** | `s01:57-62` and `s09:23-25` are unchanged. The paper still does not say that P_s is a scheduling policy for pure folds, or which orders matter. |
| W4 signposting | **Partly addressed** | There is now a contributions list (`s01:84-101`) and the appendix is referenced (`s01:106`). Still missing: a roadmap, and a statement in the body of which results are mechanised. |
| W5 related work | **Not addressed** | The related-work section has no new positioning. It still omits defunctionalised continuations and abstract machines, species derivatives, series-parallel orders, event structures, step semantics, and the expansion law. |
| W6 terse definitions | **Addressed** | Q_ν (`s03:23-27`), Q′_μ (`s03:38-42`), W_ℓ (`s03:169-174`) and Mid_Q (`s03:273-277`) are now given as formulas. |

### Round-10 restore list

| Item | Status |
|---|---|
| Contributions list | **Addressed** (`s01:84-101`) |
| ∂₁⋄∂₁ = M_{δ⋆δ} and the C₂/A₂ table | **Addressed and extended** (`inversion.tex:227-271`, eq. `successive`) |
| f_P − f_{C_ℓ} = (a+z)(z+b)w_ℓ, with the nonnegative quotient | **Addressed** (`inversion.tex:201-209`) |
| Derivative vs divided difference | **Addressed** (`inversion.tex:185-199`) |
| "p_z is a character" | **Not addressed.** Harmless: the product law now comes from Thm `three`. |
| Races/conflict as future work | **Not addressed.** There is still no limitations or future-work paragraph. |

Of my other round-10 comments, these were resolved:
- the derivative notation was renamed to F′_P (C15);
- the run-tree legend was added (C36);
- fusion now has its own subsection (C39, partly: it is still not a numbered proposition, and the parity example still comes before the general statement).

These were not addressed:
- C12 and C13 (the wording of Def. `dissection`, `s04:85-95`);
- C25 (no citation for the bicomodule statement, `inversion.tex:70-71`);
- C26 (the Möbius-function citation is still placed after the proof, `inversion.tex:156-157`);
- C28 (the unmotivated "side of cancellation" paragraph, `inversion.tex:166-169`).

### New problems introduced by the revision

**N1. Classical results are presented as new.**
- The Leibniz rule L(P‖Q) = L(P)‖Q + P‖L(Q) (Prop. `batch`, `s09:264-280`) is the expansion law for interleaving parallel composition. It is the same as the Brzozowski-derivative rule for the shuffle product, (u⧢v)′ = u′⧢v + u⧢v′.
- The family (L_k) is a Hasse–Schmidt ("higher") derivation.
- L² − 2L₂ (Cor. `enabled`) separates interleavings of independent moves from causally ordered pairs. This is the standard diamond/independence picture of Mazurkiewicz traces and step semantics.

These are fine as worked instances of the bialgebra, but they need citations. The abstract (`main.tex:48-51`) should not present them as headline findings.

**N2. The "inspection" model is invented and informal.** `s09:241-242` and `s09:282-285` ("inspect a saved state once and issue several moves … One inspection suffices for the whole batch") introduce an operational notion that is defined nowhere. The standard notion is a *step* in step semantics: a set of concurrently enabled transitions fired together. Use that notion and delete "inspection".

**N3. The word "step" is overloaded.** It now means three things:
- the Haskell `step` function, which returns single moves (`s09:132`);
- a single move ("A single step is a derivation", `s09:265`; "Taking two successive steps", `s09:285`);
- in the abstract, the operator L ("a single step acts as a derivation", `main.tex:49`).

In concurrency, "step" usually means a *set* of concurrent transitions, which is exactly what the paper calls a "batch". See Part B, items 10–11.

**N4. The inversion section is now even more of a detour.** §5 now also contains `sec:successive` (`inversion.tex:227-271`), which is used only in §7.4 (`s09:298`). Move it next to Fig. `square` (`s04:110-126`), where the "two paths vs one square" question is first raised, or to just before `sec:batch`.

**N5. Notation clashes, including new ones.**
- T denotes trees (`s09:17`), operators compatible with cuts (`inversion.tex:43`) and maximal elements T_I (`s03:35`).
- L_k (`s09:250`) sits next to the layer type 𝓛 (`s09:87`).
- M_d (`inversion.tex:35`) sits next to the frame type 𝓜 (`s09:52`).

Rename T_I to max(P|_I) or M_I, the operators to Φ or Θ, and L_k to N_k or "batch operators B_k" (B is free in that section).

**N6. The appendix scope list is incomplete.** `appendix.tex:45-49` lists the results proved on paper, but omits Thm `three`, eq. `positive`, `sec:successive` and Thm `status-antipode` by name. The word "include" makes the list non-exhaustive. Make it exhaustive. The round-10 version listed the three-factor formula; that entry has been lost.

**N7. The conclusion is now redundant.** `s10:44-49` opens oddly ("At the multiplication, …"). `s10:85-89` restates the table it follows ("Cor. enabled separates the two cases" repeats the preceding sentence). The table is good. Trim the surrounding prose to two or three sentences and add the missing limitations paragraph.

**N8. The abstract has lengthened.** Its last four sentences (`main.tex:46-52`) carry too much and are cryptic to both communities ("Comparing two steps with one simultaneous batch isolates the moves enabled by the first step"). For a suggested rewrite see Part C, item 7.

**N9. The Haskell naming for the dissection type is non-standard.** `Hole g a b` (`s03:71-75`) names McBride's dissection type. McBride calls it `Diss p c j`, putting *clowns* (results) before *jokers* (inputs), and he uses "hole" for the one-hole context of the *derivative*. Use `Diss g b a`, or at least note the change of argument order.

---

## B. Terminology audit

Guiding principle: the paper speaks to two communities. On the FP side, the key vocabulary is McBride/Huet (dissection, clowns/jokers, one-hole context, focus, zipper), containers (shape, position), abstract machines (frame, continuation, stack) and folds (algebra, fusion). On the concurrency side, it is event structures (event, configuration, causality, enabling), ST semantics (start/end events, ST-configurations), runs and interleavings, step semantics, and schedulers. Where the two communities use one word differently, prefer a word that clashes with neither.

### B1. Terms that are misused or clash between communities (fix these)

**1. "checkpoint" for a reachable pair (D, I).** Defined at `s04:35-37`. Used at `s04:45, 59, 86, 160, 167, 211`; `s03:103-104, 155, 166, 212, 260-261, 269, 298, 322`; `inversion.tex:183`; `s09:6`; `s10:71`.
- *Problem.* In systems and distributed computing, a checkpoint is a *saved global state used for recovery*, typically saved by a protocol. In event-structure semantics, a pair (finished set, started set) of an ST-semantics is an **ST-configuration**. (The author should check the exact definition and citation; van Glabbeek and Plotkin's configuration-structure work is the usual source.) The paper's own result St(P) ≅ J(P̂) (`s04:217-220`) shows that (D, I) is exactly a **configuration of the split order**. The macro name `\St` already reads as "ST".
- *Replacement.* "ST-configuration" (or just "configuration" once St(P) ≅ J(P̂) is stated). Keep "checkpoint" only for the *saved machine state* m_C in §7.3 (`s09:232`), where its systems meaning is exactly right.

**2. "continuation" for a run.** At `s09:234` "Maximal continuations are exactly the linear extensions of U(m_C)"; at `s01:82` "calculate the possible continuations".
- *Problem.* In PL a continuation is the *rest of the computation as a function or evaluation context*. Here the word means "a sequence of further moves", which concurrency theory calls a run or execution. In a paper that also has frames and stacks, FP readers will read "continuation" in the PL sense and be misled.
- *Replacement.* At `s09:234`: "The maximal runs from m_C are exactly the linear extensions of U(m_C)". At `s01:82`: "and compute the possible next moves".

**3. "frame" for the whole suspended state of a subtree, and "layer" for what PL calls a frame.** At `s09:43-60` (𝓜, "frame type"), `s09:75-120`, `s03:229`, `main.tex:46-47`, `s10:39`.
- *Problem.* In abstract machines (CEK, Danvy's functional correspondence) and in runtimes, a *frame* is **one layer** of the continuation or stack, and the continuation is a *stack of frames*. The paper inverts this: 𝓜 (a tree containing many `run` nodes) is called a "frame", and one level of the path to the running call is called a "layer" (`s09:85-89`). Prop. `genstack` then says, in effect, that "frames are lists of layers", whereas the standard phrasing is "the context is a list of frames".
- *Replacement.* Call 𝓜 the type of **suspended subtrees** (or "in-progress subtrees"; the Haskell type could be `Susp g b`). Call 𝓛 the **frame** type. Then Prop. `genstack` reads: "suspended subtrees with one running application ≅ a stack of frames × arguments", which is exactly the standard zipper/stack statement. In the parallel case, 𝓜 with several running applications is close to what parallel runtimes call a **cactus stack** (a tree of stacks, as in Cilk), and this is worth one sentence in related work.

**4. "step" vs "move" vs "batch".** "Step" appears at `s01:103`, `s09:132, 136, 150, 188, 211-224, 265, 285` and `main.tex:49-50`. "Move" appears at `s01:33-34, 98-99`, `s04:226`, `s09:135, 244, 256` and in Cor. `enabled`. "Batch" appears at `s01:98`, `s09:269, 283-284` and `s10:77`.
- *Problem.* In concurrency, a single transition is a move, transition or event occurrence. A **step** is a set of concurrently enabled transitions fired together (step semantics, as for Petri nets). The paper uses "step" and "move" as synonyms for a single transition and invents "batch" for the standard *step*.
- *Replacement.* Use "move" for a single transition everywhere in the prose; keeping the Haskell name `step` for the small-step function is fine. Rename "batch" to "**step** (in the sense of step semantics)", or keep "batch" but define it once as "a step in the sense of step semantics" with a citation. Fix `main.tex:49` ("a single step acts as a derivation") to "the one-move operator L is a derivation", and `s09:285` to "two successive moves".

**5. "A scheduler chooses as follows"** (`s09:136`).
- *Problem.* The itemised list (`s09:138-148`) defines the **enabled moves**, the transition relation. A scheduler is the *policy that picks one* of them. As written, the list reads as a scheduling policy.
- *Replacement.* "The possible moves are the following; a scheduler picks one of them."

**6. "run": constructor vs execution.** The constructor `run`/`Run` (a running root holding its arguments, `s09:56, 129`) sits next to Theorem "Exact runs" (`s09:184`) and "All six complete runs" (`s09:166`), where "run" means an execution.
- *Problem.* Two meanings within one section. In concurrency, "run" means an execution sequence.
- *Replacement.* Keep "run" for executions. Rename the constructor `Active` (or `Apply`/`Call`). If the theorem is renamed, use "Reachable states are configurations".

**7. "hole" for positions that carry data.** Def. `dissection` (`s04:86-89`) calls R the holes. F_P(A, Z, B) then puts a Z-value at each of them (`s04:149`, "a suspended call at each position in the middle"; `s04:169-170`).
- *Problem.* For McBride and Huet a hole is *empty*. A context-with-hole plus a value in the hole is a zipper (context + **focus**). The paper's usage is correct only for Z = 1, which the paper notes at `s04:164-165`.
- *Replacement.* Keep "hole" for the positions of R in the untyped dissection and in F_P(A, 1, B). For general Z, say "the running positions carry Z-values", or "F_P(A, Z, B) plugs a Z-value into each hole". Drop "suspended call" at `s04:149` in favour of "running call", the word used everywhere else.

**8. "a hole now denotes a move"** (`s09:244-245`).
- *Problem.* A hole is a position. Here the positions are *events* (start and finish endpoints), so a hole is an event, and choosing it is a move.
- *Replacement.* "Its positions are start and finish events, so a hole is an event that can occur next; in Dep(v) a hole was a running call."

**9. "middle layer" vs "middle piece" vs "middle order" vs "intervening piece" vs "gap".**
- "Middle layer": `inversion.tex:4, 11` and the label `sec:running-layer` (`s04:29`).
- "Middle piece": `s04:14-25, 41, 47`.
- "Middle order": `inversion.tex:17, 32`.
- "Intervening piece": `inversion.tex:236`.
- "Gap": `inversion.tex:244`.
- *Problem.* There are five names for one object, and "layer" also names the stack levels in §7.
- *Replacement.* Use "middle piece" throughout. Use "middle order" only when stressing that it is an order.

**10. "inspection" / "inspect a saved state once"** (`s09:241-242, 284-285`). This is an invented operational notion (N2).
- *Replacement.* "A scheduler that fires a set of concurrently enabled moves at once (a step) can choose any set of minimal events." Delete `s09:284-285`.

**11. "derivation for parallel composition", "higher derivation"** (`s09:265-269`, `main.tex:49`).
- *Problem.* These are correct algebraic terms, but the concurrency name of the same fact is the **expansion law** for interleaving, and the formal-language name is the **Brzozowski derivative of the shuffle**. FP and concurrency readers recognise those names, not "derivation".
- *Replacement.* Keep the algebraic statement, add "(the expansion law of interleaving; cf. the derivative of a shuffle product)", and call (L_k) a Hasse–Schmidt derivation with a citation.

**12. "enables"** (Cor. `enabled`, `s09:287-303`; `s01:99-100`; `s10:80`).
- This matches the Petri-net and event-structure sense (y is not enabled before x and is enabled after it). It is fine.
- One exception: at `s09:301-303` say "x is the only remaining causal predecessor of y", which is the event-structure phrasing.

### B2. Terms used inconsistently (unify)

**13. Call states.** The paper uses "pending" (`s04:11, 33`), "fresh" (subtrees, `s09:45, 61`; blocks, `s03:316`), "ready" (`s03:216`, `s09:66, 310`, and Fig. `batch` `s09:332-333`), "waiting" (`s09:49, 310`), "running", "in progress" (blocks and subtrees, `s03:271`), "finished", "returned", "done", "completed" (`s03:81, 83`; `s10:65`) and "terminations" (`s04:224`).
- *Standard alignment.* Task and thread vocabulary distinguishes *ready* (enabled, not started), *waiting/blocked*, *running* and *terminated/completed*. The paper's statuses map onto it cleanly:
  - pending = ready ∪ waiting;
  - running;
  - finished.
- *Replacement.* Add one sentence at `s04:31-35`: "A pending call is *ready* if all its predecessors have finished (it is minimal in the residual) and *waiting* otherwise." Then:
  - use "finished" for calls and "done" only as the constructor;
  - replace "completed structure" (`s03:81, 83`, `s10:65`) with "finished structure";
  - replace "terminations" (`s04:224`) with "finishes", or "start and end events" if ST terminology is preferred;
  - fix `s09:310` "The multiplication w is waiting", which is correct in this sense, but only once "waiting" has been defined.

**14. "running" vs "in progress" for an outer position** (`s03:280-281`: "A block in progress occupies a running position in the outer order").
- *Problem.* A block can be in progress while nothing inside it runs (Fig. `block`). Calling its outer position "running" stretches the word. ST semantics uses *active* for a started-but-unfinished action.
- *Replacement.* "A block in progress occupies a position of R in the outer order." Optionally, define R once as the **active** positions and keep "running" for calls.

**15. "application" vs "call".** "Call" is used in `s01`–`s04`; "application" in `s01:36, 103-105` and throughout `s09`.
- *Replacement.* Choose one ("call"). If "application of the algebra" is meant in §7, say so once.

**16. "cursor" vs "focus".** "Cursor": `s01:41-44, 93`, `s03:50, 191`, `s04:265`, `inversion.tex:225`. "Focus": `s04:138, 197`, `s10:4, 9`.
- *Replacement.* "Focus" is Huet's term and the zipper standard. Use it throughout, or define "cursor" once as the focus of a left-to-right traversal.

**17. "slot" vs "position".** "Slot" appears at `s05:48-49`, `s09:144, 179, 200, 357` and `s10:68`. "Position" is the container term (`s04:203-207`).
- *Replacement.* Use "position", and "argument position" where the child index is meant.

**18. "cut" vs "down-set" vs "configuration".**
- "Cut" for a down-set agrees with distributed snapshots (consistent cut) and, for trees, with Connes–Kreimer admissible cuts.
- *Replacement.* Keep "cut", but say once (at `s05:25-26`) that a cut is a *configuration* in event-structure terms and a *consistent cut* in snapshot terms. With that sentence, the paper serves both communities.

**19. "dependency order" vs "precedence".** "Dependency order" is used throughout; "precedence" appears at `s10:28-31`.
- *Problem.* For pure folds the order is a scheduling constraint, not a data dependency (W3). Scheduling theory calls it a **precedence order** (precedence constraints). Event structures call it **causality**.
- *Replacement.* Either keep "dependency order" and state once that for pure folds it is a precedence constraint chosen by the programmer, or switch to "precedence order". Do not alternate.

**20. "block"** (`s03:225-345`; `s09:36, 173, 199`).
- *Problem.* "Block" is informal. The order-theoretic name of P∘(Q_e) is the **lexicographic sum** (also "substitution composition"). The Q_e are its summands, or *modules* in modular decomposition.
- *Replacement.* Name the construction "lexicographic sum" once with a citation. "Block" is fine informally afterwards.

**21. "split order", "endpoint", "unexecuted endpoints".** "Split order" is used at `s04:209-228` and in `s09`; "endpoint" in `s04:212`, `s09:170-245`; "unexecuted endpoints" at `s09:170`.
- "Split order" matches van Glabbeek–Vaandrager *splitting* (ST semantics) and is fine. Cite the splitting construction at the definition (`s04:213-215`), not only at `s04:225`.
- *Replacement.* Prefer "start event x⁻ and finish event x⁺" over "endpoint", which is a geometric word, and "remaining events" over "unexecuted endpoints".

**22. "residual" vs "remaining work".** "Remaining work" is used at `s05:6, 27`; "residual order" from `s09:170`.
- "Residual" matches process-calculus usage (what is left after a transition) and is fine.
- *Replacement.* Introduce "residual" at `s05:27` ("the remaining work, or *residual*, has order P|_{D^c}") and use it consistently.

**23. "resumable".** "Resumable fold" is fine. Note that PL semantics has *resumptions* (Plotkin; the resumption monad) as the standard domain for interleaving concurrency. The machine states here are concrete resumptions, so one sentence in related work would connect the two.

**24. "thread"** (`s04:143`: "the other thread contributes an ordinary cut").
- *Problem.* A thread is a sequential process, but a component of P‖Q need not be sequential.
- *Replacement.* "the other component".

**25. "Busy"** (`s09:131, 134`). This is an invented constructor name.
- *Replacement.* `InProgress` or `Susp`, consistent with item 3.

**26. "Hole g a b"** (`s03:71-75`). See N9. Use `Diss g b a` (clowns first, as McBride does).

### B3. Purple prose, redundancy and coinages to delete

- `s01:78-82` "Together they let us describe the context of a pause and calculate the possible continuations." Vague, and it misuses "continuation". Replace with: "The coproduct enumerates pairs of cuts; the product handles parallel composition."
- `s04:92` "This distinction matters even for V." The antecedent is unclear. Replace with: "Named positions matter even for V."
- `s04:95` "Exchanging u and v gives two more dissections." Ambiguous (round-10 C13). Say which.
- `s04:190-191` "The construction so far has used only cuts and the positions they separate." Delete.
- `s04:262-265` The transition paragraph can shrink to one sentence.
- `inversion.tex:156-164` This repeats `inversion.tex:3-13` and `s04`. Compress to two sentences.
- `inversion.tex:166-169` The "side of cancellation" paragraph has no stated consequence. Delete or motivate it.
- `inversion.tex:224-225` "The type … also retains the positions needed to move the cursor." This is the fourth statement of the same point. Delete.
- `s09:282-285` The four short sentences about inspections should be deleted (N2).
- `s09:150-154` Fine, but "A record of the moves would distinguish the two paths" should say "a history (the run tree)" to match Fig. `runtree`.
- `s10:44-49` and `s10:85-89`: see N7.
- `main.tex:46-52`: see N8.
- Coinages that can stay because they are defined and useful: "concurrent dissection", "k-hole dissection", "compatible with cuts" (with the standard bicomodule name given once), "remainder law".

---

## C. Highest-value remaining edits (in priority order)

1. **Terminology pass (Part B, items 1–7 and 13).**
   - "checkpoint" → "ST-configuration" for (D, I); keep "checkpoint" only for the saved machine state;
   - 𝓜 → "suspended subtree" and 𝓛 → "frame";
   - "continuation" → "run";
   - "move" for single transitions and "step" (step semantics) for sets;
   - "scheduler chooses" → "possible moves";
   - rename the `run` constructor;
   - define pending = ready ∪ waiting.
2. **Cite classical results where they are used.**
   - The Möbius function of a distributive lattice, inside the proof of Thm `status-antipode`.
   - The expansion law / shuffle-derivative rule, and Hasse–Schmidt derivations, for Prop. `batch`.
   - Independence diamonds (traces and step semantics) for Cor. `enabled`.
   - The bicomodule statement (`inversion.tex:70`).
3. **Related work (W5).** Add one short paragraph each on:
   - defunctionalised continuations and abstract machines, including the cactus stack;
   - species derivatives;
   - event structures, ST-configurations and step semantics;
   - series-parallel orders, the boundary between ‖/; and general P_s;
   - resumptions.
4. **Limitations paragraph** in §8: effects, cancellation, races/conflict (event structures without distributive configuration lattices), and dynamic dependencies.
5. **Move `sec:successive`** out of §5, next to Fig. `square` or just before `sec:batch`.
6. **Make the appendix scope list exhaustive** (Thm `three`, Thm `status-antipode`, eq. `positive`, `sec:successive`, Prop. `batch`, Cor. `enabled`, Prop. `extra`, Thm `exact`). Add one sentence in §1 saying which results are mechanised.
7. **Rewrite the end of the abstract**, for example: "Substitution of orders gives the suspended states of a resumable tree fold; with one running call they form a stack of frames that may hold unfinished siblings. The reachable states are exactly the configurations of the order of start and finish events, and fold fusion holds at every pause." Drop or shorten the sentences on derivations and batches.
8. **W3.** In §1, state that for pure folds P_s is a precedence policy. Name the important cases: an antichain gives tree orders and Connes–Kreimer cuts; a chain gives McBride's dissection; intermediate orders and their uses.
9. **Resolve the notation clashes** (N5): T, L_k/𝓛, M_d/𝓜.
10. **Small fixes.**
    - Make fusion a numbered proposition with the general statement first.
    - Trim the conclusion around Table `programs`.
    - Rename `Hole g a b` → `Diss g b a`.
    - Fix Def. `dissection` wording (`s04:88-89`, "the order P in which the cuts were made").
