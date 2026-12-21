# JLAMP referee report, round 12 (light third round)

I re-read only the eight changed files. Everything else is from memory.

## 1. Verdict: minor revision (close to accept)

Almost all round-11 requests have been carried out, and the abstract, introduction, terminology and appendix are now clearly better. What remains is a light terminology pass and one decision about scope: the new Prop. `summary` material adds algebra that the programming story does not need.

## 2. Round-11 items

- **Addressed:**
  - top-10 items 4 (limitations, `s10:38-44`), 5 (`sec:successive` moved to `s09:317`), 6 (appendix list now exhaustive, `appendix:45-53`), 7 (abstract), 8 (W3, `s01:55-62`) and 9 (T_I → N⁺_I, `Tree`, `Susp`/`Frame`);
  - most of item 10: fusion is now Prop. `fusion` with the general statement first, the conclusion is trimmed, and Def. `dissection` is reworded;
  - N2 ("inspection" is gone), N3 (`moves`, and "step" now means a step in the step-semantics sense, `s09:238-240`), N4, N6, N7, N8.
- **Partly addressed:**
  - **Item 1 (terminology).** checkpoint → configuration, frame/layer → `Susp`/`Frame`, continuation → run, and the `active` constructor are all done, as is pending = ready ∪ waiting (`s04:31-36`). The remaining inconsistencies are listed in §3.
  - **Item 2 / N1 (citations).** Möbius is now cited inside the proof (`inversion.tex:128`). Hasse–Schmidt (`s09:264`) and the independence diamond (`s09:320`) are cited. The interleaving rule is named (`s09:278-281`). The expansion law or shuffle-derivative citation for eq. `leibniz` is still missing.
  - **Item 3 (related work).** Series-parallel orders, conflict-free event structures and ST-structures were added (`s10:15-21`). Defunctionalised continuations and abstract machines, species derivatives, cactus stacks and resumptions are still missing.
  - **N5 (notation clashes).** The old clashes are fixed, but there are new ones: R(t) (`s09:291`) against R = I∖D (`s04:41`), and E_d (`s09:303`) against E_P.
- **Not addressed:**
  - **N9.** The dissection type is still called `Hole g a b` (`s03:73-77`) instead of McBride's `Diss` with clowns first. The constructor `Busy` (`s09:126`) also remains.

## 3. New problems

- **Scope creep.** Prop. `summary` (`s09:432-476`) introduces "summary", "sufficient summary" and "coarsest" without defining them precisely, adds a Hopf-quotient remark with no proof, and links to Aguiar–Bergeron–Sottile ([ABS06]). Prop. `res-inv` (`s09:285-315`) is a neat identity but marginal. Together they make §7 the heaviest section and obscure the fold story. Either move them to an appendix or cut them. If Prop. `summary` stays, define "summary" formally.
- **Prop. `update` (`s04:286-317`).** It assumes *local* maps a_x: A→Z and b_x: Z→B. A fold's finish map needs the children's results, as `s04:318-320` itself admits. State that the proposition is about map-like traversals.
- **Terminology:**
  - **"configuration" has two meanings.** It names the pair (D,I) at `s04:38` and a single down-set at `s10:18-20`. Either say once that (D,I) is a configuration of P̂ (via eq. `split`), or use "ST-configuration" throughout.
  - **"active" vs "running".** The constructor is `active`, but Prop. `genstack` and its proof (`s09:86-105`) and `s09:166, 199, 206` say "running application/root/node". Use "active" for positions and "running" only for calls, or vice versa, consistently.
  - **"prefix sum" (`s10:77-78`).** In FP and parallel programming this means a scan. Use "sum over prefixes".
  - **"suspension" (`s09:58, 73-101`).** In FP this is a thunk. Write "suspended subtree" in full.
  - **"original elements" (`s04:151`)** vs "inputs" everywhere else. Use "inputs".
  - **"until its traversal starts" (`s04:31`).** Write "until it starts".
  - **Leftovers:**
    - "dependency order" (`s01:70`, `s04:212`, `s09:121`) next to "precedence" (`s01:48`);
    - "thread" (`s04:147`);
    - "slot" and "completed structure" (`s10:63-66`, `s03:85-87`);
    - "unexecuted endpoints" (`s09:164`).
- **Redundant sentences.** Delete or fix:
  - `s04:97` ("This distinction matters even for V", which has no clear antecedent);
  - `s04:196-197`;
  - `inversion.tex:166-169` (the side-of-cancellation paragraph, still unmotivated);
  - `inversion.tex:224-225`.
- **Contributions item 3 (`s01:96-98`).** "Inverting the sum over all possible prefixes recovers the moves enabled together" is cryptic, so rephrase it or drop it together with Prop. `res-inv`.

## 4. Remaining edits (priority order)

1. Move Prop. `summary` and the Hopf/[ABS06] remark (and possibly Prop. `res-inv`) to an appendix or cut them. Keep §7 focused on the fold.
2. Terminology pass:
   - active/running;
   - configuration (pair) vs configuration (set);
   - "prefix sum" → "sum over prefixes";
   - "suspension" → "suspended subtree";
   - "inputs";
   - precedence/dependency;
   - `Hole` → `Diss`, `Busy` → `InProgress`;
   - R(t) and E_d → fresh symbols.
3. Related work: one paragraph on defunctionalised continuations and abstract machines (cactus stacks), species derivatives and resumptions. Cite the expansion law or shuffle-derivative rule at eq. `leibniz`.
4. Add a scope sentence to Prop. `update`: it covers map-like traversals with local maps, and the fold case is handled in §7.
5. Delete the redundant sentences listed in §3.
