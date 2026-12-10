# Resuming Partial Programs with Effects, Copies and Concurrent Fills

Dec 7, 2026 · @Botkin Proton

*Draft: §1–2 for review. The status of every claim and its Lean proof are listed in
`claims.md`.*

## Abstract

Programs are increasingly finished while they run. A loop that answers support tickets may
start before the code that drafts each reply exists. The drafts are supplied later, often by an
AI agent and often concurrently, and the run is resumed, not restarted. Resuming is easy to get
wrong. Restarting repeats effects that already happened, and resuming naively can send the same
reply to every customer, send replies to the wrong customers, or send and log in an order no
complete run would produce. We give a calculus in which this kind of resumption is correct by
construction. Each runtime copy of an unfinished piece of code (a *hole*) gets a stable name,
made of the places where it was copied. Each hole declares the effects its eventual code may
have, and evaluation runs ahead of an unfilled hole only past effects that cannot interfere.
We prove that, for holes whose code may have effects, resuming after any fill (the same code
everywhere, different code per copy, or several fills in any order) reaches the result of a
complete rerun, with an effect history equal to the rerun's up to reordering independent
effects. All results are mechanised in Lean 4.

## 1. Introduction

Consider a support system that answers a batch of tickets:

```
for t in tickets do
  (let reply = ?draft(t) in send_email(t, reply));
  log(t)
```

The reply to each ticket is not yet written. It is a *hole*, `?draft(t)`, to be filled later,
perhaps by a language model, perhaps by a person. We would like to start the loop now, let it
do whatever does not depend on the missing replies, and, as drafts arrive, continue from where
it stopped. This is *fill-and-resume*. Live programming environments with typed holes, notably
Hazel, already evaluate around holes and resume after a fill, and prove that resuming agrees
with rerunning the finished program. That guarantee is for pure code, and every copy of a hole
receives the same code.

Our example has neither property. It has effects: `send_email` and `log` change the world, and
the drafting itself calls an external model. And the hole is copied: the loop body runs once
per ticket, so `?draft` has one runtime copy per ticket, and each copy needs its own reply.

Two simple strategies fail.

- **Restart.** Wait until all drafts exist, then run the finished program from the beginning.
  Every `log(t)` the partial run already performed happens again, and nothing is gained from
  having started early. With an agent in the loop, restarting may even redo work that was
  expensive or not repeatable.
- **Resume naively.** Fill the hole and continue from the partial run as if the program were
  pure. This goes wrong in several ways, each of which we exhibit in §2. If the hole is filled
  by name, every ticket gets the same reply. If drafts are produced once and shared, the model is
  consulted once instead of once per ticket. If copies are numbered in the order evaluation
  happens to meet them, a draft written for one ticket can be sent to another. And if the
  evaluator runs ahead freely while drafts are missing, it can log a ticket before its reply is
  sent, an order the finished program never produces.

**Contributions.**

1. A core calculus for evaluating around holes in the presence of effects and copying
   (§3). Every runtime copy of a hole has a name: the set of places where it was copied. Names
   do not depend on the order of evaluation. Each hole declares a bound on the effects its code
   may have, and evaluation proceeds past an unfilled hole only through effects independent of
   that bound.
2. **Correct resumption** (§4). After a hole is filled, whether with the same code for every
   copy, different code per copy, or several holes at once, resuming the partial run reaches the
   value of a complete rerun, and the effects of the partial run followed by the resumed run
   equal the rerun's effects up to reordering independent ones. This covers holes whose code
   may have effects, the case existing work leaves open. Holes declared pure need a weaker
   comparison of results (§7).
3. **Order-independence of fills** (§4). Fills may arrive in any order, and a filler may
   itself contain holes. Filling one hole and resuming, then another, is equivalent to filling
   both at once.
4. **Predicting copies before running** (§5). The names and number of copies a hole will
   have can be computed from the program, and through functions whose code is unknown, from
   their types.
5. **Parallel evaluation by distribution** (§6). A program can be cut into a trunk and pieces
   that run as independent components, including pieces under copying sites (one component
   per copy, named by its keys), pieces with free variables (which become bounded holes), and
   components that distribute their own work. Assembling the results and resuming agrees with
   sequential evaluation up to reordering independent effects, for pieces whose effects commute
   with one another and with the rest of the program (pieces with non-commuting effects, such
   as two copies that print, need their effects committed in the rerun's order; §8).
6. **An algebraic account of why this works** (§7). Copies obey two laws, sharing (copies
   divide among the places that use them) and nesting (copies inside a copy are copied again,
   associatively). Programs with typed holes form an operad of contexts: filling is its
   composition, which under Curry–Howard is Cut, and the associativity of filling is the law
   the order-independence proofs rest on. Distributing a program is the dual decomposition,
   compatible with running components side by side. We also give a hypersequent reading of
   concurrent completion.
7. **Type safety and termination** for the calculus with holes (§4), and eleven small
   counterexamples showing where the obvious alternatives fail.

All theorems are mechanised in Lean 4; the appendix points to the proofs.

## 2. Overview by example

We return to the ticket loop and introduce the ideas in the order a run meets them. In this
section the surface syntax is informal. §3 gives the core calculus.

### 2.1 Evaluating around holes

Suppose there are three tickets. Running the loop unfolds it into three copies of the body,
one for each ticket. In each copy, `let reply = ?draft(t)` cannot proceed, because its value is
a hole, so the copy stops there. We call such a stopped expression *residual*. The
`send_email` inside its scope depends on `reply`, so it waits too. The result of the partial
run is the program with three residual `let`s, one per ticket, plus whatever effects have
already happened.

What about `log(t)`? It does not use `reply`, so in principle it could run now. Whether it may
is the question of §2.4.

### 2.2 Copies and their names

The hole `?draft` appears once in the source but three times at run time. To fill the copies
differently, we must be able to refer to each one, and the reference must mean the same thing
in the partial run, in the resumed run, and in a complete rerun.

We name each copy by the set of *duplication sites* it passed through. A duplication site is
a place in the program together with an index: the loop and the iteration number, or a binder
that is used several times and the occurrence that used it. In our example the three copies of
`?draft` are named {(loop, 0)}, {(loop, 1)} and {(loop, 2)}. If the tickets were grouped by
mailbox, with an outer loop over mailboxes, the copy for ticket 1 of mailbox 2 would be named
{(mailboxes, 2), (tickets, 1)}.

*Why not just number the copies?* An obvious alternative is to number copies in the order
evaluation creates them, or to record the path of copies as a sequence. Both depend on
evaluation order. With nested copying, a copy can meet the inner site before the outer one or
after it, depending on whether the inner code is evaluated before or after it is copied, and
the two orders give different numbers to the same copy. Names that are *sets* of sites are
unaffected by the order in which the sites are met. This is the first place where the
structure, not just the count, of copies matters.

### 2.3 Filling: the same code everywhere, or code per copy

A *uniform* fill gives every copy of a hole the same code. That is what filling a hole by name
means in existing systems, and it is right for, say, a helper function that every iteration
calls. For the ticket loop it is wrong: every customer would receive the same reply.

A *per-copy* fill supplies a family of fillers indexed by copy names: for the copy named
{(loop, i)}, a draft written for ticket i. Each copy runs its own filler where it stands, once.

*Why not just draft once and share the result?* For uniform fills, one might evaluate the
filler once and share its value among the copies. If the filler has an effect, such as calling
the drafting model, the shared version performs that effect once, while a complete rerun
performs it once per copy. The two runs disagree. Our semantics runs a filler at each copy, as a
rerun would.

*Why not just key the family by position?* If the family is keyed by positional copy numbers,
the mismatch of §2.2 becomes a correctness problem. The partial run and the resumed run can meet
the copying sites in different orders, so the same filler is delivered to different copies, and
ticket 1's reply goes to ticket 2. With set-valued names, every run applies the family in the
same way.

### 2.4 Running ahead, and effect bounds

Back to `log(t)`. Each partial step that runs ahead makes resumption faster, and for a slow
model in the loop this is the point of starting early. But an effect that runs ahead of the
missing code changes the order of effects compared with a complete run. A complete run of the
loop body performs `send_email(t, …)` and then `log(t)`. A partial run that logs before the
draft arrives performs `log(t)` first, and `send_email` only after resumption.

Whether this reordering is acceptable depends on whether the two effects interfere. If
`send_email` and `log` write to unrelated systems, the reordered history is as good as the
original: no observer can tell them apart. If both append to the same audit trail, the
reordered history is wrong.

We make this precise in two parts. First, the program declares which effects are *independent*,
a symmetric relation on effect labels. Effect histories are compared up to swapping adjacent
independent effects (Mazurkiewicz traces). Second, each hole declares an *effect bound*: the
effects its eventual code may perform. `?draft` might be bounded by {model}, the label of the
drafting call. While a copy of the hole is unfilled, its stopped surroundings have a *pending
footprint*: the hole's bound, plus every effect in the code waiting on it, here `send_email`.
Evaluation may run an effect ahead only if it is independent of every pending effect.
Otherwise the effect waits.

In our example, `log(t)` runs ahead exactly when logging is independent of drafting and
sending. When it does, the resumed run performs the remaining effects, and the combined history
differs from a complete rerun only by swapping independent effects. When it does not, `log(t)`
waits, and resumption performs the effects in the rerun's order.

*A worked run.* Take three tickets. Write `m` for a call to the drafting model, `s` for
sending and `l` for logging, and suppose `l` is independent of `m` and `s`, while `m` and `s`
are dependent (a reply is sent after it is drafted). The partial run unfolds the three
iterations. In each, the `let` is stuck on its copy of `?draft`, and its pending footprint is
{`m`, `s`}; `log(t)` is independent of both, so it runs. The partial history is

```
partial:   l  l  l
```

The three drafts arrive, one per copy, each of the form "call the model, then return the reply
text". Resuming runs each copy's draft and then its `send_email`:

```
resumed:   m  s  m  s  m  s
```

A complete rerun of the finished program performs, iteration by iteration, the draft, the
send, and the log:

```
rerun:     m  s  l  m  s  l  m  s  l
```

The partial history followed by the resumed one, `l l l m s m s m s`, becomes the rerun's by
moving each `l` to the right past `m`s and `s`s. Every such move swaps two adjacent independent
effects, so the two histories are equal as traces. The `m`s and `s`s are never reordered
relative to each other, and they could not be, since they are dependent. If instead `l` and
`s` both write to an audit trail and so are dependent, `log(t)` is not independent of the
pending footprint, the partial run performs nothing, and resuming performs exactly the rerun's
history.

*Why not just run ahead whenever the code does not use the hole's value?* Because data
dependence is not the only dependence. `log(t)` does not use `reply`, but if it shares the audit
trail with `send_email`, running it ahead produces a history no complete run produces, and no
swap of independent effects repairs it.

### 2.5 Fills that contain holes, in any order

Fills may be partial. An agent may return a draft with a hole of its own, for example
`"Dear customer, … " ++ ?signature`, to be filled later by someone else. Each copy of the draft
then carries its own copy of `?signature`, and those copies need names too. We give them the
names a complete rerun would give: the name of the copy the draft landed in is added to every
name inside the draft. We call this *transport*.

*Why not just substitute the filler?* Plain substitution leaves the inner holes with the names
they had in the filler, the same for every ticket. The copies of `?signature` then cannot be
told apart, while a complete rerun names them by ticket. With transport, the resumed run and the
rerun agree.

Fills may also arrive in any order. The signature may be filled before the drafts of some
tickets and after others, and drafts for different tickets may arrive in any order. Filling one
hole and resuming, then another and resuming, gives the same outcome as filling both and running
once. Thanks to transport this holds even when the second fill fills holes that the first fill
introduced.

### 2.6 What the example shows

Each failure above has the right number of copies and the wrong *identities*: positional names
that change with evaluation order, filler families sent to the wrong copies, nested holes that
cannot be told apart. Counting copies is not enough; what makes resumption correct is a stable
naming of copies together with two laws about how copies arise. Copies of a piece of code are
divided among the places that use it, and copies inside a copied piece are copied again. §7
shows where these laws, and the associativity of filling, enter the proofs.

## 3. The calculus

### 3.1 Syntax

Terms are given by the grammar below. Variables `x`, hole names `u`, effect labels `k` and
binder identifiers `b` range over natural numbers; `i` ranges over *instance names*, defined in
§3.2.

```
t ::= k                      constant
    | x                      variable
    | (t, t)                 pair
    | box t                  suspension
    | letbox_b x = t in t    open a suspension, binding its contents
    | if c then t else t     conditional (c a boolean constant)
    | eff k t                fire effect k, then continue as t
    | rep_b^n x. t           n copies of t, copy j with x := j
    | λx. t                  function
    | t t                    application (unknown callee)
    | (λx. t) t              application of a known callee
    | open t                 the contents of t, once t is a box
    | ?u^i                   copy i of hole u
    | ?u⟨i⟩                  placeholder: copy i of hole u, filled per copy
```

Boxes are *suspensions*: `box t` is a value, and its contents run each time a copy of them is
used. The ticket loop of §1 is `rep` over the tickets. A `let` that waits for a reply is a
`letbox` whose bound term is the hole. Every binder carries an identifier `b`, assigned once by
a numbering pass, so that copy names survive shadowing. Source holes carry the empty instance
name.

### 3.2 Instance names

A *site* is a pair (b, j) of a binder identifier and an index. For a `letbox` binder the index
is an occurrence of the bound variable in the body, counted left to right; for `rep` it is the
iteration. An *instance name* is a finite **set** of sites. Write `i + (b, j)` for adding a site.

Copying is substitution that records sites. For `letbox_b x = box w in u`, the result
`u[w/x]_b` replaces the j-th occurrence of `x` by a copy of `w` in which every hole `?v^i`
becomes `?v^{i + (b, j)}`. We call this *tagging* the copy with (b, j). Iteration does the same
with the site (b, j) for copy j. Substitution for a function's parameter adds no site: a
function call copies nothing by itself; copies arise only at boxes and iteration.

When a hole copy `?u^i` is filled with code `d`, the filler is *transported* to i: every hole
`?v^{i'}` inside `d` becomes `?v^{i' ∪ i}`. This gives inner holes the names a complete rerun
would give them (§2.5).

### 3.3 Evaluation

Evaluation is a big-step relation `t ⇓ r ▷ ℓ`: the term t evaluates to the result r, and the
effects ℓ (a list of labels) happen along the way. A result is either a value or a *residual*:
a term stopped at a hole. The relation is parameterised by an *effect context*, which gives:

- the *bound* of each hole name, `bound(u)`: the labels its code may fire;
- a symmetric *independence* relation on labels.

The *footprint* `foot(t)` collects every label in t, counting a hole `?u` as `bound(u)`. The
*pending footprint* `pend(r)` of a result is what resuming it may still fire: it is empty for
values whose effects are suspended (boxes, functions, constants), sums over the parts of a pair,
and is the whole footprint of a residual. A result is *indeterminate* if it is a hole, a
placeholder, or a residual `open`, `letbox` or application.

The main rules are as follows; the rest are structural.

```
                       a ⇓ ra ▷ ℓa    b ⇓ rb ▷ ℓb    ℓb independent of pend(ra)
(pair, run ahead)      ──────────────────────────────────────────────────────────
                                    (a, b) ⇓ (ra, rb) ▷ ℓa ℓb

                       a ⇓ ra ▷ ℓa    b ⇓ rb ▷ ℓb    ℓb not independent of pend(ra)
(pair, block)          ──────────────────────────────────────────────────────────
                                    (a, b) ⇓ (ra, b) ▷ ℓa

                       t ⇓ box w ▷ ℓ₁      u[w/x]_b ⇓ v ▷ ℓ₂
(letbox)               ─────────────────────────────────────
                       letbox_b x = t in u ⇓ v ▷ ℓ₁ ℓ₂

                       t ⇓ r ▷ ℓ₁   r indeterminate   foot(r) = ∅   u[open r/x]_b ⇓ v ▷ ℓ₂
(letbox, live)         ───────────────────────────────────────────────────────────────
                       letbox_b x = t in u ⇓ v ▷ ℓ₁ ℓ₂

                       t ⇓ r ▷ ℓ₁   r indeterminate   foot(r) ≠ ∅
(letbox, residual)     ─────────────────────────────────────────────
                       letbox_b x = t in u ⇓ letbox_b x = r in u ▷ ℓ₁

                       a ⇓ ra ▷ ℓa    pend(ra) = ∅    s[ra/x] ⇓ v ▷ ℓ
(known call)           ────────────────────────────────────────────
                       (λx. s) a ⇓ v ▷ ℓa ℓ

                       t ⇓ v ▷ ℓ                       t ⇓ box w ▷ ℓ    w ⇓ v ▷ ℓ'
(effect)               ─────────────────     (open)    ──────────────────────────
                       eff k t ⇓ v ▷ k ℓ               open t ⇓ v ▷ ℓ ℓ'
```

A known call whose argument still has pending effects, or an `open` of an indeterminate result,
stops as a residual. An unknown call `f a` evaluates `f` and `a` with the running-ahead rule of
pairs, and then proceeds as a known call if `f` returned a function. `rep_b^n x. t` evaluates
the tuple of its copies, so the running-ahead rule applies between iterations. Holes are values.
A placeholder `?u⟨i⟩` runs the per-copy filler `Φ(u, i)`, transported to i, when it is reached.

The *live* rule is Hazel's: when nothing in a stuck result can fire, the body proceeds with
copies of `open r` in place of the missing value. When something can fire, continuing would
duplicate those pending effects, so the `letbox` stops instead. The known-call rule stops in
the same situation, for the same reason.

The relation is implemented as a function with a fuel bound, which fails when the fuel runs
out. §4.1 shows that for well-typed terms this is the only way it fails, and that enough fuel
always exists.

### 3.4 Effect histories

Two histories are *equivalent*, written ℓ ≡ ℓ', if one becomes the other by repeatedly swapping
adjacent independent labels. These are Mazurkiewicz traces. A partial history p is *consistent*
with a complete history ℓ if `p s ≡ ℓ` for some s: p is a prefix of some linearisation of ℓ. If
all labels are independent, ≡ is equality of multisets.

### 3.5 Filling

A *fill* G is a finite map from hole names to closed code. `G(t)` replaces each hole copy
`?u^i` with `G(u)` transported to i, and leaves other holes in place. A fill is *good* if every
filler is closed, hole-free (unless stated otherwise) and *within bound*: `foot(G(u)) ⊆
bound(u)`. A fill *completes* t if it covers every hole of t. Filling is associative:
`G₂(G₁(t)) = (G₂ ∘ G₁)(t)`, where `G₂ ∘ G₁` fills u with `G₂(G₁(u))` where `G₁` is defined
(transporting `G₂`'s fillers into `G₁`'s), and with `G₂(u)` elsewhere.

## 4. Metatheory

All results in this section are mechanised. Appendix A gives the full proofs of Theorems 4.4
and 4.3, following the structure of the mechanisation.

### 4.1 Types, safety and termination

Types are `A ::= base | A × A | □A | A → A`. A hole context Δ assigns a type to each hole name;
a hole or placeholder of name u has type Δ(u). The typing rules are the standard ones. A
`letbox` whose bound term has type □A binds x : A in its body, `open t` has type A when t has
type □A, `rep` produces an n-tuple, and `eff k t` has the type of t.

**Lemma 4.1 (substitution).** If `x : A ⊢ s : B` and `⊢ w : A` with w closed, then `⊢ s[w/x] : B`,
for every assignment of sites to the copies.

**Theorem 4.2 (type safety).** Let `Δ ⊢ t : A` with t closed.

1. *Preservation.* If `t ⇓ r ▷ ℓ` then `Δ ⊢ r : A`. This holds for every result, including
   residuals.
2. *Progress up to fuel.* If evaluation of t fails with fuel n + 1, then evaluation of some
   closed term of some type fails with fuel n. Evaluation never fails on an unbound variable,
   on opening a non-box, or on calling a non-function.
3. *Holes are the only reason to stop.* If r is indeterminate or `pend(r) ≠ ∅`, then r contains
   a hole or a placeholder.

*Proof.* Preservation is by induction on the fuel and on the evaluation, using Lemma 4.1 for
the `letbox`, live `letbox` and call rules (`open r` has type A when r has type □A). Progress
follows from preservation and *canonical forms*: a closed result of type □A is a box or
indeterminate, and one of type A → B is a function or indeterminate. So in every rule that
inspects a result, either a successful rule applies or the result is indeterminate and a
residual is produced. Part 3 is an induction on the evaluation: every rule that produces a
residual does so because a sub-result is indeterminate or has pending effects, and the only
sources of either are holes and placeholders. ∎

**Theorem 4.3 (termination).** If `Δ ⊢ t : A` with t closed, then `t ⇓ r ▷ ℓ` for some r and ℓ.

The proof uses Tait's method. Define reducible results by induction on types:

- every result of type `base` or `A × B` is reducible (products have no eliminator);
- a result of type □A is reducible if, whenever it is `box w`, the term w is reducible at A;
- a result of type A → B is reducible if, whenever it is `λx. s`, then for every reducible
  argument a and every way of tagging the body with sites, `s[a/x]` is reducible at B;
- a closed term is reducible at A if it has type A and evaluates to a reducible result.

Indeterminate results are reducible at every type, since the conditions only constrain boxes
and functions. Two facts about evaluation carry the proof.

- **Results are fixed points.** If `t ⇓ r ▷ ℓ`, then `r ⇓ r ▷ ε`: re-evaluating a result
  returns it and fires nothing.
- **Equivariance.** If `t ⇓ r ▷ ℓ`, then `t + (b, j) ⇓ r + (b, j) ▷ ℓ`, where `t + (b, j)`
  adds the site to every instance name in t. This holds because instance names are *sets*.
  Substitution tags copies with sites, and evaluation may later tag a hole again at an outer
  site. With names as sets, adding two sites in either order gives the same name, so tagging
  commutes with every step of evaluation. Under positional names it would not (§2.2).

Equivariance makes reducibility stable under tagging, which is needed because substitution
tags each copy of a variable's value. The *fundamental lemma* states that a well-typed term,
closed by a substitution of reducible terms and tagged with any sites, is reducible. The
closing substitution is a sequence of single substitutions, applied in order. This choice
makes each `letbox` and call step of the evaluator literally the next step of the sequence, so
no commutation between substitutions is needed. Theorem 4.3 is the case of the empty
substitution. Appendix A.2 gives the proof. ∎

Termination discharges the one hypothesis of Theorems 4.4 and 4.6 that is not about fills: that
the complete rerun returns. For well-typed programs and fillers it always does.

### 4.2 Correct resumption

**Theorem 4.4 (resume after fill).** Let u be the only hole of a closed program t, with
`bound(u) ≠ ∅`, and let d be closed, hole-free and within bound. If

```
t ⇓ r ▷ ℓp          (the partial run)
G(t) ⇓ v ▷ ℓf       (the rerun, with G = {u ↦ d})
```

then `G(r) ⇓ v ▷ ℓr` (the resumed run) for some ℓr with `ℓp ℓr ≡ ℓf`.

The same holds for any good fill G that completes t, possibly filling several holes at once.
It also holds for per-copy fills, where copy i of u runs `F(i)` and the reference rerun runs
each copy's filler where the copy is reached.

The proof is by induction on the partial run. It rests on four lemmas.

**Lemma 4.5.**

1. *Footprint containment.* If `t ⇓ r ▷ ℓ` then every label in ℓ is in `foot(t)`, and
   `foot(r) ⊆ foot(t)`. Resuming a result fires only labels in its pending footprint, and
   filling within bound does not enlarge it: `pend(G(r)) ⊆ pend(r)`.
2. *Fill commutes with copying.* `G(s[w/x]_b) = (G s)[G w/x]_b` and `G(t + (b, j)) =
   G(t) + (b, j)`. This is where transport is needed. The copy of w at occurrence j is tagged
   with (b, j), and so is every hole inside it. Filling such a hole must therefore place the
   filler with (b, j) added to its inner names, and that is what transport does.
3. *Completed values are inert.* A complete program evaluates to a completed value (a
   constant, pair of completed values, box or function), and re-evaluating a completed value
   returns it and fires nothing.
4. *Independent blocks commute.* If every label of ℓ₁ is independent of every label of ℓ₂,
   then `ℓ₁ ℓ₂ ≡ ℓ₂ ℓ₁`.

*Proof of Theorem 4.4.* The invariant carried by the induction is the statement itself: for
every sub-run of the partial run, resuming its result after the fill reaches the rerun's value
for that subterm, and the partial history followed by the resumed one is equivalent to the
rerun's history. The interesting cases are these.

- *Pair, running ahead.* The partial run gives `(ra, rb)` with history `ℓa ℓb`, where ℓb is
  independent of `pend(ra)`. The rerun of a filled pair never blocks, because its left result
  is a completed value with empty pending footprint, so it gives `(va, vb)` with history
  `La Lb`. By induction, `ℓa ℓa' ≡ La` and `ℓb ℓb' ≡ Lb`, where `ℓa'` and `ℓb'` are the resumed
  histories. Resuming the pair fires `ℓa' ℓb'`. By Lemma 4.5(1), ℓa' lies in `pend(G(ra)) ⊆
  pend(ra)`, so ℓb is independent of ℓa', and by Lemma 4.5(4)
  `ℓa ℓb ℓa' ℓb' ≡ ℓa ℓa' ℓb ℓb' ≡ La Lb`. This is the step that justifies running ahead.
- *Pair, blocked.* The partial run leaves b unevaluated, so resuming evaluates `G(b)` from
  scratch, exactly as the rerun does.
- *letbox.* The partial run of the bound term gives `box w` or an indeterminate result. In the
  first case, `G(box w) = box (G w)` is a completed value (Lemma 4.5(3)), so by induction the
  rerun's bound term also evaluates to `box (G w)`. The two runs then continue with
  `G(u)[G w/x]_b = G(u[w/x]_b)` (Lemma 4.5(2)), and the induction hypothesis for the body
  applies. In the second case, the result contains the hole, whose bound is non-empty, so its
  footprint is non-empty and the `letbox` is residual. Resuming then evaluates the filled
  `letbox` as the rerun does.
- *Known call.* If the argument's pending footprint is empty, its result is a completed value
  (because the hole's bound is non-empty), and the case is as for `letbox`. Otherwise the call
  is residual and resumes like the rerun.

The remaining cases follow the same pattern. ∎

The hypothesis `bound(u) ≠ ∅` is where effects enter. A stuck result that contains the hole has
a non-empty footprint, so the live rule never fires on it, and filler code is never duplicated
ahead of the fill. With an empty bound (pure holes, Hazel's setting) the live rule does fire.
Resumption then leaves filler code where the rerun has its value: for instance `box (open (box
5))` against `box 5`. The two runs agree only up to a simulation relating code to its value, a
case we discuss in §8.

### 4.3 Fills in any order

A pair (r, ℓp) is a *correct partial run* of t if, for every good fill G that completes t,
resuming `G(r)` reaches the value of the rerun `G(t)`, and ℓp followed by the resumed history is
equivalent to the rerun's history. Theorem 4.4 says that `t ⇓ r ▷ ℓp` gives a correct partial
run.

**Lemma 4.6 (composition).** If (r, ℓp) is a correct partial run of t, F is a good fill (whose
fillers may contain holes), and `F(r) ⇓ r₂ ▷ ℓ₁`, then (r₂, ℓp ℓ₁) is a correct partial run of
`F(t)`.

*Proof.* Let G complete `F(t)`. By associativity of filling, `G(F(t)) = (G ∘ F)(t)` and
`G(F(r)) = (G ∘ F)(r)`. First, `G ∘ F` completes t, so correctness of (r, ℓp) gives: resuming
`(G ∘ F)(r)` reaches the rerun's value with history ℓr', and `ℓp ℓr' ≡` the rerun's history.
Second, `F(r) ⇓ r₂ ▷ ℓ₁` is a partial run of `F(r)`, and G completes it, so Theorem 4.4 gives:
resuming `G(r₂)` reaches the value of `G(F(r)) = (G ∘ F)(r)` with history ℓr, and
`ℓ₁ ℓr ≡ ℓr'`. Together, `ℓp ℓ₁ ℓr ≡` the rerun's history. ∎

The lemma is two applications of Theorem 4.4 glued by associativity of filling. This is the
first place where the algebra does work. Without associativity, the fill applied after a partial
fill would not be a fill of the original program, and the second application of Theorem 4.4
would not connect to the first. Terms with typed holes form an operad of contexts whose
composition is filling; read as proofs, filling a hole is a Cut, and associativity of filling is
associativity of Cut.

**Theorem 4.7 (diamond).** Let F₁ and F₂ be good fills on disjoint holes that together complete
t, and let `t ⇓ r ▷ ℓp`. Filling F₁ and resuming, then filling F₂ and resuming, reaches the value
of the complete rerun `F₂(F₁(t))`. So does the opposite order. In both orders, the whole history
is equivalent to the rerun's.

*Proof.* Two applications of Lemma 4.6, one for each fill, then Theorem 4.4 for the last fill. ∎

Fills need not complete the program, and a filler may contain holes. To compare the
intermediate states, call two partial states *observationally equivalent* if every good fill
that completes the program resumes both to the same value with equivalent total histories.

**Theorem 4.8 (fills commute).** Assume independence is symmetric.

1. Filling F₁, resuming, then filling F₂ and resuming gives a state equivalent to filling the
   combined fill `F₂ ∘ F₁` at once and resuming. This holds even when F₂ fills holes that F₁'s
   fillers introduced; transport names them as in a rerun.
2. If F₁ and F₂ fill disjoint holes and neither's fillers contain the other's holes, the two
   orders give equivalent states.

*Proof.* By Lemma 4.6, both states are correct partial runs of the same program. Two correct
partial runs of the same program are observationally equivalent: for any completing fill, both
resume to the rerun's value with histories equivalent to the rerun's, hence to each other. ∎

*(Sections 5–9 follow after review of §3–4. Planned: §5 static prediction of copies and
graded types; §6 parallel evaluation by distribution: soundness for every independent pruning
(stated by pruning and assembly, covering every factorisation), pieces under copying sites,
open pieces, nested distribution, the base case for components at evaluated-once positions,
and the two failures N10 and N11; §7 the algebraic structure (operad of contexts, filling as
Cut, the dual decomposition), kept light until §6 is in place; §8 discussion and limitations, including pure holes
and the logic track; §9 related work; §10 conclusion.)*

## Appendix A. Full proofs

The proofs below follow the structure of the mechanisation. Lean names are given in footnotes.

### A.1 Theorem 4.4 (resume after fill)

We prove the statement for a single hole u with filler d; the parallel version¹ is identical
with G in place of `{u ↦ d}`, and the per-copy version² replaces G by the placeholder rule.

*Setting.* Effect context E with `bound(u) ≠ ∅`. The filler d is complete (no holes or
placeholders), closed, and `foot(d) ⊆ bound(u)`. The program t has no hole other than u and no
placeholder.

*Auxiliary facts.*

- (F1) If t has no hole other than u and `t ⇓ r ▷ ℓ`, then r has no hole other than u.³
- (F2) If t is complete then `t ⇓ r ▷ ℓ` implies r is a completed value and complete.⁴
- (F3) A completed value v satisfies `v ⇓ v ▷ ε` for all sufficient fuel, and only then.⁵
- (F4) `G(s[w/x]_b) = (G s)[G w/x]_b` for d complete and closed; `G(rep copies) = rep copies of
  G`.⁶
- (F5) Events of `t ⇓ r ▷ ℓ` lie in `pend(t)`; `pend(G r) ⊆ pend(r)`.⁷
- (F6) *Shape.* With `bound(u) ≠ ∅`: if `t ⇓ r ▷ ℓ` then (a) if r is indeterminate it contains
  u; (b) if `pend(r) ≠ ∅` it contains u; (c) if `pend(r) = ∅` it is a completed value.⁸ The
  proof is an induction on the run; (c) uses that a hole contributes `bound(u) ≠ ∅` to the
  pending footprint, so a result with empty pending footprint has no hole in an active position.

*Induction.* We prove, by induction on the fuel n of the partial run and then by cases on t:
for all r, ℓp, m, v, ℓf, if `t ⇓ⁿ r ▷ ℓp` and `G(t) ⇓ᵐ v ▷ ℓf`, then there are m₁ and ℓr with
`G(r) ⇓^{m₁} v ▷ ℓr` and `ℓp ℓr ≡ ℓf`.

- *Values* (constant, box, function, hole). Then r = t, ℓp = ε, and `G(r) = G(t)`; take the
  rerun itself.
- *Effect* `eff k t₀`. The partial run is `k ℓ₀` with `t₀ ⇓ r ▷ ℓ₀`; the rerun is `k L` with
  `G t₀ ⇓ v ▷ L`. The induction hypothesis gives ℓr with `ℓ₀ ℓr ≡ L`, so `k ℓ₀ ℓr ≡ k L`.
- *Conditional, iteration.* Immediate from the induction hypothesis, using (F4) for the copies
  of `rep`.
- *Pair* `(a, c)`. The rerun evaluates `G a ⇓ va ▷ La` and `G c ⇓ vc ▷ Lc`; va is a completed
  value by (F2), so `pend(va) = ∅` and the rerun runs ahead: `v = (va, vc)`, `ℓf = La Lc`. The
  partial run evaluates `a ⇓ ra ▷ ℓa` and `c ⇓ rc ▷ ℓc`.
  - If it runs ahead (`ℓc` independent of `pend(ra)`), then r = (ra, rc), ℓp = ℓa ℓc. By
    induction, `G ra ⇓ va ▷ ℓa'` with `ℓa ℓa' ≡ La`, and `G rc ⇓ vc ▷ ℓc'` with `ℓc ℓc' ≡ Lc`.
    The resumed pair evaluates both and runs ahead (va has empty pending footprint), giving
    `(va, vc)` with history `ℓa' ℓc'`. By (F5), ℓa' lies in `pend(G ra) ⊆ pend(ra)`, so every
    label of ℓc is independent of every label of ℓa', and Lemma 4.5(4) gives
    `ℓa ℓc ℓa' ℓc' ≡ ℓa ℓa' ℓc ℓc' ≡ La Lc`.
  - If it blocks, then r = (ra, c), ℓp = ℓa. Resuming evaluates `G ra ⇓ va ▷ ℓa'` (induction)
    and `G c ⇓ vc ▷ Lc` (the rerun's own sub-run), so the history is `ℓa' Lc` and
    `ℓa ℓa' Lc ≡ La Lc`.
- *letbox* `letbox_b x = t₀ in s`. The rerun evaluates `G t₀ ⇓ R₀ ▷ L₁`. R₀ is a completed
  value by (F2), so it is `box W`, and then `G(s)[W/x]_b ⇓ v ▷ L₂` with ℓf = L₁ L₂ (the live and
  residual rules cannot apply to a completed value). The partial run evaluates `t₀ ⇓ r' ▷ ℓ₁`;
  by induction `G r' ⇓ box W ▷ ℓ₁'` with `ℓ₁ ℓ₁' ≡ L₁`.
  - If `r' = box w`, then `G r' = box (G w)` is a completed value, so by (F3) `ℓ₁' = ε` and
    `W = G w`. The partial run continues with `s[w/x]_b ⇓ r ▷ ℓ₂`, and
    `G(s[w/x]_b) = G(s)[G w/x]_b` by (F4) is the rerun's body. By induction on the body,
    `G r ⇓ v ▷ ℓr` with `ℓ₂ ℓr ≡ L₂`, so `ℓ₁ ℓ₂ ℓr ≡ L₁ L₂`.
  - If r' is indeterminate, it contains u by (F6a), so `foot(r') ⊇ bound(u) ≠ ∅` and the
    `letbox` is residual: r = `letbox_b x = r' in s`, ℓp = ℓ₁. Resuming evaluates `G r'` to
    `box W` with ℓ₁', then the same body as the rerun, with history `ℓ₁' L₂`; and
    `ℓ₁ ℓ₁' L₂ ≡ L₁ L₂`.
- *open, known call, unknown call.* As for `letbox`. In the known call, if the argument's result
  ra has `pend(ra) = ∅`, it is a completed value by (F6c), hence fixed by G; the partial body
  `s[ra/x]` is then the rerun's body after filling, by (F4). Otherwise the call is residual and
  resumes like the rerun. In the unknown call, the case where the partial run runs ahead of an
  incomplete callee result uses (F5) and Lemma 4.5(4) exactly as in the pair case. ∎

¹ `resume_plug` · ² `resume_family` · ³ `eval_onlyHole` · ⁴ `eval_done` · ⁵ `done_eval`,
`eval_idem` · ⁶ `fill_substG`, `fill_copies` · ⁷ `eval_events_pend`, `pend_fill` ·
⁸ `eval_shape`; the theorem itself is `resume_effectful`.

### A.2 Theorem 4.3 (termination)

*Fixed points.*⁹ By induction on the run: each rule that produces a value returns it unchanged
on re-evaluation, and each residual rule re-derives itself. For instance, a residual pair `(ra,
b)` arose because the events of b were not independent of `pend(ra)`; re-evaluation computes
the same ra (with empty history, by induction) and the same run of b, and so blocks again. The
re-evaluation history is empty because every sub-result re-evaluates silently and blocked
subterms contribute nothing.

*Equivariance.*¹⁰ By induction on the run, with three facts: tagging commutes with substitution
(`(s[w/x]_b) + p = (s + p)[w + p/x]_b`), with itself (`(t + p) + q = (t + q) + p`, because
names are sets), and it does not change footprints, pending footprints, or whether a result is
a box, a function or indeterminate. So each rule applies to the tagged term exactly when it
applies to the original, and produces the tagged result with the same history.

*Reducibility is stable under tagging.*¹¹ By induction on the type. For □A: if r is reducible
and `r + p = box w'`, then `r = box w` with `w' = w + p`, and w + p is reducible by the
induction hypothesis, since evaluation is equivariant and the result of w + p is the tagged
result of w. For A → B the definition already quantifies over all taggings of the body, so a
tagged function is reducible whenever the original is: tagging it with p and then with c is
tagging the original with p followed by c.

*Closing substitutions.*¹² A closing substitution σ is a list of single substitutions
`x := w` (each with its sites and occurrence offset), applied in order; σ *closes* Γ if each
variable of Γ is bound exactly once, to a closed reducible term of its type. Structural lemmas
compute `σ` on each term former. For example, `σ(letbox_b x = t in u) = letbox_b x = σ(t) in
σ'(u)`, where σ' binds the same variables to the same terms as σ, minus x, and differs only in
sites and offsets. Applying σ and then one more substitution is applying the list σ extended by
one entry.

*Fundamental lemma.*¹³ If `Γ ⊢ t : A`, σ closes Γ and c is any list of sites, then σ(t + c)
is reducible at A. By induction on the typing derivation.

- *Variable.* σ(x) is `w + c'` for the term w that σ binds to x and some sites c'. It is
  reducible by stability under tagging.
- *letbox* `letbox_b x = t in u`. By induction, σ(t + c) evaluates to a reducible r of type
  □A. If r = box w, then w is reducible, and the body evaluates as `σ'(u + c)[w/x]_b`, which is
  σ' extended by `x := w`, applied to u + c. This substitution closes `Γ, x : A`, so the
  induction hypothesis applies. If r is indeterminate with empty footprint, the body evaluates
  with `open r` for x. Since r is a fixed point, `open r` evaluates to itself, an indeterminate
  result, so it is reducible and the same argument applies. Otherwise the `letbox` is residual,
  and residuals are reducible.
- *Function* `λx. s`. The result is a function, and reducibility asks: for reducible a and
  sites c', `(σ'(s + c) + c')[a/x]` is reducible. Tagging distributes over σ, giving
  `(σ' + c')(s + c c')[a/x]`, which is a closing substitution extended by `x := a` applied to s
  tagged with `c c'`. The induction hypothesis applies; this is why the lemma quantifies over c.
- *Iteration.* Each copy is `(σ'(t + c)[j/x]_b) + (b, j)`, reducible by the induction
  hypothesis and stability under tagging; a tuple of terminating terms terminates.
- *Calls, pairs, open, effects, conditionals, holes.* Directly from the induction hypotheses,
  canonical forms (Theorem 4.2) and the fact that results of reducible terms are reducible
  fixed points.

Theorem 4.3 is the fundamental lemma with the empty substitution and no sites. ∎

⁹ `eval_idem` · ¹⁰ `eval_tag` · ¹¹ `tag_inv`, `red_tagC` · ¹² `close`, `close_letbox` and
neighbours · ¹³ `fundamental`; the theorem is `normalise`.
