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
5. **Type safety and termination** for the calculus with holes (§4), and nine small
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
divided among the places that use it, and copies inside a copied piece are copied again. §6
shows that these two laws, and the way they interact, are what the proofs rely on.

*(Sections 3–9 and the appendix follow after review of §1–2.)*
