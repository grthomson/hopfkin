# S2S8 reproof: Part II (A) and (B)

Scope: Part II (A) and (B) only. Part I and (C) are out of scope. This proof was written from
`statement.md` alone. No file under `research/hunt/lines/` or any other review file was read.
Part I's SF map (start/finish logs without pointers) is not used anywhere below.

**Verdict: PROVED (written proof).** Every key step (i) to (v) goes through. No gap was found and
no counterexample exists. One reading had to be fixed, in §0: in "Φ(P;Q) = Φ(P)·Φ(Q)
(concatenation)", the slot pointers of the right factor are shifted by the number of slots in the
left factor. Nothing was mechanised. The Lean file named in the statement was not consulted
because it lies under `lines/`.

Bounded cross-check (CODE-CHECKED, not a proof). I ran a scratch script once. It used only
`research/hunt/lib/posets.py` plus a brute-force Cell-machine run enumerator. It printed `ALL OK`.
It checked the following:
- coefficient of w in Φ(P) = ext(P, I_w), for all P with n ≤ 5;
- Φ kills every 2+2 generator, for n ≤ 5;
- rank Φ|_{V_n} = rank Φ|_{span IO_n} = #IO_n = 1, 1, 2, 5, 15, 53 for n = 0..5;
- dim R_n = #posets − #IO_n = 0, 0, 0, 0, 1, 10;
- Φ(P∥Q) = Φ(P) ⧢ Φ(Q) and Φ(P;Q) = Φ(P)·Φ(Q), for |P| ≤ 3 and |Q| ≤ 2;
- Δ_W Φ = (Φ⊗Φ)Δ_V, for all P with n ≤ 5.

---

## 0. Definitions

**Posets.** P is a finite strict order on a set X, and |P| = n. V has basis the iso classes. All
counts below are taken on a representative and are invariant under isomorphism.

ext(P, Q) is the number of bijections g: P → Q with x <_P y ⇒ g(x) <_Q g(y).

**Runs.** Each element is in one of three states: pending, active, done. There are two kinds of
event:
- start(x): allowed when x is pending and every y <_P x is done;
- term(x): allowed when x is active.

A complete run is an event sequence that ends with every element done. Each element is then
started once and terminated once, and its termination comes after its start.

**Pointer words.** A pointer word on n slots is a sequence of 2n letters. Its '+' letters number
the slots 0..n−1 in order of appearance. Each slot k is named exactly once by a letter k, placed
after its '+'. Equivalently, slot k is an interval [s_k, e_k] of positions. All 2n endpoints are
distinct, and s_0 < s_1 < … .

The pointer word of an event sequence: write '+' for each start, and write k for term(x) where x
was the k-th element started.

**The order I_w.** I_w is the order on the slots given by k < l iff e_k < s_l. This is a strict
order: it is irreflexive since s_k < e_k, and transitive since e_k < s_l < e_l < s_m.

**Product on W (shuffle).** For u on m slots and v on n slots, realise them as event sequences on
disjoint slot sets. Sum over all C(2m+2n, 2m) interleavings, and take the pointer word of each
(that is, renumber the slots in start order).

**Coproduct on W.** Δ_W w = Σ u ⊗ v′, where w = uv, the prefix u is balanced (every slot started
in u also ends in u), and v′ is v with each pointer reduced by #slots(u). The empty prefix and the
whole word are included. The counit is ε_W(w) = [w empty].

**Concatenation (reading fixed).** u·v = u followed by v with v's pointers shifted by m.

**Interval order.** A poset with no induced 2+2. That is, there are no a<b and c<d with a∥d and
c∥b. (The other incomparabilities then follow, as shown in §2.) The equivalence with "≅ I_w for
some w" is Lemma F below.

---

## 1. Part (A)

### Step (i): the run ↔ (w, g) bijection. PROVED.

Fix P with |P| = n. Define the map

  r ↦ (word(r), g_r),  where g_r: P → slots and g_r(x) is the start rank of x.

**Claim.** This map is a bijection from complete runs of P onto pairs (w, g). Here w is a pointer
word on n slots and g: P → I_w is an order-preserving bijection.

*Well-defined.* g_r is a bijection because each element is started exactly once. Suppose
y <_P x. When x started, y was already done, so e_{g(y)} < s_{g(x)}. This means g(y) <_{I_w} g(x).

*Injective.* r can be rebuilt from (w, g). The i-th letter of w is either '+' as the k-th '+'
(meaning start(g⁻¹(k))) or a letter k (meaning term(g⁻¹(k))).

*Surjective.* Given (w, g), build the event sequence just described. Each element is started once
and later terminated once, since slot k's '+' comes before its letter k.
- term events are always enabled, because the element is active.
- start(x) at position s_{g(x)} is enabled. x is pending at that point. Every y <_P x has
  g(y) <_{I_w} g(x), so e_{g(y)} < s_{g(x)}, so y is already done.

Hence the sequence is a complete run with word w and start ranks g.

**Why the pointers make this exact.** Injectivity uses the fact that each termination letter names
its slot. Without pointers, a word with several open slots does not say which one ends. Then
(w, g) would not determine the run, and I_w would not be defined.

**Consequence.** The coefficient of w in Φ(P) is ext(P, I_w). Writing Ψ(Q) := Σ_{w : I_w ≅ Q} w,
we get

  Φ(P) = Σ_w ext(P, I_w) w = Σ_{Q} ext(P, Q) Ψ(Q).

Here Q ranges over iso classes of n-element posets of the form I_w. The Ψ(Q) have pairwise
disjoint supports.

### Φ(P∥Q) = Φ(P) ⧢ Φ(Q). PROVED.

In P∥Q, whether a start(x) with x ∈ P is enabled depends only on the states of P's elements, and
similarly for Q.

So restricting a run of P∥Q to P-events gives a run of P, and restricting it to Q-events gives a
run of Q. Conversely, every interleaving of a P-run with a Q-run is a run of P∥Q. This gives a
bijection

  runs(P∥Q) ↔ (r_P, r_Q, interleaving pattern).

The pointer word of the interleaved event sequence is exactly the summand of word(r_P) ⧢ word(r_Q)
for that pattern: both renumber the slots by global start rank. Summing over all three components
gives the identity. The empty poset maps to the empty word.

### Φ(P;Q) = Φ(P)·Φ(Q). PROVED.

Any start of a Q-element requires all of P to be done. Q-terminations follow Q-starts. So in every
run, all P-events precede all Q-events, and the run is a P-run followed by a Q-run. Conversely,
every such concatenation is a run, because Q's internal enabling conditions are those of Q alone.

The word of the run is word(r_P) followed by word(r_Q) with pointers shifted by |P|.

### Δ_W ∘ Φ = (Φ⊗Φ) ∘ Δ_V and ε_W ∘ Φ = ε_V. PROVED.

**Claim.** There is a bijection between
- pairs (r, t), with r a run of P and t a balanced cut position of word(r), and
- triples (D, r₁, r₂), with D a down-set, r₁ a run of P|D and r₂ a run of P|Dᶜ.

The map sends (r, t) to D = {elements started before t}, r₁ = r[..t], r₂ = r[t..].

*Forward direction.*
- Balancedness means every x ∈ D is also done before t.
- D is a down-set. If x ∈ D and y < x, then y was done when x started, so y ∈ D.
- r₁ is a complete run of P|D, because the predecessors of x ∈ D all lie in D.
- r₂ consists only of Dᶜ-events. It is a run of P|Dᶜ: when a start(x) is reached, x's predecessors
  in D are already done, so the enabling condition reduces to the one in P|Dᶜ.

*Inverse.* Concatenate r₁ and r₂. Starts in r₁ are enabled because D is a down-set. Starts in r₂
are enabled because all of D is done.

*Words.* word(r)[..t] = word(r₁), and the renumbered suffix is word(r₂).

Summing over the bijection gives Δ_W Φ(P) = Σ_D Φ(P|D) ⊗ Φ(P|Dᶜ), with the same multiplicity as
Δ_V. For the counit, ε_W Φ(P) = [P = ∅] = ε_V(P).

### W is a bialgebra. PROVED, standard.

The statement presupposes this.
- Shuffle is associative and commutative with unit the empty word, as for ordinary shuffle on
  event sequences followed by standardisation.
- Balanced deconcatenation is coassociative. Let t₁ ≤ t₂ with t₁ balanced. Then t₂ is balanced in
  w iff t₂ − t₁ is balanced in the suffix, because every slot opened before t₁ is already closed
  by t₁.
- Compatibility Δ_W(u ⧢ v) = Δ_W u ⧢ Δ_W v. A cut of an interleaving is balanced iff its
  restrictions to the u-events and to the v-events are both balanced. So

    (interleaving, balanced cut) ↔ (balanced cut of u, balanced cut of v,
                                    interleaving of the prefixes, interleaving of the suffixes).

  This is the same argument as for P∥Q above.

So (A) holds. Φ is a bialgebra morphism V → W, the concatenation law holds, and the coefficient
formula holds.

---

## 2. Part (B)

### Lemma F (Fishburn; both directions needed). PROVED.

**(F1) Every I_w satisfies the interval axiom.** If a<b and c<d in I_w, then a<d or c<b. This
holds even when the four slots are not distinct.

Proof: e_a < s_b and e_c < s_d.
- If e_a ≤ e_c, then e_a ≤ e_c < s_d, so a<d.
- Otherwise e_c < e_a < s_b, so c<b.

So I_w has no induced 2+2.

**(F2) Every 2+2-free poset Q is ≅ I_w for some w.**

First, the strict down-sets D(x) = {y : y<x} form a chain under ⊆. Suppose not: take
y ∈ D(x)∖D(x′) and y′ ∈ D(x′)∖D(x). Then y<x, y′<x′, y≮x′ and y′≮x. The four elements are
distinct, and the only relations among them are y<x and y′<x′:
- x=x′ is impossible, since y would then lie in D(x′);
- x<x′ would give y<x′;
- x<y′ would give y<x′;
- y<y′ would give y<x′;
- y=x′ would give y′<x;
- the remaining cases are symmetric.

That is an induced 2+2, which contradicts the hypothesis.

Next, construct the intervals. Let D₁ ⊊ … ⊊ D_m be the distinct sets D(x). Put l(x) = i where
D(x) = D_i. Put t(x) = min{i : x ∈ D_i}, or m+1 if there is no such i. Put r(x) = t(x) − ½.

Since x ∉ D(x), we have t(x) > l(x), so l(x) < r(x). Because the D_i are nested,
x ∈ D_{l(y)} iff l(y) ≥ t(x). Hence

  x<y ⟺ x ∈ D(y) ⟺ r(x) < l(y).

The l values are integers and the r values are half-integers, so r(x) ≠ l(y) always. Break ties
among the l values, and among the r values, by perturbations smaller than ¼. This changes no
comparison between an r value and an l value, and it keeps l(x) < r(x).

Reading the 2n endpoints in increasing order gives a pointer word w with I_w ≅ Q.

So "interval order" = 2+2-free = "≅ some I_w". Induced subposets of interval orders are again
interval orders.

### Well-definedness of the generators. PROVED.

Let a<b and c<d be an induced 2+2 in P.

P ∪ {(a,d)} is acyclic, since a cycle would need d ≤_P a. Its transitive closure P[a<d] is

  x <′ y  ⟺  x<y, or (x ≤ a and d ≤ y).

For P ∪ {(a,d), (c,b)}: in a cycle, each added edge must be followed by a P-path into the source
of an added edge. That needs one of d ≤ a, d ≤ c, b ≤ a or b ≤ c. Each of these is false: the two
of the form "x ≤ y" with x∥y contradict incomparability, and d ≤ c, b ≤ a contradict c<d, a<b.
So all four terms of a generator are posets.

### Step (ii): R ⊆ ker Φ. PROVED.

Fix w and put I = I_w. Let E be the set of order-preserving bijections P → I. Since I is
transitive, g preserves the closure P[S] iff g preserves P and each added pair. So

  ext(P[a<d], I) = |A|,  ext(P[c<b], I) = |B|,  ext(P[a<d, c<b], I) = |A∩B|,

where A = {g ∈ E : g(a) < g(d)} and B = {g ∈ E : g(c) < g(b)}.

By inclusion–exclusion, the w-coefficient of Φ(generator) is

  |E| − |A| − |B| + |A∩B| = |E ∖ (A∪B)|.

Any g ∈ E has g(a) < g(b) and g(c) < g(d). By (F1), g(a) < g(d) or g(c) < g(b). So E ∖ (A∪B) is
empty, and the coefficient is 0 for every w.

The closure matters only through the equivalence "g preserves P[S] ⟺ g preserves P plus S". That
equivalence uses only the transitivity of the target I.

### Step (iii): straightening terminates, so V = span(IO) + R. PROVED.

The induction is on the number of non-relations, C(n,2) − |<_P|, downward.

If P is 2+2-free, there is nothing to do. Otherwise pick an induced 2+2. Then

  P ≡ P[a<d] + P[c<b] − P[a<d, c<b]  (mod R).

Each poset on the right strictly contains <_P: it adds (a,d), which is not in P. So each has fewer
non-relations. The base case is the chain, which is 2+2-free.

### Step (iv): Φ is injective on span(IO). PROVED.

The argument is triangularity. If ext(Q, Q′) ≠ 0, then |<_Q| ≤ |<_{Q′}|, because an
order-preserving injection maps relations injectively to relations. Equality holds iff the
bijection is an isomorphism. Also ext(Q, Q) ≥ 1.

Suppose Σ c_Q Φ(Q) = 0 is a finite sum over pairwise non-isomorphic interval orders Q (sizes may
be mixed), with some c_Q ≠ 0. Pick Q₀ with c_{Q₀} ≠ 0 and |<_{Q₀}| minimal. By (F2), choose w with
I_w ≅ Q₀. By §1, the w-coefficient of the sum is Σ c_Q ext(Q, Q₀).

A term with c_Q ≠ 0 and ext(Q, Q₀) ≠ 0 must have |<_Q| ≤ |<_{Q₀}|, so equality holds by
minimality, so Q ≅ Q₀. The coefficient is therefore c_{Q₀} · ext(Q₀, Q₀) ≠ 0, a contradiction.

Note that (F2) is essential here. Without it, some interval order might never appear as I_w.

### ker Φ = R, and the basis of V/R. PROVED, from (ii) to (iv).

Let v ∈ ker Φ. By (iii), write v = u + ρ with u ∈ span(IO) and ρ ∈ R. By (ii), Φ(ρ) = 0, so
Φ(u) = 0, and by (iv), u = 0. Hence ker Φ ⊆ R, and with (ii), ker Φ = R.

The interval orders span V/R by (iii). They are independent modulo R, since Σ c_Q Q ∈ R = ker Φ
forces c = 0 by (iv). Φ induces an injective bialgebra map V/R → W once R is known to be a
bi-ideal.

### Step (v): R is a bi-ideal. PROVED both ways.

**Ideal half, direct.** An induced 2+2 of P stays induced in P∥S, and (P∥S)[a<d] = P[a<d] ∥ S
because the added pair lies inside P. So (generator of P) ∥ S = generator of P∥S ∈ R.
Alternatively, Φ(ρ ∥ s) = Φ(ρ) ⧢ Φ(s) = 0.

**Coideal half via the kernel.** By (A), (Φ⊗Φ)(Δρ) = Δ_W(Φρ) = 0. Over a field,

  ker(Φ⊗Φ) = ker Φ ⊗ V + V ⊗ ker Φ = R⊗V + V⊗R.

Also ε(ρ) = ε_W(Φρ) = 0.

**Coideal half, direct (independent check).** Write the generator as Σ_{S ⊆ {1,2}} (−1)^{|S|} P_S,
where pair 1 is (a,d) and pair 2 is (c,b).

The down-sets of a transitive closure are the sets closed under the generating edges. So D is a
down-set of P_S iff D is a down-set of P and:
- if 1 ∈ S: d ∈ D ⇒ a ∈ D;
- if 2 ∈ S: b ∈ D ⇒ c ∈ D.

Restriction commutes with the closure formula. P_S|D adds a pair only when both its ends lie in D;
otherwise P_S|D equals the restriction without that pair. The same holds for Dᶜ. (This uses the
explicit form of the one-pair closure x<′y ⟺ x<y or (x ≤ a and d ≤ y), applied twice.)

Now sort the down-sets D of P. Recall that b ∈ D ⇒ a ∈ D and d ∈ D ⇒ c ∈ D.

- **a ∈ D, d ∉ D.** Condition 1 holds, and pair 1 has no effect on either side. So the terms S and
  S ∪ {1} cancel.
- **d ∈ D, a ∉ D.** Condition 1 fails, so the S ∋ 1 terms are absent. Here c ∈ D and b ∉ D, so
  pair 2 has no effect. The remaining terms are P|D⊗P|Dᶜ − P|D⊗P|Dᶜ = 0.
- **a, d on the same side, c, b split.** Symmetric to the cases above, so 0.
- **All four in D, or all four in Dᶜ.** These are the only remaining cases. "a,d ∈ D and
  c,b ∉ D" is impossible because d ∈ D ⇒ c ∈ D. "c,b ∈ D and a,d ∉ D" is impossible because
  b ∈ D ⇒ a ∈ D. In these two cases the contribution is (generator of P|D) ⊗ P|Dᶜ ∈ R⊗V or
  P|D ⊗ (generator of P|Dᶜ) ∈ V⊗R. The 2+2 is still induced in the restriction.

Hence Δ(R) ⊆ R⊗V + V⊗R. With ε(R) = 0 (the generators have size ≥ 4), R is a coideal.

**Coproduct on V/R needs no straightening.** For an interval order I, every I|D and I|Dᶜ is
again 2+2-free. So Δ on the basis of V/R is literally the configuration coproduct. The product is
∥ followed by straightening, which is well-defined on V/R.

---

## Per-step report

| step | result |
|---|---|
| (i) runs ↔ (I_w, order-preserving bijection); pointers make it exact | proved |
| (A) ∥ ↦ shuffle, Δ ↦ balanced deconcatenation, ε, ; ↦ shifted concatenation | proved |
| (ii) each 2+2 relation killed (inclusion–exclusion + (F1)) | proved |
| (iii) straightening terminates (non-relation count strictly drops) | proved |
| (iv) Φ injective on span(IO) (triangularity in #relations + (F2)) | proved |
| ker Φ = R_{2+2}; V/R has basis IO; Φ embeds V/R in W | proved |
| (v) R bi-ideal: ideal (direct and via Φ), coideal (via ker(Φ⊗Φ) and direct) | proved |

Not covered: Part I, (C), the labelled version (asserted to be "the same"; not checked here), and
the Lean file `S2.straighten22` (not read, by instruction).
