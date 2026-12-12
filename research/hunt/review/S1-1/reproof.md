# S1-1 (A): independent reproof

**Verdict: PROVED** (written proof, part (A) only). Lean was not used. No code was run.
The bounded check (≤ 5) in `paper/P17-theorems.md` §9, row "the same with connected convex
classes, order quotient", can be upgraded from "conjectured in general" to a proof. Parts (B) and (C)
are not covered here.

Sources: only `statement.md`, plus a grep of that §9 row. I did not read `research/hunt/lines/` or any
other review file.

## Conventions

- P is a finite poset with strict order <. "Connected" means the comparability graph is connected.
  P|S is the induced suborder on S.
- For an equivalence ∼ on P, a **∼-edge** K → L (K ≠ L classes) means there exist x∈K, y∈L with x<y.
  ≺ is the transitive closure of the ∼-edges. ∼ is admissible iff every class is connected
  and ≺ is irreflexive (no directed cycle of edges). Then P/∼ = (classes, ≺).
- Config P = downsets of P, as in the task statement.
- Every identity below is proved as an equality of sums indexed by structures on a fixed labelled P,
  using an index bijection that preserves terms. It therefore holds on iso classes.

**Convexity.** Suppose x<z<y, with x,y∈K and z∈L≠K. Then K→L→K is a cycle. So every admissible
class is convex.

**Lemma 0 (groupings of a disjoint union).** Let P = ∥_i P_i, with no relations between the parts.
Then the admissible groupings of P are exactly the families (∼_i) with each ∼_i admissible on P_i.
Proof: a connected class lies inside one P_i. All edges stay within one P_i, so a cycle lies within
one P_i. Moreover P/∼ = ∥ P_i/∼_i and P|∼ = ∥ P_i|∼_i. ∎

Special case: let σ be admissible. Then the components of P|σ are exactly the P|K for K∈σ, because
each P|K is connected. So the admissible groupings τ of P|σ are exactly the refinements τ ≤ σ with
τ|K admissible on P|K for every K∈σ. Also (P|σ)/τ = ∥_{K∈σ} (P|K)/(τ|K).

## 1. ∥-multiplicativity and counit

By Lemma 0, δ(P∥P') = δ(P)·δ(P'). The empty poset has exactly one grouping, so δ(∅) = 1⊗1.

ε_δ(P) = [P antichain] is ∥-multiplicative, and ε_δ(∅) = 1.

- (id⊗ε_δ)δ(P) = Σ_∼ [P|∼ antichain]·P/∼. Every class must be a connected antichain, which means a
  singleton. So ∼ is the discrete grouping. It is admissible, because ≺ = < is acyclic, and
  P/disc ≅ P.
- (ε_δ⊗id)δ(P) = Σ_∼ [P/∼ antichain]·P|∼. There must be no edges, so every comparability lies
  inside one class. Then each class is a union of components, and since it is connected it is exactly
  one component. That grouping is admissible, because it has no edges. Hence P|∼ = P.

(Also (ε_Δ⊗id)δ(P) = [P=∅]: P/∼ = ∅ only when P = ∅.)

## 2. Coassociativity

The two sides are:

- (δ⊗id)δ(P) = Σ_{(∼,≈)} (Q/≈) ⊗ (Q|≈) ⊗ P|∼. Here Q = P/∼, ∼ is admissible on P, and ≈ is
  admissible on Q.
- (id⊗δ)δ(P) = Σ_{(σ,τ)} P/σ ⊗ (P|σ)/τ ⊗ (P|σ)|τ. Here σ is admissible on P, and τ is admissible
  on P|σ. By Lemma 0, τ is a refinement τ ≤ σ that is admissible on each σ-class.

**Bijection.** Send (∼,≈) ↦ (σ, τ) = (pullback of ≈ to P, ∼). Here x σ y iff [x]_∼ ≈ [y]_∼.
The inverse sends (σ,τ) ↦ (τ, σ/τ). The two maps are inverse as maps of equivalence relations.
Fix ∼ ≤ σ with ∼ admissible, set Q = P/∼, and let ≈ = σ/∼. Then:

**(a) Same quotient order.** Let R_P be the transitive closure of the σ-edges on P. Let R_Q be the
transitive closure of the ≈-edges on Q. Both live on the set of σ-classes.

- Every σ-edge K_c→L_c is witnessed by some x<y. This is a ∼-edge K→L with K⊆K_c, L⊆L_c, so K≺L.
  Hence K_c→L_c is also a ≈-edge.
- Conversely, take a ≈-edge 𝒦→𝓛. It is witnessed by a chain of ∼-edges K_0→…→K_n with K_0∈𝒦 and
  K_n∈𝓛. Project each K_i to its σ-class and drop repetitions. The result is a σ-walk from 𝒦 to 𝓛,
  and it has length ≥1 because 𝒦≠𝓛.

So R_P = R_Q. In particular, σ is acyclic on P iff ≈ is acyclic on Q, and **P/σ = Q/≈**.

**(b) Connectedness.**

- (⇐, used for Ψ) Suppose K_c is connected in P. Each comparability x<y in K_c either lies inside one
  ∼-class or gives a ∼-edge K→L, so K≺L. Collapsing ∼-classes therefore turns the connected
  comparability graph of P|K_c into a connected graph on 𝒦. So 𝒦 is connected in Q.
- (⇒, used for Φ) Suppose 𝒦 is connected in Q and ≈ is admissible, so 𝒦 is convex in Q. Take
  K≺L inside 𝒦, with a chain of ∼-edges K=K_0→…→K_n=L. Every K_i satisfies K ≼ K_i ≼ L, so
  K_i∈𝒦 by convexity. So each edge is witnessed by some x<y inside K_c. Each K_i is connected in P,
  so K and L lie in the same component of P|K_c. Since 𝒦 is connected in Q, K_c is connected.

**(c) Inner quotients.** Assume ≈ is admissible. Take K,L∈𝒦. Then K≺L iff K reaches L through
∼-edges witnessed inside K_c. (⇐ is trivial. ⇒ is the convexity argument in (b).) So
**Q|𝒦 = (P|K_c)/(∼|K_c)**, and therefore Q|≈ = ∥_𝒦 Q|𝒦 = (P|σ)/τ. The sum of these over 𝒦 is
acyclic because it is a suborder of Q, so τ=∼ is admissible on each σ-class.

**Φ is well defined.** Start from ∼ and ≈ both admissible.

- σ is admissible: classes are connected by (b ⇒), and σ is acyclic by (a).
- τ = ∼ is admissible on P|σ: its classes are connected, and acyclicity follows from (c).

**Ψ is well defined.** Start from σ admissible and τ ≤ σ admissible on each σ-class.

- τ is admissible on P: its classes are connected. Now take a cycle of τ-edges and project it to
  σ-classes.
  - If it makes any genuine σ-step, it gives a closed σ-walk, which contradicts acyclicity of σ.
  - Otherwise it stays inside one P|K_c. Then it is a cycle of (P|K_c)/(τ|K_c), again a
    contradiction.
- ≈ = σ/τ is admissible on Q: it is acyclic by (a), and its classes are connected by (b ⇐).

**Terms match.**

| factor | equality |
|---|---|
| 1 | Q/≈ = P/σ, by (a) |
| 2 | Q\|≈ = (P\|σ)/τ, by (c) |
| 3 | P\|∼ = ∥_{K∈∼} P\|K = (P\|σ)\|τ |

∎

## 3. Cointeraction (the key step)

The two sides are:

- (Δ⊗id)δ(P) = Σ_{(∼,𝒟)} (P/∼)|𝒟 ⊗ (P/∼)|𝒟ᶜ ⊗ P|∼. Here ∼ is admissible and 𝒟 is a downset of P/∼.
- m^{1,3}(δ⊗δ)Δ(P) = Σ_{(D,∼₁,∼₂)} (P|D)/∼₁ ⊗ (P|Dᶜ)/∼₂ ⊗ (P|D)|∼₁ ∥ (P|Dᶜ)|∼₂. Here D is a
  downset of P, ∼₁ is admissible on P|D, and ∼₂ is admissible on P|Dᶜ.

**Map Φ: (∼,𝒟) ↦ (D := ∪𝒟, ∼|D, ∼|Dᶜ).**

- *D is a downset.* Let y<x with x∈K∈𝒟 and y∈L. If L=K, then y∈D. Otherwise L→K, so L≺K, and
  L∈𝒟 because 𝒟 is a downset.
- *D is a union of whole classes.* So ∼|D and ∼|Dᶜ have the same classes as ∼. These classes are
  connected, and their induced orders are unchanged.
- *Quotients match.*
  - Take K,L∈𝒟 with K≺L. Every class on a chain of edges from K to L lies ≼ L, so it is in 𝒟. Each
    edge is therefore witnessed inside D. Conversely, any edge in P|D is an edge in P. Hence
    **(P/∼)|𝒟 = (P|D)/(∼|D)**.
  - The dual argument works for 𝒟ᶜ, which is an upset: every class on the chain is ≽ K. Hence
    **(P/∼)|𝒟ᶜ = (P|Dᶜ)/(∼|Dᶜ)**.
  - Both quotient orders are acyclic, because they are restrictions of ≺.
- *Third factor.* P|∼ = (P|D)|∼₁ ∥ (P|Dᶜ)|∼₂, since both are ∥ of the same classes.

**Map Ψ: (D,∼₁,∼₂) ↦ (∼ := ∼₁ ⊔ ∼₂, 𝒟 := classes of ∼₁).**

- *Classes are connected.* They are the same sets with the same induced orders.
- *No edge goes from a Dᶜ-class to a D-class.* If x<y with y∈D, then x∈D.
- *∼ is acyclic.* Every edge goes D→D, Dᶜ→Dᶜ, or D→Dᶜ. So a cycle never re-enters D after leaving
  it, and it lies entirely in D or entirely in Dᶜ. Edges between D-classes are exactly the edges of
  (P|D)/∼₁, and likewise for Dᶜ. So such a cycle would be a cycle of ∼₁ or of ∼₂, a contradiction.
- *𝒟 is a downset of P/∼.* Suppose L≺K with K∈𝒟, via a chain L=K_0→…→K_n=K. The last edge ends in
  D, so its source class meets D. That class therefore lies in D, by the previous bullet. By backward
  induction, every K_i∈𝒟.

**Inverse.**

- Ψ∘Φ = id, because ∼|D ⊔ ∼|Dᶜ = ∼ when no class straddles D.
- Φ∘Ψ = id, because ∪(classes of ∼₁) = D.

Terms match as shown under Φ. ∎

**How straddling classes are handled.** In this bijection no class ever straddles the checkpoint.

- On the left, D = ∪𝒟 is a union of ∼-classes by construction.
- On the right, the groupings are built separately on P|D and on P|Dᶜ.
- A pair (∼, D) where the downset D of P cuts through a ∼-class simply does not appear on either side.

This is exactly why the cointeraction needs no "in-flight" or straddled states. That is consistent
with (C), where straddled states appear only for 𝒜 outside this class.

## What the proof used

The proof needed nothing beyond the following two facts:

1. Classes are connected. This is used in Lemma 0 and in (b), and it makes ε_δ work.
2. Acyclicity, through convexity of quotient classes. This is used in (b ⇒) and (c), and it is
   needed for coassociativity.

Neither the cointeraction (§3) nor Lemma 0 needs convexity of P-classes. Downsets and upsets are
automatically convex, and that is all §3 uses.

## Sanity check (by hand, not code)

C-N, with a<c, b<c, b<d, has these admissible groupings:

- the discrete grouping;
- {ac}, {bc}, {bd};
- {ac|bd};
- {abc}, {bcd};
- the whole poset.

That is 8, which matches the control. {acd} and {abd} are disconnected and therefore excluded.

## Status

- (A): **PROVED** in general, by written proof. It is not mechanized.
- Not checked: (B), (C), the FFM correspondence (C-prior), and the identification Config P = downsets
  (taken from the task statement).
