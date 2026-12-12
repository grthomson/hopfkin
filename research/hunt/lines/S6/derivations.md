# S6 — Duality: the graded dual of the Config/Cell bialgebra

Outcome in one line: the graded dual is identified, but every true statement found is an instance
of prior work (Joni–Rota/Schmitt, Aguiar–Bergeron–Sottile, Cartier–Foata, Stanley), and the only
non-classical candidate (a pre-Lie / Grossman–Larson structure) is refuted by check. **No card.**

## 0. Definitions

- **H**: the k-span (char k = 0) of isomorphism classes of finite posets (unlabelled), graded by size.
  Product: disjoint union `P ∥ Q`, unit the empty poset. Coproduct (the checkpoint split):
  `Δ(P) = Σ_{D ∈ Config P} P|D ⊗ P|Dᶜ`, counit `ε(P) = [P = ∅]`. This is the bialgebra of
  `configParT` / `configSeqT` (Yeats–Zalel 2024 §2.3; FMP 2016 Thm 19). Commutative, not
  cocommutative, connected graded, so it has an antipode, given by Takeuchi's formula
  `S(P) = Σ_{∅ = D₀ ⊊ D₁ ⊊ … ⊊ D_k = P in J(P)} (−1)^k ∏_i P|(D_i ∖ D_{i−1})`.
- **H°**: the graded dual, basis `P*` dual to iso classes. **Ĥ\***: all functionals (the completion),
  with convolution `(f ⋆ g)(P) = Σ_D f(P|D) g(P|Dᶜ)`. Characters = functionals multiplicative for ∥.
- **H_Σ**: the same with Σ-labelled posets (pomsets).
- Characters used: `ζ_x(P) = x^{|P|}`; `α_x(P) = x^{|P|} · [P is an antichain]`.
- **Cell polynomial** `Z_P(c, a, j) = Σ_{cells} c^{#done} a^{#active} j^{#pending}` (spec A2e,
  `A_t(c, j, a)`; the cell condition is "below a started position everything is done").
- **CoCell polynomial** `CoCell_P(j, a, c)` = Σ over maps `f : P → {1 < 2 < 3}`, order-preserving,
  with levels 1 and 3 antichains (strict) and level 2 unrestricted (weak), weight
  `j^{#1} a^{#2} c^{#3}`.

## 1. Identification of H° (PROVED, standard; CHECKED small)

**D1.** `P* · Q* = Σ_R c^R_{P,Q} R*`, `c^R_{P,Q} = #{D ∈ Config R : R|D ≅ P, R|Dᶜ ≅ Q}`.
Such R are exactly the *collages* of P below Q: `P ⊔ Q` plus a relation `C ⊆ P × Q` with
`x' ≤ x, x C y, y ≤ y' ⇒ x' C y'` (a Bool-valued profunctor `P^op × Q → 2`). No new relation
inside P or inside Q arises, since nothing of Q lies below P. The coproduct of H° is dual to ∥
(split the connected components), so H° is cocommutative and connected. By Milnor–Moore,
`H° ≅ U(L)`, where `L = span{R* : R connected}` (dual to the indecomposables, since H is free
commutative on connected posets).

Proof sketch: dualise Δ. The identification with known algebras:
- `P ↦ J(P)` (Birkhoff) is injective on iso classes; `[D, D'] ≅ J(P|D'∖D)`;
  `J(P∥Q) ≅ J(P) × J(Q)`. So H is Schmitt's incidence Hopf algebra of the hereditary family of
  finite distributive lattices (spec Δ8 4(d) already notes that Δ is Joni–Rota's coalgebra of
  J(P)), and **Ĥ\* is the reduced incidence algebra of finite distributive lattices**
  (Joni–Rota 1979; Schmitt 1994). H° is its finitely supported part.
- Restrictions (dual to sub-coalgebra inclusions, hence surjective algebra maps out of H°):
  - (a) **chains**: span a sub-coalgebra (deconcatenation, `Δ C_n = Σ C_k ⊗ C_{n−k}`). The dual
    quotient is `k[t]`, the ordinary generating functions: Joni–Rota's reduced incidence algebra
    of chains, the algebra behind McBride's `;` rule.
  - (b) **antichains**: a sub-bialgebra `k[x]` with x primitive (binomial). The dual quotient is
    the divided powers, i.e. exponential generating functions: Joni–Rota on Boolean lattices.
  - (c) **forests, roots maximal**: the sub-bialgebra CK (Yeats–Zalel §2.3). The dual quotient is
    CK* = Grossman–Larson.
  - (d) **labelled**: for a trace monoid `M(Σ, I)`, dependence graphs span a sub-coalgebra of H_Σ
    isomorphic to the factorisation coalgebra `t ↦ Σ_{uv=t} u ⊗ v`, since prefixes correspond to
    downsets (Mazurkiewicz). The dual quotient is the Cartier–Foata algebra `k⟨M⟩` (completed:
    `k⟨⟨M⟩⟩`).

  So H° is a common cover of the OGF, EGF, Grossman–Larson and Cartier–Foata algebras. All four
  quotients are classical.

Check (`dual_check.py`, part (1)): the collage product is associative on all 34 triples of
nonempty posets of total size ≤ 5; the chain coefficient is 1 (OGF); the antichain coefficient is
`C(k+l, k)` (EGF); `pt*·pt* = 2·(pt∥pt)* + C₂*`.
(c) and (d) are not checked directly. (c) is indirectly consistent with the tree control in §5.

## 2. α = ζ∘S (PROVED; CHECKED n ≤ 5) — uses the antipode

**D2.** `ζ_{−a} ∘ S = α_a`.
Proof: ζ_{−a} is a character, so `ζ_{−a}(S P) = (−a)^{|P|} Σ_k (−1)^k #{strict chains ∅ ⊊ … ⊊ P}
= (−a)^{|P|} μ_{J(P)}(∅, P)` (Takeuchi + P. Hall). In a finite distributive lattice,
`μ(∅, P) = (−1)^{|P|}` if `[∅, P]` is Boolean, i.e. P is an antichain, and 0 otherwise
(Stanley EC1 Ex. 3.9.6; spec A2e(iii), `Mobius.lean` checked on 5 posets).
In the trace reading this is Cartier–Foata's inversion `(Σ_t t)^{-1} = Σ_{F step} (−1)^{|F|} F`
restricted to multilinear traces. Every unlabelled poset P is the dependence graph of a multilinear
trace (Σ = P, I = incomparability), so D2 at a = 1 is equivalent to that case of Cartier–Foata.

## 3. Cell as a convolution of three characters (PROVED; CHECKED n ≤ 5)

**D3.** `Z = ζ_c ⋆ α_a ⋆ ζ_j = ζ_c ⋆ (ζ_{−a}∘S) ⋆ ζ_j` in Ĥ\* (with grading variables).
Proof: a cell is the same as a pair `D ⊆ D'` of configurations with `D' ∖ D` an antichain:
- D = done, `D' ∖ D` = active, the rest pending.
- Conversely, if x < y and y is active, then x ∈ D' (downset) and x ∉ D'∖D (antichain), so x ∈ D.

So `Z(P) = (ζ_c ⊗ α_a ⊗ ζ_j) Δ²(P)`, which is the spec's own `A = (id ⊗ π_antichain ⊗ id)∘Δ²`.
Then apply D2.

Corollaries:
- H is commutative, so characters form a group under ⋆. So Z is a character, and `cellParT` (the
  par law) follows without combinatorics.
- `Z(c, −c, j) = j^{|P|}` and `Z(c, −j, j) = c^{|P|}`. At c = j = 1 this gives Σ_cells
  (−1)^{dim} = 1, the Euler characteristic of the cube complex of J(P).

Through ABS (Aguiar–Bergeron–Sottile 2006): let `Ψ : H → QSym` be the terminal morphism for ζ.
Then `Ψ(P)` is Gessel's weak P-partition function `K_P`, i.e. Ehrenborg's `F(J(P))`. Each `ζ_x` is
evaluation of `Ψ(P)` at one weak variable x. `ζ_{−a}∘S` is evaluation at one *strict* (super)
variable a. So **Z(P) = Ψ(P) evaluated at the super-alphabet c < ā < j** (c, j weak; a strict).
This reading is stated, not checked against the papers.

## 4. Cell / CoCell reciprocity (PROVED; CHECKED n ≤ 5) — uses the antipode

**D4.** `Z ∘ S = Z^{⋆−1} = α_{−j} ⋆ ζ_{−a} ⋆ α_{−c}`, i.e. `Z(S P) = (−1)^{|P|} CoCell_P(j, a, c)`.
Proof: `Z^{−1} = ζ_j^{−1} ⋆ α_a^{−1} ⋆ ζ_c^{−1}`. By D2 with a = −x, `ζ_x^{−1} = ζ_x∘S = α_{−x}`,
and `α_a^{−1} = ζ_{−a}`. Evaluating the threefold convolution gives maps to {1 < 2 < 3} with
levels 1 and 3 antichains, weights `(−j), (−a), (−c)`. For a character φ, `φ ∘ S = φ^{⋆−1}`.
Reading:
- Running the cell character backwards (antipode) reverses the status order: pending at the
  bottom, done at the top.
- It swaps strict and weak: done and pending become antichains, active becomes free.
- At a = 0 this is Stanley's order-polynomial reciprocity `Ω°(P, n) = (−1)^{|P|} Ω(P, −n)` at
  n = 2.
- In QSym terms it is the antipode on super-alphabets: reverse the alphabet, swap parity, sign.
So it is an ABS instance.

## 5. Check scripts and output

`python dual_check.py` (≈2 s):
```
unlabelled posets per size: [1, 1, 2, 5, 16, 63]
(1) collage product associative on 34 triples: True
(1) chain coefficient 1 (OGF): True ; antichain coefficient binomial (EGF): True
    pt* . pt* = {(2, ()): 2, (2, ((0, 1),)): 1}
(2) zeta_{-a} o S = alpha_a on all 88 posets n<=5: True
(3) Cell = zeta_c * alpha_a * zeta_j on all posets n<=5: True
(4) Z o S = (-1)^n CoCell(j,a,c) on all posets n<=5: True
(5) Z(c,-c,j)=j^n and Z(c,-j,j)=c^n on all posets n<=5: True
controls:
  C-lin chain5: #Config=6 #Cell=11  Z(1,-1,1)=1  (3) True  (4) True
  C-anti antichain5: #Config=32 #Cell=243  Z(1,-1,1)=1  (3) True  (4) True
  C-N  (a<c, b<c, b<d): #Config=8 #Cell=21  Z(1,-1,1)=1  (3) True  (4) True
  C-root tree rule(I||I) (2 leaves < root): #Config=5 #Cell=11  Z(1,-1,1)=1  (3) True  (4) True
  C-root opposite (root < 2 leaves): #Config=5 #Cell=11  Z(1,-1,1)=1  (3) True  (4) True
  C-auto P1=(a;a)||(a;a)||(a;a): #Config=27 #Cell=125  Z(1,-1,1)=1  (3) True  (4) True
  C-auto P2=(a;a)||((a||a);(a||a)): #Config=21 #Cell=85  Z(1,-1,1)=1  (3) True  (4) True
  C-auto: cell polynomials differ: True
```
The antipode in (2) and (4) is computed by Takeuchi's formula over chains in J(P). The cell and
cocell polynomials are computed by direct enumeration of status maps. The N count 8 agrees with
`n_growth`; I;I-type and T₁ counts are not re-derived here.

`python prelie_check.py` (pre-Lie test, §6):
```
connected posets by size: [1, 1, 3, 10, 44]
triples tested: 16
left-symmetric associator failures: 10 first: ((1, ()), (2, ((0, 1),)), (1, ()))
right-symmetric associator failures: 10 first: ((1, ()), (1, ()), (2, ((0, 1),)))
  assoc(x,y,z) = {(4, ((0, 1), (0, 2), (0, 3), (1, 2))): 1, (4, ((0, 1), (0, 2), (1, 2), (3, 2))): -1}
  assoc(y,x,z) = {(4, ((0, 1), (0, 2), (0, 3))): 6, ...}
rooted trees (roots maximal) by size: [1, 1, 2, 4, 9]
tree triples tested: 13  left-symmetric failures: 0  right-symmetric failures: 8
```

## 6. The one non-classical candidate: a Grossman–Larson structure on H° (REFUTED by check)

H° ≅ U(L), with L spanned by the connected posets. For CK, `CK* = GL = U(pre-Lie)` (Oudom–Guin;
Chapoton–Livernet), where the pre-Lie product is the connected part of the dual product (grafting).
The analogue for posets is `x ▷ y` := the connected part of `x*·y*`: collages of x below y with a
nonempty profunctor.
- Conjecture: ▷ is (left or right) pre-Lie.
- Check: it fails both ways, in 10 of the 16 triples of connected posets of total size ≤ 5. The
  smallest left failure is `(pt, C₂, pt)`; the smallest right failure is `(pt, pt, C₂)`.
- Control: the same code, restricted to rooted trees with roots maximal (projection to CK* = GL),
  gives 0 left-symmetry failures in 13 triples. That is the Chapoton–Livernet pre-Lie law, so the
  code is sound and the failure is specific to non-forest collages.

Reading: a collage may attach one element of x below *several* incomparable elements of y at
once, e.g. pt below both minima of `(a∥b);c` inside `pt ▷ ((a∥b);c)`. Then pt has two upper
covers, which no forest grafting produces. That needs multi-input brace operations. This is consistent with
the B∞-structure of Foissy–Malvenuto–Patras 2016 (cited from the spec's attribution, **not checked
against the paper**).

## 7. Controls for the identification (why no card)

| control | object | what the identification says there |
|---|---|---|
| C-lin | chain | dual quotient = `k[t]` (OGF), Joni–Rota on chains; Cell = `(1/(1−ct))(1+at)(1/(1−jt))`, i.e. McBride's rule as a convolution of three characters |
| C-anti | antichain | sub-bialgebra `k[x]` (CK's single-vertex forests, the core image); dual = divided powers (EGF); `Z = (c+a+j)^n`, i.e. `e^{ct}e^{at}e^{jt}` |
| C-N | N | meaningful: Z_N has 21 cells, `Z(1,−1,1) = 1`, and D2–D4 hold; N is not SP, so the identification is not SP-bound |
| C-auto | (a;a)^{∥3} vs (a;a)∥((a∥a);(a∥a)) | H° separates trivially (distinct basis vectors); Z separates them (27 vs 21 configurations; 125 vs 85 cells) |
| C-root | rooted order | restriction to forests gives GL = U(pre-Lie). Directed containers (Ahman–Uustalu) only see this rooted quotient. On general posets the pre-Lie structure fails (§6) |
| C-shadow | Boolean shadow | the collage product survives as the language operation `L ⊙ K = {R : ∃ D ∈ Config R, R|D ∈ L, R|Dᶜ ∈ K}`, so D1 alone is shadow-level. D2–D4 need signs and do not survive |
| C-prior | known results | D1 = Joni–Rota/Schmitt incidence algebra of distributive lattices; D2 = Schmitt (antipode = Möbius) / Cartier–Foata; D3–D4 = ABS super-specialisation of Ψ(P) and the QSym antipode, with Stanley reciprocity at a = 0. **Instance: dies** |

Open, not attempted (and outside S6's budget): whether the good status relations of C2 that are
not weak/strict-per-level (e.g. allowed pairs `{(1,3)}` only, where level 2 must be isolated
points) are ⋆-products of characters in Ĥ\*, or need the dual of ∥ as well.
