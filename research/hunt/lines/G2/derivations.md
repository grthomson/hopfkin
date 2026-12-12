# G2 derivations

## Definitions
- Status structure G = (Σ, R), Σ finite, R ⊆ Σ×Σ. State of a finite strict order P: f: P → Σ with
  x<y ⇒ R(fx, fy) (= `IsHom`, Classifier.lean). Weighted character
  χ_G(P) = Σ_states Π_x y_{f(x)} ∈ Q[y_s : s ∈ Σ]; each monomial coefficient is a linear functional on V.
- Window family: Σ = finite list of time windows [l_s, r_s) with l_s ≤ r_s (reals), R(s,t) ⟺ r_s ≤ l_t.
  s is looped ⟺ l_s = r_s (instantaneous). *Proper*: no window strictly nests another
  (indexable with l and r both non-decreasing).
- Good (StatusGood.lean): Σ a chain, R ⊆ ≤, R closed under enlarging intervals.
- Time concatenation W₁·W₂: W₂ shifted to start strictly after every endpoint of W₁ (a gap is needed:
  see refuted R3). Then R_{W₁·W₂} = R₁ ⊔ R₂ ⊔ (W₁×W₂), the ordinal sum of digraphs.
- Int_k = all windows [l, r) with 0 ≤ l < r ≤ k (integers); nested windows occur for k ≥ 3.
- R_{2+2} (S2S8 Part II) and R_{3+1} := span of P − P[a<d] − P[d<c] + P[a<d, d<c] over induced
  3+1's (a<b<c, d ∥ a,b,c) of posets P.

## (1) Good = proper window family (PROVED; checked m ≤ 5)
Good R ⟺ R(s,t) ⟺ t ≥ φ(s) for a monotone φ: Σ → Σ ∪ {∞} with φ(s) ≥ s (rows are up-sets because of
right-enlarging; nested and monotone because of left-enlarging; R ⊆ ≤ gives φ(s) ≥ s).
Windows: l_s = s, r_s = s if φ(s) = s, else φ(s) − ½ (∞ if φ(s) = ∞). Then r_s ≤ l_t ⟺ t ≥ φ(s), and both
l and r are monotone, so the family is proper. Conversely, a proper family ordered by (l, r) gives a good R:
r_s ≤ l_t ⇒ l_s ≤ l_t (R ⊆ ≤), and enlarging [s,t] lowers r_{s'} and raises l_{t'}.
Reading: φ(s) = the first phase at which a dependent of an s-element may sit; s-elements occupy [s, φ(s)).
Check (`python family.py`): φ-parametrisation = Good for all R, m ≤ 3; #good = 2, 5, 14, 42, 132 (m=1..5);
each good R (m ≤ 5) equals the R of its window family: True.

## (2) Convolution = time concatenation (PROVED; checked n ≤ 4)
(χ_{W₁} ⊗ χ_{W₂}) Δ P = χ_{W₁·W₂}(P), with disjoint variable sets. Proof: a state f of P in W₁·W₂ gives
D = f⁻¹(W₁); D is a down-set since no W₂ status R-precedes a W₁ status; pairs across D, Dᶜ are always
allowed. Conversely any (D, f₁, f₂) glues. This is a bijection of states (so it survives at set level).
Instances: ζ := [one instantaneous window] (χ = 1), α_x := [one window of positive length] weighted x
(χ = x^n on antichains, 0 otherwise). Then
- Config P = states of ζ·ζ (R = ≤ on d<p) ⇒ |Config| = ζ^{*2};
- n-stage plans = ζ^{*n}; strict step schedules on m stages = α^{*m};
- Cell P (d<a<p, R = ≤ minus (a,a)) = ζ·α_x·ζ ⇒ graded cell count = ζ * α_x * ζ; grade 1 = ζ*α₁*ζ =
  dissections (McBride).
Check (`python checks2.py` (a)): identity holds for 16 pairs of families {ζ, α, nested pair, Int_3}, all
posets n ≤ 4: True. (First run without gap: False, see R3.)

## (3) Window matrix law (PROVED; checked |P|,|Q| ≤ 3)
For any window family, index states by (L, U) = (first start, last finish). For P;Q: all cross pairs allowed
⟺ U(g) ≤ L(h) (max r ≤ min l), and then L(g∪h) = L(g), U(g∪h) = U(h). Hence
M_{P;Q}(L, U') = Σ_{U ≤ L'} M_P(L, U) M_Q(L', U'), and M_{P∥Q} is the min–max convolution in (L, U).
For proper families (L, U) are the (lo, hi) statuses, recovering `glue_good` / `Mx_seq` / `Mx_par`.
Check (b): True for Int_3, a nested family with instants, and the cell family.

## (4) Kernels (PROVED, written; checked)
K1. Every window family is Ferrers (R(a,b), R(c,d) ⇒ R(a,d) or R(c,b): compare r_a, r_c) and transitive
(r_a ≤ l_b ≤ r_b ≤ l_c). Transitivity gives: g preserves P[S] ⟺ g preserves P and S. So the
inclusion–exclusion of S2S8 reproof step (ii), run over all homs (not only bijections), shows every
weighted χ_W kills R_{2+2}.
K2. Proper families are also semitransitive: R(a,b), R(b,c) ⇒ R(a,d) or R(d,c) (if not R(a,d) then
d < φ(a) ≤ b, so φ(d) ≤ φ(b) ≤ c). The same inclusion–exclusion kills R_{3+1}.
K3. Spanning: straightening a 2+2 or a 3+1 adds a relation, so V = span(semiorders) + R_{2+2} + R_{3+1}
(induction as in reproof step (iii)).
K4. Separation: every semiorder S has a unit-interval representation with distinct endpoints (Scott–Suppes;
cited, not reproved), i.e. S is an unlooped proper window family; the coefficient of y_{s₁}⋯y_{s_n} in
χ_S(P) is ext(P, S). Triangularity in #relations (reproof step (iv)) ⇒ the good characters are injective
on span(semiorders).
⇒ ∩_{good G} ker χ_G = R_{2+2} + R_{3+1}, quotient basis = semiorders.
K5. Bi-ideal: ideal since each χ_G is multiplicative for ∥ (`hom_par`); coideal since by (2) the functionals
(coef ⊗ coef)∘Δ are coefficients of χ_{G·H}, and proper families are closed under concatenation, so
Ann(K) ⊗ Ann(K) kills ΔK; graded pieces are finite-dim ⇒ ΔK ⊆ K⊗V + V⊗K. Same argument for all windows.
K6. All window families: ∩ ker = R_{2+2}. ⊇ by K1. ⊆: a pointer word w with 2n distinct endpoints is a
window family inside Int_{2n} (slot k ↦ [s_k, e_k)), R = I_w; the squarefree coefficients of χ_{Int_{2n}}
are ext(P, I_w), whose common kernel is ker Φ = R_{2+2} (S2S8 reproof). So Φ = squarefree part of
χ_{Int_{2n}}: complete pointer runs are the injective states of the nested-window structure.
K7. R_{3+1} ⊄ R_{2+2}: the four terms of the 3+1 generator at P = 3+1 are distinct interval orders, so Φ
of it is nonzero (reproof (iv)). Check (c): its squarefree Int_8 image has 2442 nonzero coefficients;
killed by all good R, m ≤ 5: True.
Check (`python family.py`, kernel dims n = 0..5):
| n | posets | IO | semiorders | ker good (m ≤ 5, weighted) | ker Int_{≤6} weighted |
|---|---|---|---|---|---|
| 4 | 16 | 15 | 14 | 2 | 1 |
| 5 | 63 | 53 | 42 | 21 | skipped (cost) |
n ≤ 3: all kernels 0.
