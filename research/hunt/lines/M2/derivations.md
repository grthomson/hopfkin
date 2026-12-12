# M2 derivations

"Bialgebra" below = Hopf-algebraic sense (product + coproduct), never Turi–Plotkin.

## 1. Species setting (Aguiar–Mahajan; cited, not re-verified)
- 𝐏_Σ[I] = Σ-labelled strict orders on I. μ_{S,T} = disjoint union; Δ_{S,T}(p) = p|S ⊗ p|T if S is a
  down-set of p, else 0. Bosonic Fock K̄(𝐏_Σ) = iso classes (pomsets) with ∥ and Δ_C
  = the P17 Config bialgebra (`configParT`, Config coproduct). Full Fock K(𝐏_Σ): orders on [n], keys = [n].
- 𝐋*_Σ[I] = Σ-labelled linear orders on I; μ = all shuffles, Δ_{S,T}(ℓ) = ℓ|S ⊗ ℓ|T if S initial in ℓ, else 0.
  K̄(𝐋*_Σ) = shuffle bialgebra Sh(Σ) (shuffle, deconcatenation).
- Lin: 𝐏_Σ → 𝐋*_Σ, p ↦ Σ_{ℓ ∈ Lin p} ℓ. Morphism of bimonoids (proof): Lin(p ⊔ q) = shuffles of
  Lin p, Lin q; some ℓ ∈ Lin p has S initial iff S down-set, and then {ℓ : S initial} = Lin(p|S)·Lin(p|T)
  (ordinal sum; Lean `osum_log`, `lin_restrict`, `lin_restrict_compl`). PROVED (paper).
- Φ_ℕ := K̄(Lin): pomset P ↦ Σ_ℓ word(ℓ) ∈ ℕ⟨Σ*⟩. Bialgebra morphism (functoriality). CODE-CHECKED
  as well: `fock.py coalg_ok`, 1 label n ≤ 5, 2 labels n ≤ 4: True.
- Φ_𝔹 := supp Φ_ℕ = set of words = LogsFail's `logAlg` fold. supp is not a coalgebra map
  (it forgets coefficients), so Φ_𝔹 is not K̄ of any linear map composed with a bialgebra map.

## 2. Resumability (P17 relational sense)
Spl_Φ(P) = {(Φ(P|D), Φ(P|Dᶜ)) : D down-set}. Φ resumable on a class C iff Φ(P)=Φ(P') ⇒ Spl(P)=Spl(P').
Bialgebra morphism only gives Δ(Φ P) = Σ_D Φ(P|D)⊗Φ(P|Dᶜ), a tensor; it does not determine the
set of pure-tensor summands.

Hand example (PROVED by enumeration): V = a;(a∥a), Λ = (a∥a);a. Φ_ℕ = 2aaa for both.
V: D={bottom} gives (a, 2aa). Λ: one-element down-sets give (a, aa), twice; (a, 2aa) never occurs.
So Φ_ℕ is not resumable.

## 3. Checks (`python fock.py`, ~1 min)
| set | Φ_ℕ collisions / non-resumable | Φ_𝔹 collisions / non-resumable |
|---|---|---|
| 1 label, n ≤ 5 (87) | 24 / 24 | 4 / 0 (one class per n, splits = all sizes) |
| 1 label SP, n ≤ 5 (71) | 18 / 18 | 4 / 0 |
| 2 labels, n ≤ 4 (233) | 23 / 23 | 54 / 27 |
| 2 labels, n ≤ 4, no autoconcurrency (63) | 0 / 0 | 0 / 0 |
LogsFail pair: Φ_𝔹 equal, Φ_ℕ differ (2aab+aba vs aab+aba). C-auto pair: Φ_𝔹 equal, Φ_ℕ 90a⁶ vs 60a⁶.
N: Φ_ℕ = 5a⁴, no partner among 4-element orders. 2+2: 6a⁴, partners a;(a∥a∥a) and its dual.

## 4. Cell as a convolution (side remark, PROVED, not carded)
α_x(Q) = x^{|Q|}[Q antichain] and ζ ≡ 1 are characters of K̄(𝐏) (multiplicative for ⊔).
|Cell P|_x = (ζ ⋆ α_x ⋆ ζ)(P): Δ^{(2)} terms (D, E∖D, Eᶜ), D ⊆ E down-sets, with E∖D an antichain
⇔ E∖D ⊆ min(P∖D). |Config P| = (ζ⋆ζ)(P). cellParT is then "convolution of characters is a
character". Likely overlaps `Mx_seq`/StatusMatrix; not pursued.
