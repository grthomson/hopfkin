-- P17, A6b instances. `sizeAlg` (number of positions; split = `d + p = n`) satisfies all laws.
-- `flagAlg` (size, "contains a seq node") is resumable, yet the unit laws and the infinitesimal
-- law fail on folded values: the unit hypothesis of `resumable_iff_laws` cannot be dropped.
import Hopfkin.Dissect.FoldConverse

namespace Hopfkin.Dissect

/-- sizes: `(d, p)` splits `n` iff `d + p = n` -/
def sizeAlg : ResAlg Nat where
  unit := 0
  leaf := 1
  seqM := (· + ·)
  parM := (· + ·)
  rootM _ n := n + 1
  split n d p := d + p = n

theorem sizeAlg_laws (P : Nat → Prop) : Laws sizeAlg P where
  units := ⟨fun y _ => Nat.zero_add y, fun x _ => Nat.add_zero x, rfl⟩
  split_unit d p := by simp only [sizeAlg]; omega
  split_leaf d p := by simp only [sizeAlg]; omega
  bialg x y _ _ d p := by
    simp only [sizeAlg]
    exact ⟨fun h => if hd : d ≤ x then ⟨d, x - d, 0, y, by omega, by omega, by omega, by omega⟩
      else ⟨x, 0, d - x, p, by omega, by omega, by omega, by omega⟩,
      fun ⟨_, _, _, _, h₁, h₂, h₃, h₄⟩ => by omega⟩
  inf x y _ _ d p := by
    simp only [sizeAlg]
    exact ⟨fun h => if hd : d ≤ x then .inl ⟨x - d, by omega, by omega⟩
      else .inr ⟨d - x, by omega, by omega⟩, by rintro (⟨_, h₁, h₂⟩ | ⟨_, h₁, h₂⟩) <;> omega⟩
  cocycle r x _ d p := by
    simp only [sizeAlg]
    exact ⟨fun h => if hp : p = 0 then .inr ⟨by omega, hp⟩ else .inl ⟨p - 1, by omega, by omega⟩,
      by rintro (⟨_, h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> omega⟩

/-- every number of done positions occurs: the splits of `⟦t⟧` in sizes are those of `Config t` -/
theorem size_split (t : SP) (s : Shape t) (d p : Nat) :
    d + p = den sizeAlg t s ↔ Spl sizeAlg t s d p :=
  fold_split (sizeAlg_laws _) t s d p

/-! ### Resumable without the unit laws -/

/-- size and a flag "contains a `seq` node" (restriction keeps every `seq` node) -/
def flagAlg : ResAlg (Nat × Bool) where
  unit := (0, false)
  leaf := (1, false)
  seqM x y := (x.1 + y.1, true)
  parM x y := (x.1 + y.1, x.2 || y.2)
  rootM _ x := (x.1 + 1, x.2)
  split m d p := d.1 + p.1 = m.1 ∧ d.2 = m.2 ∧ p.2 = m.2

theorem flag_fst (u : SPTerm) : (u.fold flagAlg).1 = u.fold sizeAlg := by
  induction u with
  | nil => rfl
  | leaf => rfl
  | seq a b iha ihb =>
    show (a.fold flagAlg).1 + (b.fold flagAlg).1 = a.fold sizeAlg + b.fold sizeAlg
    rw [iha, ihb]
  | par a b iha ihb =>
    show (a.fold flagAlg).1 + (b.fold flagAlg).1 = a.fold sizeAlg + b.fold sizeAlg
    rw [iha, ihb]
  | rule r a ih =>
    show (a.fold flagAlg).1 + 1 = a.fold sizeAlg + 1
    rw [ih]

theorem flag_restrict : ∀ (t : SP) (s : Shape t) (D : Pos t s → Bool),
    ((restrict t s D).fold flagAlg).2 = (den flagAlg t s).2
  | .K, _, _ => rfl
  | .I, _, D => by
    show (SPTerm.fold flagAlg (bif D () then .leaf else .nil)).2 = false
    cases D () <;> rfl
  | .sum p _, .inl a, D => flag_restrict p a D
  | .sum _ q, .inr b, D => flag_restrict q b D
  | .seq _ _, _, _ => rfl
  | .par p q, s, D => by
    show (((restrict p s.1 _).fold flagAlg).2 || ((restrict q s.2 _).fold flagAlg).2) =
      ((den flagAlg p s.1).2 || (den flagAlg q s.2).2)
    rw [flag_restrict p s.1, flag_restrict q s.2]
  | .rule r p, s, D => by
    show _ = (den flagAlg p s).2
    cases h : D (Sum.inr ())
    · simp only [restrict, h, cond_false]; exact flag_restrict p s _
    · simp only [restrict, h, cond_true]; exact flag_restrict p s _

theorem flag_resumable : Resumable flagAlg := by
  intro t s d p
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [show (den flagAlg t s).1 = den sizeAlg t s from flag_fst _] at h1
    obtain ⟨D, e1, e2⟩ := (size_split t s d.1 p.1).1 h1
    exact ⟨D, Prod.ext (by rw [flag_fst]; exact e1) (by rw [flag_restrict]; exact h2),
      Prod.ext (by rw [flag_fst]; exact e2) (by rw [flag_restrict]; exact h3)⟩
  · rintro ⟨D, rfl, rfl⟩
    refine ⟨?_, flag_restrict _ _ _, flag_restrict _ _ _⟩
    rw [flag_fst, flag_fst, show (den flagAlg t s).1 = den sizeAlg t s from flag_fst _]
    exact (size_split t s _ _).2 ⟨D, rfl, rfl⟩

/-- **the unit laws are not implied by resumability**, and without them the infinitesimal law
fails on folded values -/
theorem flag_counterexample : Resumable flagAlg ∧ ¬ UnitLaws flagAlg (Img flagAlg) ∧
    ¬ InfLaw flagAlg (Img flagAlg) := by
  refine ⟨flag_resumable, fun h => ?_, fun h => ?_⟩
  · have := h.seq_unit_l _ (img_fold .leaf)
    simp [flagAlg, SPTerm.fold] at this
  · have := (h _ _ (img_fold .nil) (img_fold .leaf) (0, true) (1, true)).1
      (by simp [flagAlg, SPTerm.fold])
    rcases this with ⟨_, ⟨_, h, _⟩, _⟩ | ⟨_, ⟨_, _, h⟩, _⟩ <;> simp [flagAlg, SPTerm.fold] at h

end Hopfkin.Dissect
