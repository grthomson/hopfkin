-- P17, Δ8 item 5 (A2d): antichain division and its chain rule, mechanised. For an SP type `p`,
-- `p X = Σ s, (Pos s → X)` (the extension of the polynomial functor).
--   * `cellMin`: in a cell with nothing done, every active position is minimal. So "nothing done,
--     active set exactly the minimal positions" is one cell per shape (`actMin`), the top of the
--     nothing-done cells. `◁ₖp X` is those shapes with `k` minimal positions, with an `X` at each
--     pending (non-minimal) position;
--   * `division`: p X ≅ p 0 + Σ_{k≥1} X^k × ◁ₖp X. A shape with no positions is `p 0`. Otherwise
--     its minimal positions are nonempty (`exists_minB`), number `k ≥ 1`, and are enumerated by
--     `Fin k`. The enumeration is a choice, so the isomorphism is natural in `X` but not canonical
--     in `k`; the canonical form is `divisionMin` (minimal positions as a set);
--   * `minB_lex`, `minLex`: the chain rule min(p∘q) = Σ_{e ∈ min p} min q_e, for nonempty blocks
--     (and an irreflexive outer order). Without nonemptiness it fails (`Lattice.min_comp`).
import Hopfkin.Dissect.Lattice
import Hopfkin.Dissect.Three
import Mathlib.Order.WellFoundedSet
import Mathlib.Data.Fintype.EquivFin

namespace Hopfkin.Dissect

open Lattice

variable {γ : Type} [Fintype γ] {lt : γ → γ → Bool}

/-- a nonempty finite strict order has a minimal element -/
theorem exists_minB (hs : IsStrict lt) [Nonempty γ] : ∃ x, minB lt x = true := by
  haveI : IsTrans γ (fun a b => lt a b = true) := ⟨hs.2⟩
  haveI : Std.Irrefl (fun a b : γ => lt a b = true) := ⟨fun a h => by rw [hs.1] at h; cases h⟩
  obtain ⟨x⟩ := ‹Nonempty γ›
  obtain ⟨m, -, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl (fun a b : γ => lt a b = true)).has_min
    Set.univ ⟨x, trivial⟩
  exact ⟨m, decide_eq_true fun y => Bool.eq_false_iff.2 fun h => hm y trivial h⟩

/-- **in a cell with nothing done, the active positions are minimal** -/
theorem cellMin (c : Cell lt) (hc : ∀ x, c.1 x ≠ .done) {x : γ} (hx : c.1 x = .active) :
    minB lt x = true :=
  decide_eq_true fun y => Bool.eq_false_iff.2 fun h => hc y (c.2 y x h (by rw [hx]; decide))

/-- the cell with nothing done and exactly the minimal positions active -/
def actMin (lt : γ → γ → Bool) : Cell lt :=
  ⟨fun x => if minB lt x then .active else .pending, fun x y h hy => by
    have : minB lt y = true := by by_contra h'; simp [h'] at hy
    have := (of_decide_eq_true this) x; rw [h] at this; cases this⟩

/-! ### Antichain division -/

variable (t : SP) (X : Type)

/-- minimal and non-minimal positions of a shape -/
abbrev MinP (s : Shape t) : Type := {x : Pos t s // minB (ord t s) x = true}
abbrev RestP (s : Shape t) : Type := {x : Pos t s // minB (ord t s) x = false}

/-- **canonical division**: p X ≅ p 0 + Σ_{s nonempty} X^{min s} × X^{rest s} -/
noncomputable def divisionMin : (Σ s : Shape t, (Pos t s → X)) ≃
    {s : Shape t // IsEmpty (Pos t s)} ⊕ Σ s : {s : Shape t // Nonempty (Pos t s)},
      (MinP t s.1 → X) × (RestP t s.1 → X) := by
  classical
  exact (Equiv.sigmaCongrRight fun s =>
      (Equiv.arrowCongr ((Equiv.sumCompl fun x => minB (ord t s) x = true).symm.trans
        (Equiv.sumCongr (Equiv.refl _)
          (Equiv.subtypeEquivRight (q := fun x => minB (ord t s) x = false) fun x => by simp)))
        (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans <|
    (Equiv.sumCompl fun y : (Σ s : Shape t, (MinP t s → X) × (RestP t s → X)) =>
      IsEmpty (Pos t y.1)).symm.trans <|
    Equiv.sumCongr
      ⟨fun y => ⟨y.1.1, y.2⟩,
        fun s => ⟨⟨s.1, fun x => (s.2.false x.1).elim, fun x => (s.2.false x.1).elim⟩, s.2⟩,
        by
          rintro ⟨⟨s, f, g⟩, h⟩
          have hf : (fun x : MinP t s => (h.false x.1).elim) = f := funext fun x => (h.false x.1).elim
          have hg : (fun x : RestP t s => (h.false x.1).elim) = g := funext fun x => (h.false x.1).elim
          simp only [hf, hg],
        fun _ => rfl⟩
      ⟨fun y => ⟨⟨y.1.1, not_isEmpty_iff.1 y.2⟩, y.1.2⟩,
        fun z => ⟨⟨z.1.1, z.2⟩, not_isEmpty_iff.2 z.1.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- the number of minimal positions of a nonempty shape is positive -/
theorem card_min_pos (s : {s : Shape t // Nonempty (Pos t s)}) : 0 < Fintype.card (MinP t s.1) := by
  haveI := s.2
  obtain ⟨x, hx⟩ := exists_minB (ord_strict t s.1)
  exact Fintype.card_pos_iff.2 ⟨⟨x, hx⟩⟩

/-- the number of minimal positions, as a positive number -/
def kMin (s : {s : Shape t // Nonempty (Pos t s)}) : {k : Nat // 0 < k} := ⟨_, card_min_pos t s⟩

/-- the nonempty shapes with `k` minimal positions -/
abbrev Fib (k : {k : Nat // 0 < k}) : Type := {s : {s : Shape t // Nonempty (Pos t s)} // kMin t s = k}

/-- `◁ₖp X`: shapes with `k` minimal positions (the cell `actMin`), an `X` at each pending one -/
abbrev Del (k : {k : Nat // 0 < k}) : Type := Σ s : Fib t k, (RestP t s.1.1 → X)

/-- pull the factor that does not depend on the shape out of the sum -/
def pullOut (k : {k : Nat // 0 < k}) :
    (Σ s : Fib t k, (Fin k.1 → X) × (RestP t s.1.1 → X)) ≃ (Fin k.1 → X) × Del t X k :=
  ⟨fun u => (u.2.1, ⟨u.1, u.2.2⟩), fun v => ⟨v.2.1, v.1, v.2.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- **A2d, antichain division**: p X ≅ p 0 + Σ_{k≥1} X^k × ◁ₖp X -/
noncomputable def division : (Σ s : Shape t, (Pos t s → X)) ≃
    {s : Shape t // IsEmpty (Pos t s)} ⊕ Σ k : {k : Nat // 0 < k}, (Fin k.1 → X) × Del t X k :=
  (divisionMin t X).trans <| Equiv.sumCongr (Equiv.refl _) <|
    (Equiv.sigmaCongrLeft (Equiv.sigmaFiberEquiv (kMin t))).symm.trans <|
    (Equiv.sigmaAssoc fun (k : {k : Nat // 0 < k}) (s : Fib t k) =>
      (MinP t s.1.1 → X) × (RestP t s.1.1 → X)).trans <|
    Equiv.sigmaCongrRight fun k =>
      (Equiv.sigmaCongrRight fun s => Equiv.prodCongr
        (Equiv.arrowCongr (Fintype.equivFinOfCardEq (congrArg Subtype.val s.2)) (Equiv.refl X))
        (Equiv.refl _)).trans (pullOut t X k)

/-! ### Chain rule -/

variable {α : Type} {β : α → Type} [DecidableEq α] [Fintype α] [∀ i, Fintype (β i)]
  {lp : α → α → Bool} {lq : ∀ i, β i → β i → Bool}

/-- **chain rule, pointwise**: a position of `p ∘ q` is minimal iff its block is minimal in `p`
and it is minimal in its block (blocks nonempty, `p` irreflexive) -/
theorem minB_lex (hp : ∀ i, lp i i = false) (hne : ∀ i, Nonempty (β i)) (i : α) (x : β i) :
    minB (lexR lp lq) ⟨i, x⟩ = (minB lp i && minB (lq i) x) := by
  apply Bool.eq_iff_iff.2
  simp only [minB, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun j => ?_, fun y => by have := h ⟨i, y⟩; rwa [lexR_same, hp, Bool.false_or] at this⟩
    by_cases e : j = i
    · subst e; exact hp j
    · obtain ⟨y⟩ := hne j; have := h ⟨j, y⟩; rwa [lexR_diff e] at this
  · rintro ⟨h₁, h₂⟩ ⟨j, y⟩
    by_cases e : j = i
    · subst e; rw [lexR_same, hp, h₂]; rfl
    · rw [lexR_diff e, h₁]

/-- **chain rule**: min(p∘q) = Σ_{e ∈ min p} min q_e -/
def minLex (hp : ∀ i, lp i i = false) (hne : ∀ i, Nonempty (β i)) :
    {u : Σ i, β i // minB (lexR lp lq) u = true} ≃ Σ e : {i // minB lp i = true}, {x // minB (lq e.1) x = true} where
  toFun u := ⟨⟨u.1.1, by have := u.2; rw [minB_lex hp hne, Bool.and_eq_true] at this; exact this.1⟩,
    ⟨u.1.2, by have := u.2; rw [minB_lex hp hne, Bool.and_eq_true] at this; exact this.2⟩⟩
  invFun v := ⟨⟨v.1.1, v.2.1⟩, by rw [minB_lex hp hne, v.1.2, v.2.2]; rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Hopfkin.Dissect
