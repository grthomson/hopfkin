-- P17 revision, the state space as a Birkhoff transform. The split order P̂ on `α × Bool` has
-- `(x, false) = x⁻` (start) and `(x, true) = x⁺` (termination), with x⁻ < x⁺ and, for x < y,
-- every endpoint of x below every endpoint of y; it is P ∘ (C₂)ₑ.
--   * `cellBirkhoff`: cells of P ≃ down-closed sets of P̂ (`Config (splitR lt)`), by
--     s ↦ {x⁻ : s x ≠ pending} ∪ {x⁺ : s x = done};
--   * `rankLe_iff`: the pointwise order on statuses is inclusion of the down-sets;
--   * `cover_iff_step`: the covers of the cells in the pointwise order are the machine steps.
import Hopfkin.Dissect.Machine
import Hopfkin.Dissect.Poset

namespace Hopfkin.Dissect

open Function

variable {α : Type} [DecidableEq α] {lt : α → α → Bool}

/-- the split order P̂: `(x,false)` is x⁻, `(x,true)` is x⁺ -/
def splitR (lt : α → α → Bool) (u v : α × Bool) : Bool :=
  lt u.1 v.1 || (decide (u.1 = v.1) && !u.2 && v.2)

theorem isStrict_splitR (hs : IsStrict lt) : IsStrict (splitR lt) := by
  refine ⟨fun ⟨x, b⟩ => by cases b <;> simp [splitR, hs.1 x], ?_⟩
  rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ h₁ h₂
  simp only [splitR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h₁ h₂ ⊢
  rcases h₁ with h₁ | ⟨⟨rfl, -⟩, rfl⟩ <;> rcases h₂ with h₂ | ⟨⟨rfl, h⟩, rfl⟩
  · exact Or.inl (hs.2 _ _ _ h₁ h₂)
  · exact Or.inl h₁
  · exact Or.inl h₂
  · cases h

/-- the down-set of P̂ of a status map -/
def toSplit (c : α → Prog) (u : α × Bool) : Bool :=
  if u.2 then decide (c u.1 = .done) else decide (c u.1 ≠ .pending)

/-- the status map of a set of endpoints -/
def ofSplit (D : α × Bool → Bool) (x : α) : Prog :=
  if D (x, true) then .done else if D (x, false) then .active else .pending

theorem toSplit_down {c : α → Prog} (hc : IsCell lt c) : DownClosed (splitR lt) (toSplit c) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h hy
  simp only [splitR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  have hy' : c y ≠ .pending := by
    cases b <;> simp [toSplit] at hy <;> simp [hy]
  rcases h with h | ⟨⟨rfl, rfl⟩, rfl⟩
  · have := hc x y h hy'; cases a <;> simp [toSplit, this]
  · simp [toSplit] at hy ⊢; simp [hy]

theorem ofSplit_cell {D : α × Bool → Bool} (hD : DownClosed (splitR lt) D) :
    IsCell lt (ofSplit D) := by
  intro x y h hy
  have hy0 : D (y, false) = true := by
    by_cases h1 : D (y, true) = true
    · exact hD (y, false) (y, true) (by simp [splitR]) h1
    · by_contra h0; simp [ofSplit, h1, h0] at hy
  have : D (x, true) = true := hD (x, true) (y, false) (by simp [splitR, h]) hy0
  simp [ofSplit, this]

/-- **states are down-sets of the split order** -/
def cellBirkhoff (lt : α → α → Bool) : Cell lt ≃ Config (splitR lt) where
  toFun c := ⟨toSplit c.1, toSplit_down c.2⟩
  invFun D := ⟨ofSplit D.1, ofSplit_cell D.2⟩
  left_inv c := by
    apply Subtype.ext; funext x
    simp only [ofSplit, toSplit]
    cases c.1 x <;> simp
  right_inv D := by
    apply Subtype.ext; funext ⟨x, b⟩
    have hx : D.1 (x, true) = true → D.1 (x, false) = true :=
      D.2 (x, false) (x, true) (by simp [splitR])
    cases b <;> cases h1 : D.1 (x, true) <;> cases h0 : D.1 (x, false) <;>
      simp_all [ofSplit, toSplit]

/-- the pointwise order on statuses -/
def RankLe (c c' : α → Prog) : Prop := ∀ x, (c x).rank ≤ (c' x).rank

omit [DecidableEq α] in
/-- the pointwise order is inclusion of down-sets of P̂ -/
theorem rankLe_iff (c c' : α → Prog) :
    RankLe c c' ↔ ∀ u, toSplit c u = true → toSplit c' u = true := by
  constructor
  · rintro h ⟨x, b⟩ hu
    have := h x
    cases b <;> cases hc : c x <;> cases hc' : c' x <;> simp_all [toSplit, Prog.rank]
  · intro h x
    have h0 := h (x, false); have h1 := h (x, true)
    cases hc : c x <;> cases hc' : c' x <;> simp_all [toSplit, Prog.rank]

/-- `c'` covers `c` among the cells, in the pointwise order -/
def CellCover (lt : α → α → Bool) (c c' : α → Prog) : Prop :=
  IsCell lt c' ∧ RankLe c c' ∧ c ≠ c' ∧
    ∀ d, IsCell lt d → RankLe c d → RankLe d c' → d = c ∨ d = c'

theorem Prog.rank_inj {a b : Prog} (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b <;> simp_all [Prog.rank]

theorem mstep_ne {H : α → Bool} {c c' : α → Prog} (h : MStep lt H c c') : c ≠ c' := by
  cases h with
  | start x hx _ _ => intro e; have := congrFun e x; rw [update_self, hx] at this; cases this
  | finish x hx => intro e; have := congrFun e x; rw [update_self, hx] at this; cases this

/-- a cell between `c` and a one-coordinate change of `c` is one of the two -/
theorem between_update {c d : α → Prog} {x : α} {v : Prog} (hv : (c x).rank + 1 = v.rank)
    (h₁ : RankLe c d) (h₂ : RankLe d (update c x v)) : d = c ∨ d = update c x v := by
  have off : ∀ y, y ≠ x → d y = c y := fun y hy => by
    have a := h₁ y; have b := h₂ y; rw [update_of_ne hy] at b
    exact Prog.rank_inj (le_antisymm b a)
  have a := h₁ x; have b := h₂ x; rw [update_self] at b
  rcases Nat.lt_or_ge (c x).rank (d x).rank with hlt | hge
  · right; funext y
    by_cases hy : y = x
    · subst hy; rw [update_self]; exact Prog.rank_inj (by omega)
    · rw [update_of_ne hy]; exact off y hy
  · left; funext y
    by_cases hy : y = x
    · subst hy; exact Prog.rank_inj (le_antisymm hge a)
    · exact off y hy

variable [Fintype α]

/-- **the covers of the state lattice are the machine steps** -/
theorem cover_iff_step (hs : IsStrict lt) {c c' : α → Prog} (hc : IsCell lt c) :
    CellCover lt c c' ↔ MStep lt (fun _ => false) c c' := by
  constructor
  · rintro ⟨hc', hle, hne, hmid⟩
    have hR : Reach lt (fun _ => false) c c' :=
      reach_complete hs hc hc' fun x => ⟨hle x, fun _ _ => rfl⟩
    rcases Relation.ReflTransGen.cases_head hR with h | ⟨c₁, hs₁, hr₁⟩
    · exact absurd h hne
    · obtain ⟨hc₁, ha₁⟩ := step_sound hs₁ hc
      have ha₂ := (reach_sound hr₁ hc₁).2
      rcases hmid c₁ hc₁ (fun x => (ha₁ x).1) (fun x => (ha₂ x).1) with e | e
      · exact absurd e.symm (mstep_ne hs₁)
      · exact e ▸ hs₁
  · intro h
    obtain ⟨hc', ha⟩ := step_sound h hc
    refine ⟨hc', fun x => (ha x).1, mstep_ne h, fun d _ h₁ h₂ => ?_⟩
    cases h with
    | start x hx _ _ => exact between_update (by rw [hx]; rfl) h₁ h₂
    | finish x hx => exact between_update (by rw [hx]; rfl) h₁ h₂

end Hopfkin.Dissect
