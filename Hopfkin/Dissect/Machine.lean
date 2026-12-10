-- P17, A4: the machine on cells. A step starts an enabled pending position (pending → active) or
-- terminates an active one (active → done, a face map); hole positions `H` are frozen (never
-- started). For a finite strict order: `c'` is reachable from a cell `c` iff it is a cell, ahead
-- of `c` pointwise, and starts no hole. Corollaries: reachable from all-pending = cells (configs
-- when nothing is active) whose started set avoids the holes' up-closure; after filling (no
-- frozen holes) every cell reaches the completed state.
import Hopfkin.Dissect.Cell
import Hopfkin.Dissect.Subst
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

namespace Hopfkin.Dissect

open Finset Function

variable {α : Type} [DecidableEq α] {lt : α → α → Bool}

/-- pending < active < done -/
def Prog.rank : Prog → ℕ
  | .pending => 0
  | .active => 1
  | .done => 2

/-- one machine step with the holes `H` frozen -/
inductive MStep (lt : α → α → Bool) (H : α → Bool) : (α → Prog) → (α → Prog) → Prop
  | start (c : α → Prog) (x : α) : c x = .pending → H x = false →
      (∀ y, lt y x = true → c y = .done) → MStep lt H c (update c x .active)
  | finish (c : α → Prog) (x : α) : c x = .active → MStep lt H c (update c x .done)

abbrev Reach (lt : α → α → Bool) (H : α → Bool) := Relation.ReflTransGen (MStep lt H)

/-- `c'` is pointwise ahead of `c` and starts no hole -/
def Ahead (H : α → Bool) (c c' : α → Prog) : Prop :=
  ∀ x, (c x).rank ≤ (c' x).rank ∧ (c x = .pending → c' x ≠ .pending → H x = false)

theorem isCell_start {c : α → Prog} {x : α} (hc : IsCell lt c) (hx : c x = .pending)
    (hb : ∀ y, lt y x = true → c y = .done) : IsCell lt (update c x .active) := by
  intro a b hab hb'
  by_cases hbx : b = x
  · subst hbx
    have hab' : a ≠ b := by rintro rfl; rw [hb a hab] at hx; cases hx
    rw [update_of_ne hab']; exact hb a hab
  · rw [update_of_ne hbx] at hb'
    have h := hc a b hab hb'
    have hax : a ≠ x := by rintro rfl; rw [h] at hx; cases hx
    rw [update_of_ne hax]; exact h

theorem isCell_finish {c : α → Prog} {x : α} (hc : IsCell lt c) (hx : c x = .active) :
    IsCell lt (update c x .done) := by
  intro a b hab hb'
  by_cases hax : a = x
  · subst hax; exact update_self _ _ _
  · rw [update_of_ne hax]
    by_cases hbx : b = x
    · subst hbx; exact hc a b hab (by rw [hx]; decide)
    · rw [update_of_ne hbx] at hb'; exact hc a b hab hb'

omit [DecidableEq α] in
theorem Ahead.refl (H : α → Bool) (c : α → Prog) : Ahead H c c :=
  fun _ => ⟨le_rfl, fun h h' => absurd h h'⟩

omit [DecidableEq α] in
theorem Ahead.trans {H : α → Bool} {c c' c'' : α → Prog} (h₁ : Ahead H c c')
    (h₂ : Ahead H c' c'') : Ahead H c c'' := fun x =>
  ⟨(h₁ x).1.trans (h₂ x).1, fun hp hp'' => by
    by_cases h : c' x = .pending
    · exact (h₂ x).2 h hp''
    · exact (h₁ x).2 hp h⟩

theorem step_sound {H : α → Bool} {c c' : α → Prog} (hs : MStep lt H c c') (hc : IsCell lt c) :
    IsCell lt c' ∧ Ahead H c c' := by
  cases hs with
  | start x hx hH hb =>
    refine ⟨isCell_start hc hx hb, fun y => ?_⟩
    by_cases hy : y = x
    · subst hy; rw [hx, update_self]; exact ⟨by decide, fun _ _ => hH⟩
    · rw [update_of_ne hy]; exact ⟨le_rfl, fun h h' => absurd h h'⟩
  | finish x hx =>
    refine ⟨isCell_finish hc hx, fun y => ?_⟩
    by_cases hy : y = x
    · subst hy; rw [hx, update_self]; exact ⟨by decide, fun h => by cases h⟩
    · rw [update_of_ne hy]; exact ⟨le_rfl, fun h h' => absurd h h'⟩

/-- soundness: runs stay cells, move forward, and start no hole -/
theorem reach_sound {H : α → Bool} {c c' : α → Prog} (h : Reach lt H c c') (hc : IsCell lt c) :
    IsCell lt c' ∧ Ahead H c c' := by
  induction h with
  | refl => exact ⟨hc, Ahead.refl _ _⟩
  | tail _ hs ih =>
    have := step_sound hs ih.1
    exact ⟨this.1, ih.2.trans this.2⟩

variable [Fintype α]

private theorem measure_lt {c c₁ c' : α → Prog} (x : α) (h₁ : ∀ y, y ≠ x → c₁ y = c y)
    (hx : (c' x).rank - (c₁ x).rank < (c' x).rank - (c x).rank) :
    ∑ y, ((c' y).rank - (c₁ y).rank) < ∑ y, ((c' y).rank - (c y).rank) :=
  Finset.sum_lt_sum (fun y _ => by
    by_cases hy : y = x
    · subst hy; exact hx.le
    · rw [h₁ y hy]) ⟨x, mem_univ _, hx⟩

/-- completeness: a cell ahead of a cell, starting no hole, is reachable -/
theorem reach_complete (hs : IsStrict lt) {H : α → Bool} {c c' : α → Prog} (hc : IsCell lt c)
    (hc' : IsCell lt c') (ha : Ahead H c c') : Reach lt H c c' := by
  induction hm : ∑ y, ((c' y).rank - (c y).rank) using Nat.strong_induction_on generalizing c with
  | _ n ih =>
  by_cases hA : ∃ x, c x = .active ∧ c' x = .done
  · obtain ⟨x, hx, hx'⟩ := hA
    have hst : MStep lt H c (update c x .done) := .finish c x hx
    have ha₁ : Ahead H (update c x .done) c' := fun y => by
      by_cases hy : y = x
      · subst hy; rw [update_self, hx']; exact ⟨le_rfl, fun h => by cases h⟩
      · rw [update_of_ne hy]; exact ha y
    refine .head hst (ih _ ?_ (step_sound hst hc).1 ha₁ rfl)
    rw [← hm]
    exact measure_lt x (fun y hy => update_of_ne hy _ _) (by simp [update_self, hx, hx', Prog.rank])
  by_cases hE : ∀ x, c x = c' x
  · obtain rfl : c = c' := funext hE; exact .refl
  push_neg at hE
  obtain ⟨x, hxS, hmin⟩ := (univ.filter fun y => c y ≠ c' y).exists_min_image
    (fun y => (univ.filter fun z => lt z y = true).card) (by obtain ⟨x, hx⟩ := hE; exact ⟨x, by simp [hx]⟩)
  simp only [mem_filter, mem_univ, true_and] at hxS hmin
  have hpx : c x = .pending ∧ c' x ≠ .pending := by
    have hr := (ha x).1
    cases h : c x <;> cases h' : c' x <;> simp_all [Prog.rank]
  have hb : ∀ y, lt y x = true → c y = .done := by
    intro y hy
    have h'y : c' y = .done := hc' y x hy hpx.2
    by_contra hcy
    have hle := hmin y (by rw [h'y]; exact hcy)
    have hsub : (univ.filter fun z => lt z y = true) ⊂ (univ.filter fun z => lt z x = true) := by
      refine (Finset.ssubset_iff_of_subset fun z => ?_).2 ⟨y, by simp [hy], by simp [hs.1 y]⟩
      simp only [mem_filter, mem_univ, true_and]
      exact fun hz => hs.2 z y x hz hy
    exact absurd (Finset.card_lt_card hsub) (not_lt.2 hle)
  have hst : MStep lt H c (update c x .active) := .start c x hpx.1 ((ha x).2 hpx.1 hpx.2) hb
  have hr : 1 ≤ (c' x).rank := by
    cases h : c' x
    · decide
    · decide
    · exact absurd h hpx.2
  have ha₁ : Ahead H (update c x .active) c' := fun y => by
    by_cases hy : y = x
    · subst hy; rw [update_self]; exact ⟨hr, fun h => by cases h⟩
    · rw [update_of_ne hy]; exact ha y
  refine .head hst (ih _ ?_ (step_sound hst hc).1 ha₁ rfl)
  rw [← hm]
  refine measure_lt x (fun y hy => update_of_ne hy _ _) ?_
  rw [update_self, hpx.1]
  show (c' x).rank - 1 < (c' x).rank - 0
  omega

/-! ### Corollaries -/

def allPending : α → Prog := fun _ => .pending
def allDone : α → Prog := fun _ => .done

/-- the started set avoids the holes' up-closure -/
def Avoids (lt : α → α → Bool) (H : α → Bool) (c : α → Prog) : Prop :=
  ∀ x h, H h = true → c x ≠ .pending → h ≠ x ∧ lt h x = false

omit [DecidableEq α] [Fintype α] in
theorem isCell_allPending : IsCell lt (allPending (α := α)) := fun _ _ _ h => absurd rfl h

/-- **A4.** With the holes frozen, the states reachable from all-pending are exactly the cells
whose started set avoids the holes' up-closure -/
theorem reach_iff (hs : IsStrict lt) {H : α → Bool} {c : α → Prog} :
    Reach lt H allPending c ↔ IsCell lt c ∧ Avoids lt H c := by
  constructor
  · intro h
    obtain ⟨hc, ha⟩ := reach_sound h isCell_allPending
    have hH : ∀ x, c x ≠ .pending → H x = false := fun x hx => (ha x).2 rfl hx
    refine ⟨hc, fun x k hk hx => ⟨fun hkx => ?_, ?_⟩⟩
    · subst hkx; rw [hH k hx] at hk; cases hk
    · cases hkx : lt k x
      · rfl
      · have := hc k x hkx hx
        rw [hH k (by rw [this]; decide)] at hk; cases hk
  · rintro ⟨hc, hav⟩
    refine reach_complete hs isCell_allPending hc fun x => ⟨Nat.zero_le _, fun _ hx => ?_⟩
    cases hk : H x
    · rfl
    · exact absurd rfl (hav x x hk hx).1

/-- without holes: reachable = cells -/
theorem reach_iff_cell (hs : IsStrict lt) {c : α → Prog} :
    Reach lt (fun _ => false) allPending c ↔ IsCell lt c :=
  (reach_iff hs).trans ⟨And.left, fun h => ⟨h, fun _ _ hk => by cases hk⟩⟩

omit [DecidableEq α] [Fintype α] in
theorem isCell_statB_iff {D : α → Bool} : IsCell lt (statB D) ↔ DownClosed lt D := by
  constructor
  · intro h x y hxy hy
    have := h x y hxy (by simp [statB, hy])
    cases hD : D x <;> simp_all [statB]
  · intro h x y hxy hy
    cases hDy : D y
    · simp [statB, hDy] at hy
    · simp [statB, h x y hxy hDy]

omit [DecidableEq α] [Fintype α] in
theorem avoids_statB_iff {H : α → Bool} {D : α → Bool} (hD : DownClosed lt D) :
    Avoids lt H (statB D) ↔ ∀ h, H h = true → D h = false := by
  constructor
  · intro hav k hk
    cases hDk : D k
    · rfl
    · exact absurd rfl (hav k k hk (by simp [statB, hDk])).1
  · intro hH x k hk hx
    have hDx : D x = true := by cases h : D x <;> simp_all [statB]
    refine ⟨fun hkx => (by subst hkx; rw [hH k hk] at hDx; cases hDx), ?_⟩
    cases hkx : lt k x
    · rfl
    · have := hH k hk; rw [hD k x hkx hDx] at this; cases this

/-- **A4 on splits.** With the holes frozen, the reachable configurations (nothing active) are
exactly the down-closed sets in which no hole is done (equivalently: avoiding the holes'
up-closure); with no holes, all of `Config` -/
theorem reach_config (hs : IsStrict lt) {H : α → Bool} {D : α → Bool} :
    Reach lt H allPending (statB D) ↔ DownClosed lt D ∧ ∀ h, H h = true → D h = false := by
  rw [reach_iff hs, isCell_statB_iff]
  exact ⟨fun h => ⟨h.1, (avoids_statB_iff h.1).1 h.2⟩, fun h => ⟨h.1, (avoids_statB_iff h.1).2 h.2⟩⟩

omit [DecidableEq α] [Fintype α] in
theorem isCell_allDone : IsCell lt (allDone (α := α)) := fun _ _ _ _ => rfl

/-- **A4, after filling.** Unfreezing the holes, every reachable state reaches completion -/
theorem fill_complete (hs : IsStrict lt) {H : α → Bool} {c : α → Prog}
    (h : Reach lt H allPending c) : Reach lt (fun _ => false) c allDone :=
  reach_complete hs (reach_sound h isCell_allPending).1 isCell_allDone fun x =>
    ⟨by cases c x <;> simp [allDone, Prog.rank], fun _ _ => rfl⟩

end Hopfkin.Dissect
