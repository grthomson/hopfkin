-- P17: division and the toggling involution for an arbitrary finite order (`eq:rightdiv`,
-- toggling (`sec:division`)). A selector `ν` picks, at every down-closed finished set other than everything,
-- an enabled position: unfinished, with all its predecessors finished (`Selects`). One exists for
-- every finite strict order on a nonempty set (`selects_exists`). Toggling the selected position
-- between pending and active keeps the finished set and the selected position, and is an
-- involution without fixed points on the cells that are not all done (`toggleSel_toggleSel`,
-- `toggle`). The typed division
--   `divide : G lt B Z A ≃ ((A ⊕ Z) × DivQuot ν lt B Z A) ⊕ (α → B)`
-- is this involution made into an isomorphism of types. A cell that is not all done gives the
-- value at its selected position, in `A` if pending and in `Z` if active, together with the
-- other values of the cell in which that position is pending. The remainder holds a result at
-- every position. `G lt B Z A` is `F_P(A,Z,B)` (`ChainRule`).
-- Not shown here: naturality in `A, Z, B`, and the dual division `eq:leftdiv`.
import Hopfkin.Dissect.ChainRule
import Hopfkin.Dissect.SP
import Hopfkin.Dissect.RecursiveRun

namespace Hopfkin.Dissect

variable {α : Type} [DecidableEq α] {lt : α → α → Bool}

/-- the finished set of a labelling -/
def doneSet (c : α → Prog) (x : α) : Bool := decide (c x = .done)

omit [DecidableEq α] in
theorem doneSet_down {c : α → Prog} (hc : IsCell lt c) : DownClosed lt (doneSet c) :=
  fun x y hxy hy => decide_eq_true (hc x y hxy (by simp [of_decide_eq_true hy]))

/-- `ν` picks an enabled position at every down-closed finished set other than everything -/
def Selects (lt : α → α → Bool) (ν : (α → Bool) → α) : Prop :=
  ∀ D, DownClosed lt D → (∃ x, D x = false) → Enabled lt D (ν D)

omit [DecidableEq α] in
/-- Every finite strict order has a selector. -/
theorem selects_exists [Fintype α] [Nonempty α] (hs : IsStrict lt) : ∃ ν, Selects lt ν := by
  classical
  refine ⟨fun D => if h : ∃ x, D x = false then
      Classical.choose (OBif.exists_min_of_strict hs (fun x => D x = false) h)
    else Classical.arbitrary α, fun D _ h => ?_⟩
  simp only [dif_pos h]
  obtain ⟨h1, h2⟩ :=
    Classical.choose_spec (OBif.exists_min_of_strict hs (fun x => D x = false) h)
  exact ⟨h1, fun x hx => by simpa using h2 x hx⟩

/-- exchange pending and active, and keep done -/
def tog : Prog → Prog
  | .pending => .active
  | .active => .pending
  | .done => .done

theorem tog_tog {s : Prog} (h : s ≠ .done) : tog (tog s) = s := by
  cases s <;> simp_all [tog]

section Toggle
variable (ν : (α → Bool) → α)

/-- the selected position of a labelling: `ν` at its finished set -/
abbrev sel (c : α → Prog) : α := ν (doneSet c)

/-- toggle the selected position between pending and active -/
def toggleSel (c : α → Prog) : α → Prog := Function.update c (sel ν c) (tog (c (sel ν c)))

variable {ν}

theorem toggleSel_ne {c : α → Prog} {x : α} (h : x ≠ sel ν c) : toggleSel ν c x = c x :=
  Function.update_of_ne h _ _

theorem toggleSel_sel (c : α → Prog) : toggleSel ν c (sel ν c) = tog (c (sel ν c)) :=
  Function.update_self _ _ _

theorem doneSet_toggleSel {c : α → Prog} (h : c (sel ν c) ≠ .done) :
    doneSet (toggleSel ν c) = doneSet c := by
  funext x
  by_cases hx : x = sel ν c
  · rw [hx]
    unfold doneSet
    rw [toggleSel_sel]
    cases hc : c (sel ν c) <;> simp_all [tog]
  · unfold doneSet
    rw [toggleSel_ne hx]

/-- Toggling keeps the selected position. -/
theorem sel_toggleSel {c : α → Prog} (h : c (sel ν c) ≠ .done) :
    sel ν (toggleSel ν c) = sel ν c := by
  show ν (doneSet (toggleSel ν c)) = ν (doneSet c)
  rw [doneSet_toggleSel h]

/-- toggling (`sec:division`): toggling is an involution. -/
theorem toggleSel_toggleSel {c : α → Prog} (h : c (sel ν c) ≠ .done) :
    toggleSel ν (toggleSel ν c) = c := by
  have hs := sel_toggleSel h
  funext x
  by_cases hx : x = sel ν c
  · have h2 := toggleSel_sel (ν := ν) (toggleSel ν c)
    rw [hs, toggleSel_sel, tog_tog h] at h2
    rw [hx, h2]
  · rw [toggleSel_ne (by rw [hs]; exact hx), toggleSel_ne hx]

/-- toggling (`sec:division`): toggling has no fixed points, since it changes the selected position. -/
theorem toggleSel_sel_ne {c : α → Prog} (h : c (sel ν c) ≠ .done) :
    toggleSel ν c (sel ν c) ≠ c (sel ν c) := by
  rw [toggleSel_sel]
  cases hc : c (sel ν c) <;> simp_all [tog]

/-- The selected position of a cell that is not all done is enabled. -/
theorem sel_enabled (hν : Selects lt ν) {c : α → Prog} (hc : IsCell lt c)
    (hnd : ¬ ∀ x, c x = .done) :
    c (sel ν c) ≠ .done ∧ ∀ y, lt y (sel ν c) = true → c y = .done := by
  obtain ⟨x, hx⟩ := not_forall.mp hnd
  obtain ⟨h1, h2⟩ := hν (doneSet c) (doneSet_down hc) ⟨x, decide_eq_false hx⟩
  exact ⟨of_decide_eq_false h1, fun y hy => of_decide_eq_true (h2 y hy)⟩

/-- toggling (`sec:division`): toggling stays among the cells. -/
theorem isCell_toggleSel (hν : Selects lt ν) {c : α → Prog} (hc : IsCell lt c)
    (hnd : ¬ ∀ x, c x = .done) : IsCell lt (toggleSel ν c) := by
  obtain ⟨he, hpred⟩ := sel_enabled hν hc hnd
  intro x y hxy hy
  by_cases hye : y = sel ν c
  · have hxe : x ≠ sel ν c := by
      intro hxe
      rw [hxe, hye] at hxy
      exact he (hpred _ hxy)
    rw [toggleSel_ne hxe]
    rw [hye] at hxy
    exact hpred x hxy
  · rw [toggleSel_ne hye] at hy
    have hcx := hc x y hxy hy
    have hxe : x ≠ sel ν c := by
      intro hxe
      rw [hxe] at hcx
      exact he hcx
    rw [toggleSel_ne hxe]
    exact hcx

end Toggle

section Types

/-- cells that are not all done, with the selected position pending -/
def CellP (ν : (α → Bool) → α) (lt : α → α → Bool) : Type :=
  {c : Cell lt // (¬ ∀ x, c.1 x = .done) ∧ c.1 (sel ν c.1) = .pending}

/-- cells that are not all done, with the selected position active -/
def CellA (ν : (α → Bool) → α) (lt : α → α → Bool) : Type :=
  {c : Cell lt // (¬ ∀ x, c.1 x = .done) ∧ c.1 (sel ν c.1) = .active}

/-- the values at the positions other than the selected one -/
abbrev Rest (ν : (α → Bool) → α) (lt : α → α → Bool) (B Z A : Type) (c : Cell lt) : Type :=
  ∀ x : {x // x ≠ sel ν c.1}, Pay B Z A (c.1 x.1)

/-- the quotient of the division: a cell whose selected position is pending, with the values at
the other positions -/
abbrev DivQuot (ν : (α → Bool) → α) (lt : α → α → Bool) (B Z A : Type) : Type :=
  Σ c : CellP ν lt, Rest ν lt B Z A c.1

variable {ν : (α → Bool) → α} (B Z A : Type)

/-- toggling (`sec:division`) on cells: toggling exchanges a pending and an active selected position. -/
def toggle (hν : Selects lt ν) : CellP ν lt ≃ CellA ν lt where
  toFun c := ⟨⟨toggleSel ν c.1.1, isCell_toggleSel hν c.1.2 c.2.1⟩, by
    have hne : c.1.1 (sel ν c.1.1) ≠ .done := by rw [c.2.2]; simp
    refine ⟨fun hall => ?_, ?_⟩
    · have h : toggleSel ν c.1.1 (sel ν c.1.1) = .done := hall (sel ν c.1.1)
      rw [toggleSel_sel, c.2.2] at h
      simp [tog] at h
    · show toggleSel ν c.1.1 (sel ν (toggleSel ν c.1.1)) = .active
      rw [sel_toggleSel hne, toggleSel_sel, c.2.2]
      rfl⟩
  invFun c := ⟨⟨toggleSel ν c.1.1, isCell_toggleSel hν c.1.2 c.2.1⟩, by
    have hne : c.1.1 (sel ν c.1.1) ≠ .done := by rw [c.2.2]; simp
    refine ⟨fun hall => ?_, ?_⟩
    · have h : toggleSel ν c.1.1 (sel ν c.1.1) = .done := hall (sel ν c.1.1)
      rw [toggleSel_sel, c.2.2] at h
      simp [tog] at h
    · show toggleSel ν c.1.1 (sel ν (toggleSel ν c.1.1)) = .pending
      rw [sel_toggleSel hne, toggleSel_sel, c.2.2]
      rfl⟩
  left_inv c := Subtype.ext (Subtype.ext (toggleSel_toggleSel (by rw [c.2.2]; simp)))
  right_inv c := Subtype.ext (Subtype.ext (toggleSel_toggleSel (by rw [c.2.2]; simp)))

/-- Toggling keeps the selected position and the values at the other positions. -/
def restToggle (hν : Selects lt ν) (c : CellP ν lt) :
    Rest ν lt B Z A (toggle hν c).1 ≃ Rest ν lt B Z A c.1 :=
  have hne : c.1.1 (sel ν c.1.1) ≠ .done := by rw [c.2.2]; simp
  Equiv.piCongr
    (Equiv.subtypeEquivRight fun x => by
      show x ≠ sel ν (toggleSel ν c.1.1) ↔ x ≠ sel ν c.1.1
      rw [sel_toggleSel hne])
    fun x => Equiv.cast (congrArg (Pay B Z A) (toggleSel_ne (by
      have hx : x.1 ≠ sel ν (toggleSel ν c.1.1) := x.2
      rwa [sel_toggleSel hne] at hx)))

/-- not all done splits by the status of the selected position -/
def ndSplit (hν : Selects lt ν) :
    CellP ν lt ⊕ CellA ν lt ≃ {c : Cell lt // ¬ ∀ x, c.1 x = .done} where
  toFun := Sum.elim (fun c => ⟨c.1, c.2.1⟩) (fun c => ⟨c.1, c.2.1⟩)
  invFun c := if h : c.1.1 (sel ν c.1.1) = .pending then .inl ⟨c.1, c.2, h⟩
    else .inr ⟨c.1, c.2, by
      have hne := (sel_enabled hν c.1.2 c.2).1
      cases hs : c.1.1 (sel ν c.1.1) <;> simp_all⟩
  left_inv s := by rcases s with c | c <;> simp [c.2.2]
  right_inv c := by by_cases h : c.1.1 (sel ν c.1.1) = .pending <;> simp [h]

/-- the cells that are all done carry a result at every position -/
def donePart :
    (Σ c : {c : Cell lt // ∀ x, c.1 x = .done}, ∀ x, Pay B Z A (c.1.1 x)) ≃ (α → B) where
  toFun s x := cast (congrArg (Pay B Z A) (s.1.2 x)) (s.2 x)
  invFun b := ⟨⟨⟨fun _ => .done, fun _ _ _ _ => rfl⟩, fun _ => rfl⟩, b⟩
  left_inv s := by
    rcases s with ⟨⟨⟨c, hc⟩, hd⟩, p⟩
    have : c = fun _ => .done := funext hd
    subst this
    rfl
  right_inv _ := rfl

/-- a factor that does not depend on the base point -/
def sigmaProdLeft {X C : Type} (R : X → Type) : (Σ a, C × R a) ≃ C × Σ a, R a where
  toFun s := (s.2.1, ⟨s.1, s.2.2⟩)
  invFun s := ⟨s.2.1, (s.1, s.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- the cells that are not all done: extract the value at the selected position -/
def ndPart (hν : Selects lt ν) :
    (Σ c : {c : Cell lt // ¬ ∀ x, c.1 x = .done}, ∀ x, Pay B Z A (c.1.1 x)) ≃
      (A ⊕ Z) × DivQuot ν lt B Z A :=
  (Equiv.sigmaCongrRight fun c : {c : Cell lt // ¬ ∀ x, c.1 x = .done} =>
      Equiv.piSplitAt (sel ν c.1.1) fun x => Pay B Z A (c.1.1 x)).trans <|
  ((Equiv.sigmaCongrLeft (β := fun c : {c : Cell lt // ¬ ∀ x, c.1 x = .done} =>
      Pay B Z A (c.1.1 (sel ν c.1.1)) × Rest ν lt B Z A c.1) (ndSplit hν)).symm).trans <|
  (sigmaSumBase _).trans <|
  (Equiv.sumCongr
    (Equiv.sigmaCongrRight fun c : CellP ν lt =>
      Equiv.prodCongr (Equiv.cast (congrArg (Pay B Z A) c.2.2)) (Equiv.refl _))
    ((Equiv.sigmaCongrRight fun c : CellA ν lt =>
      Equiv.prodCongr (Equiv.cast (congrArg (Pay B Z A) c.2.2)) (Equiv.refl _)).trans <|
      ((Equiv.sigmaCongrLeft (β := fun c : CellA ν lt => Z × Rest ν lt B Z A c.1)
        (toggle hν)).symm).trans <|
      Equiv.sigmaCongrRight fun c : CellP ν lt =>
        Equiv.prodCongr (Equiv.refl Z) (restToggle B Z A hν c))).trans <|
  (Equiv.sumCongr (sigmaProdLeft _) (sigmaProdLeft _)).trans <|
  (Equiv.sumProdDistrib _ _ _).symm

variable [Fintype α]

/-- **Division** (`eq:rightdiv`): `F_P(A,Z,B) ≅ ((A ⊔ Z) × Quot_ν) ⊔ B^{E_P}`. -/
def divide (hν : Selects lt ν) : G lt B Z A ≃ ((A ⊕ Z) × DivQuot ν lt B Z A) ⊕ (α → B) :=
  ((Equiv.sigmaCongrLeft (β := fun c : Cell lt => ∀ x, Pay B Z A (c.1 x))
      (Equiv.sumCompl fun c : Cell lt => ∀ x, c.1 x = .done)).symm).trans <|
  (sigmaSumBase _).trans <|
  (Equiv.sumCongr (donePart B Z A) (ndPart B Z A hν)).trans (Equiv.sumComm _ _)

end Types

end Hopfkin.Dissect
