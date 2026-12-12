/-
P17 Δ12 A1–A3, A5: order changes on keyed events (migration and growth).
Events are keyed, so an order change either keeps the event type or embeds it (added events start
pending). A change of the order to `lt'` is admissible at a state `c` iff `c` is a cell of `lt'`
(`Admissible`).
* A1 `cell_subset_iff`: on the same events, every cell of `lt` is a cell of `lt'` iff `lt' ⊆ lt`
  (safe for all executions = only dependencies removed). `cell_subset_add_iff`: with added events
  (pending), iff `lt'` adds no dependency among old events and puts no old event above a new one.
* A2 `admissible_iff_reach`: admissible at `c` iff `c` is reachable from all-pending in `lt'`.
* A3 `cellGrow`: Cell(grow S P) ≃ Cell P ⊕ {done, active} × {cells of P with ↓S done}
  (hunt G1; the active-free part is `configGrow`). For strict P the last factor is Cell(P∖↓S); that
  identification is not stated here. `grow_admissible`: every cell of P, with the new
  event pending, is a cell of grow S P, so every growth step, in particular every discovery, is
  admissible where it happens. `discovery_enabled`: at a discovery the new event can start at once.
* A5 `admissible_par`: admissibility for `lp ∥ lq` is checked per component.
  `admissible_checkpoint`: at a checkpoint D a change is admissible iff it makes no pending event a
  predecessor of a done event; the orders inside D and inside Dᶜ are unconstrained.
  `migrate_term` only packages this: D stays down-closed in P′, and under the extra hypothesis that
  P′ agrees with P on D the done part is unchanged. The statement about the coproduct term (via
  `keyed_split`: the split at D becomes P|D ⊗ P′|Dᶜ) is not mechanised.
-/
import Hopfkin.Dissect.Machine
import Hopfkin.Dissect.Growth

namespace Hopfkin.Dissect

open Function

variable {α β : Type}

/-- a change to the order `lt'` is admissible at the state `c` -/
def Admissible (lt' : α → α → Bool) (c : α → Prog) : Prop := IsCell lt' c

/-! ### A1 -/

/-- the cell with `y` active and exactly its strict predecessors done -/
def upTo [DecidableEq α] (lt : α → α → Bool) (y z : α) : Prog :=
  if z = y then .active else if lt z y then .done else .pending

theorem isCell_upTo [DecidableEq α] {lt : α → α → Bool} (hs : IsStrict lt) (y : α) :
    IsCell lt (upTo lt y) := by
  intro a b hab hb
  unfold upTo at hb ⊢
  by_cases hby : b = y
  · subst hby
    have : a ≠ b := fun e => by subst e; rw [hs.1] at hab; cases hab
    simp [this, hab]
  · by_cases hb' : lt b y = true
    · have hay := hs.2 _ _ _ hab hb'
      have : a ≠ y := fun e => by subst e; have := hs.2 _ _ _ hab hb'; rw [hs.1] at this; cases this
      simp [this, hay]
    · simp [hby, hb'] at hb

/-- **A1, same events**: safe for all executions iff only dependencies are removed -/
theorem cell_subset_iff [DecidableEq α] {lt lt' : α → α → Bool} (hs : IsStrict lt)
    (hirr' : ∀ x, lt' x x = false) :
    (∀ c, IsCell lt c → IsCell lt' c) ↔ ∀ x y, lt' x y = true → lt x y = true := by
  constructor
  · intro h x y hxy
    have hc := h _ (isCell_upTo hs y) x y hxy (by simp [upTo])
    have hne : x ≠ y := fun e => by subst e; rw [hirr'] at hxy; cases hxy
    by_contra hn
    simp [upTo, hne, hn] at hc
  · intro h c hc x y hxy hy
    exact hc x y (h x y hxy) hy

/-- **A1, added events**: every cell of `lt`, new events pending, is a cell of `lt'` iff `lt'` adds
no dependency among old events and no old event lies above a new one -/
theorem cell_subset_add_iff [DecidableEq α] {lt : α → α → Bool} {lt' : α ⊕ β → α ⊕ β → Bool}
    (hs : IsStrict lt) (hirr' : ∀ x, lt' (.inl x) (.inl x) = false) :
    (∀ c, IsCell lt c → IsCell lt' (Sum.elim c fun _ => .pending)) ↔
      (∀ x y, lt' (.inl x) (.inl y) = true → lt x y = true) ∧ ∀ b a, lt' (.inr b) (.inl a) = false := by
  constructor
  · intro h
    refine ⟨fun x y hxy => ?_, fun b a => ?_⟩
    · have hc := h _ (isCell_upTo hs y) (.inl x) (.inl y) hxy (by simp [upTo])
      have hne : x ≠ y := fun e => by subst e; rw [hirr'] at hxy; cases hxy
      by_contra hn
      simp [upTo, hne, hn] at hc
    · cases hba : lt' (.inr b) (.inl a)
      · rfl
      · have hc := h _ (isCell_upTo hs a) (.inr b) (.inl a) hba (by simp [upTo])
        simp at hc
  · rintro ⟨h1, h2⟩ c hc u v huv hv
    rcases u with x | b <;> rcases v with y | a
    · exact hc x y (h1 x y huv) hv
    · simp at hv
    · rw [h2] at huv; cases huv
    · simp at hv

/-! ### A2 -/

/-- **A2**: admissible at `c` iff `c` is reachable from all-pending in the new order -/
theorem admissible_iff_reach [Fintype α] [DecidableEq α] {lt' : α → α → Bool} (hs' : IsStrict lt')
    {c : α → Prog} : Admissible lt' c ↔ Reach lt' (fun _ => false) allPending c :=
  (reach_iff_cell hs').symm

/-! ### A3 growth -/

section Grow
variable [Fintype α] {lt : α → α → Bool} {S : α → Bool}

/-- **A3 (hunt G1)**: the cell growth law -/
def cellGrow : Cell (growR lt S) ≃
    Cell lt ⊕ ({p : Prog // p ≠ .pending} × {c : Cell lt // ∀ x, downC lt S x = true → c.1 x = .done}) where
  toFun c := if h : c.1 none = .pending then
      .inl ⟨fun x => c.1 (some x), fun x y hxy hy => c.2 (some x) (some y) hxy hy⟩
    else .inr (⟨c.1 none, h⟩, ⟨⟨fun x => c.1 (some x), fun x y hxy hy => c.2 (some x) (some y) hxy hy⟩,
      fun x hx => c.2 (some x) none hx h⟩)
  invFun
    | .inl E => ⟨fun o => o.elim .pending E.1, by
        rintro (_ | x) (_ | y) h hy <;> simp only [growR, Option.elim, Bool.false_eq_true] at h hy ⊢
        · exact absurd rfl hy
        · exact E.2 x y h hy⟩
    | .inr (p, E) => ⟨fun o => o.elim p.1 E.1.1, by
        rintro (_ | x) (_ | y) h hy <;> simp only [growR, Option.elim, Bool.false_eq_true] at h hy ⊢
        · exact E.2 x h
        · exact E.1.2 x y h hy⟩
  left_inv c := by
    by_cases h : c.1 none = .pending
    · simp only [h, dite_true]; apply Subtype.ext; funext o; rcases o with _ | x
      exacts [h.symm, rfl]
    · simp only [h, dite_false]; apply Subtype.ext; funext o; rcases o with _ | x <;> rfl
  right_inv
    | .inl E => by simp [Option.elim]
    | .inr (p, E) => by simp [Option.elim, p.2]

/-- every growth step is admissible at every cell (the new event starts pending) -/
theorem grow_admissible {c : α → Prog} (hc : IsCell lt c) :
    Admissible (growR lt S) (fun o => o.elim .pending c) :=
  (cellGrow.symm (.inl ⟨c, hc⟩)).2

/-- at a discovery (↓S done) the new event is enabled -/
theorem discovery_enabled {c : α → Prog} (hd : ∀ x, downC lt S x = true → c x = .done) :
    ∀ y, growR lt S y none = true → (fun o => o.elim .pending c) y = .done := by
  rintro (_ | x) h
  · simp [growR] at h
  · exact hd x h

end Grow

/-! ### A5 compositionality -/

/-- **A5**: admissibility for a parallel composition is checked per component -/
theorem admissible_par {lp : α → α → Bool} {lq : β → β → Bool} {c : α ⊕ β → Prog} :
    Admissible (parR lp lq) c ↔ Admissible lp (c ∘ .inl) ∧ Admissible lq (c ∘ .inr) := by
  constructor
  · intro h
    exact ⟨fun x y hxy hy => h (.inl x) (.inl y) hxy hy, fun x y hxy hy => h (.inr x) (.inr y) hxy hy⟩
  · rintro ⟨h1, h2⟩ (x | x) (y | y) hxy hy <;> simp only [parR, Bool.false_eq_true] at hxy
    · exact h1 x y hxy hy
    · exact h2 x y hxy hy

/-- **A5**: at a checkpoint `D`, a change is admissible iff no pending event becomes a predecessor of a
done event -/
theorem admissible_checkpoint {lt' : α → α → Bool} {D : α → Bool} :
    Admissible lt' (statB D) ↔ ∀ x y, D x = false → D y = true → lt' x y = false := by
  unfold Admissible
  rw [isCell_statB_iff]
  constructor
  · intro h x y hx hy
    cases hxy : lt' x y
    · rfl
    · have := h x y hxy hy; rw [hx] at this; cases this
  · intro h x y hxy hy
    cases hx : D x
    · rw [h x y hx hy] at hxy; cases hxy
    · rfl

/-- **A5**: a migration at a checkpoint `D` that agrees with `lt` on the done part keeps the done
term `lt|D` and replaces the residual by `lt'|Dᶜ` -/
theorem migrate_term {lt lt' : α → α → Bool} {D : α → Bool} (hadm : Admissible lt' (statB D))
    (hagree : ∀ x y, D x = true → D y = true → lt' x y = lt x y) :
    DownClosed lt' D ∧
      (fun a b : {x // D x = true} => lt' a.1 b.1) = (fun a b : {x // D x = true} => lt a.1 b.1) :=
  ⟨isCell_statB_iff.1 hadm, by funext a b; exact hagree a.1 b.1 a.2 b.2⟩

end Hopfkin.Dissect
