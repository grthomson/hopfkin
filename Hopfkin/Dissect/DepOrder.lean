-- P17, A5 (Δ4): the dependence order of a family of effect events, on a general finite strict
-- order. Events are `Fin n` with labels `lab`, listed in reference order; `i` is below `j` when a
-- chain of earlier-and-non-commuting events leads from `i` to `j`. A log trace-equivalent to the
-- reference is a linear extension of this order; the sound checkpoints (`IsDownset`) are exactly
-- its configurations, as event sets.
import Hopfkin.Dissect.Subst
import Hopfkin.Core.Trace
import Mathlib.Logic.Relation

namespace Hopfkin.Dissect

open Hopfkin List

variable (I : Nat → Nat → Bool) {n : Nat} (lab : Fin n → Nat)

/-- immediate dependence: earlier, and the labels do not commute -/
def Imm (i j : Fin n) : Prop := i < j ∧ I (lab i) (lab j) = false

/-- the dependence order -/
def Dep : Fin n → Fin n → Prop := Relation.TransGen (Imm I lab)

variable {I lab}

theorem Dep.lt {i j : Fin n} (h : Dep I lab i j) : i < j := by
  induction h with
  | single h => exact h.1
  | tail _ h ih => exact ih.trans h.1

theorem Dep.irrefl (i : Fin n) : ¬ Dep I lab i i := fun h => lt_irrefl _ h.lt

variable (I lab) in
open Classical in
/-- the dependence order as a Boolean relation (for `Config`) -/
noncomputable def depB (i j : Fin n) : Bool := decide (Dep I lab i j)

theorem depB_iff {i j : Fin n} : depB I lab i j = true ↔ Dep I lab i j := by simp [depB]

theorem depB_strict : IsStrict (depB I lab) :=
  ⟨fun x => Bool.eq_false_iff.2 fun h => Dep.irrefl x (depB_iff.1 h), fun _ _ _ h₁ h₂ => by
    rw [depB_iff] at *; exact h₁.trans h₂⟩

/-! ### Linear extensions -/

variable (I lab) in
/-- a listing of all events, each once, never putting an event after one that depends on it -/
def LinExt (w : List (Fin n)) : Prop :=
  (∀ x, x ∈ w) ∧ w.Nodup ∧ w.Pairwise fun a b => ¬ Dep I lab b a

variable (I lab) in
/-- a swap of adjacent commuting events, on event lists -/
inductive TStep : List (Fin n) → List (Fin n) → Prop
  | swap (p s : List (Fin n)) (a b : Fin n) :
      I (lab a) (lab b) = true → TStep (p ++ a :: b :: s) (p ++ b :: a :: s)

theorem linExt_finRange : LinExt I lab (finRange n) :=
  ⟨mem_finRange, nodup_finRange n,
    (pairwise_lt_finRange n).imp fun {_ _} h h' => lt_asymm h (Dep.lt h')⟩

theorem TStep.linExt {w w' : List (Fin n)} (hs : TStep I lab w w') (hw : LinExt I lab w) :
    LinExt I lab w' := by
  cases hs with
  | swap p s a b hab =>
  have hperm : (p ++ b :: a :: s).Perm (p ++ a :: b :: s) := (Perm.swap a b s).append_left p
  obtain ⟨hall, hnd, hpw⟩ := hw
  refine ⟨fun x => hperm.mem_iff.2 (hall x), hperm.nodup_iff.2 hnd, ?_⟩
  simp only [pairwise_append, pairwise_cons, mem_cons, forall_eq_or_imp] at hpw ⊢
  obtain ⟨hp, ⟨⟨hab', has⟩, hbs, hs⟩, hx⟩ := hpw
  -- `a` cannot depend-precede `b`: a witness would sit strictly between two adjacent events
  have hnab : ¬ Dep I lab a b := by
    intro h
    cases h with
    | single h => rw [h.2] at hab; cases hab
    | tail h₁ h₂ =>
      rename_i c
      have hcb : Dep I lab c b := .single h₂
      have hc := hall c
      simp only [mem_append, mem_cons] at hc
      rcases hc with hc | rfl | rfl | hc
      · exact (hx c hc).1 h₁
      · exact Dep.irrefl _ h₁
      · exact Dep.irrefl _ hcb
      · exact hbs c hc hcb
  exact ⟨hp, ⟨⟨hnab, hbs⟩, has, hs⟩, fun x hx' => ⟨(hx x hx').2.1, (hx x hx').1, (hx x hx').2.2⟩⟩

/-- lift a trace equivalence of labels to one of events -/
theorem lift_traceEq {w : List (Fin n)} {l' : List Nat} (h : TraceEq I (w.map lab) l') :
    ∃ w', Relation.ReflTransGen (TStep I lab) w w' ∧ w'.map lab = l' := by
  induction h with
  | refl => exact ⟨w, .refl, rfl⟩
  | tail _ hs ih =>
    obtain ⟨w₁, hw₁, hm⟩ := ih
    cases hs with
    | swap p s a b hab =>
    obtain ⟨L₁, L₂, rfl, h₁, h₂⟩ := map_eq_append_iff.1 hm
    obtain ⟨x, L₃, rfl, hx, h₃⟩ := map_eq_cons_iff.1 h₂
    obtain ⟨y, L₄, rfl, hy, h₄⟩ := map_eq_cons_iff.1 h₃
    refine ⟨L₁ ++ y :: x :: L₄, hw₁.tail (.swap L₁ L₄ x y (by rw [hx, hy]; exact hab)), ?_⟩
    simp [h₁, hx, hy, h₄]

/-- **every log trace-equivalent to the reference is a linear extension of the dependence order** -/
theorem traceEq_linExt {l' : List Nat} (h : TraceEq I ((finRange n).map lab) l') :
    ∃ w, LinExt I lab w ∧ w.map lab = l' := by
  obtain ⟨w, hw, rfl⟩ := lift_traceEq h
  refine ⟨w, ?_, rfl⟩
  clear h
  induction hw with
  | refl => exact linExt_finRange
  | tail _ hs ih => exact hs.linExt ih

/-! ### Checkpoints are configurations -/

/-- **(ii)** the events of a sound checkpoint form a configuration of the dependence order -/
theorem checkpoint_config (hI : ∀ a b, I a b = I b a) {p s : List Nat}
    (h : TraceEq I (p ++ s) ((finRange n).map lab)) :
    ∃ D : Config (depB I lab), ∃ wp : List (Fin n),
      wp.map lab = p ∧ wp.Nodup ∧ ∀ x, x ∈ wp ↔ D.1 x = true := by
  classical
  obtain ⟨w, ⟨hall, hnd, hpw⟩, hm⟩ := traceEq_linExt (TraceEq.symm' hI h)
  obtain ⟨wp, ws, rfl, hp, -⟩ := map_eq_append_iff.1 hm
  refine ⟨⟨fun x => decide (x ∈ wp), fun x y hxy hy => ?_⟩, wp, hp, (nodup_append.1 hnd).1,
    fun x => by simp⟩
  simp only [decide_eq_true_eq] at hy ⊢
  rcases mem_append.1 (hall x) with hx | hx
  · exact hx
  · exact absurd ((depB_iff).1 hxy) ((pairwise_append.1 hpw).2.2 y hy x hx)

/-- `D`-events first, then the rest, both in reference order -/
theorem filter_traceEq (hI : ∀ a b, I a b = I b a) (D : Config (depB I lab)) :
    ∀ w : List (Fin n), w.Pairwise (· < ·) →
      TraceEq I ((w.filter D.1).map lab ++ (w.filter fun x => !D.1 x).map lab) (w.map lab)
  | [], _ => TraceEq.refl' I []
  | x :: w, hw => by
    obtain ⟨hx, hw⟩ := pairwise_cons.1 hw
    have ih := filter_traceEq hI D w hw
    cases hD : D.1 x
    · -- `x` is not in `D`: every `D`-event after it commutes with it
      have hc : ∀ b ∈ (w.filter D.1).map lab, I (lab x) b = true := by
        simp only [mem_map, mem_filter] at *
        rintro _ ⟨y, ⟨hy, hDy⟩, rfl⟩
        cases hxy : I (lab x) (lab y)
        · have := D.2 x y ((depB_iff).2 (.single ⟨hx y hy, hxy⟩)) hDy
          rw [hD] at this; cases this
        · rfl
      have h₁ := (TraceEq.symm' hI (TraceEq.move_past hc)).append (TraceEq.refl' I
        ((w.filter fun x => !D.1 x).map lab))
      have h₂ := TraceEq.append (TraceEq.refl' I [lab x]) ih
      simp only [filter_cons, hD, map_cons, append_assoc, singleton_append, Bool.not_false,
        if_true, if_false, Bool.false_eq_true] at h₁ h₂ ⊢
      exact h₁.trans h₂
    · simpa [filter_cons, hD] using TraceEq.append (TraceEq.refl' I [lab x]) ih

/-- **(i)** every configuration of the dependence order is a sound checkpoint -/
theorem config_checkpoint (hI : ∀ a b, I a b = I b a) (D : Config (depB I lab)) :
    IsDownset I (((finRange n).filter D.1).map lab) ((finRange n).map lab) :=
  ⟨_, filter_traceEq hI D _ (pairwise_lt_finRange n)⟩

end Hopfkin.Dissect
