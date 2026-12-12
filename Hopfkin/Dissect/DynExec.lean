/-
P17 Δ12 A4: keyed-log resumption is correct for dynamic executions.
Events are keyed by a fixed finite type `α` of keys, which includes work not yet discovered:
undiscovered events are frozen (`H`, the machine's holes) and pending. A dynamic-execution state is
(order, undiscovered set, cell). Its log entries are machine steps on keys (start x, finish x) and
change markers `m`; the code `code m` names the new order and undiscovered set. A step is
* a machine step of the current order (start an enabled, discovered, pending event; finish an active
  one), or
* an admissible order change: the state is a cell of the new order (`Admissible`), and every event
  the new code leaves undiscovered is pending. Migrations (versioning) are such changes; a discovery
  is modelled as a pre-allocated key leaving `H` (no lemma here identifies this with `growR`, A3).
`dyn_resume` (main theorem). For strict orders, after a dynamic execution from all-pending with log `l`:
  (1) replaying `l` against the code (`replay`) reconstructs the current order, undiscovered set and
      state (by construction: entries name keys);
  (2) the state is reachable from all-pending by a plain run of the current order, with the current
      holes frozen (the state, not the log, is that of a run of the current order);
  (3) every continuation by machine steps stays a cell of the current order;
  (4) once everything is discovered (holes unfrozen), the run can be completed.
"Correct run" here means (2)–(4); nothing is said about computed values, and `resumable_iff_laws` is
not used. Hypotheses beyond the definitions: the initial order and every order named by the code are
strict; all keys, including undiscovered work, form one finite type. The machine theorems
(`reach_iff`, `reach_sound`, `fill_complete`) carry the proof.
-/
import Hopfkin.Dissect.Migration

namespace Hopfkin.Dissect

open Function

variable {α M : Type} [DecidableEq α]

/-- a dynamic-execution state -/
structure DState (α : Type) where
  lt : α → α → Bool
  H : α → Bool
  c : α → Prog

/-- a log entry: a machine step on a key, or a change marker -/
inductive Entry (M α : Type)
  | start (x : α)
  | finish (x : α)
  | change (m : M)

variable (code : M → (α → α → Bool) × (α → Bool))

/-- one labelled step of a dynamic execution -/
inductive DStep : DState α → Entry M α → DState α → Prop
  | start (s : DState α) (x : α) : s.c x = .pending → s.H x = false →
      (∀ y, s.lt y x = true → s.c y = .done) → DStep s (.start x) ⟨s.lt, s.H, update s.c x .active⟩
  | finish (s : DState α) (x : α) : s.c x = .active → DStep s (.finish x) ⟨s.lt, s.H, update s.c x .done⟩
  | change (s : DState α) (m : M) : Admissible (code m).1 s.c →
      (∀ x, (code m).2 x = true → s.c x = .pending) → DStep s (.change m) ⟨(code m).1, (code m).2, s.c⟩

/-- a dynamic execution with its log -/
inductive Exec : DState α → List (Entry M α) → DState α → Prop
  | nil (s : DState α) : Exec s [] s
  | cons {s s₁ s' : DState α} {e : Entry M α} {l : List (Entry M α)} :
      DStep code s e s₁ → Exec s₁ l s' → Exec s (e :: l) s'

/-- replaying one log entry against the code -/
def replay (s : DState α) : Entry M α → DState α
  | .start x => ⟨s.lt, s.H, update s.c x .active⟩
  | .finish x => ⟨s.lt, s.H, update s.c x .done⟩
  | .change m => ⟨(code m).1, (code m).2, s.c⟩

variable {code}

/-- **(1)** replaying the log reconstructs the current order, undiscovered set and state -/
theorem exec_replay {s s' : DState α} {l : List (Entry M α)} (h : Exec code s l s') :
    l.foldl (replay code) s = s' := by
  induction h with
  | nil => rfl
  | cons hs _ ih =>
    rw [List.foldl_cons, ← ih]
    congr 1
    cases hs <;> rfl

/-- the invariant: a cell of the current order, undiscovered events pending -/
def Inv (s : DState α) : Prop := IsCell s.lt s.c ∧ ∀ x, s.H x = true → s.c x = .pending

theorem dstep_inv {s s₁ : DState α} {e : Entry M α} (h : DStep code s e s₁) (hi : Inv s) : Inv s₁ := by
  cases h with
  | start x hx hH hen =>
    refine ⟨isCell_start hi.1 hx hen, fun y hy => ?_⟩
    have hyx : y ≠ x := fun e => by subst e; rw [hH] at hy; cases hy
    simp only [update_of_ne hyx]; exact hi.2 y hy
  | finish x hx =>
    refine ⟨isCell_finish hi.1 hx, fun y hy => ?_⟩
    have hyx : y ≠ x := fun e => by subst e; rw [hi.2 y hy] at hx; cases hx
    simp only [update_of_ne hyx]; exact hi.2 y hy
  | change m hadm hpend => exact ⟨hadm, hpend⟩

theorem exec_inv {s s' : DState α} {l : List (Entry M α)} (h : Exec code s l s') (hi : Inv s) :
    Inv s' := by
  induction h with
  | nil => exact hi
  | cons hs _ ih => exact ih (dstep_inv hs hi)

theorem exec_strict {s s' : DState α} {l : List (Entry M α)} (h : Exec code s l s')
    (hcode : ∀ m, IsStrict (code m).1) (hs : IsStrict s.lt) : IsStrict s'.lt := by
  induction h with
  | nil => exact hs
  | cons hst _ ih => exact ih (by cases hst <;> first | exact hs | exact hcode _)

omit [DecidableEq α] in
/-- a cell whose holes are pending avoids the holes' up-closure -/
theorem avoids_of_inv {s : DState α} (hi : Inv s) : Avoids s.lt s.H s.c := by
  intro x h hh hx
  refine ⟨fun e => by subst e; exact hx (hi.2 h hh), ?_⟩
  cases hhx : s.lt h x
  · rfl
  · have := hi.1 h x hhx hx; rw [hi.2 h hh] at this; cases this

/-- **A4, main theorem**: keyed-log resumption is correct for dynamic executions -/
theorem dyn_resume [Fintype α] (hcode : ∀ m, IsStrict (code m).1) {lt₀ : α → α → Bool} (hs₀ : IsStrict lt₀)
    {H₀ : α → Bool} {l : List (Entry M α)} {s : DState α} (h : Exec code ⟨lt₀, H₀, allPending⟩ l s) :
    l.foldl (replay code) ⟨lt₀, H₀, allPending⟩ = s ∧
      Reach s.lt s.H allPending s.c ∧
      (∀ c', Reach s.lt s.H s.c c' → IsCell s.lt c') ∧
      Reach s.lt (fun _ => false) s.c allDone := by
  have hi := exec_inv h ⟨isCell_allPending, fun _ _ => rfl⟩
  have hs := exec_strict h hcode hs₀
  have hr : Reach s.lt s.H allPending s.c := (reach_iff hs).2 ⟨hi.1, avoids_of_inv hi⟩
  exact ⟨exec_replay h, hr, fun c' h' => (reach_sound h' hi.1).1, fill_complete hs hr⟩

end Hopfkin.Dissect
