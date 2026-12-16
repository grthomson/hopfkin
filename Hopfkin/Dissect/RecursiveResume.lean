-- A checkpoint for the pure parallel fold. Finished subtrees have already
-- become results. Neither the input tree nor the schedule is used to restore.
import Hopfkin.Dissect.RecursivePrune
import Hopfkin.Dissect.RecursiveRun

namespace Hopfkin.Dissect.OBif

variable {F : OBif} {A B : Type} {φ : F.Obj A B → B}

/-- The invariant needed by the dependent constructor Fr.wait. -/
def PS.valid : PS F A B → Prop
  | .wait s _ k => IsCell (F.lt s) (fun i => (k i).st) ∧
      (∃ i, (k i).st ≠ .pending) ∧ ∀ i, (k i).valid
  | _ => True

theorem Step.started {x y : PS F A B} (h : Step φ x y) : y.st ≠ .pending := by
  cases h <;> simp [PS.st]

theorem Step.unfinished {x y : PS F A B} (h : Step φ x y) : x.st ≠ .done := by
  cases h <;> simp [PS.st]

theorem Step.valid {x y : PS F A B} (h : Step φ x y) (hx : x.valid) : y.valid := by
  induction h with
  | leaf | apply | finish => trivial
  | enter s e c i x hmin hstep ih =>
    rw [PS.valid]
    refine ⟨?_, ⟨i, by rw [Function.update_self]; exact hstep.started⟩, ?_⟩
    · intro j l hjl hl
      by_cases hli : l = i
      · subst l; rw [hmin j] at hjl; contradiction
      · simp only [Function.update_of_ne hli] at hl
        exact (hl rfl).elim
    · intro j
      by_cases hji : j = i
      · subst j; rw [Function.update_self]; exact ih trivial
      · rw [Function.update_of_ne hji]; trivial
  | inner s e k i x hen hstep ih =>
    rw [PS.valid] at hx ⊢
    obtain ⟨hc, _, hv⟩ := hx
    refine ⟨?_, ⟨i, by rw [Function.update_self]; exact hstep.started⟩, ?_⟩
    · intro j l hjl hl
      have old : (k j).st = .done := by
        by_cases hli : l = i
        · subst l
          by_cases hi : (k i).st = .pending
          · exact hen hi j hjl
          · exact hc j i hjl hi
        · simp only [Function.update_of_ne hli] at hl
          exact hc j l hjl hl
      have hji : j ≠ i := by
        rintro rfl
        exact hstep.unfinished old
      simp only [Function.update_of_ne hji]
      exact old
    · intro j
      by_cases hji : j = i
      · subst j; rw [Function.update_self]; exact ih (hv i)
      · rw [Function.update_of_ne hji]; exact hv j

theorem valid_of_reachable {v : F.Mu A} {x : PS F A B}
    (h : Relation.ReflTransGen (Step φ) (.pend v) x) : x.valid := by
  induction h with
  | refl => trivial
  | tail _ hs ih => exact hs.valid ih

/-- The pure machine suspends an application with its argument and no extra token. -/
def PS.save : (x : PS F A B) → x.valid → FSlot F A B Unit x.st
  | .pend v, _ => .pending v
  | .done b, _ => .done b
  | .run ⟨s, e, b⟩, _ => .active (.run s e b ())
  | .wait s e k, h => .active (.wait s e (fun i => (k i).st) h.1 h.2.1
      (fun i => (k i).save (h.2.2 i)))

mutual
def Fr.restore : Fr F A B Unit → PS F A B
  | .run s e b _ => .run ⟨s, e, b⟩
  | .wait s e _ _ _ k => .wait s e fun i => (k i).restore

def FSlot.restore : {u : Prog} → FSlot F A B Unit u → PS F A B
  | _, .pending v => .pend v
  | _, .done b => .done b
  | _, .active f => f.restore
end

theorem PS.restore_save (x : PS F A B) (h : x.valid) : (x.save h).restore = x := by
  induction x with
  | pend | done => rfl
  | run x => obtain ⟨s, e, b⟩ := x; rfl
  | wait s e k ih =>
    change PS.wait s e (fun i => ((k i).save (h.2.2 i)).restore) = PS.wait s e k
    exact congrArg (PS.wait s e) (funext fun i => ih i (h.2.2 i))

/-- The restored state admits exactly the original continuations, even
when two different schedules have reached it. -/
theorem saved_continuations {x y : PS F A B} (hx : x.valid) :
    Relation.ReflTransGen (Step φ) (x.save hx).restore y ↔
    Relation.ReflTransGen (Step φ) x y := by rw [PS.restore_save]

/-- Every maximal continuation of the restored checkpoint ends at the original fold. -/
theorem resume_saved (hF : ∀ s, IsStrict (F.lt s)) {v : F.Mu A} {x y : PS F A B}
    (h : Relation.ReflTransGen (Step φ) (.pend v) x)
    (hr : Relation.ReflTransGen (Step φ) (x.save (valid_of_reachable h)).restore y)
    (halt : ∀ z, ¬ Step φ y z) : y = .done (cata φ v) := by
  exact complete_run φ hF (h.trans ((saved_continuations _).mp hr)) halt

end Hopfkin.Dissect.OBif
