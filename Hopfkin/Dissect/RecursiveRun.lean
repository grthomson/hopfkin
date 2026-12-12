-- P17, Δ15 item 5: correctness of the parallel catamorphism. A pcata state (`PS`) holds a
-- not-started subtree (`pend`), an application in progress with its input (`run`), a node waiting
-- on its recursive positions (`wait`), or a result (`done`). A step starts a leaf, enters a
-- not-started subtree at a minimal position, acts inside an enabled position (one whose
-- predecessors in the shape order are done, if it has not started), starts the application once
-- every position is done, or finishes it. `den` reads a state as the value it will compute.
-- Results (by initiality, `cata_inn`): every step keeps `den` (`step_den`), so every complete run
-- from `pend v` computes `cata φ v` (`run_cata`), and so does every run resumed from any state
-- reached on the way (`resume_cata`). This part uses no order hypothesis: the value is
-- independent of the schedule. With strict shape orders, every non-result state can step
-- (`progress`) and every step lowers `size`, so every maximal run is finite and ends in
-- `cata φ v` (`complete_run`). Not shown in Lean: that the reachable states are the frames of
-- `RecursiveFrame` (checked in Haskell, `test/RecursiveLaws.hs`).
import Hopfkin.Dissect.Recursive
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Hopfkin.Dissect
namespace OBif

variable {F : OBif} {A B : Type}

variable (F A B) in
/-- states of the parallel catamorphism -/
inductive PS
  | pend (v : F.Mu A)
  | run (x : F.Obj A B)
  | wait (s : F.Sh) (e : F.El s → A) (k : F.Rec s → PS)
  | done (b : B)

/-- the status of a position: not started, in progress, terminated -/
def PS.st : PS F A B → Prog
  | .pend _ => .pending
  | .done _ => .done
  | _ => .active

variable (φ : F.Obj A B → B)

/-- one step of the parallel catamorphism for `φ` -/
inductive Step : PS F A B → PS F A B → Prop
  | leaf (s : F.Sh) (e : F.El s → A) (c : F.Rec s → F.Mu A) (h : IsEmpty (F.Rec s)) :
      Step (.pend (.mk s e c)) (.run ⟨s, e, fun i => (h.false i).elim⟩)
  | enter (s : F.Sh) (e : F.El s → A) (c : F.Rec s → F.Mu A) (i : F.Rec s) (x : PS F A B)
      (hmin : ∀ j, F.lt s j i = false) (hx : Step (.pend (c i)) x) :
      Step (.pend (.mk s e c)) (.wait s e (Function.update (fun j => .pend (c j)) i x))
  | inner (s : F.Sh) (e : F.El s → A) (k : F.Rec s → PS F A B) (i : F.Rec s) (x : PS F A B)
      (hen : (k i).st = .pending → ∀ j, F.lt s j i = true → (k j).st = .done)
      (hx : Step (k i) x) : Step (.wait s e k) (.wait s e (Function.update k i x))
  | apply (s : F.Sh) (e : F.El s → A) (b : F.Rec s → B) :
      Step (.wait s e fun i => .done (b i)) (.run ⟨s, e, b⟩)
  | finish (x : F.Obj A B) : Step (.run x) (.done (φ x))

/-- the value a state will compute -/
def den : PS F A B → B
  | .pend v => cata φ v
  | .run x => φ x
  | .wait s e k => φ ⟨s, e, fun i => den (k i)⟩
  | .done b => b

theorem den_update {s : F.Sh} (k : F.Rec s → PS F A B) (i : F.Rec s) (x : PS F A B)
    (hx : den φ x = den φ (k i)) : (fun j => den φ (Function.update k i x j)) = fun j => den φ (k j) := by
  funext j
  by_cases h : j = i
  · subst h; rw [Function.update_self, hx]
  · rw [Function.update_of_ne h]

/-- every step keeps the value to be computed -/
theorem step_den {x y : PS F A B} (h : Step φ x y) : den φ x = den φ y := by
  induction h with
  | leaf s e c h =>
    show φ ⟨s, e, fun i => cata φ (c i)⟩ = φ ⟨s, e, _⟩
    congr; funext i; exact (h.false i).elim
  | enter s e c i x _ _ ih =>
    show φ ⟨s, e, fun j => cata φ (c j)⟩ =
      φ ⟨s, e, fun j => den φ (Function.update (fun j => PS.pend (c j)) i x j)⟩
    rw [den_update φ _ i x ih.symm]; rfl
  | inner s e k i x _ _ ih =>
    show φ ⟨s, e, fun j => den φ (k j)⟩ = φ ⟨s, e, fun j => den φ (Function.update k i x j)⟩
    rw [den_update φ k i x ih.symm]
  | apply => rfl
  | finish => rfl

theorem reach_den {x y : PS F A B} (h : Relation.ReflTransGen (Step φ) x y) : den φ x = den φ y := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (step_den φ hs)

/-- **Item 5.** Every complete run of the parallel catamorphism computes `cata φ`. -/
theorem run_cata {v : F.Mu A} {b : B} (h : Relation.ReflTransGen (Step φ) (.pend v) (.done b)) :
    b = cata φ v :=
  (reach_den φ h).symm

/-- **Item 5, resumption.** Resuming from any state reached on the way computes `cata φ`. -/
theorem resume_cata {v : F.Mu A} {x : PS F A B} {b : B}
    (h₁ : Relation.ReflTransGen (Step φ) (.pend v) x)
    (h₂ : Relation.ReflTransGen (Step φ) x (.done b)) : b = cata φ v :=
  run_cata φ (h₁.trans h₂)

/-! ### Progress and termination (shape orders strict) -/

/-- in a finite strict order, a nonempty set has an element with no predecessor in the set -/
theorem exists_min_of_strict {α : Type} [Fintype α] {lt : α → α → Bool} (hs : IsStrict lt)
    (S : α → Prop) [DecidablePred S] (h : ∃ x, S x) : ∃ i, S i ∧ ∀ j, lt j i = true → ¬ S j := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter S)
    (fun x => (Finset.univ.filter fun j => lt j x = true).card)
    (by obtain ⟨x, hx⟩ := h; exact ⟨x, by simp [hx]⟩)
  refine ⟨i, by simpa using hi, fun j hj hSj => ?_⟩
  have hle := hmin j (by simp [hSj])
  have hsub : (Finset.univ.filter fun k => lt k j = true) ⊂ Finset.univ.filter fun k => lt k i = true :=
    (Finset.ssubset_iff_of_subset fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hs.2 k j i hk hj).2 ⟨j, by simp [hj], by simp [hs.1 j]⟩
  exact absurd (Finset.card_lt_card hsub) (not_lt.2 hle)

theorem PS.st_done {x : PS F A B} : x.st = .done ↔ ∃ b, x = .done b := by
  cases x <;> simp [PS.st]

theorem progress_pend (hF : ∀ s, IsStrict (F.lt s)) : ∀ v : F.Mu A, ∃ y, Step φ (.pend v) y
  | .mk s e c => by
    by_cases hE : IsEmpty (F.Rec s)
    · exact ⟨_, .leaf s e c hE⟩
    · rw [not_isEmpty_iff] at hE
      obtain ⟨i0⟩ := hE
      classical
      obtain ⟨i, -, hi⟩ := exists_min_of_strict (hF s) (fun _ => True) ⟨i0, trivial⟩
      obtain ⟨x, hx⟩ := progress_pend hF (c i)
      exact ⟨_, .enter s e c i x (fun j => Bool.eq_false_iff.2 fun h => hi j h trivial) hx⟩

/-- **Progress.** With strict shape orders, every state other than a result can step. -/
theorem progress (hF : ∀ s, IsStrict (F.lt s)) : ∀ x : PS F A B, (∃ b, x = .done b) ∨ ∃ y, Step φ x y
  | .done b => .inl ⟨b, rfl⟩
  | .run x => .inr ⟨_, .finish x⟩
  | .pend v => .inr (progress_pend φ hF v)
  | .wait s e k => by
    classical
    by_cases hall : ∀ i, (k i).st = .done
    · choose b hb using fun i => PS.st_done.1 (hall i)
      have : k = fun i => .done (b i) := funext hb
      subst this
      exact .inr ⟨_, .apply s e b⟩
    · push_neg at hall
      obtain ⟨i, hi, hmin⟩ := exists_min_of_strict (hF s) (fun i => (k i).st ≠ .done) hall
      rcases progress hF (k i) with ⟨b, hb⟩ | ⟨x, hx⟩
      · exact absurd (by rw [hb]; rfl) hi
      · exact .inr ⟨_, .inner s e k i x (fun _ j hj => not_not.1 (hmin j hj)) hx⟩

/-- the size of a not-started subtree -/
def psize : F.Mu A → ℕ
  | .mk _ _ c => 3 + ∑ i, psize (c i)

/-- a measure that every step lowers -/
def size : PS F A B → ℕ
  | .pend v => psize v
  | .run _ => 1
  | .wait _ _ k => 2 + ∑ i, size (k i)
  | .done _ => 0

theorem sum_update_lt {s : F.Sh} (k : F.Rec s → PS F A B) (i : F.Rec s) (x : PS F A B)
    (hx : size x < size (k i)) : ∑ j, size (Function.update k i x j) < ∑ j, size (k j) :=
  Finset.sum_lt_sum (fun j _ => by
      by_cases h : j = i
      · subst h; rw [Function.update_self]; exact hx.le
      · rw [Function.update_of_ne h])
    ⟨i, Finset.mem_univ _, by rw [Function.update_self]; exact hx⟩

theorem step_size {x y : PS F A B} (h : Step φ x y) : size y < size x := by
  induction h with
  | leaf => show 1 < 3 + _; omega
  | enter s e c i x _ _ ih =>
    have := sum_update_lt (fun j => PS.pend (c j)) i x ih
    show 2 + _ < 3 + ∑ j, psize (c j)
    simp only [size] at this; omega
  | inner s e k i x _ _ ih =>
    have := sum_update_lt k i x ih
    show 2 + _ < 2 + _; omega
  | apply => show 1 < 2 + _; omega
  | finish => show 0 < 1; omega

/-- **Every maximal run is finite and complete.** A run from `pend v` takes at most `psize v`
steps (`step_size`), and a state with no step is the result `cata φ v`. -/
theorem complete_run (hF : ∀ s, IsStrict (F.lt s)) {v : F.Mu A} {x : PS F A B}
    (h : Relation.ReflTransGen (Step φ) (.pend v) x) (hx : ∀ y, ¬ Step φ x y) :
    x = .done (cata φ v) := by
  rcases progress φ hF x with ⟨b, rfl⟩ | ⟨y, hy⟩
  · rw [run_cata φ h]
  · exact absurd hy (hx y)

end OBif
end Hopfkin.Dissect
