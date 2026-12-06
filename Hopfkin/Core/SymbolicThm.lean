-- Thm 1(a), symbolic: pointwise correctness by substituting sizes, reducing to Thm 1.
import Hopfkin.Core.Symbolic
import Hopfkin.Core.InstancesExact

namespace Hopfkin

/-- the number of copy chains is the graded-typing grade (whatever sites occurrences add) -/
theorem chains_length (s : Tm) :
    ∀ (x : Nat) (st : Nat → List Site) (k : Nat), (chains x st k s).length = grade x s := by
  induction s with
  | letbox c y t u iht ihu =>
    intro x st k
    by_cases hxy : x = y <;> simp [chains, grade, join_length, iht, ihu, hxy]
  | beta y s a ihs iha =>
    intro x st k
    by_cases hxy : x = y <;> simp [chains, grade, join_length, ihs, iha, hxy]
  | rep c n y t ih =>
    intro x st k; by_cases hxy : x = y <;> simp [chains, grade, join_length, ih, iters, hxy,
      Nat.mul_comm]
  | lam y t ih => intro x st k; by_cases hxy : x = y <;> simp [chains, grade, ih, hxy]
  | _ => simp_all [chains, grade] <;> intros <;> split <;> simp_all

theorem sgrade_eval (sz : Sizes) (ρ : Nat → Nat) (t : Tm) :
    ∀ x, (sgrade sz x t).eval ρ = grade x (instantiate sz ρ t) := by
  induction t with
  | var y => intro x; by_cases h : x = y <;> simp [sgrade, grade, instantiate, Poly.eval, h]
  | letbox b y t u iht ihu =>
    intro x; by_cases h : x = y <;> simp [sgrade, grade, instantiate, Poly.eval, iht, ihu, h]
  | beta y s a ihs iha =>
    intro x; by_cases h : x = y <;> simp [sgrade, grade, instantiate, Poly.eval, ihs, iha, h]
  | rep b k y t ih =>
    intro x; by_cases h : x = y <;> simp [sgrade, grade, instantiate, Poly.eval, ih, h]
  | lam y t ih =>
    intro x; by_cases h : x = y <;> simp [sgrade, grade, instantiate, Poly.eval, ih, h]
  | _ => simp_all [sgrade, grade, instantiate, Poly.eval]

theorem length_cross (I : List Inst) (C : List Chain) :
    (cross I C).length = I.length * C.length := by
  induction C with
  | nil => simp [cross]
  | cons c C ih => simp [cross_cons, ih, Nat.mul_succ, Nat.add_comm]

theorem scount_eval (sz : Sizes) (ρ : Nat → Nat) (u : Nat) (t : Tm) :
    (scount sz u t).eval ρ = (staticInst u (instantiate sz ρ t)).length := by
  induction t with
  | hole w i => by_cases h : w = u <;> simp [scount, staticInst, instantiate, Poly.eval, h]
  | letbox b y t s iht ihs =>
    simp [scount, staticInst, instantiate, Poly.eval, iht, ihs, length_cross, chains_length,
      sgrade_eval]
  | beta y s a ihs iha =>
    simp [scount, staticInst, instantiate, Poly.eval, ihs, iha, length_cross, chains_length,
      sgrade_eval]
  | rep b k x t ih =>
    simp [scount, staticInst, instantiate, Poly.eval, ih, length_cross, iters]
  | _ => simp_all [scount, staticInst, instantiate, Poly.eval]

theorem occ_instantiate (sz : Sizes) (ρ : Nat → Nat) (y : Nat) (t : Tm) :
    occ y (instantiate sz ρ t) = occ y t := by
  induction t <;> simp_all [occ, instantiate]

theorem noIte_instantiate (sz : Sizes) (ρ : Nat → Nat) {t : Tm} (h : NoIte t) :
    NoIte (instantiate sz ρ t) := by
  induction t <;> simp_all [NoIte, instantiate]

theorem known_instantiate (sz : Sizes) (ρ : Nat → Nat) {t : Tm} (h : Known t) :
    Known (instantiate sz ρ t) := by
  induction t <;> simp_all [Known, instantiate]

/-- **Thm 1(a), symbolic (soundness).** At every size assignment, evaluation of the
instantiated program never leaves its static instance set. -/
theorem instance_sound_symbolic (E : EffCtx) (sz : Sizes) (ρ : Nat → Nat) (u n : Nat)
    {t r : Tm} {l : List Nat} (hc : Closed t) (hk : Known t)
    (h : eval E n (instantiate sz ρ t) = some (r, l)) :
    ∀ i ∈ staticInst u r, i ∈ staticInst u (instantiate sz ρ t) :=
  instance_sound E u n (fun y => (occ_instantiate sz ρ y t).trans (hc y))
    (known_instantiate sz ρ hk) h

/-- **Thm 1(a), symbolic (count).** Without conditionals, for a first-order result, the number
of instances at every size assignment is the polynomial `scount` evaluated there. -/
theorem instance_count_symbolic (E : EffCtx) (sz : Sizes) (ρ : Nat → Nat) (u n : Nat)
    {t r : Tm} {l : List Nat} (hc : Closed t) (hk : Known t) (hn : NoIte t)
    (h : eval E n (instantiate sz ρ t) = some (r, l)) (hf : Flat r) :
    (instances u r).length = (scount sz u t).eval ρ := by
  rw [scount_eval]
  exact (instance_exact_flat E u n (fun y => (occ_instantiate sz ρ y t).trans (hc y))
    (known_instantiate sz ρ hk) (noIte_instantiate sz ρ hn) h hf).length_eq

/-- the grade of a variable at every size assignment is its symbolic grade evaluated there -/
theorem grade_symbolic (sz : Sizes) (ρ : Nat → Nat) (x : Nat) (t : Tm) :
    grade x (instantiate sz ρ t) = (sgrade sz x t).eval ρ :=
  (sgrade_eval sz ρ t x).symm

end Hopfkin
