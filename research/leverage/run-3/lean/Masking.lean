/-
Key step of card 01 (no masking), stated abstractly.
A commutative algebra over ℚ with derivations `D a` such that
* every element is killed by all sufficiently long words of derivations, and
* an element killed by every `D a` is a scalar
has no zero divisors. For counted logs, `D a` is "the next event is an `a`".
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

namespace Masking

/-- An additive map satisfying Leibniz's rule. -/
structure Deriv (A : Type*) [CommRing A] extends A →+ A where
  leibniz : ∀ x y, toFun (x * y) = x * toFun y + toFun x * y

variable {A : Type*} [CommRing A] {ι : Type*}

instance : CoeFun (Deriv A) (fun _ => A → A) := ⟨fun d => d.toFun⟩

theorem Deriv.zero (d : Deriv A) : d 0 = 0 := d.toAddMonoidHom.map_zero
theorem Deriv.add (d : Deriv A) (x y : A) : d (x + y) = d x + d y := d.toAddMonoidHom.map_add x y

variable (D : ι → Deriv A)

/-- Apply a word of derivations, first letter first. -/
def word : List ι → A → A
  | [], x => x
  | a :: w, x => word w (D a x)

theorem iter_zero (d : Deriv A) (n : ℕ) : d^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, d.zero, ih]

theorem iter_add (d : Deriv A) (n : ℕ) (x y : A) :
    d^[n] (x + y) = d^[n] x + d^[n] y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, d.add, ih]

/-- The top term of the iterated Leibniz rule. -/
theorem top_leibniz (d : Deriv A) : ∀ (k N M : ℕ), N + M = k → ∀ x y : A,
    d^[N + 1] x = 0 → d^[M + 1] y = 0 →
    d^[k] (x * y) = ((N + M).choose N : A) * (d^[N] x * d^[M] y) := by
  intro k
  induction k with
  | zero =>
    intro N M h x y _ _
    obtain ⟨rfl, rfl⟩ : N = 0 ∧ M = 0 := by omega
    simp
  | succ k ih =>
    intro N M h x y hx hy
    have hd : d (x * y) = x * d y + d x * y := d.leibniz x y
    rw [Function.iterate_succ_apply, hd, iter_add]
    rcases N with _ | N
    · have hx0 : d x = 0 := by simpa using hx
      rcases M with _ | M
      · omega
      · rw [ih 0 M (by omega) x (d y) hx (by simpa [Function.iterate_succ_apply] using hy), hx0,
          zero_mul, iter_zero]
        simp [Function.iterate_succ_apply]
    · rcases M with _ | M
      · have hy0 : d y = 0 := by simpa using hy
        rw [hy0, mul_zero, iter_zero,
          ih N 0 (by omega) (d x) y (by simpa [Function.iterate_succ_apply] using hx) hy]
        simp [Function.iterate_succ_apply]
      · rw [ih (N + 1) M (by omega) x (d y) hx (by simpa [Function.iterate_succ_apply] using hy),
          ih N (M + 1) (by omega) (d x) y (by simpa [Function.iterate_succ_apply] using hx) hy]
        have p : (N + 1 + (M + 1)).choose (N + 1)
            = (N + (M + 1)).choose N + (N + 1 + M).choose (N + 1) := by
          rw [show N + 1 + (M + 1) = (N + (M + 1)) + 1 by omega, Nat.choose_succ_succ,
            show N + (M + 1) = N + 1 + M by omega]
        rw [p]
        simp only [Function.iterate_succ_apply]
        push_cast
        ring

theorem word_iter (a : ι) (N : ℕ) (w : List ι) (x : A) :
    word D w ((D a)^[N] x) = word D (List.replicate N a ++ w) x := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply, ih]; rfl

variable [Algebra ℚ A]

theorem smul_cancel {q : ℚ} (hq : q ≠ 0) {a : A} (h : q • a = 0) : a = 0 := by
  have : (q⁻¹ * q) • a = 0 := by rw [mul_smul, h, smul_zero]
  rwa [inv_mul_cancel₀ hq, one_smul] at this

theorem no_zero_divisors
    (scalar : ∀ x : A, (∀ a, D a x = 0) → ∃ q : ℚ, x = algebraMap ℚ A q) :
    ∀ (k n m : ℕ), n + m ≤ k → ∀ x y : A,
      (∀ w : List ι, n ≤ w.length → word D w x = 0) →
      (∀ w : List ι, m ≤ w.length → word D w y = 0) →
      x * y = 0 → x = 0 ∨ y = 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro n m h x y hx _ _
    exact Or.inl (hx [] (by simp; omega))
  | succ k ih =>
    intro n m h x y hx hy hxy
    by_contra hne
    obtain ⟨x0, y0⟩ := not_or.mp hne
    have key : ∀ a, D a x = 0 ∧ D a y = 0 := by
      intro a
      have ex : ∃ N, (D a)^[N + 1] x = 0 := ⟨n, by
        have := word_iter D a (n + 1) [] x
        rw [show (D a)^[n+1] x = word D [] ((D a)^[n+1] x) from rfl, this]
        exact hx _ (by simp)⟩
      have ey : ∃ M, (D a)^[M + 1] y = 0 := ⟨m, by
        have := word_iter D a (m + 1) [] y
        rw [show (D a)^[m+1] y = word D [] ((D a)^[m+1] y) from rfl, this]
        exact hy _ (by simp)⟩
      have top : ∀ (z : A) (z0 : z ≠ 0) (e : ∃ N, (D a)^[N + 1] z = 0),
          (D a)^[Nat.find e] z ≠ 0 := by
        intro z z0 e
        rcases h' : Nat.find e with _ | N
        · simpa using z0
        · exact Nat.find_min e (by omega)
      have hN := top x x0 ex
      have hM := top y y0 ey
      have sN := Nat.find_spec ex
      have sM := Nat.find_spec ey
      generalize Nat.find ex = N at hN sN
      generalize Nat.find ey = M at hM sM
      have t := top_leibniz (D a) (N + M) N M rfl x y sN sM
      rw [hxy, iter_zero] at t
      have prod : (D a)^[N] x * (D a)^[M] y = 0 := by
        have c : ((N + M).choose N : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right N M)).ne'
        have t' : ((N + M).choose N : ℚ) • ((D a)^[N] x * (D a)^[M] y) = 0 := by
          rw [Algebra.smul_def, map_natCast]; exact t.symm
        exact smul_cancel c t'
      have hNM : N + M = 0 := by
        by_contra pos
        have := ih (n - N) (m - M) (by
            have : N < n ∨ n ≤ N := lt_or_ge _ _
            have hNn : N < n := by
              by_contra q
              apply hN
              rw [show (D a)^[N] x = word D [] ((D a)^[N] x) from rfl, word_iter]
              exact hx _ (by simp; omega)
            have hMm : M < m := by
              by_contra q
              apply hM
              rw [show (D a)^[M] y = word D [] ((D a)^[M] y) from rfl, word_iter]
              exact hy _ (by simp; omega)
            omega) _ _
          (fun w hw => by rw [word_iter]; exact hx _ (by simp; omega))
          (fun w hw => by rw [word_iter]; exact hy _ (by simp; omega)) prod
        exact this.elim hN hM
      obtain ⟨rfl, rfl⟩ : N = 0 ∧ M = 0 := by omega
      exact ⟨by simpa using sN, by simpa using sM⟩
    obtain ⟨q, rfl⟩ := scalar x fun a => (key a).1
    rw [← Algebra.smul_def] at hxy
    by_cases h0 : q = 0
    · exact x0 (by rw [h0, map_zero])
    · exact y0 (smul_cancel h0 hxy)

/-- Background work `r` cannot mask a difference between `p` and `q`. -/
theorem no_masking
    (scalar : ∀ x : A, (∀ a, D a x = 0) → ∃ q : ℚ, x = algebraMap ℚ A q)
    (nilp : ∀ x : A, ∃ n, ∀ w : List ι, n ≤ w.length → word D w x = 0)
    {p q r : A} (hr : r ≠ 0) (h : p * r = q * r) : p = q := by
  obtain ⟨n, hn⟩ := nilp (p - q)
  obtain ⟨m, hm⟩ := nilp r
  have := no_zero_divisors D scalar (n + m) n m le_rfl (p - q) r hn hm (by rw [sub_mul, h, sub_self])
  exact sub_eq_zero.mp (this.resolve_right hr)

end Masking

#print axioms Masking.no_masking
