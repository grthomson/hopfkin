/-
P17. Recovering linked observations with signed stage-word counts.

A level is the number of completed stages of one occurrence, from 0
to n. A jump between two internal levels is silent as far as dependency
checks are concerned. Commutators isolate jumps belonging to one and
the same occurrence, even when many occurrences carry the same label.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Hopfkin.Dissect.Stages

open Classical

variable {A L : Type}

/-- Occurrences are named internally. Only their labels are observed. -/
structure Program (A L : Type) where
  label : A → L
  before : A → A → Prop

abbrev Val (A : Type) := (A → ℕ) → ℤ
abbrev Letter (L : Type) := L × ℕ

namespace Program

variable (P : Program A L) (n : ℕ)

def enabled (a : L) (i : ℕ) (x : A) (s : A → ℕ) : Prop :=
  P.label x = a ∧ s x = i ∧ (i = 0 → ∀ y, P.before y x → s y = n)

noncomputable def put (s : A → ℕ) (x : A) (j : ℕ) : A → ℕ :=
  fun y => if y = x then j else s y

noncomputable def one (a : L) (i j : ℕ) (x : A) (F : Val A) : Val A :=
  fun s => if P.enabled n a i x s then F (put s x j) else 0

private theorem enabled_other {s : A → ℕ} {a : L} {x y : A} {i j k : ℕ}
    (h : x ≠ y) (hy : P.enabled n a j y s) (safe : i ≠ 0 ∨ (j ≠ n ∧ k ≠ n)) :
    P.enabled n a i x (put s y k) ↔ P.enabled n a i x s := by
  have same (z : A) (hi : i = 0) : put s y k z = n ↔ s z = n := by
    by_cases hz : z = y
    · subst z
      obtain ⟨hj, hk⟩ := safe.resolve_left (fun hi' => hi' hi)
      simp [put, hy.2.1, hj, hk]
    · simp [put, hz]
  refine ⟨fun b => ⟨b.1, by simpa [put, h] using b.2.1, ?_⟩,
    fun b => ⟨b.1, by simpa [put, h] using b.2.1, ?_⟩⟩
  · exact fun hi z hz => (same z hi).mp (b.2.2 hi z hz)
  · exact fun hi z hz => (same z hi).mpr (b.2.2 hi z hz)

-- On distinct occurrences the two moves commute. On the diagonal
-- only the forward order can fire, and it carries out the direct jump.
private theorem local_cancel (a : L) (x y : A) (F : Val A) (s : A → ℕ)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hkn : k ≤ n)
    (safe : i ≠ 0 ∨ k ≠ n) :
    P.one n a i j x (P.one n a j k y F) s -
      P.one n a j k y (P.one n a i j x F) s =
    if y = x then P.one n a i k x F s else 0 := by
  have hj : j ≠ 0 := by omega
  by_cases e : y = x
  · subst y
    have rev : ¬ P.enabled n a i x (put s x k) := by
      intro h
      have : k = i := by simpa [put] using h.2.1
      omega
    by_cases hx : P.enabled n a i x s
    · have fwd : P.enabled n a j x (put s x j) :=
        ⟨hx.1, by simp [put], fun h => (hj h).elim⟩
      have twice : put (put s x j) x k = put s x k := by
        funext z
        by_cases h : z = x <;> simp [put, h]
      simp [one, hx, rev, fwd, twice]
    · simp [one, hx, rev]
  · have swap : put (put s x j) y k = put (put s y k) x j := by
      funext z
      by_cases h : z = y
      · subst z; simp [put, e]
      · simp [put, h]
    have s' : i ≠ 0 ∨ (j ≠ n ∧ k ≠ n) := by omega
    by_cases hx : P.enabled n a i x s
    · have a1 := P.enabled_other n (i := j) (k := j) e hx (.inl hj)
      by_cases hy : P.enabled n a j y s
      · have a2 := P.enabled_other n (i := i) (k := k) (Ne.symm e) hy s'
        simp [one, hx, hy, e, a1, a2, swap]
      · simp [one, hx, hy, e, a1]
    · by_cases hy : P.enabled n a j y s
      · have a2 := P.enabled_other n (i := i) (k := k) (Ne.symm e) hy s'
        simp [one, hx, hy, e, a2]
      · simp [one, hx, hy, e]

variable [Fintype A]

noncomputable def jump (a : L) (i j : ℕ) (F : Val A) : Val A :=
  fun s => ∑ x, P.one n a i j x F s

theorem jump_sub (a : L) (i j : ℕ) (F G : Val A) :
    P.jump n a i j (F - G) = P.jump n a i j F - P.jump n a i j G := by
  funext s
  simp only [jump, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P.enabled n a i x s <;> simp [one, h]

/-- The side condition prevents a finish enabling a new dependent start. -/
theorem commutator (a : L) (F : Val A) {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hkn : k ≤ n) (safe : i ≠ 0 ∨ k ≠ n) :
    P.jump n a i j (P.jump n a j k F) - P.jump n a j k (P.jump n a i j F) =
      P.jump n a i k F := by
  funext s
  have expand (u v w z : ℕ) :
      P.jump n a u v (P.jump n a w z F) s =
        ∑ x, ∑ y, P.one n a u v x (P.one n a w z y F) s := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : P.enabled n a u x s <;> simp [one, h, jump]
  rw [Pi.sub_apply, expand, expand j k i j, Finset.sum_comm (f := fun y x =>
    P.one n a j k y (P.one n a i j x F) s), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  simp only [P.local_cancel n a x _ F s hij hjk hkn safe]
  simp

end Program

/-- A signed test built solely from individual staged words and subtraction. -/
inductive Test (L : Type) where
  | word (w : List (Letter L))
  | diff (p q : Test L)

namespace Test

def prepend (w : List (Letter L)) : Test L → Test L
  | .word u => .word (w ++ u)
  | .diff p q => .diff (prepend w p) (prepend w q)

def prod : Test L → Test L → Test L
  | .word w, q => prepend w q
  | .diff p p', q => .diff (prod p q) (prod p' q)

def bracket (p q : Test L) : Test L := .diff (prod p q) (prod q p)

def atom (a : L) (i : ℕ) : Test L := .word [(a,i)]

-- Internal registers are numbered 1,...,n-1.
def enter (a : L) : ℕ → Test L
  | 0 => .word []
  | h+1 => if h = 0 then atom a 1 else bracket (enter a h) (atom a (h+1))

def leave (a : L) (i : ℕ) : ℕ → Test L
  | 0 => .word []
  | d+1 => if d = 0 then atom a (i+1) else bracket (atom a (i+1)) (leave a (i+1) d)

variable [Fintype A] (P : Program A L) (n : ℕ)

noncomputable def runWord : List (Letter L) → Val A → Val A
  | [], F => F
  | (a,i) :: w, F => P.jump n a (i-1) i (runWord w F)

noncomputable def eval : Test L → Val A → Val A
  | .word w, F => runWord P n w F
  | .diff p q, F => eval p F - eval q F

theorem word_sub (w : List (Letter L)) (F G : Val A) :
    runWord P n w (F-G) = runWord P n w F - runWord P n w G := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [runWord, runWord, runWord, ih, P.jump_sub]

theorem eval_prepend (w : List (Letter L)) (q : Test L) (F : Val A) :
    eval P n (prepend w q) F = runWord P n w (eval P n q F) := by
  induction q with
  | word u =>
    simp only [prepend, eval]
    induction w with
    | nil => rfl
    | cons l w ih => rw [List.cons_append, runWord, runWord, ih]
  | diff p q hp hq => rw [prepend, eval, hp, hq, eval, word_sub]

theorem eval_prod (p q : Test L) (F : Val A) :
    eval P n (prod p q) F = eval P n p (eval P n q F) := by
  induction p with
  | word w => exact eval_prepend P n w q F
  | diff p p' hp hp' => rw [prod, eval, hp, hp', eval]

theorem eval_bracket (p q : Test L) (F : Val A) :
    eval P n (bracket p q) F =
      eval P n p (eval P n q F) - eval P n q (eval P n p F) := by
  rw [bracket, eval, eval_prod, eval_prod]

theorem eval_enter (a : L) {h : ℕ} (pos : 0 < h) (inside : h < n) (F : Val A) :
    eval P n (enter a h) F = P.jump n a 0 h F := by
  induction h generalizing F with
  | zero => omega
  | succ h ih =>
    by_cases z : h = 0
    · subst h; rfl
    rw [enter, if_neg z, eval_bracket, ih (by omega) (by omega),
      ih (by omega) (by omega)]
    exact P.commutator n a F (j := h) (by omega) (by omega) (by omega) (.inr (by omega))

theorem eval_leave (a : L) {i d : ℕ} (pos : 0 < i) (len : 0 < d) (bound : i+d ≤ n)
    (F : Val A) :
    eval P n (leave a i d) F = P.jump n a i (i+d) F := by
  induction d generalizing i F with
  | zero => omega
  | succ d ih =>
    by_cases z : d = 0
    · subst d; rfl
    rw [leave, if_neg z, eval_bracket, ih (by omega) (by omega) (by omega),
      ih (by omega) (by omega) (by omega), show i+1+d = i+(d+1) by omega]
    exact P.commutator n a F (j := i+1) (by omega) (by omega) (by omega) (.inl (by omega))

end Test

inductive Endpoint (L : Type) where
  | start (a : L) (reg : ℕ)
  | finish (a : L) (reg : ℕ)

namespace Endpoint

def reg : Endpoint L → ℕ
  | .start _ i | .finish _ i => i

def compile (n : ℕ) : List (Endpoint L) → Test L
  | [] => .word []
  | .start a i :: w => Test.prod (Test.enter a i) (compile n w)
  | .finish a i :: w => Test.prod (Test.leave a i (n-i)) (compile n w)

variable [Fintype A] (P : Program A L) (n : ℕ)

noncomputable def run : List (Endpoint L) → Val A → Val A
  | [], F => F
  | .start a i :: w, F => P.jump n a 0 i (run w F)
  | .finish a i :: w, F => P.jump n a i n (run w F)

/-- Uniform in both the initial state and the final continuation. -/
theorem compile_correct (w : List (Endpoint L))
    (good : ∀ e ∈ w, 0 < e.reg ∧ e.reg < n) (F : Val A) :
    Test.eval P n (compile n w) F = run P n w F := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨lo, hi⟩ := good e List.mem_cons_self
    have tail := ih (fun l hl => good l (List.mem_cons_of_mem _ hl))
    cases e with
    | start a i =>
      change 0 < i at lo
      change i < n at hi
      rw [compile, Test.eval_prod, tail, Test.eval_enter P n a lo hi, run]
    | finish a i =>
      change 0 < i at lo
      change i < n at hi
      rw [compile, Test.eval_prod, tail, Test.eval_leave P n a lo (by omega) (by omega),
        show i + (n-i) = n by omega, run]

end Endpoint

/-- A linear identity on counts of stage words implies the same identity
on register-labelled ST tests. Different summands can use different carriers. -/
theorem recover {I : Type} [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]
    (P : ∀ i, Program (X i) L) (c : I → ℤ) (n : ℕ)
    (s : ∀ i, X i → ℕ) (F : ∀ i, Val (X i))
    (zero : ∀ u, (∑ i, c i * Test.runWord (P i) n u (F i) (s i)) = 0)
    (w : List (Endpoint L)) (good : ∀ e ∈ w, 0 < e.reg ∧ e.reg < n) :
    (∑ i, c i * Endpoint.run (P i) n w (F i) (s i)) = 0 := by
  have lift (t : Test L) : (∑ i, c i * Test.eval (P i) n t (F i) (s i)) = 0 := by
    induction t with
    | word u => exact zero u
    | diff t u ht hu =>
      simp only [Test.eval, Pi.sub_apply, Int.mul_sub, Finset.sum_sub_distrib, ht, hu, sub_self]
  simp_rw [← Endpoint.compile_correct _ n w good]
  exact lift _

end Hopfkin.Dissect.Stages
