/-
Card 01 for counted logs, complete.

* `Series L`: any rational weighting of words over `L`, finite or not.
* `mul`: the shuffle product, by the first letter of the word. `mul_word` checks it against the
  usual list of all shuffles of two words.
* `mul_ne_zero`, `cancel`: no zero divisors, hence cancellation.
* `Prog`, `log`, `Mix`: finite labelled strict orders, their runs counted by labels, and finite
  rational mixtures. `log_par`: the counts of `P ∥ R` are the shuffle of the counts.
* `background_cannot_mask`: the theorem for mixtures of programs.
* `calibrate`: one run of a known job identifies an unknown background for later use.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open Classical

namespace Masking

abbrev Series (L : Type*) := List L → ℚ

variable {L : Type*}

/-- what is counted after a first letter `a` -/
def D (a : L) (f : Series L) : Series L := fun w => f (a :: w)

def sh : List L → Series L → Series L → ℚ
  | [], f, g => f [] * g []
  | a :: w, f, g => sh w (D a f) g + sh w f (D a g)

/-- shuffle product -/
def mul (f g : Series L) : Series L := fun w => sh w f g

theorem D_mul (a : L) (f g : Series L) : D a (mul f g) = mul (D a f) g + mul f (D a g) := rfl
theorem D_add (a : L) (f g : Series L) : D a (f + g) = D a f + D a g := rfl
theorem D_smul (a : L) (c : ℚ) (f : Series L) : D a (c • f) = c • D a f := rfl
theorem D_zero (a : L) : D a (0 : Series L) = 0 := rfl

theorem mul_add_left (f f' g : Series L) : mul (f + f') g = mul f g + mul f' g := by
  funext w
  show sh w _ _ = sh w _ _ + sh w _ _
  induction w generalizing f f' g with
  | nil => simp only [sh, Pi.add_apply]; ring
  | cons a w ih => simp only [sh, D_add, ih]; ring

theorem mul_add_right (f g g' : Series L) : mul f (g + g') = mul f g + mul f g' := by
  funext w
  show sh w _ _ = sh w _ _ + sh w _ _
  induction w generalizing f g g' with
  | nil => simp only [sh, Pi.add_apply]; ring
  | cons a w ih => simp only [sh, D_add, ih]; ring

theorem mul_smul_left (c : ℚ) (f g : Series L) : mul (c • f) g = c • mul f g := by
  funext w
  show sh w _ _ = c * sh w _ _
  induction w generalizing f g with
  | nil => simp only [sh, Pi.smul_apply, smul_eq_mul]; ring
  | cons a w ih => simp only [sh, D_smul, ih]; ring

theorem mul_smul_right (c : ℚ) (f g : Series L) : mul f (c • g) = c • mul f g := by
  funext w
  show sh w _ _ = c * sh w _ _
  induction w generalizing f g with
  | nil => simp only [sh, Pi.smul_apply, smul_eq_mul]; ring
  | cons a w ih => simp only [sh, D_smul, ih]; ring

theorem mul_zero_left (g : Series L) : mul 0 g = 0 := by
  have := mul_smul_left 0 0 g; simpa using this
theorem mul_zero_right (f : Series L) : mul f 0 = 0 := by
  have := mul_smul_right 0 f 0; simpa using this

theorem mul_comm' (f g : Series L) : mul f g = mul g f := by
  funext w
  show sh w _ _ = sh w _ _
  induction w generalizing f g with
  | nil => simp only [sh]; ring
  | cons a w ih => simp only [sh, ih (D a f) g, ih f (D a g)]; ring

/-! ### Comparison with shuffles of words -/

/-- all shuffles of two words, with repetition -/
def shuffles : List L → List L → List (List L)
  | [], v => [v]
  | u, [] => [u]
  | a :: u, b :: v => (shuffles u (b :: v)).map (a :: ·) ++ (shuffles (a :: u) v).map (b :: ·)
termination_by u v => u.length + v.length

/-- a single word -/
noncomputable def word (u : List L) : Series L := fun w => if w = u then 1 else 0

theorem D_word_nil (a : L) : D a (word []) = 0 := by funext w; simp [D, word]
theorem D_word_cons (a b : L) (u : List L) :
    D a (word (b :: u)) = if a = b then word u else 0 := by
  funext w; by_cases h : a = b <;> simp [D, word, h]

theorem count_map_cons (a b : L) (w : List L) (l : List (List L)) :
    (l.map (b :: ·)).count (a :: w) = if a = b then l.count w else 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : a = b
    · subst h; simp
    · have : ¬ b = a := fun q => h q.symm
      simp [h, this]

theorem count_map_nil (b : L) (l : List (List L)) : (l.map (b :: ·)).count [] = 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

theorem mul_word (u v w : List L) : mul (word u) (word v) w = ((shuffles u v).count w : ℚ) := by
  show sh w _ _ = _
  induction w generalizing u v with
  | nil =>
    cases u <;> cases v <;> simp [sh, word, shuffles, count_map_nil]
  | cons a w ih =>
    have z1 : ∀ g : Series L, sh w 0 g = 0 := fun g => congrFun (mul_zero_left g) w
    have z2 : ∀ g : Series L, sh w g 0 = 0 := fun g => congrFun (mul_zero_right g) w
    rcases u with _ | ⟨b, u⟩ <;> rcases v with _ | ⟨c, v⟩
    · simp [sh, D_word_nil, z1, z2, shuffles]
    · have := ih [] v
      simp only [sh, D_word_nil, D_word_cons, z1, zero_add]
      by_cases h : a = c
      · subst h; simp only [if_true, this, shuffles]; simp [List.count_cons]
      · have h' : ¬ c = a := fun q => h q.symm
        simp [h, h', z2, shuffles, List.count_cons]
    · have := ih u []
      simp only [sh, D_word_nil, D_word_cons, z2, add_zero]
      by_cases h : a = b
      · subst h
        have e : shuffles u ([] : List L) = [u] := by cases u <;> simp [shuffles]
        simp only [if_true, this, shuffles, e]; simp [List.count_cons]
      · have h' : ¬ b = a := fun q => h q.symm
        simp [h, h', z1, shuffles, List.count_cons]
    · simp only [sh, D_word_cons, shuffles, List.count_append, count_map_cons]
      by_cases h : a = b <;> by_cases h' : a = c <;> simp [h, h', z1, z2, ih]
      all_goals (try subst h) <;> (try subst h') <;> simp_all

/-! ### No zero divisors -/

theorem iter_zero (a : L) (k : ℕ) : (D a)^[k] (0 : Series L) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, D_zero, ih]

theorem iter_add (a : L) (k : ℕ) (x y : Series L) :
    (D a)^[k] (x + y) = (D a)^[k] x + (D a)^[k] y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, D_add, ih]

/-- the surviving term of the iterated Leibniz rule -/
theorem top_leibniz (a : L) : ∀ (k N M : ℕ), N + M = k → ∀ x y : Series L,
    (D a)^[N + 1] x = 0 → (D a)^[M + 1] y = 0 →
    (D a)^[k] (mul x y) = ((N + M).choose N : ℚ) • mul ((D a)^[N] x) ((D a)^[M] y) := by
  intro k
  induction k with
  | zero =>
    intro N M h x y _ _
    obtain ⟨rfl, rfl⟩ : N = 0 ∧ M = 0 := by omega
    simp
  | succ k ih =>
    intro N M h x y hx hy
    rw [Function.iterate_succ_apply, D_mul, iter_add]
    rcases N with _ | N
    · have hx0 : D a x = 0 := hx
      rcases M with _ | M
      · omega
      · rw [ih 0 M (by omega) x (D a y) hx hy, hx0, mul_zero_left, iter_zero]
        simp
    · rcases M with _ | M
      · have hy0 : D a y = 0 := hy
        rw [hy0, mul_zero_right, iter_zero, ih N 0 (by omega) (D a x) y hx hy]
        simp
      · rw [ih (N + 1) M (by omega) x (D a y) hx hy, ih N (M + 1) (by omega) (D a x) y hx hy]
        have p : (N + 1 + (M + 1)).choose (N + 1)
            = (N + (M + 1)).choose N + (N + 1 + M).choose (N + 1) := by
          rw [show N + 1 + (M + 1) = (N + (M + 1)) + 1 by omega, Nat.choose_succ_succ,
            show N + (M + 1) = N + 1 + M by omega]
        rw [p, Nat.cast_add, add_smul]
        simp only [Function.iterate_succ_apply]

/-- supported on words of length `n` -/
def Homog (n : ℕ) (x : Series L) : Prop := ∀ w, w.length ≠ n → x w = 0

theorem iter_apply (a : L) (k : ℕ) (x : Series L) (w : List L) :
    (D a)^[k] x w = x (List.replicate k a ++ w) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih]; rfl

theorem Homog.iter {n : ℕ} {x : Series L} (h : Homog n x) (a : L) (k : ℕ) :
    Homog (n - k) ((D a)^[k] x) := by
  intro w hw
  rw [iter_apply]
  by_cases hk : k ≤ n
  · exact h _ (by simp; omega)
  · exact h _ (by simp; omega)

theorem Homog.kill {n : ℕ} {x : Series L} (h : Homog n x) (a : L) : (D a)^[n + 1] x = 0 := by
  funext w; rw [iter_apply]; exact h _ (by simp; omega)

theorem exists_top (a : L) {n : ℕ} {x : Series L} (h : Homog n x) (x0 : x ≠ 0) :
    ∃ N, N ≤ n ∧ (D a)^[N] x ≠ 0 ∧ (D a)^[N + 1] x = 0 := by
  have ex : ∃ N, (D a)^[N + 1] x = 0 := ⟨n, h.kill a⟩
  refine ⟨Nat.find ex, Nat.find_le (h.kill a), ?_, Nat.find_spec ex⟩
  rcases h' : Nat.find ex with _ | N
  · simpa using x0
  · exact Nat.find_min ex (by omega)

theorem homog_ne_zero : ∀ (k n m : ℕ), n + m = k → ∀ x y : Series L,
    Homog n x → Homog m y → x ≠ 0 → y ≠ 0 → mul x y ≠ 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n m h x y hx hy x0 y0 hxy
    -- one letter that makes progress on one side is enough
    have step : ∀ a : L, D a x ≠ 0 ∨ D a y ≠ 0 → False := by
      intro a ha
      obtain ⟨N, hNn, hN, sN⟩ := exists_top a hx x0
      obtain ⟨M, hMm, hM, sM⟩ := exists_top a hy y0
      have pos : N + M ≠ 0 := by
        intro z
        obtain ⟨rfl, rfl⟩ : N = 0 ∧ M = 0 := by omega
        exact ha.elim (fun q => q sN) (fun q => q sM)
      have t := top_leibniz a (N + M) N M rfl x y sN sM
      rw [hxy, iter_zero] at t
      have c : ((N + M).choose N : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right N M)).ne'
      have z : mul ((D a)^[N] x) ((D a)^[M] y) = 0 := by
        funext w
        have := congrFun t w
        simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
        exact (mul_eq_zero.mp this.symm).resolve_left c
      exact ih _ (by omega) (n - N) (m - M) rfl _ _ (hx.iter a N) (hy.iter a M) hN hM z
    obtain ⟨u, hu⟩ := Function.ne_iff.mp x0
    obtain ⟨v, hv⟩ := Function.ne_iff.mp y0
    rcases u with _ | ⟨a, u⟩
    · rcases v with _ | ⟨b, v⟩
      · have := congrFun hxy []
        exact (mul_ne_zero hu hv) this
      · exact step b (Or.inr fun q => hv (congrFun q v))
    · exact step a (Or.inl fun q => hu (congrFun q u))

/-- the part of length `n` -/
def part (n : ℕ) (x : Series L) : Series L := fun w => if w.length = n then x w else 0

theorem low (w : List L) : ∀ (n m : ℕ) (x y : Series L), (∀ u, u.length < n → x u = 0) →
    (∀ v, v.length < m → y v = 0) →
    (w.length < n + m → sh w x y = 0) ∧
    (w.length = n + m → sh w x y = sh w (part n x) (part m y)) := by
  induction w with
  | nil =>
    intro n m x y hx hy
    constructor
    · intro h
      simp only [List.length_nil] at h
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [sh, hy [] (by simpa using h)]
      · simp [sh, hx [] (by simpa using hn)]
    · intro h
      simp only [List.length_nil] at h
      obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
      simp [sh, part]
  | cons a w ih =>
    intro n m x y hx hy
    have dx : ∀ u : List L, u.length < n - 1 → D a x u = 0 :=
      fun u hu => hx _ (by simp; omega)
    have dy : ∀ v : List L, v.length < m - 1 → D a y v = 0 :=
      fun v hv => hy _ (by simp; omega)
    have Dp : ∀ (k : ℕ) (z : Series L), D a (part (k + 1) z) = part k (D a z) := by
      intro k z; funext u; simp [D, part]
    have D0 : ∀ z : Series L, D a (part 0 z) = 0 := by
      intro z; funext u; simp [D, part]
    constructor
    · intro h
      simp only [List.length_cons] at h
      simp only [sh]
      rw [(ih (n - 1) m _ y dx hy).1 (by omega), (ih n (m - 1) x _ hx dy).1 (by omega), add_zero]
    · intro h
      simp only [List.length_cons] at h
      simp only [sh]
      congr 1
      · rcases n with _ | n
        · rw [D0, (ih 0 m _ y (fun u hu => absurd hu (by omega)) hy).1 (by omega)]
          exact (congrFun (mul_zero_left _) w).symm
        · rw [Dp]; exact (ih n m _ y dx hy).2 (by omega)
      · rcases m with _ | m
        · rw [D0, (ih n 0 x _ hx (fun u hu => absurd hu (by omega))).1 (by omega)]
          exact (congrFun (mul_zero_right _) w).symm
        · rw [Dp]; exact (ih n m x _ hx dy).2 (by omega)

theorem part_homog (n : ℕ) (x : Series L) : Homog n (part n x) := by
  intro w h; simp [part, h]

theorem exists_least {x : Series L} (x0 : x ≠ 0) :
    ∃ n, part n x ≠ 0 ∧ ∀ u, u.length < n → x u = 0 := by
  obtain ⟨u, hu⟩ := Function.ne_iff.mp x0
  have ex : ∃ n, ∃ u : List L, u.length = n ∧ x u ≠ 0 := ⟨_, u, rfl, hu⟩
  refine ⟨Nat.find ex, ?_, ?_⟩
  · obtain ⟨v, hv, hxv⟩ := Nat.find_spec ex
    intro z
    have := congrFun z v
    simp only [part, hv, if_true, Pi.zero_apply] at this
    exact hxv this
  · intro v hv
    by_contra q
    exact Nat.find_min ex hv ⟨v, rfl, q⟩

/-- The shuffle product of two nonzero weightings of words, finite or infinite, is nonzero. -/
theorem mul_ne_zero' {x y : Series L} (x0 : x ≠ 0) (y0 : y ≠ 0) : mul x y ≠ 0 := by
  obtain ⟨n, hn, ln⟩ := exists_least x0
  obtain ⟨m, hm, lm⟩ := exists_least y0
  have h := homog_ne_zero _ n m rfl _ _ (part_homog n x) (part_homog m y) hn hm
  obtain ⟨w, hw⟩ := Function.ne_iff.mp h
  intro z
  apply hw
  by_cases hl : w.length = n + m
  · have := (low w n m x y ln lm).2 hl
    exact this.symm.trans (congrFun z w)
  · -- a product of homogeneous series is homogeneous
    have hom : ∀ (w : List L) (n m : ℕ) (x y : Series L), Homog n x → Homog m y →
        w.length ≠ n + m → sh w x y = 0 := by
      intro w
      induction w with
      | nil =>
        intro n m x y hx hy h
        simp only [List.length_nil] at h
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [sh, hy [] (by simp; omega)]
        · simp [sh, hx [] (by simp; omega)]
      | cons a w ih =>
        intro n m x y hx hy h
        simp only [List.length_cons] at h
        have e1 : sh w (D a x) y = 0 := by
          rcases n with _ | n
          · have : D a x = 0 := hx.kill a
            rw [this]; exact congrFun (mul_zero_left _) w
          · exact ih n m _ y (hx.iter a 1) hy (by omega)
        have e2 : sh w x (D a y) = 0 := by
          rcases m with _ | m
          · have : D a y = 0 := hy.kill a
            rw [this]; exact congrFun (mul_zero_right _) w
          · exact ih n m x _ hx (hy.iter a 1) (by omega)
        simp only [sh, e1, e2, add_zero]
    exact hom w n m _ _ (part_homog n x) (part_homog m y) hl

theorem cancel {p q r : Series L} (hr : r ≠ 0) (h : mul p r = mul q r) : p = q := by
  by_contra ne
  have d : p + (-1 : ℚ) • q ≠ 0 := by
    intro z
    apply ne
    funext w
    have := congrFun z w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linarith
  apply mul_ne_zero' d hr
  rw [mul_add_left, mul_smul_left, h]
  funext w
  simp

/-- A known job `p` beside an unknown background `r` identifies `r`; so any other job `q` observed
beside the same background is identified too. -/
theorem calibrate {p q q' r r' : Series L} (hp : p ≠ 0) (hr : r ≠ 0)
    (h1 : mul p r = mul p r') (h2 : mul q r = mul q' r') : r = r' ∧ q = q' := by
  have e : r = r' := cancel hp (by rw [mul_comm' r p, mul_comm' r' p, h1])
  subst e
  exact ⟨rfl, cancel hr h2⟩

/-! ### Programs -/

/-- a finite set of labelled tasks with a relation, `lt x y`: `y` needs `x` -/
structure Prog (L : Type) where
  α : Type
  fin : Fintype α
  lt : α → α → Prop
  lab : α → L

instance {L : Type} (P : Prog L) : Fintype P.α := P.fin

variable {Λ : Type}

/-- `x` can run when just the tasks of `s` remain -/
def Prog.Enabled (P : Prog Λ) (s : Finset P.α) (x : P.α) : Prop := ∀ y ∈ s, ¬ P.lt y x

/-- number of ways to run the tasks of `s`, one enabled task at a time, reading the labels `w` -/
noncomputable def runs (P : Prog Λ) : List Λ → Finset P.α → ℚ
  | [], s => if s = ∅ then 1 else 0
  | a :: w, s => ∑ x ∈ s, if P.Enabled s x ∧ P.lab x = a then runs P w (s.erase x) else 0

noncomputable def log (P : Prog Λ) : Series Λ := fun w => runs P w Finset.univ

/-- disjoint union, no dependency across -/
def par (P Q : Prog Λ) : Prog Λ where
  α := P.α ⊕ Q.α
  fin := inferInstance
  lt := Sum.LiftRel P.lt Q.lt
  lab := Sum.elim P.lab Q.lab

theorem sh_sum_left {ι : Type} (w : List Λ) (s : Finset ι) (f : ι → Series Λ) (g : Series Λ) :
    sh w (fun v => ∑ i ∈ s, f i v) g = ∑ i ∈ s, sh w (f i) g := by
  induction s using Finset.induction_on with
  | empty => simpa using congrFun (mul_zero_left g) w
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ← ih]
    have := congrFun (mul_add_left (f i) (fun v => ∑ i ∈ s, f i v) g) w
    refine Eq.trans ?_ this
    show sh w _ g = sh w _ g
    congr 1; funext v; simp [Finset.sum_insert hi]

theorem sh_ite_left (w : List Λ) (c : Prop) (f g : Series Λ) :
    sh w (fun v => if c then f v else 0) g = if c then sh w f g else 0 := by
  by_cases h : c
  · simp [h]
  · simpa [h] using congrFun (mul_zero_left g) w

theorem sh_comm (w : List Λ) (f g : Series Λ) : sh w f g = sh w g f := congrFun (mul_comm' f g) w

theorem runs_par (P Q : Prog Λ) (w : List Λ) : ∀ (s : Finset P.α) (t : Finset Q.α),
    runs (par P Q) w (s.disjSum t) = sh w (fun v => runs P v s) (fun v => runs Q v t) := by
  induction w with
  | nil =>
    intro s t
    have : s.disjSum t = ∅ ↔ s = ∅ ∧ t = ∅ := Finset.disjSum_eq_empty
    by_cases h : s = ∅ <;> by_cases h' : t = ∅ <;> simp [runs, sh, h, h']
  | cons a w ih =>
    intro s t
    have el : ∀ x, (s.disjSum t).erase (Sum.inl x) = (s.erase x).disjSum t := by
      intro x; ext z; rcases z with z | z <;> simp
    have er : ∀ x, (s.disjSum t).erase (Sum.inr x) = s.disjSum (t.erase x) := by
      intro x; ext z; rcases z with z | z <;> simp
    have nl : ∀ x, (par P Q).Enabled (s.disjSum t) (Sum.inl x) ↔ P.Enabled s x := by
      intro x; simp [Prog.Enabled, par]
    have nr : ∀ x, (par P Q).Enabled (s.disjSum t) (Sum.inr x) ↔ Q.Enabled t x := by
      intro x; simp [Prog.Enabled, par]
    have e1 : D a (fun v => runs P v s) = fun v => ∑ x ∈ s,
        if P.Enabled s x ∧ P.lab x = a then runs P v (s.erase x) else 0 := rfl
    have e2 : D a (fun v => runs Q v t) = fun v => ∑ x ∈ t,
        if Q.Enabled t x ∧ Q.lab x = a then runs Q v (t.erase x) else 0 := rfl
    have split : runs (par P Q) (a :: w) (s.disjSum t)
        = (∑ x ∈ s, if P.Enabled s x ∧ P.lab x = a then
              runs (par P Q) w ((s.erase x).disjSum t) else 0)
          + ∑ x ∈ t, if Q.Enabled t x ∧ Q.lab x = a then
              runs (par P Q) w (s.disjSum (t.erase x)) else 0 := by
      refine (Finset.sum_disjSum s t _).trans ?_
      congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [el]; simp only [nl]; rfl
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [er]; simp only [nr]; rfl
    rw [split]
    simp only [sh]
    congr 1
    · rw [e1, sh_sum_left]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sh_ite_left, ih]
    · rw [sh_comm, e2, sh_sum_left]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sh_ite_left, ih, sh_comm]

/-- the counted logs of `P ∥ Q` are the shuffle of the counted logs -/
theorem log_par (P Q : Prog Λ) : log (par P Q) = mul (log P) (log Q) := by
  funext w
  have : (Finset.univ : Finset (P.α ⊕ Q.α)) = Finset.univ.disjSum Finset.univ := by
    ext z; rcases z with z | z <;> simp
  show runs (par P Q) w (Finset.univ : Finset (P.α ⊕ Q.α)) = _
  rw [this]; exact runs_par P Q w _ _

/-- a finite rational combination of programs -/
abbrev Mix (Λ : Type) := List (ℚ × Prog Λ)

noncomputable def logM : Mix Λ → Series Λ
  | [] => 0
  | c :: p => c.1 • log c.2 + logM p

def scalePar (c : ℚ × Prog Λ) (r : Mix Λ) : Mix Λ := r.map fun d => (c.1 * d.1, par c.2 d.2)

/-- `∥` extended bilinearly -/
def parM : Mix Λ → Mix Λ → Mix Λ
  | [], _ => []
  | c :: p, r => scalePar c r ++ parM p r

theorem logM_append (p q : Mix Λ) : logM (p ++ q) = logM p + logM q := by
  induction p with
  | nil => simp [logM]
  | cons c p ih => simp only [List.cons_append, logM, ih, add_assoc]

theorem logM_scalePar (c : ℚ × Prog Λ) (r : Mix Λ) :
    logM (scalePar c r) = mul (c.1 • log c.2) (logM r) := by
  induction r with
  | nil => simp [scalePar, logM, mul_zero_right]
  | cons d r ih =>
    have : scalePar c (d :: r) = (c.1 * d.1, par c.2 d.2) :: scalePar c r := rfl
    rw [this]
    simp only [logM]
    rw [ih, log_par, mul_add_right, mul_smul_right, mul_smul_left c.1 (log c.2) (log d.2),
      smul_smul, mul_comm d.1 c.1]

theorem logM_par (p r : Mix Λ) : logM (parM p r) = mul (logM p) (logM r) := by
  induction p with
  | nil => simp [parM, logM, mul_zero_left]
  | cons c p ih => rw [parM, logM_append, logM_scalePar, ih, logM, mul_add_left]

/-- **Background work cannot mask a difference.** -/
theorem background_cannot_mask (p q r : Mix Λ) (hr : logM r ≠ 0)
    (h : logM (parM p r) = logM (parM q r)) : logM p = logM q :=
  cancel hr (by rw [← logM_par, ← logM_par, h])

end Masking

#print axioms Masking.background_cannot_mask
#print axioms Masking.mul_word
#print axioms Masking.calibrate
