import Hopfkin.Dissect.QuietMobius

/-!
# Steps from prefixes

The states of a run are the cuts of its order. A matrix entry `(D, I)` says how often the state `I` is
reached from the state `D`. Resuming along any prefix and taking a signed step are inverse, and
`L² - 2 L₂` keeps the pairs of moves in which the first enables the second.
-/

namespace Hopfkin.Dissect.Quiet
open Finset

variable {α R : Type} [Fintype α] [DecidableEq α] [CommRing R] {lt : α → α → Bool}

/-- Resume along any prefix, with `h` marking each move. -/
def pref (lt : α → α → Bool) (h : R) : Matrix (Config lt) (Config lt) R :=
  Matrix.of fun D I => if Sub D.1 I.1 then h ^ (gap D I).card else 0

/-- Take one step, with `h` marking each move. -/
def step (lt : α → α → Bool) (h : R) : Matrix (Config lt) (Config lt) R :=
  Matrix.of fun D I => if Sub D.1 I.1 ∧ IsCell lt (cellOf D.1 I.1) then h ^ (gap D I).card else 0

theorem gap_card {D E I : Config lt} (de : Sub D.1 E.1) (ei : Sub E.1 I.1) :
    (gap D I).card = (gap D E).card + (gap E I).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext x
    have a := de x
    have b := ei x
    simp only [mem_union, gap_mem]
    cases d : D.1 x <;> cases e : E.1 x <;> cases i : I.1 x <;> simp [d, e, i] at a b ⊢
  · refine disjoint_left.mpr fun x hx hy => ?_
    rw [gap_mem] at hx hy
    exact Bool.false_ne_true (hy.2.symm.trans hx.1)

theorem pref_mul_step (hs : IsStrict lt) (h : R) : pref lt h * step lt (-h) = 1 := by
  ext D I
  have key : (pref lt h * step lt (-h)) D I =
      h ^ (gap D I).card * (((zeta lt * mu lt) D I : ℤ) : R) := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun E _ => ?_
    by_cases de : Sub D.1 E.1
    · by_cases ei : Sub E.1 I.1 ∧ IsCell lt (cellOf E.1 I.1)
      · have m : mob lt E I = (-1) ^ (gap E I).card := if_pos ei
        simp only [pref, step, zeta, mu, Matrix.of_apply, if_pos de, if_pos ei, m]
        rw [gap_card de ei.1, pow_add, neg_pow]
        push_cast
        ring
      · have m : mob lt E I = 0 := if_neg ei
        simp [pref, step, zeta, mu, if_neg ei, m]
    · simp [pref, zeta, if_neg de]
  rw [key, (inverse hs).1, Matrix.one_apply, Matrix.one_apply]
  by_cases e : D = I
  · subst e
    have : gap D D = ∅ := by ext x; simp [gap_mem]
    simp [this]
  · simp [e]

/-- `Pref(h)⁻¹ = L(-h)`. -/
theorem steps_from_prefixes (hs : IsStrict lt) (h : R) :
    pref lt h * step lt (-h) = 1 ∧ step lt (-h) * pref lt h = 1 :=
  ⟨pref_mul_step hs h, mul_eq_one_comm.mp (pref_mul_step hs h)⟩

/-- Steps of exactly `k` moves. -/
def stepOf (lt : α → α → Bool) (k : ℕ) : Matrix (Config lt) (Config lt) ℤ :=
  Matrix.of fun D I =>
    if (Sub D.1 I.1 ∧ IsCell lt (cellOf D.1 I.1)) ∧ (gap D I).card = k then 1 else 0

omit [Fintype α] [DecidableEq α] in
theorem isCell_iff [Fintype α] {D I : Config lt} :
    IsCell lt (cellOf D.1 I.1) ↔ ∀ x ∈ gap D I, ∀ y ∈ gap D I, lt x y = false := by
  constructor
  · intro c x hx y hy
    rw [gap_mem] at hx hy
    cases l : lt x y
    · rfl
    · have := c x y l (by simp [cellOf, hy.1, hy.2])
      simp [cellOf, hx.1, hx.2] at this
  · intro c x y l hy
    cases d : D.1 x
    · exfalso
      have dy : D.1 y = false := by
        cases e : D.1 y
        · rfl
        · exact absurd (D.2 x y l e) (by simp [d])
      have iy : I.1 y = true := by
        cases e : I.1 y
        · simp [cellOf, dy, e] at hy
        · rfl
      have := c x ((gap_mem _ _ _).mpr ⟨I.2 x y l iy, d⟩) y ((gap_mem _ _ _).mpr ⟨iy, dy⟩)
      simp [l] at this
    · simp [cellOf, d]

omit [DecidableEq α] in
theorem gap_empty {D I : Config lt} (di : Sub D.1 I.1) (h : (gap D I).card = 0) : D = I := by
  by_contra ne
  apply ne
  apply Subtype.ext
  funext x
  have n : x ∉ gap D I := by rw [card_eq_zero.mp h]; simp
  rw [gap_mem] at n
  have a := di x
  cases d : D.1 x <;> cases i : I.1 x <;> simp [d, i] at a n ⊢

/-- `L² - 2 L₂` counts the two-move paths in which the first move enables the second. -/
theorem newly_enabled (hs : IsStrict lt) :
    stepOf lt 1 * stepOf lt 1 - 2 • stepOf lt 2 =
      Matrix.of fun D I : Config lt =>
        if Sub D.1 I.1 ∧ ∃ x y, lt x y = true ∧ gap D I = {x, y} then 1 else 0 := by
  ext D I
  rw [Matrix.sub_apply, show (2 • stepOf lt 2) D I = 2 * stepOf lt 2 D I by
    rw [two_nsmul, Matrix.add_apply]; ring, Matrix.mul_apply]
  by_cases good : Sub D.1 I.1 ∧ (gap D I).card = 2
  swap
  · have z : ∀ E, stepOf lt 1 D E * stepOf lt 1 E I = 0 := by
      intro E
      by_contra ne
      simp only [stepOf, Matrix.of_apply] at ne
      split_ifs at ne with a b <;> simp at ne
      exact good ⟨fun x hx => b.1.1 x (a.1.1 x hx), by rw [gap_card a.1.1 b.1.1, a.2, b.2]⟩
    have r : ¬(Sub D.1 I.1 ∧ ∃ x y, lt x y = true ∧ gap D I = {x, y}) := by
      rintro ⟨di, x, y, l, g⟩
      refine good ⟨di, ?_⟩
      rw [g, card_pair]
      rintro rfl
      simp [hs.1 x] at l
    have s : ¬((Sub D.1 I.1 ∧ IsCell lt (cellOf D.1 I.1)) ∧ (gap D I).card = 2) :=
      fun h => good ⟨h.1.1, h.2⟩
    rw [sum_eq_zero fun E _ => z E]
    simp only [stepOf, Matrix.of_apply, if_neg r, if_neg s]
    simp
  obtain ⟨di, two⟩ := good
  have ne : D ≠ I := by
    rintro rfl
    have : gap D D = ∅ := by ext x; simp [gap_mem]
    simp [this] at two
  have single : ∀ {A C : Config lt}, (gap A C).card = 1 → IsCell lt (cellOf A.1 C.1) := by
    intro A C h
    obtain ⟨a, ha⟩ := card_eq_one.mp h
    rw [isCell_iff, ha]
    intro x hx y hy
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
    exact hs.1 a
  -- the Möbius sum at `(D, I)`, split by where the cut in the middle lies
  have term : ∀ E, zeta lt D E * mu lt E I =
      (if E = I then 1 else 0) - stepOf lt 1 D E * stepOf lt 1 E I
        + (if E = D then stepOf lt 2 D I else 0) := by
    intro E
    by_cases de : Sub D.1 E.1
    swap
    · have a : E ≠ I := by rintro rfl; exact de di
      have b : E ≠ D := by rintro rfl; exact de fun _ h => h
      simp [zeta, stepOf, de, a, b]
    by_cases ei : Sub E.1 I.1
    swap
    · have a : E ≠ I := by rintro rfl; exact ei fun _ h => h
      have b : E ≠ D := by rintro rfl; exact ei di
      simp [mu, mob, stepOf, ei, a, b]
    have c := gap_card de ei
    rw [two] at c
    by_cases a : E = I
    · subst a
      have g : gap E E = ∅ := by ext x; simp [gap_mem]
      have cell : IsCell lt (cellOf E.1 E.1) := by rw [isCell_iff, g]; simp
      have m : mob lt E E = 1 := by
        have : mob lt E E = (-1) ^ (gap E E).card := if_pos ⟨ei, cell⟩
        rw [this, g]; rfl
      simp [zeta, mu, stepOf, de, m, g, Ne.symm ne]
    by_cases b : E = D
    · subst b
      have g : gap E E = ∅ := by ext x; simp [gap_mem]
      by_cases k : IsCell lt (cellOf E.1 I.1)
      · have m : mob lt E I = (-1) ^ (gap E I).card := if_pos ⟨di, k⟩
        rw [two] at m
        simp [zeta, mu, stepOf, de, m, g, a, di, k, two]
      · have m : mob lt E I = 0 := if_neg fun h => k h.2
        simp [zeta, mu, stepOf, m, g, a, k]
    have one : (gap D E).card = 1 ∧ (gap E I).card = 1 := by
      have p : (gap D E).card ≠ 0 := fun h => b (gap_empty de h).symm
      have q : (gap E I).card ≠ 0 := fun h => a (gap_empty ei h)
      omega
    have m : mob lt E I = (-1) ^ (gap E I).card := if_pos ⟨ei, single one.2⟩
    rw [one.2] at m
    simp [zeta, mu, stepOf, de, ei, m, a, b, one.1, one.2, single one.1, single one.2]
  have total : (zeta lt * mu lt) D I = 0 := by rw [(inverse hs).1, Matrix.one_apply, if_neg ne]
  rw [Matrix.mul_apply, sum_congr rfl fun E _ => term E, sum_add_distrib, sum_sub_distrib,
    sum_ite_eq' univ I, sum_ite_eq' univ D] at total
  simp only [mem_univ, if_true] at total
  have sq : ∑ E, stepOf lt 1 D E * stepOf lt 1 E I = 1 + stepOf lt 2 D I := by omega
  rw [sq]
  have iff : (∃ x y, lt x y = true ∧ gap D I = {x, y}) ↔ ¬IsCell lt (cellOf D.1 I.1) := by
    rw [isCell_iff]
    constructor
    · rintro ⟨x, y, l, g⟩ c
      have := c x (by simp [g]) y (by simp [g])
      simp [l] at this
    · intro c
      push_neg at c
      obtain ⟨x, hx, y, hy, l⟩ := c
      have l' : lt x y = true := by simpa using l
      have xy : x ≠ y := by rintro rfl; simp [hs.1 x] at l'
      refine ⟨x, y, l', (eq_of_subset_of_card_le ?_ ?_).symm⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hx
        · rwa [mem_singleton.mp hz]
      · rw [two, card_pair xy]
  by_cases k : IsCell lt (cellOf D.1 I.1)
  · simp [stepOf, iff, di, k, two]
  · simp [stepOf, iff, di, k]

end Hopfkin.Dissect.Quiet

#print axioms Hopfkin.Dissect.Quiet.steps_from_prefixes
#print axioms Hopfkin.Dissect.Quiet.newly_enabled
