-- P17, A5 (Δ4): when is the dependence order series-parallel? Split the events into a left block
-- (`Fin m`) and a right block (`Fin k`), in reference order. Inside each block the order is the
-- block's own dependence order. If every left event commutes with every right event, the order is
-- `parR`; if none does, it is `seqR`. With mixed rows neither holds: `mixed_not_seq` is an
-- order that is series-parallel but not the `seq` one, although the rows do not commute.
import Hopfkin.Dissect.DepOrder
import Mathlib.Logic.Equiv.Fin.Basic

namespace Hopfkin.Dissect

variable {I : Nat → Nat → Bool} {m k : Nat} (lab : Fin (m + k) → Nat)

/-- labels of the left and right blocks -/
def labL : Fin m → Nat := fun i => lab (Fin.castAdd k i)
def labR : Fin k → Nat := fun j => lab (Fin.natAdd m j)

theorem dep_left_iff {i i' : Fin m} :
    Dep I lab (Fin.castAdd k i) (Fin.castAdd k i') ↔ Dep I (labL lab) i i' := by
  constructor
  · -- a chain ending in the left block stays in it
    suffices H : ∀ x y, Dep I lab x y → ∀ (hx : x.1 < m) (hy : y.1 < m),
        Dep I (labL lab) ⟨x.1, hx⟩ ⟨y.1, hy⟩ from fun h => H _ _ h i.2 i'.2
    intro x y h
    induction h with
    | single h => exact fun hx hy => .single ⟨h.1, h.2⟩
    | tail _ h₂ ih =>
      exact fun hx hy => .tail (ih hx (lt_trans h₂.1 hy)) ⟨h₂.1, h₂.2⟩
  · intro h
    exact Relation.TransGen.lift (Fin.castAdd k) (fun a b h => ⟨h.1, h.2⟩) h

theorem dep_right_iff {j j' : Fin k} :
    Dep I lab (Fin.natAdd m j) (Fin.natAdd m j') ↔ Dep I (labR lab) j j' := by
  constructor
  · -- a chain starting in the right block stays in it
    suffices H : ∀ x y, Dep I lab x y → ∀ (hx : m ≤ x.1),
        Dep I (labR lab) ⟨x.1 - m, by omega⟩ ⟨y.1 - m, by omega⟩ by
      intro h
      have := H _ _ h (by simp)
      simpa using this
    intro x y h
    induction h with
    | @single y h =>
      intro hx
      have hy : Fin.natAdd m ⟨y.1 - m, by omega⟩ = y := Fin.ext (by simp; have := h.1; omega)
      have hx' : Fin.natAdd m ⟨x.1 - m, by omega⟩ = x := Fin.ext (by simp; omega)
      refine .single ⟨Fin.lt_def.2 (by simp; have := Fin.lt_def.1 h.1; omega), ?_⟩
      unfold labR; rw [hx', hy]; exact h.2
    | @tail c y h₁ h₂ ih =>
      intro hx
      have hc := Fin.lt_def.1 (Dep.lt (I := I) (lab := lab) h₁)
      have hy : Fin.natAdd m ⟨y.1 - m, by omega⟩ = y := Fin.ext (by simp; have := h₂.1; omega)
      have hc' : Fin.natAdd m ⟨c.1 - m, by omega⟩ = c := Fin.ext (by simp; omega)
      refine .tail (ih hx) ⟨Fin.lt_def.2 (by simp; have := Fin.lt_def.1 h₂.1; omega), ?_⟩
      unfold labR; rw [hc', hy]; exact h₂.2
  · intro h
    exact Relation.TransGen.lift (Fin.natAdd m) (fun a b h => ⟨by simpa using h.1, h.2⟩) h

theorem not_dep_right_left (i : Fin m) (j : Fin k) :
    ¬ Dep I lab (Fin.natAdd m j) (Fin.castAdd k i) := fun h => by
  have := Fin.lt_def.1 h.lt; simp at this; omega

/-- commuting rows: no chain crosses from the left block to the right one -/
theorem not_dep_left_right (hpar : ∀ i j, I (labL lab i) (labR lab j) = true)
    (i : Fin m) (j : Fin k) : ¬ Dep I lab (Fin.castAdd k i) (Fin.natAdd m j) := by
  suffices H : ∀ x y, Dep I lab x y → x.1 < m → y.1 < m by
    intro h; have := H _ _ h (by simp); simp at this; omega
  intro x y h
  have step : ∀ c y, Imm I lab c y → c.1 < m → y.1 < m := fun c y hcy hc => by
    by_contra hy
    have h₁ := hpar ⟨c.1, hc⟩ ⟨y.1 - m, by omega⟩
    have hy' : Fin.natAdd m ⟨y.1 - m, by omega⟩ = y := Fin.ext (by simp; omega)
    unfold labL labR at h₁; rw [hy'] at h₁
    rw [show Fin.castAdd k ⟨c.1, hc⟩ = c from Fin.ext rfl, hcy.2] at h₁; cases h₁
  induction h with
  | single h => exact step _ _ h
  | tail _ h₂ ih => exact fun hx => step _ _ h₂ (ih hx)

open Sum in
/-- **commuting rows give `par`** -/
theorem depB_par (hpar : ∀ i j, I (labL lab i) (labR lab j) = true) (u v : Fin m ⊕ Fin k) :
    depB I lab (finSumFinEquiv u) (finSumFinEquiv v) =
      parR (depB I (labL lab)) (depB I (labR lab)) u v := by
  rcases u with i | j <;> rcases v with i' | j' <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, parR]
  · exact Bool.eq_iff_iff.2 (depB_iff.trans ((dep_left_iff lab).trans depB_iff.symm))
  · exact Bool.eq_false_iff.2 fun h => not_dep_left_right lab hpar i j' (depB_iff.1 h)
  · exact Bool.eq_false_iff.2 fun h => not_dep_right_left lab i' j (depB_iff.1 h)
  · exact Bool.eq_iff_iff.2 (depB_iff.trans ((dep_right_iff lab).trans depB_iff.symm))

open Sum in
/-- **fully conflicting rows give `seq`** -/
theorem depB_seq (hseq : ∀ i j, I (labL lab i) (labR lab j) = false) (u v : Fin m ⊕ Fin k) :
    depB I lab (finSumFinEquiv u) (finSumFinEquiv v) =
      seqR (depB I (labL lab)) (depB I (labR lab)) u v := by
  rcases u with i | j <;> rcases v with i' | j' <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, seqR]
  · exact Bool.eq_iff_iff.2 (depB_iff.trans ((dep_left_iff lab).trans depB_iff.symm))
  · exact depB_iff.2 (.single ⟨Fin.lt_def.2 (by simp; omega), hseq i j'⟩)
  · exact Bool.eq_false_iff.2 fun h => not_dep_right_left lab i' j (depB_iff.1 h)
  · exact Bool.eq_iff_iff.2 (depB_iff.trans ((dep_right_iff lab).trans depB_iff.symm))

/-! ### Mixed rows: neither `par` nor `seq` -/

/-- labels `1, 2 | 3`: only `2` and `3` conflict -/
def mixLab : Fin (2 + 1) → Nat := fun i => i.1 + 1
def mixI (a b : Nat) : Bool := !((a == 2 && b == 3) || (a == 3 && b == 2))

/-- the rows `{1, 2}` and `{3}` do not commute, yet event `0` (label 1) is not below event `2`
(label 3): the order is `0 ∥ (1 < 2)`, series-parallel but not `seqR` of the blocks -/
theorem mixed_not_seq :
    ¬ (∀ i j, mixI (labL mixLab i) (labR mixLab j) = true) ∧
      Dep mixI mixLab 1 2 ∧ ¬ Dep mixI mixLab 0 2 := by
  refine ⟨fun h => absurd (h 1 0) (by decide), .single ⟨by decide, by decide⟩, fun h => ?_⟩
  obtain ⟨b, ⟨-, hb⟩, -⟩ := Relation.TransGen.head'_iff.1 h
  have : ∀ b : Fin (2 + 1), mixI (mixLab 0) (mixLab b) = true := by decide
  rw [this] at hb; cases hb

end Hopfkin.Dissect
