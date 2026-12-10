-- P17, Δ9 C2: which status structures compose sequentially. A status structure is a linearly
-- ordered set of statuses `σ` with an allowed-pairs relation `R`; the states of a finite order are
-- the maps `f` with `x < y ⇒ R (f x) (f y)`. Call `R` *good* when
--   * `R ⊆ ≤` (an allowed pair never goes down), and
--   * `R` is closed under enlarging intervals: `R s t`, `s' ≤ s`, `t ≤ t'` ⇒ `R s' t'`;
-- i.e. `R` is an up-set of the intervals `[s, t]` of the chain ordered by containment.
--   * `glue_good`: for good `R`, gluing two state maps along an ordinal sum is allowed iff
--     `R (latest of the first) (earliest of the second)`, and then the earliest status of the glued
--     map is the first's and the latest is the second's. Summing over states, this is exactly the
--     matrix law M_{P;Q} = M_P · R · M_Q (the collapse argument of `StatusMatrix.Mx_seq`).
--   * `good_of_glue`: conversely, if gluing behaves so for maps on two-element sets, `R` is good.
-- Named good structures: configurations / n-stage plans (`R = ≤`), strict step schedules
-- (`R = <`), cells (d < a < p, `R = ≤` minus `(a, a)`). "At most one active" is not of this form
-- at all (two incomparable actives are never constrained by any `R`); it is the grade ≤ 1 part
-- of the cell matrices. Disjoint union always gives the min–max convolution, for every `R`.
-- Checked by enumeration (`haskell/explore/Status.hs`): every R on 2 and 3 statuses, every order,
-- all pairs of posets with ≤ 3 elements: the matrix law holds iff `R` is good; per order there
-- are 5 and 14 good relations (Catalan(m + 1)).
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Lattice.Fold

namespace Hopfkin.Dissect

variable {σ α β : Type} [LinearOrder σ] (R : σ → σ → Prop)

/-- good allowed-pairs relations -/
def Good : Prop := (∀ s t, R s t → s ≤ t) ∧ ∀ s t s' t', R s t → s' ≤ s → t ≤ t' → R s' t'

section
variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

/-- earliest and latest status -/
def loS (f : α → σ) : σ := Finset.univ.inf' Finset.univ_nonempty f
def hiS (f : α → σ) : σ := Finset.univ.sup' Finset.univ_nonempty f

theorem loS_le (f : α → σ) (a : α) : loS f ≤ f a := Finset.inf'_le _ (Finset.mem_univ a)
theorem le_hiS (f : α → σ) (a : α) : f a ≤ hiS f := Finset.le_sup' f (Finset.mem_univ a)
theorem exists_loS (f : α → σ) : ∃ a, loS f = f a := by
  obtain ⟨a, -, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f; exact ⟨a, h⟩
theorem exists_hiS (f : α → σ) : ∃ a, hiS f = f a := by
  obtain ⟨a, -, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f; exact ⟨a, h⟩

variable {R}

/-- **gluing for good relations** -/
theorem glue_good (hR : Good R) (g : α → σ) (h : β → σ) :
    ((∀ a b, R (g a) (h b)) ↔ R (hiS g) (loS h)) ∧
      (R (hiS g) (loS h) → loS (Sum.elim g h) = loS g ∧ hiS (Sum.elim g h) = hiS h) := by
  refine ⟨⟨fun H => ?_, fun H a b => hR.2 _ _ _ _ H (le_hiS g a) (loS_le h b)⟩, fun H => ?_⟩
  · obtain ⟨a, ha⟩ := exists_hiS g; obtain ⟨b, hb⟩ := exists_loS h
    rw [ha, hb]; exact H a b
  · have hle := hR.1 _ _ H
    obtain ⟨c, hc⟩ := exists_loS (Sum.elim g h)
    obtain ⟨d, hd⟩ := exists_hiS (Sum.elim g h)
    obtain ⟨a, ha⟩ := exists_loS g; obtain ⟨b, hb⟩ := exists_hiS h
    have h1 := loS_le (Sum.elim g h) (.inl a); have h2 := le_hiS (Sum.elim g h) (.inr b)
    simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
    constructor
    · refine le_antisymm (ha ▸ h1) ?_
      rcases c with c | c
      · rw [hc]; exact loS_le g c
      · obtain ⟨a', -⟩ := exists_hiS g
        rw [hc]; exact ((loS_le g a').trans (le_hiS g a')).trans (hle.trans (loS_le h c))
    · refine le_antisymm ?_ (hb ▸ h2)
      rcases d with d | d
      · rw [hd]; exact ((le_hiS g d).trans hle).trans ((loS_le h b).trans (le_hiS h b))
      · rw [hd]; exact le_hiS h d

end

/-- **conversely**, gluing on two-element sets forces a good relation -/
theorem good_of_glue
    (H : ∀ g h : Bool → σ, ((∀ a b, R (g a) (h b)) ↔ R (hiS g) (loS h)) ∧
      (R (hiS g) (loS h) → loS (Sum.elim g h) = loS g ∧ hiS (Sum.elim g h) = hiS h)) : Good R := by
  refine ⟨fun s t hst => ?_, fun s t s' t' hst hs ht => ?_⟩
  · obtain ⟨-, H2⟩ := H (fun _ => s) (fun _ => t)
    have e1 : hiS (fun _ : Bool => s) = s := le_antisymm (by
      obtain ⟨a, ha⟩ := exists_hiS (fun _ : Bool => s); rw [ha]) (le_hiS (fun _ : Bool => s) true)
    have e2 : loS (fun _ : Bool => t) = t := le_antisymm (loS_le _ true) (by
      obtain ⟨a, ha⟩ := exists_loS (fun _ : Bool => t); rw [ha])
    have e3 : loS (fun _ : Bool => s) = s := le_antisymm (loS_le _ true) (by
      obtain ⟨a, ha⟩ := exists_loS (fun _ : Bool => s); rw [ha])
    obtain ⟨hl, -⟩ := H2 (by rw [e1, e2]; exact hst)
    have := loS_le (Sum.elim (fun _ : Bool => s) fun _ : Bool => t) (.inr true)
    rw [hl, e3] at this; exact this
  · let g : Bool → σ := fun b => if b then s else s'
    let h : Bool → σ := fun b => if b then t else t'
    have e1 : hiS g = s := le_antisymm (by
      obtain ⟨a, ha⟩ := exists_hiS g; rw [ha]; cases a <;> simp [g, hs]) (le_hiS g true)
    have e2 : loS h = t := le_antisymm (loS_le h true) (by
      obtain ⟨a, ha⟩ := exists_loS h; rw [ha]; cases a <;> simp [h, ht])
    have := ((H g h).1.2 (by rw [e1, e2]; exact hst)) false false
    simpa [g, h] using this

end Hopfkin.Dissect
