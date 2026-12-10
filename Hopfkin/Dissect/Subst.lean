-- P17, A2b (generic): causal splits and the substitution theorem. Fix a focus `f` of a finite
-- strict order: positions strictly below `f` are past, strictly above are future, incomparable
-- ones are concurrent. A dissection with focus `f` is exactly a configuration of the concurrent
-- region: the past is all done, the future all pending. Holds for every finite strict order.
import Hopfkin.Dissect.Natural

namespace Hopfkin.Dissect

variable {α : Type} [Fintype α] [DecidableEq α] (lt : α → α → Bool)

/-- irreflexive and transitive -/
def IsStrict : Prop :=
  (∀ x, lt x x = false) ∧ ∀ x y z, lt x y = true → lt y z = true → lt x z = true

/-- concurrent positions of `f`: incomparable to it -/
def Conc (f x : α) : Prop := x ≠ f ∧ lt x f = false ∧ lt f x = false

instance (f : α) : DecidablePred (Conc lt f) := fun _ => by unfold Conc; infer_instance

/-- the order restricted to the concurrent positions of `f` -/
def concR (f : α) (x y : {x // Conc lt f x}) : Bool := lt x.1 y.1

/-- the done set rebuilt from a focus and a concurrent position progress state -/
def rebuild (f : α) (E : {x // Conc lt f x} → Bool) (x : α) : Bool :=
  if hx : Conc lt f x then E ⟨x, hx⟩ else lt x f

variable {lt}

omit [Fintype α] [DecidableEq α] in
theorem not_conc {f x : α} (h : ¬ Conc lt f x) : x = f ∨ lt x f = true ∨ lt f x = true := by
  unfold Conc at h; by_contra h'; push_neg at h'
  exact h ⟨h'.1, by simpa using h'.2.1, by simpa using h'.2.2⟩

/-- **Substitution theorem.** `Diss ≃ Σ (focus f), Config (concurrent positions of f)`. -/
def subst (hs : IsStrict lt) : Diss lt ≃ Σ f : α, Config (concR lt f) where
  toFun d := ⟨d.1.2, ⟨fun x => d.1.1 x.1, fun x y hxy hy => d.2.1 x.1 y.1 hxy hy⟩⟩
  invFun e := ⟨(rebuild lt e.1 e.2.1, e.1), by
      intro x y hxy hy
      simp only [rebuild] at hy ⊢
      by_cases hsy : Conc lt e.1 y
      · rw [dif_pos hsy] at hy
        by_cases hsx : Conc lt e.1 x
        · rw [dif_pos hsx]; exact e.2.2 ⟨x, hsx⟩ ⟨y, hsy⟩ hxy hy
        · rw [dif_neg hsx]
          rcases not_conc hsx with rfl | h | h
          · simp [hsy.2.2] at hxy
          · exact h
          · have := hs.2 _ _ _ h hxy; simp [hsy.2.2] at this
      · rw [dif_neg hsy] at hy
        have hxf := hs.2 _ _ _ hxy hy
        have hsx : ¬ Conc lt e.1 x := fun h => by simp [h.2.1] at hxf
        rw [dif_neg hsx]; exact hxf,
    by
      refine ⟨?_, fun x hx => ?_⟩
      · have : ¬ Conc lt e.1 e.1 := fun h => h.1 rfl
        simp [rebuild, this, hs.1]
      · have : ¬ Conc lt e.1 x := fun h => by simp [h.2.1] at hx
        simp [rebuild, this, hx]⟩
  left_inv d := by
    obtain ⟨⟨D, f⟩, hD, hf₁, hf₂⟩ := d
    refine Subtype.ext (Prod.ext (funext fun x => ?_) rfl)
    show rebuild lt f (fun y => D y.1) x = D x
    unfold rebuild
    by_cases hx : Conc lt f x
    · rw [dif_pos hx]
    · rw [dif_neg hx]
      cases hlt : lt x f
      · rcases not_conc hx with rfl | h | h
        · exact hf₁.symm
        · simp [hlt] at h
        · cases hDx : D x
          · rfl
          · have := hD f x h hDx; rw [hf₁] at this; cases this
      · exact (hf₂ x hlt).symm
  right_inv e := by
    obtain ⟨f, E, hE⟩ := e
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun x => ?_)))
    show rebuild lt f E x.1 = E x
    simp [rebuild, x.2]

/-- the position of `x` relative to the focus `f` -/
def rel (lt : α → α → Bool) (f x : α) : Rel :=
  if x = f then .active else bif lt x f then .past else bif lt f x then .future else .concurrent

/-- progress read off a focus and a configuration of its concurrent region -/
def substLab (f : α) (E : Config (concR lt f)) (x : α) : Prog :=
  if h : Conc lt f x then statC E ⟨x, h⟩ else if x = f then .active else bif lt x f then .done
  else .pending

omit [Fintype α] in
/-- the transport lemma: the substitution carries each position's progress to the same progress -/
theorem subst_lab (hs : IsStrict lt) (f : α) (E : Config (concR lt f)) :
    statD ((subst hs).symm ⟨f, E⟩) = substLab f E := by
  funext x
  show (if x = f then .active else statB (rebuild lt f E.1) x) = _
  unfold substLab rebuild statB statC statB
  by_cases hc : Conc lt f x
  · simp [hc, hc.1]
  · simp only [hc, dif_neg, not_false_eq_true]

variable (lt) in
/-- the substitution's two sides as labelled families over the positions `α` -/
abbrev substFam : Fam Prog := ⟨Σ f : α, Config (concR lt f), fun _ => α, fun e => substLab e.1 e.2⟩
variable (lt) in
abbrev dissFam : Fam Prog := ⟨Diss lt, fun _ => α, fun d => statD d⟩

/-- **Substitution theorem, as a natural isomorphism** (polymorphic in done/active/pending) -/
def substL (hs : IsStrict lt) : LIso (substFam lt) (dissFam lt) where
  e := (subst hs).symm
  π _ := Equiv.refl α
  lab_eq e x := congrFun (subst_lab hs e.1 e.2) x

theorem sum_restrict (f : α) (g : {x // Conc lt f x} → Nat) :
    ∑ x, g x = ∑ x, if h : Conc lt f x then g ⟨x, h⟩ else 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (Conc lt f)]
  have : ∑ x : {x // ¬ Conc lt f x}, (if h : Conc lt f x.1 then g ⟨x, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => dif_neg x.2
  rw [this, add_zero]
  exact Finset.sum_congr rfl fun x _ => by rw [dif_pos x.2]

omit [Fintype α] in
theorem subst_pt (f : α) (E : Config (concR lt f)) (x : α) (l : Prog) :
    (if substLab f E x = l then 1 else 0) = (if rel lt f x = l.toRel then 1 else 0) +
      (if h : Conc lt f x then (if statC E ⟨x, h⟩ = l then 1 else 0) else 0) := by
  by_cases hc : Conc lt f x
  · have : rel lt f x = .concurrent := by
      have := hc.2.1; have := hc.2.2; simp_all [rel, hc.1]
    cases l <;> simp [substLab, hc, this, Prog.toRel]
  · by_cases h1 : x = f
    · subst h1; cases l <;> simp [substLab, hc, rel, Prog.toRel]
    · have hc' : ¬ (lt x f = false ∧ lt f x = false) := fun h => hc ⟨h1, h.1, h.2⟩
      cases h2 : lt x f <;> cases h3 : lt f x <;> cases l <;>
        simp_all [substLab, rel, Prog.toRel]

/-- **Weights of the substitution:** done = past + the concurrent region's done; active = the
focus; pending = future + the concurrent region's pending. -/
theorem subst_w (hs : IsStrict lt) (f : α) (E : Config (concR lt f)) (l : Prog) :
    wt (statD ((subst hs).symm ⟨f, E⟩)) l = wt (rel lt f) l.toRel + wt (statC E) l := by
  rw [subst_lab]
  simp only [wt, subst_pt, Finset.sum_add_distrib]
  rw [sum_restrict f fun y => if statC E y = l then 1 else 0]

end Hopfkin.Dissect
