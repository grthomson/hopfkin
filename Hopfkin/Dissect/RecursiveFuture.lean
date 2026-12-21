/- Fixed-input faithfulness of the actual recursive machine. Payloads are
determined by the input and by the location of the suspension. -/
import Hopfkin.Dissect.RecursiveMigration
import Hopfkin.Dissect.RecursiveResume

namespace Hopfkin.Dissect.OBif
variable {F : OBif} {A B C : Type} {φ : F.Obj A B → B} {ψ : F.Obj A C → C}

inductive Fits (φ : F.Obj A B → B) : F.Mu A → PS F A B → Prop
  | fresh (v) : Fits φ v (.pend v)
  | result (v) : Fits φ v (.done (cata φ v))
  | running (s : F.Sh) (e : F.El s → A) (c : F.Rec s → F.Mu A) :
      Fits φ (.mk s e c) (.run ⟨s,e,fun i => cata φ (c i)⟩)
  | waiting (s : F.Sh) (e : F.El s → A) (c : F.Rec s → F.Mu A) (k)
      (h : ∀ i, Fits φ (c i) (k i)) : Fits φ (.mk s e c) (.wait s e k)

theorem Fits.done_eq {v : F.Mu A} {b : B} (h : Fits φ v (.done b)) : b = cata φ v := by
  cases h; rfl

theorem Step.fits {x y : PS F A B} (st : Step φ x y) {v : F.Mu A}
    (hx : Fits φ v x) : Fits φ v y := by
  induction st generalizing v with
  | leaf s e c h =>
    cases hx
    have eq : (fun i => (h.false i).elim : F.Rec s → B) =
        fun i => cata φ (c i) := funext fun i => (h.false i).elim
    rw [eq]
    exact .running _ _ _
  | enter s e c i x _ _ ih =>
    cases hx
    apply Fits.waiting
    intro j
    by_cases e : j = i
    · subst j; rw [Function.update_self]; exact ih (.fresh _)
    · rw [Function.update_of_ne e]; exact .fresh _
  | inner s e k i x _ _ ih =>
    cases hx with
    | waiting _ _ c _ hk =>
      apply Fits.waiting
      intro j
      by_cases e : j = i
      · subst j; rw [Function.update_self]; exact ih (hk i)
      · rw [Function.update_of_ne e]; exact hk j
  | apply s e b =>
    cases hx with
    | waiting _ _ c _ hk =>
      have eq : b = fun i => cata φ (c i) := funext fun i => (hk i).done_eq
      rw [eq]
      exact .running _ _ _
  | finish x =>
    cases hx
    exact .result _

theorem fits_reachable {x : PS F A B} {v : F.Mu A}
    (h : Relation.ReflTransGen (Step φ) (.pend v) x) : Fits φ v x := by
  induction h with
  | refl => exact .fresh _
  | tail _ st ih => exact st.fits ih

/-- Even a constant payload map is injective on the states of one input. -/
theorem Fits.faithful {x y : PS F A B} {v : F.Mu A} (hx : Fits φ v x) (hy : Fits φ v y)
    {g : B → C} (eq : x.migrate g = y.migrate g) : x = y := by
  induction hx generalizing y with
  | fresh | result | running => cases hy <;> simp [PS.migrate] at eq ⊢
  | waiting s e c k hk ih =>
    cases hy with
    | waiting _ _ _ l hl =>
      have h : (fun i => (k i).migrate g) = fun i => (l i).migrate g := by
        simpa [PS.migrate] using eq
      rw [show k = l from funext fun i => ih i (hl i) (congrFun h i)]
    | _ => simp [PS.migrate] at eq

private theorem update_payload (g : B → C) {s : F.Sh} (k : F.Rec s → PS F A B)
    (i : F.Rec s) (x : PS F A B) :
    (fun j => (Function.update k i x j).migrate g) =
      Function.update (fun j => (k j).migrate g) i (x.migrate g) := by
  funext j
  by_cases h : j = i
  · subst j; rw [Function.update_self,Function.update_self]
  · rw [Function.update_of_ne h,Function.update_of_ne h]

/-- Lift a target step from the actual saved source. No surjectivity
of the map on result carriers is used, even at an all-returned Wait. -/
theorem liftStep {g : B → C} (hg : ∀ x, g (φ x) = ψ (F.bimap id g x))
    {z w : PS F A C} (st : Step ψ z w) {x : PS F A B} (eq : x.migrate g = z) :
    ∃ y, Step φ x y ∧ y.migrate g = w := by
  induction st generalizing x with
  | leaf s e c h =>
    cases x <;> simp [PS.migrate] at eq
    subst_vars
    refine ⟨_,.leaf s e c h,?_⟩
    have he : (g ∘ fun i => (h.false i).elim : F.Rec s → C) =
        fun i => (h.false i).elim := funext fun i => (h.false i).elim
    rw [PS.migrate,bimap,he,Function.id_comp]
  | enter s e c i y hmin _ ih =>
    cases x <;> simp [PS.migrate] at eq
    subst_vars
    obtain ⟨u,hu,rfl⟩ := ih (x := .pend (c i)) rfl
    exact ⟨_,.enter s e c i u hmin hu,congrArg (PS.wait s e) (update_payload g (s := s) (fun j => .pend (c j)) i u)⟩
  | inner s e k i y hen _ ih =>
    cases x with
    | wait t a l =>
      simp [PS.migrate] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      obtain ⟨u,hu,rfl⟩ := ih (x := l i) rfl
      refine ⟨_,.inner _ _ l i u ?_ hu,congrArg (PS.wait _ _) (update_payload g l i u)⟩
      simpa only [PS.st_migrate] using hen
    | _ => simp [PS.migrate] at eq
  | apply s e b =>
    cases x with
    | wait t a l =>
      simp [PS.migrate] at eq
      obtain ⟨rfl,rfl,he⟩ := eq
      have he := eq_of_heq he
      have all (i) : (l i).st = .done := by
        rw [← PS.st_migrate g]
        exact congrArg PS.st (congrFun he i)
      choose d hd using fun i => PS.st_done.mp (all i)
      have el : l = fun i => .done (d i) := funext hd
      subst l
      have eb : g ∘ d = b := funext fun i => PS.done.inj (congrFun he i)
      refine ⟨_,.apply _ _ d,?_⟩
      rw [PS.migrate,bimap,eb,Function.id_comp]
    | _ => simp [PS.migrate] at eq
  | finish z =>
    cases x <;> simp [PS.migrate] at eq
    subst_vars
    exact ⟨_,.finish _,congrArg PS.done (hg _)⟩

theorem future_lift {g : B → C} (hg : ∀ x, g (φ x) = ψ (F.bimap id g x))
    {x : PS F A B} {v : F.Mu A} (hx : Relation.ReflTransGen (Step φ) (.pend v) x)
    {w : PS F A C} (h : Relation.ReflTransGen (Step ψ) (x.migrate g) w) :
    ∃! y, Relation.ReflTransGen (Step φ) x y ∧ y.migrate g = w := by
  have ex : ∃ y, Relation.ReflTransGen (Step φ) x y ∧ y.migrate g = w := by
    induction h with
    | refl => exact ⟨x,.refl,rfl⟩
    | tail _ st ih =>
      obtain ⟨y,hy,eq⟩ := ih
      obtain ⟨z,hz,ez⟩ := liftStep hg st eq
      exact ⟨z,.tail hy hz,ez⟩
  obtain ⟨y,hy,eq⟩ := ex
  exact ⟨y,⟨hy,eq⟩,fun z hz => (fits_reachable (hx.trans hz.1)).faithful
    (fits_reachable (hx.trans hy)) (hz.2.trans eq.symm)⟩

end Hopfkin.Dissect.OBif
