/-
P17. The keyed (species) version of the cut bialgebra.
An index is an occurrence. A decoration may be repeated. A cut component
is zero for a nonideal; otherwise it carries BOTH induced orders.
All equalities here are before taking coinvariants.
-/
import Mathlib.Data.Finite.Sum
import Mathlib.Algebra.GroupWithZero.Basic

namespace Hopfkin.Dissect.Keyed

variable {L M A B : Type}

@[ext] structure Dep (L A : Type) where
  label : A → L
  lt : A → A → Prop
  irr : ∀ x, ¬ lt x x
  trans : ∀ x y z, lt x y → lt y z → lt x z

namespace Dep

def pull (P : Dep L A) (f : B → A) : Dep L B where
  label x := P.label (f x)
  lt x y := P.lt (f x) (f y)
  irr _ := P.irr _
  trans _ _ _ := P.trans _ _ _

def map (P : Dep L A) (u : L → M) : Dep M A :=
  ⟨u ∘ P.label, P.lt, P.irr, P.trans⟩

def point (a : L) : Dep L Unit := ⟨fun _ => a, fun _ _ => False,
  fun _ h => h, fun _ _ _ h _ => h⟩

def past (P : Dep L A) (D : A → Prop) : Prop :=
  ∀ x y, P.lt x y → D y → D x

/-- A map parametrises a past (respectively a future) by its keys. -/
def part (P : Dep L A) (f : B → A) : Prop :=
  Function.Injective f ∧
    (P.past (fun x => ∃ b, f b = x) ∨ P.past (fun x => ¬ ∃ b, f b = x))

theorem le_from_pasts (P : Dep L A) (x y : A) :
    (x = y ∨ P.lt x y) ↔ ∀ D, P.past D → D y → D x := by
  constructor
  · rintro (rfl | h) D hd hy
    · exact hy
    · exact hd x y h hy
  · intro h
    apply h (fun z => z = y ∨ P.lt z y) _ (.inl rfl)
    rintro u v uv (rfl | vy)
    · exact .inr uv
    · exact .inr (P.trans _ _ _ uv vy)

-- Both products are the same construction with different cross relations.
def join (c : Prop) (P : Dep L A) (Q : Dep L B) : Dep L (A ⊕ B) where
  label := Sum.elim P.label Q.label
  lt
    | .inl x, .inl y => P.lt x y
    | .inr x, .inr y => Q.lt x y
    | .inl _, .inr _ => c
    | .inr _, .inl _ => False
  irr
    | .inl x => P.irr x
    | .inr x => Q.irr x
  trans
    | .inl x, .inl y, .inl z, h, k => P.trans x y z h k
    | .inr x, .inr y, .inr z, h, k => Q.trans x y z h k
    | .inl _, .inl _, .inr _, _, k => k
    | .inl _, .inr _, .inr _, h, _ => h
    | .inr _, .inl _, _, h, _ => h.elim
    | _, .inr _, .inl _, _, k => k.elim

abbrev par := @join L A B False
abbrev seq := @join L A B True

theorem map_join (c : Prop) (P : Dep L A) (Q : Dep L B) (u : L → M) :
    (join c P Q).map u = join c (P.map u) (Q.map u) := by
  apply Dep.ext
  · funext x; cases x <;> rfl
  · funext x y; cases x <;> cases y <;> rfl

/-- Keyed extension pairing, with no permutations or automorphism factors. -/
def models (P Q : Dep L A) : Prop :=
  (∀ x, P.label x = Q.label x) ∧ ∀ x y, P.lt x y → Q.lt x y

theorem product_pairing (P : Dep L A) (Q : Dep L B) (R : Dep L (A ⊕ B)) :
    (par P Q).models R ↔ P.models (R.pull Sum.inl) ∧ Q.models (R.pull Sum.inr) := by
  constructor
  · rintro ⟨lab, ord⟩
    exact ⟨⟨fun x => lab (.inl x), fun x y => ord (.inl x) (.inl y)⟩,
      ⟨fun x => lab (.inr x), fun x y => ord (.inr x) (.inr y)⟩⟩
  · rintro ⟨⟨l,h⟩,⟨r,k⟩⟩
    constructor
    · rintro (x|y)
      · exact l x
      · exact r y
    · rintro (x|x) (y|y) e
      · exact h x y e
      · exact False.elim e
      · exact False.elim e
      · exact k x y e

/-- The cut coproduct is adjoint to ordinal sum. In particular, crossing
back into the past forces the zero component, not an empty program. -/
theorem cut_pairing (P : Dep L (A ⊕ B)) (Q : Dep L A) (R : Dep L B) :
    P.models (seq Q R) ↔
      (∀ x y, ¬ P.lt (.inr y) (.inl x)) ∧
      (P.pull Sum.inl).models Q ∧ (P.pull Sum.inr).models R := by
  constructor
  · rintro ⟨lab,ord⟩
    exact ⟨fun x y => ord (.inr y) (.inl x),
      ⟨fun x => lab (.inl x), fun x y => ord (.inl x) (.inl y)⟩,
      ⟨fun x => lab (.inr x), fun x y => ord (.inr x) (.inr y)⟩⟩
  · rintro ⟨no,⟨l,h⟩,⟨r,k⟩⟩
    constructor
    · rintro (x|y)
      · exact l x
      · exact r y
    · rintro (x|x) (y|y) e
      · exact h x y e
      · exact True.intro
      · exact (no y x e).elim
      · exact k x y e

end Dep

/-- The two parts of preserving each component of the cut coproduct on
basis elements: reflecting the zero component and commuting with either
restriction, allowing a change of the names of keys. -/
abbrev Family (L M : Type) := ∀ (A : Type) [Finite A], Dep L A → Dep M A

structure PreservesCuts (F : Family L M) : Prop where
  domain : ∀ (A : Type) [Finite A] (P : Dep L A) D, (F A P).past D ↔ P.past D
  sides : ∀ (A B : Type) [Finite A] [Finite B] (P : Dep L A) (f : B → A),
    P.part f → F B (P.pull f) = (F A P).pull f

theorem cut_order {F : Family L M} (h : PreservesCuts F) [Finite A]
    (P : Dep L A) : (F A P).lt = P.lt := by
  funext x y
  apply propext
  by_cases e : x = y
  · subst y; simp [(F A P).irr x, P.irr x]
  have hx : (x = y ∨ (F A P).lt x y) ↔ (x = y ∨ P.lt x y) := by
    rw [Dep.le_from_pasts, Dep.le_from_pasts]
    simp only [h.domain]
  simpa only [e, false_or] using hx

/-- Every individual occurrence is the future of a cut in its principal past. -/
theorem cut_label {F : Family L M} (h : PreservesCuts F) [Finite A]
    (P : Dep L A) (x : A) :
    (F A P).label x = (F Unit (Dep.point (P.label x))).label () := by
  let D := {y : A // y = x ∨ P.lt y x}
  let f : D → A := Subtype.val
  let t : D := ⟨x, .inl rfl⟩
  let g : Unit → D := fun _ => t
  have hf : P.part f := by
    refine ⟨Subtype.val_injective, .inl ?_⟩
    rintro a b hab ⟨z,rfl⟩
    have hx : P.lt a x := by
      rcases z.property with e | k
      · exact (show f z = x from e) ▸ hab
      · exact P.trans a (f z) x hab k
    exact ⟨⟨a,.inr hx⟩, rfl⟩
  have hg : (P.pull f).part g := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, .inr ?_⟩
    rintro a b hab _ ⟨u,rfl⟩
    change P.lt x b.val at hab
    rcases b.property with e | k
    · exact P.irr x (Eq.mp (congrArg (P.lt x) e) hab)
    · exact P.irr x (P.trans _ _ _ hab k)
  have pe : (P.pull f).pull g = Dep.point (P.label x) := by
    apply Dep.ext
    · rfl
    · funext _ _
      exact propext (iff_false_intro (P.irr x))
  have eq := h.sides D Unit (P.pull f) g hg
  rw [pe, h.sides A D P f hf] at eq
  exact congrArg (fun Q : Dep M Unit => Q.label ()) eq.symm

theorem rigidity (F : Family L M) :
    PreservesCuts F ↔
      ∃! u : L → M, ∀ (A : Type) [Finite A] (P : Dep L A), F A P = P.map u := by
  constructor
  · intro h
    let u := fun a => (F Unit (Dep.point a)).label ()
    refine ⟨u, ?_, ?_⟩
    · intro A _ P
      exact Dep.ext (funext (cut_label h P)) (cut_order h P)
    · intro v hv
      funext a
      exact congrArg (fun Q : Dep M Unit => Q.label ()) (hv Unit (Dep.point a)).symm
  · rintro ⟨u,hu,_⟩
    constructor
    · intro A _ P D
      rw [hu]; rfl
    · intro A B _ _ P f _
      rw [hu,hu]; rfl

/-- On these basis maps the coalgebra law forces the parallel product
law, and even preservation of sequential composition. -/
theorem preserves_both {F : Family L M} (h : PreservesCuts F) [Finite A] [Finite B]
    (c : Prop) (P : Dep L A) (Q : Dep L B) :
    F (A ⊕ B) (Dep.join c P Q) = Dep.join c (F A P) (F B Q) := by
  obtain ⟨u,hu,_⟩ := (rigidity F).mp h
  rw [hu,hu,hu,Dep.map_join]

/-! Order predicates are the coordinates given by extension tests.
On a fixed split the two algebra operations have particularly simple duals. -/
namespace Logic

variable {K : Type} [MonoidWithZero K] [Nontrivial K]

def agrees (C : Dep L A → Prop) (p q : Dep L A → K) : Prop := ∀ R, C R → p R = q R

def product (p : Dep L A → K) (q : Dep L B → K) (R : Dep L (A ⊕ B)) : K :=
  p (R.pull Sum.inl) * q (R.pull Sum.inr)

def cut (p : Dep L (A ⊕ B) → K) (Q : Dep L A) (R : Dep L B) : K :=
  p (Dep.seq Q R)

open Classical

/-- Exactly which predicates on observation shapes let parallel composition descend? -/
theorem product_criterion (C : Dep L A → Prop) (D : Dep L B → Prop)
    (E : Dep L (A ⊕ B) → Prop) :
    (∀ (p p' : Dep L A → K) (q q' : Dep L B → K), agrees C p p' → agrees D q q' →
      agrees E (product p q) (product p' q')) ↔
    ∀ R, E R → C (R.pull Sum.inl) ∧ D (R.pull Sum.inr) := by
  constructor
  · intro h R hr
    constructor
    · by_contra bad
      have e := h (fun _ => 0) (fun P => if C P then 0 else 1)
        (fun _ => 1) (fun _ => 1) (fun P hp => (if_pos hp).symm) (fun _ _ => rfl) R hr
      simp [product, bad] at e
    · by_contra bad
      have e := h (fun _ => 1) (fun _ => 1)
        (fun _ => 0) (fun P => if D P then 0 else 1) (fun _ _ => rfl)
        (fun P hp => (if_pos hp).symm) R hr
      simp [product, bad] at e
  · intro h p p' q q' hp hq R hr
    exact congrArg₂ (· * ·) (hp _ (h R hr).1) (hq _ (h R hr).2)

/-- The cut criterion is closure under the *other* product. -/
theorem cut_criterion (C : Dep L A → Prop) (D : Dep L B → Prop)
    (E : Dep L (A ⊕ B) → Prop) :
    (∀ (p q : Dep L (A ⊕ B) → K), agrees E p q →
      ∀ Q R, C Q → D R → cut p Q R = cut q Q R) ↔
    ∀ Q R, C Q → D R → E (Dep.seq Q R) := by
  constructor
  · intro h Q R hq hr
    by_contra bad
    have e := h (fun _ => 0) (fun P => if E P then 0 else 1)
      (fun P hp => (if_pos hp).symm) Q R hq hr
    simp [cut, bad] at e
  · exact fun h _ _ e Q R hq hr => e _ (h Q R hq hr)

end Logic
end Hopfkin.Dissect.Keyed
