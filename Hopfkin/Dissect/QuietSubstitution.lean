import Hopfkin.Dissect.FreeSuspension

namespace Hopfkin.Dissect.OBif
variable {F : OBif} {A B : Type}

/-- Terms whose canonical decoding is a valid quiet suspension. -/
def Admits (t : Term F A B) := t.decode.valid

/-- Closure under the existing substitution on free terms, across all inputs. -/
def BindClosed (F : OBif) (A : Type) : Prop :=
  ∀ {B C : Type} (t : Term F A B) (g : B → Term F A C),
    Admits t → (∀ b, Admits (g b)) → Admits (t.bind g)

private theorem oneLayer {s : F.Sh} (e : F.El s → A) (b : F.Rec s → B) (i : F.Rec s) :
    Admits (Term.node s e (fun j => .var (b j))) ∧
    (Term.node s e (fun j => .var (b j))).decode.st = .active := by
  have h : ∃ j, (PS.done (b j) : PS F A B).st ≠ .pending := ⟨i, by simp [PS.st]⟩
  change (pack s e (fun j => PS.done (b j))).valid ∧
    (pack s e (fun j => PS.done (b j))).st = .active
  rw [pack_wait h]
  exact ⟨⟨fun _ _ _ _ => rfl,h,fun _ => trivial⟩,rfl⟩

/-- Two variable names suffice. Keep one returned result, and reopen its predecessor.
All element types need only admit a labelling of the shape being tested. -/
theorem boolean_bind_test (hs : ∀ s, IsStrict (F.lt s))
    (closed : ∀ (t : Term F A Bool) (g : Bool → Term F A Unit),
      Admits t → (∀ b, Admits (g b)) → Admits (t.bind g))
    (s : F.Sh) (e : F.El s → A) (i j : F.Rec s) : F.lt s i j = false := by
  by_contra bad
  have hij : F.lt s i j = true := Bool.eq_true_of_not_eq_false bad
  have ne : j ≠ i := by intro h; subst j; simp [(hs s).1] at hij
  let b := fun x : F.Rec s => decide (x = i)
  let u := Term.node s e (fun _ => Term.var ())
  let g : Bool → Term F A Unit := fun x => if x then u else .var ()
  have hu : Admits u ∧ u.decode.st = .active := oneLayer e (fun _ => ()) i
  have hg : ∀ x, Admits (g x) := by
    intro x; cases x
    · exact True.intro
    · exact hu.1
  have h := closed _ g (oneLayer e b i).1 hg
  let k := fun x => (g (b x)).decode
  have hi : (k i).st = .active := by simpa [k,g,b] using hu.2
  have hj : (k j).st = .done := by simp [k,g,b,ne,Term.decode,PS.st]
  change (pack s e k).valid at h
  rw [pack_wait (k := k) ⟨j,by simp [hj]⟩] at h
  have he : (k i).st = .done := h.1 i j hij (by simp [hj])
  simp [hi] at he

theorem bindClosed_iff [Nonempty A] (hs : ∀ s, IsStrict (F.lt s)) :
    BindClosed F A ↔ ∀ s i j, F.lt s i j = false := by
  constructor
  · intro h s
    exact boolean_bind_test hs (fun t g => h t g) s (fun _ => Classical.arbitrary A)
  · intro h _ _ t g _ _
    exact (t.bind g).decode_valid h

end Hopfkin.Dissect.OBif
