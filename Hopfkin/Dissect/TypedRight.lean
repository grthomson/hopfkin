/- The two sides of right are presentations of a single coloured ideal.
The focus has its own slot, labelled B on entry and A on exit. -/
import Hopfkin.Dissect.Rigidity

namespace Hopfkin.Dissect.Rigidity
variable {α : Type} {lt : α → α → Bool} [DecidableEq α]

def boundary (b : Bool) : Option (Diss lt) → Config lt
  | none => ⟨fun _ => !b,fun _ _ _ h => h⟩
  | some d => if b then plugD d else ⟨d.1.1,d.2.1⟩

theorem before_bij [Finite α] (hs : IsStrict lt) (ht : Trichotomous lt) :
    Function.Bijective (boundary (lt := lt) false) := by
  constructor
  · rintro (_ | d) (_ | e) eq
    · rfl
    · have h := congrArg (fun c : Config lt => c.1 e.1.2) eq
      simp [boundary,e.2.2.1] at h
    · have h := congrArg (fun c : Config lt => c.1 d.1.2) eq
      simp [boundary,d.2.2.1] at h
    · have h : d.1.1 = e.1.1 := congrArg Subtype.val eq
      have he : Enabled lt d.1.1 e.1.2 := h.symm ▸ e.2.2
      exact congrArg some (Subtype.ext (Prod.ext h (enabled_unique ht d.2.2 he)))
  · intro c
    by_cases any : ∃ x, c.1 x = false
    · obtain ⟨x,hx⟩ := exists_enabled hs any
      exact ⟨some ⟨(c.1,x),c.2,hx⟩,rfl⟩
    · exact ⟨none,Subtype.ext (funext fun x =>
        (Bool.eq_true_of_not_eq_false (fun h => any ⟨x,h⟩)).symm)⟩

theorem after_inj (hs : IsStrict lt) (ht : Trichotomous lt) :
    Function.Injective (boundary (lt := lt) true) := by
  have outside (d e : Diss lt) (eq : plugD d = plugD e)
      (h : lt d.1.2 e.1.2 = true) : False := by
    have he : (plugD d).1 e.1.2 = true := by rw [eq]; simp [plugD]
    have ne : e.1.2 ≠ d.1.2 := fun u => by rw [u,hs.1] at h; contradiction
    have hd : d.1.1 e.1.2 = true := by simpa [plugD,ne] using he
    have := d.2.1 _ _ h hd
    simp [d.2.2.1] at this
  rintro (_ | d) (_ | e) eq
  · rfl
  · have h := congrArg (fun c : Config lt => c.1 e.1.2) eq
    simp [boundary,plugD] at h
  · have h := congrArg (fun c : Config lt => c.1 d.1.2) eq
    simp [boundary,plugD] at h
  · exact congrArg some ((focus_iff hs).mpr ht |>.1 (a₁ := d) (a₂ := e)
      (by by_contra ne; exact (ht _ _ ne).elim (outside d e eq) (outside e d eq.symm)))

theorem boundary_bij [Fintype α] (hs : IsStrict lt) (ht : Trichotomous lt) (b : Bool) :
    Function.Bijective (boundary (lt := lt) b) := by
  classical
  cases b
  · exact before_bij hs ht
  · letI : Fintype (Diss lt) := Fintype.ofFinite _
    letI : Fintype (Config lt) := Fintype.ofFinite _
    exact (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨after_inj hs ht,Fintype.card_congr (Equiv.ofBijective _ (before_bij hs ht))⟩

abbrev Slots (d : Diss lt) := Pending d ⊕ ({x // d.1.1 x = true} ⊕ Unit)

def place (d : Diss lt) : Slots d ≃ α where
  toFun
    | .inl x => x.1
    | .inr (.inl x) => x.1
    | .inr (.inr _) => d.1.2
  invFun x := if h : d.1.1 x = true then .inr (.inl ⟨x,h⟩)
    else if e : x = d.1.2 then .inr (.inr ()) else .inl ⟨x,Bool.eq_false_iff.mpr h,e⟩
  left_inv := by
    rintro (x | x | u)
    · simp [x.2.1,x.2.2]
    · simp [x.2]
    · simp [d.2.2.1]
  right_inv x := by
    by_cases h : d.1.1 x = true
    · simp [h]
    by_cases e : x = d.1.2
    · subst x; simp [d.2.2.1]
    · simp [h,e]

abbrev side (lt : α → α → Bool) (b : Bool) : Fam Bool where
  X := Option (Diss lt)
  pos | none => α | some d => Slots d
  lab | none,_ => !b
      | some _,.inl _ => false
      | some _,.inr (.inl _) => true
      | some _,.inr (.inr _) => b

abbrev cuts (lt : α → α → Bool) : Fam Bool := ⟨Config lt,fun _ => α,fun c => c.1⟩

noncomputable def plug [Fintype α] (hs : IsStrict lt) (ht : Trichotomous lt) (b : Bool) :
    LIso (side lt b) (cuts lt) where
  e := Equiv.ofBijective _ (boundary_bij hs ht b)
  π | none => Equiv.refl _ | some d => place d
  lab_eq := by
    rintro (_ | d) i
    · rfl
    change (boundary b (some d)).1 (place d i) = _
    rcases i with x | x | u
    · cases b <;> simp [boundary,plugD,place,x.2.1,x.2.2]
    · cases b <;> simp [boundary,plugD,place,x.2]
    · cases b <;> simp [boundary,plugD,place,d.2.2.1]

/-- Natural in both payload types. Its inverse unstarts the next position
and recovers the last terminated one, including the empty shape. -/
noncomputable def right [Fintype α] (hs : IsStrict lt) (ht : Trichotomous lt) :
    NatIso (side lt true) (side lt false) :=
  (plug hs ht true).toNat.trans (plug hs ht false).toNat.symm

def unpack (V : Bool → Type) (b : Bool) :
    (side lt b).Ext V ≃ ((α → V (!b)) ⊕ Layer lt (V false) (V true) × V b) where
  toFun
    | ⟨none,k⟩ => .inl k
    | ⟨some d,k⟩ => .inr (⟨d,fun x => k (.inl x),fun x => k (.inr (.inl x))⟩,k (.inr (.inr ())))
  invFun
    | .inl k => ⟨none,k⟩
    | .inr (⟨d,k,l⟩,v) => ⟨some d,fun
        | .inl x => k x
        | .inr (.inl x) => l x
        | .inr (.inr _) => v⟩
  left_inv := by
    rintro ⟨_ | d,k⟩
    · rfl
    · exact Sigma.ext rfl (heq_of_eq (funext fun | .inl _ => rfl
                                                 | .inr (.inl _) => rfl
                                                 | .inr (.inr ()) => rfl))
  right_inv := by rintro (k | ⟨⟨d,k,l⟩,v⟩) <;> rfl

noncomputable def typed [Fintype α] (hs : IsStrict lt) (ht : Trichotomous lt)
    (A B : Type) : RightType lt A B :=
  let V : Bool → Type := fun b => if b then B else A
  (unpack V true).symm.trans (((right hs ht).iso V).trans
    ((unpack V false).trans (Equiv.sumComm _ _)))

theorem rigid [Fintype α] (hs : IsStrict lt) :
    Nonempty (RightType lt Bool Unit) ↔ Trichotomous lt :=
  ⟨fun ⟨r⟩ => single_test hs r,fun ht => ⟨typed hs ht _ _⟩⟩

end Hopfkin.Dissect.Rigidity
