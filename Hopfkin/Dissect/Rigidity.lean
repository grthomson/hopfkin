/- Fixed shape rigidity. A Boolean payload at each pending position encodes
a nonempty subset by adding the focus. Every minimal member can be its focus. -/
import Hopfkin.Dissect.McBrideRight
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

namespace Hopfkin.Dissect.Rigidity

variable {α : Type} {lt : α → α → Bool}

def initial (hs : IsStrict lt) (a : α) : Diss lt :=
  ⟨(fun x => lt x a, a), fun x y h => hs.2 x y a h, hs.1 a, fun _ h => h⟩

abbrev Pending (d : Diss lt) := {x // d.1.1 x = false ∧ x ≠ d.1.2}

abbrev Layer (lt : α → α → Bool) (A B : Type) :=
  Σ d : Diss lt, (Pending d → A) × ({x // d.1.1 x = true} → B)

abbrev RightType (lt : α → α → Bool) (A B : Type) :=
  ((α → A) ⊕ (Layer lt A B × B)) ≃ ((Layer lt A B × A) ⊕ (α → B))

theorem ideals_iff (hs : IsStrict lt) :
    (∀ c d : Config lt, (∀ x, c.1 x = true → d.1 x = true) ∨
      (∀ x, d.1 x = true → c.1 x = true)) ↔ Trichotomous lt := by
  constructor
  · intro h x y ne
    classical
    rcases h (plugD (initial hs x)) (plugD (initial hs y)) with h | h
    · left; simpa [plugD,initial,ne] using h x (by simp [plugD,initial])
    · right; simpa [plugD,initial,ne.symm] using h y (by simp [plugD,initial])
  · intro ht c d
    by_cases sub : ∀ x, c.1 x = true → d.1 x = true
    · exact .inl sub
    push_neg at sub
    obtain ⟨x,hx,hx'⟩ := sub
    right
    intro y hy
    by_cases eq : x = y
    · exact eq ▸ hx
    exact (ht x y eq).elim (fun h => False.elim (hx' (d.2 x y h hy))) (fun h => c.2 y x h hx)

theorem two_ready (hs : IsStrict lt) {x y : α} (xy : lt x y = false) (yx : lt y x = false) :
    ∃ c : Config lt, Enabled lt c.1 x ∧ Enabled lt c.1 y := by
  let c : Config lt := ⟨fun z => lt z x || lt z y, by
    intro u v uv hv
    simp only [Bool.or_eq_true] at hv ⊢
    exact hv.imp (hs.2 u v x uv) (hs.2 u v y uv)⟩
  exact ⟨c,⟨by simp [c,hs.1,xy],fun z hz => by simp [c,hz]⟩,
    ⟨by simp [c,hs.1,yx],fun z hz => by simp [c,hz]⟩⟩

theorem focus_iff (hs : IsStrict lt) :
    Function.Bijective (fun d : Diss lt => d.1.2) ↔ Trichotomous lt := by
  constructor
  · intro h x y ne
    by_contra bad
    have xy := Bool.eq_false_iff.mpr (not_or.mp bad).1
    have yx := Bool.eq_false_iff.mpr (not_or.mp bad).2
    obtain ⟨c,cx,cy⟩ := two_ready hs xy yx
    classical
    let d : Diss lt := ⟨(c.1,y),c.2,cy⟩
    let e : Diss lt := ⟨((plugD d).1,x),(plugD d).2,by
      exact ⟨by simp [plugD,d,ne,cx.1], fun z hz => by simp [plugD,d,cx.2 z hz]⟩⟩
    have eq := h.1 (a₁ := e) (a₂ := initial hs x) rfl
    have eq' := congrArg (fun t : Diss lt => t.1.1 y) eq
    simp [e,d,plugD,initial,yx] at eq'
  · intro ht
    refine ⟨?_, fun x => ⟨initial hs x,rfl⟩⟩
    have det (d : Diss lt) : d.1.1 = fun x => lt x d.1.2 := by
      funext x
      by_cases eq : x = d.1.2
      · rw [eq,d.2.2.1,hs.1]
      rcases ht x _ eq with h | h
      · rw [d.2.2.2 x h,h]
      · have hd : d.1.1 x = false := Bool.eq_false_iff.mpr fun hx => by
          have := d.2.1 _ x h hx
          simp [d.2.2.1] at this
        have hh : lt x d.1.2 = false := Bool.eq_false_iff.mpr fun hx => by
          have := hs.2 _ _ _ h hx
          simp [hs.1] at this
        rw [hd,hh]
    intro a b eq
    change a.1.2 = b.1.2 at eq
    exact Subtype.ext (Prod.ext (by rw [det a,det b,eq]) eq)

variable [DecidableEq α]

def encode : Option (Layer lt Bool Unit) → α → Bool
  | none => fun _ => false
  | some ⟨d,p,_⟩ => fun x =>
      if e : x = d.1.2 then true else
      if h : d.1.1 x = false then p ⟨x,h,e⟩ else false

def marked (hs : IsStrict lt) (S : α → Bool) (x : α) : Layer lt Bool Unit :=
  ⟨initial hs x,fun z => S z.1,fun _ => ()⟩

theorem encode_marked (hs : IsStrict lt) (S : α → Bool) (x : α) (hx : S x = true)
    (min : ∀ y, lt y x = true → S y = false) :
    encode (some (marked hs S x)) = S := by
  funext y
  by_cases eq : y = x
  · subst y; simp [encode,marked,initial,hx]
  cases h : lt y x with
  | false => simp [encode,marked,initial,eq,h]
  | true => simp [encode,marked,initial,eq,h,min y h]

theorem onto [Finite α] (hs : IsStrict lt) :
    Function.Surjective (encode (lt := lt)) := by
  intro S
  by_cases ex : ∃ x, (!S x) = false
  · obtain ⟨x,hx,hmin⟩ := exists_enabled hs (D := fun y => !S y) ex
    exact ⟨some (marked hs S x),encode_marked hs S x (by simpa using hx)
      (fun y h => by simpa using hmin y h)⟩
  · refine ⟨none,funext fun y => ?_⟩
    cases h : S y
    · rfl
    · exact False.elim (ex ⟨y,by simp [h]⟩)

theorem total_of_injective (hs : IsStrict lt) (inj : Function.Injective (encode (lt := lt))) :
    Trichotomous lt := by
  intro x y ne
  by_contra bad
  have xy := Bool.eq_false_iff.mpr (not_or.mp bad).1
  have yx := Bool.eq_false_iff.mpr (not_or.mp bad).2
  let S := fun z => decide (z = x ∨ z = y)
  have hx := encode_marked hs S x (by simp [S]) (by
    intro z hz; simp [S]; grind [IsStrict])
  have hy := encode_marked hs S y (by simp [S]) (by
    intro z hz; simp [S]; grind [IsStrict])
  exact ne (congrArg (fun d : Layer lt Bool Unit => d.1.1.2)
    (Option.some.inj (inj (hx.trans hy.symm))))

theorem single_test [Fintype α] (hs : IsStrict lt) (r : RightType lt Bool Unit) :
    Trichotomous lt := by
  classical
  letI : Fintype (Diss lt) := Fintype.ofFinite _
  letI (d : Diss lt) : Fintype (Pending d) := by unfold Pending; exact Fintype.ofFinite _
  letI (d : Diss lt) : Fintype {x // d.1.1 x = true} := Fintype.ofFinite _
  letI : Fintype (Layer lt Bool Unit) := Fintype.ofFinite _
  apply total_of_injective hs
  refine ((Fintype.bijective_iff_surjective_and_card (encode (lt := lt))).mpr ⟨onto hs,?_⟩).1
  have eq := Fintype.card_congr r
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_unit,Fintype.card_bool,Fintype.card_fun,Fintype.card_fun,Fintype.card_unit,Nat.one_pow] at eq
  rw [Fintype.card_option,Fintype.card_fun]
  omega

end Hopfkin.Dissect.Rigidity
