-- P17, Δ8 item 6(c): distributed checkpoints. Place the positions of a finite order into two
-- sites `S` and `T` (positions `S ⊕ T`, any order `lt` on them). A global configuration is a
-- pair of local configurations whose union is down-closed (`configSplit`). Every pair of local
-- configurations is globally consistent iff no element of `S` is comparable to an element of `T`
-- (`all_consistent_iff`); the par law `σ(p ∥ q) = σp · σq` is the special case `lt = parR lp lq`
-- (`configPar'`). This is the consistent-cut condition of Chandy–Lamport (1985), where local
-- states are prefixes of each process and cross-site order comes from messages.
import Hopfkin.Dissect.Poset

namespace Hopfkin.Dissect

variable {S T : Type} (lt : S ⊕ T → S ⊕ T → Bool)

/-- restriction to the site `S` -/
def resS : S → S → Bool := fun a b => lt (.inl a) (.inl b)
/-- restriction to the site `T` -/
def resT : T → T → Bool := fun a b => lt (.inr a) (.inr b)

/-- **global = locally consistent pairs whose union is down-closed** -/
def configSplit :
    Config lt ≃ {p : Config (resS lt) × Config (resT lt) // DownClosed lt (Sum.elim p.1.1 p.2.1)} where
  toFun D := ⟨(⟨fun a => D.1 (.inl a), fun a b h => D.2 _ _ h⟩, ⟨fun a => D.1 (.inr a),
    fun a b h => D.2 _ _ h⟩), fun u v h hv => by
      have e : Sum.elim (fun a => D.1 (.inl a)) (fun a => D.1 (.inr a)) = D.1 :=
        funext fun u => by rcases u with u | u <;> rfl
      simp only [e] at hv ⊢; exact D.2 u v h hv⟩
  invFun p := ⟨Sum.elim p.1.1.1 p.1.2.1, p.2⟩
  left_inv D := Subtype.ext (funext fun u => by rcases u with u | u <;> rfl)
  right_inv _ := rfl

/-- **every pair is consistent iff the sites are incomparable** -/
theorem all_consistent_iff :
    (∀ (DS : Config (resS lt)) (DT : Config (resT lt)), DownClosed lt (Sum.elim DS.1 DT.1)) ↔
      ∀ a b, lt (.inl a) (.inr b) = false ∧ lt (.inr b) (.inl a) = false := by
  constructor
  · intro H a b
    constructor
    · by_contra h
      have := H ⟨fun _ => false, fun _ _ _ h => h⟩ ⟨fun _ => true, fun _ _ _ _ => rfl⟩ (.inl a) (.inr b)
        (by simpa using h) rfl
      simp at this
    · by_contra h
      have := H ⟨fun _ => true, fun _ _ _ _ => rfl⟩ ⟨fun _ => false, fun _ _ _ h => h⟩ (.inr b) (.inl a)
        (by simpa using h) rfl
      simp at this
  · intro H DS DT u v h hv
    rcases u with a | a <;> rcases v with b | b
    · exact DS.2 a b h hv
    · rw [(H a b).1] at h; cases h
    · rw [(H b a).2] at h; cases h
    · exact DT.2 a b h hv

/-- the par law as the special case of incomparable sites -/
def configPar' {α β : Type} (lp : α → α → Bool) (lq : β → β → Bool) :
    Config (parR lp lq) ≃ Config lp × Config lq :=
  (configSplit (parR lp lq)).trans <| Equiv.subtypeUnivEquiv fun p =>
    (all_consistent_iff (parR lp lq)).2 (fun _ _ => ⟨rfl, rfl⟩) p.1 p.2

end Hopfkin.Dissect
