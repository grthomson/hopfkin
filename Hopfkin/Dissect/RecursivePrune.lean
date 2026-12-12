-- P17, Δ15 item 3 (the fixpoint): `Fr B R` is the initial algebra
--   `μZ. R × F(A, B) ⊔ Σ_s F⁺_s(μF, Z, B)`,
-- where `F⁺_s(X∘, X◐, X●)` is a cell of the shape order on the recursive positions, not all
-- pending, with a not-started position carrying `X∘ = μF`, an in-progress one `X◐ = Z`, and a
-- terminated one `X● = B`. A frame over a value forgets the value by `prune φ`, which replaces each
-- terminated subtree by its result under `cata φ`: the data a machine that discards finished
-- subtrees keeps (the Haskell `pcata`; the Lean machine `RecursiveRun.PS` is not linked). Taking
-- `B = μF` and `φ = inn` (so `cata inn = id`), `pruneEquiv` is a bijection
--   `Σ v, FrOn v ≃ Fr (μF) R`,
-- so with `frEquiv` the in-progress states of all values, with payloads, are exactly `Fr (μF) R`.
import Hopfkin.Dissect.RecursiveFrame

namespace Hopfkin.Dissect
namespace OBif

variable {F : OBif} {A B R : Type}

variable (F A B R) in
mutual
/-- frames with terminated subtrees replaced by results in `B` -/
inductive Fr : Type
  | run (s : F.Sh) (e : F.El s → A) (b : F.Rec s → B) (r : R)
  | wait (s : F.Sh) (e : F.El s → A) (t : F.Rec s → Prog) (ht : IsCell (F.lt s) t)
      (hne : ∃ i, t i ≠ .pending) (k : ∀ i, FSlot (t i))
/-- a recursive position of a waiting frame: `μF`, a frame, or `B`, by block status -/
inductive FSlot : Prog → Type
  | pending (v : F.Mu A) : FSlot .pending
  | active (f : Fr) : FSlot .active
  | done (b : B) : FSlot .done
end

mutual
/-- forget the value, replacing each terminated subtree by its result -/
def FrOn.prune (φ : F.Obj A B → B) : {v : F.Mu A} → FrOn F A R v → Fr F A B R
  | _, .run s e c r => .run s e (cata φ ∘ c) r
  | _, .wait s e _ t ht hne k => .wait s e t ht hne fun i => (k i).prune φ
def Slot.prune (φ : F.Obj A B → B) : {u : Prog} → {v : F.Mu A} → Slot F A R u v → FSlot F A B R u
  | _, _, .pending v => .pending v
  | _, _, .active f => .active (f.prune φ)
  | _, _, .done v => .done (cata φ v)
end

theorem cata_inn_eq_id : cata (Mu.inn (F := F) (A := A)) = id :=
  (cata_unique _ id fun x => by rw [bimap_id]; rfl).symm

mutual
/-- the value under a frame of `Fr (μF) R` -/
def Fr.base : Fr F A (F.Mu A) R → F.Mu A
  | .run s e b _ => .mk s e b
  | .wait s e _ _ _ k => .mk s e fun i => (k i).base
def FSlot.base : {u : Prog} → FSlot F A (F.Mu A) R u → F.Mu A
  | _, .pending v => v
  | _, .active f => f.base
  | _, .done v => v
end

mutual
/-- a frame of `Fr (μF) R` as a frame over its value -/
def Fr.lift : (f : Fr F A (F.Mu A) R) → FrOn F A R f.base
  | .run s e b r => .run s e b r
  | .wait s e t ht hne k => .wait s e (fun i => (k i).base) t ht hne fun i => (k i).lift
def FSlot.lift : {u : Prog} → (k : FSlot F A (F.Mu A) R u) → Slot F A R u k.base
  | _, .pending v => .pending v
  | _, .active f => .active f.lift
  | _, .done v => .done v
end

mutual
theorem Fr.prune_lift : ∀ f : Fr F A (F.Mu A) R, f.lift.prune Mu.inn = f
  | .run s e b r => by
    show Fr.run s e (cata Mu.inn ∘ b) r = _
    rw [cata_inn_eq_id]; rfl
  | .wait s e t ht hne k => by
    show Fr.wait s e t ht hne (fun i => (k i).lift.prune Mu.inn) = _
    congr 1
    funext i
    exact FSlot.prune_lift (k i)
theorem FSlot.prune_lift : ∀ {u : Prog} (k : FSlot F A (F.Mu A) R u), k.lift.prune Mu.inn = k
  | _, .pending _ => rfl
  | _, .active f => by
    show FSlot.active (f.lift.prune Mu.inn) = _
    rw [Fr.prune_lift f]
  | _, .done v => by
    show FSlot.done (cata Mu.inn v) = _
    rw [cata_inn_eq_id]; rfl
end

theorem wait_sigma_congr {s : F.Sh} {e : F.El s → A} {t : F.Rec s → Prog}
    {ht : IsCell (F.lt s) t} {hne : ∃ i, t i ≠ .pending} {c c' : F.Rec s → F.Mu A}
    {k : ∀ i, Slot F A R (t i) (c i)} {k' : ∀ i, Slot F A R (t i) (c' i)}
    (h : ∀ i, (⟨c i, k i⟩ : Σ v, Slot F A R (t i) v) = ⟨c' i, k' i⟩) :
    (⟨.mk s e c, .wait s e c t ht hne k⟩ : Σ v, FrOn F A R v) =
      ⟨.mk s e c', .wait s e c' t ht hne k'⟩ := by
  have hc : c = c' := funext fun i => congrArg Sigma.fst (h i)
  subst hc
  have : k = k' := funext fun i => eq_of_heq (Sigma.mk.inj_iff.1 (h i)).2
  subst this
  rfl

mutual
theorem FrOn.lift_prune : ∀ {v : F.Mu A} (f : FrOn F A R v),
    (⟨(f.prune Mu.inn).base, (f.prune Mu.inn).lift⟩ : Σ v, FrOn F A R v) = ⟨v, f⟩
  | _, .run s e c r => by
    show (⟨.mk s e (cata Mu.inn ∘ c), .run s e (cata Mu.inn ∘ c) r⟩ : Σ v, FrOn F A R v) = _
    rw [cata_inn_eq_id]; rfl
  | _, .wait s e c t ht hne k => wait_sigma_congr fun i => Slot.lift_prune (k i)
theorem Slot.lift_prune : ∀ {u : Prog} {v : F.Mu A} (k : Slot F A R u v),
    (⟨(k.prune Mu.inn).base, (k.prune Mu.inn).lift⟩ : Σ v, Slot F A R u v) = ⟨v, k⟩
  | _, _, .pending _ => rfl
  | _, _, .active f => by
    have h := FrOn.lift_prune f
    show (⟨(f.prune Mu.inn).base, .active (f.prune Mu.inn).lift⟩ : Σ v, Slot F A R .active v) = _
    rw [Sigma.mk.inj_iff] at h ⊢
    obtain ⟨h₁, h₂⟩ := h
    refine ⟨h₁, ?_⟩
    revert h₂
    generalize (f.prune Mu.inn).lift = g
    generalize (f.prune Mu.inn).base = w at g h₁
    subst h₁
    intro h₂; rw [eq_of_heq h₂]
  | _, _, .done v => by
    show (⟨cata Mu.inn v, .done (cata Mu.inn v)⟩ : Σ v, Slot F A R .done v) = _
    rw [cata_inn_eq_id]; rfl
end

/-- **Item 3 (the fixpoint).** In-progress frames over all values are `Fr (μF) R`. -/
def pruneEquiv : (Σ v : F.Mu A, FrOn F A R v) ≃ Fr F A (F.Mu A) R where
  toFun x := x.2.prune Mu.inn
  invFun f := ⟨f.base, f.lift⟩
  left_inv x := FrOn.lift_prune x.2
  right_inv f := Fr.prune_lift f

/-- **Item 3, with `frEquiv`.** The in-progress states of all values, with a payload at each
running event, are the frames `Fr (μF) R`. -/
def stateEquiv : (Σ v : F.Mu A, InProg R v) ≃ Fr F A (F.Mu A) R :=
  (Equiv.sigmaCongrRight fun v => (frEquiv v).symm).trans pruneEquiv

end OBif
end Hopfkin.Dissect
