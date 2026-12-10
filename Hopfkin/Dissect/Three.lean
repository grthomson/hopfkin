-- P17, A2b/A3 over series-parallel types: causal splits (a shape and a focus), their seq/par
-- rules as natural isomorphisms with (past, active, future, concurrent) weights, the diagonal, the
-- substitution `Diss t ≃ Σ d : CausalSplit t, Config (concurrent region of d)`; diagonals in `Diagonal.lean`.
import Hopfkin.Dissect.Subst
import Hopfkin.Dissect.Natural

namespace Hopfkin.Dissect

/-! ### The orders are strict; parallel-free orders are total -/

variable {α β : Type}

theorem seqR_strict {lp : α → α → Bool} {lq : β → β → Bool} (hp : IsStrict lp)
    (hq : IsStrict lq) : IsStrict (seqR lp lq) :=
  ⟨fun | .inl x => hp.1 x | .inr x => hq.1 x, fun
    | .inl x, .inl y, .inl z, h₁, h₂ => hp.2 x y z h₁ h₂
    | .inr x, .inr y, .inr z, h₁, h₂ => hq.2 x y z h₁ h₂
    | .inl _, _, .inr _, _, _ => rfl
    | .inr _, .inl _, _, h, _ => by simp [seqR] at h
    | _, .inr _, .inl _, _, h => by simp [seqR] at h⟩

theorem parR_strict {lp : α → α → Bool} {lq : β → β → Bool} (hp : IsStrict lp)
    (hq : IsStrict lq) : IsStrict (parR lp lq) :=
  ⟨fun | .inl x => hp.1 x | .inr x => hq.1 x, fun
    | .inl x, .inl y, .inl z, h₁, h₂ => hp.2 x y z h₁ h₂
    | .inr x, .inr y, .inr z, h₁, h₂ => hq.2 x y z h₁ h₂
    | .inl _, .inr _, _, h, _ => by simp [parR] at h
    | .inr _, .inl _, _, h, _ => by simp [parR] at h
    | .inl _, .inl _, .inr _, _, h => by simp [parR] at h
    | .inr _, .inr _, .inl _, _, h => by simp [parR] at h⟩

theorem ord_strict : ∀ (t : SP) (s : Shape t), IsStrict (ord t s)
  | .K, _ => ⟨fun _ => rfl, fun _ _ _ h _ => by simp [ord] at h⟩
  | .I, _ => ⟨fun _ => rfl, fun _ _ _ h _ => by simp [ord] at h⟩
  | .sum p _, .inl a => ord_strict p a
  | .sum _ q, .inr b => ord_strict q b
  | .seq p q, s => seqR_strict (ord_strict p s.1) (ord_strict q s.2)
  | .par p q, s => parR_strict (ord_strict p s.1) (ord_strict q s.2)
  | .rule _ p, s => seqR_strict (ord_strict p s) ⟨fun _ => rfl, fun _ _ _ h _ => by simp at h⟩

/-- any two distinct positions are comparable -/
def Total (lt : α → α → Bool) : Prop := ∀ x y, x ≠ y → lt x y = true ∨ lt y x = true

def parFree : SP → Bool
  | .K | .I => true
  | .sum p q | .seq p q => parFree p && parFree q
  | .par _ _ => false
  | .rule _ p => parFree p

theorem seqR_total {lp : α → α → Bool} {lq : β → β → Bool} (hp : Total lp) (hq : Total lq) :
    Total (seqR lp lq) := fun
  | .inl x, .inl y, h => hp x y fun e => h (by rw [e])
  | .inr x, .inr y, h => hq x y fun e => h (by rw [e])
  | .inl _, .inr _, _ => .inl rfl
  | .inr _, .inl _, _ => .inr rfl

theorem ord_total : ∀ (t : SP), parFree t = true → ∀ s : Shape t, Total (ord t s)
  | .K, _, _ => fun x => x.elim
  | .I, _, _ => fun ⟨⟩ ⟨⟩ h => absurd rfl h
  | .sum p q, h, .inl a => ord_total p (by simp [parFree] at h; exact h.1) a
  | .sum p q, h, .inr b => ord_total q (by simp [parFree] at h; exact h.2) b
  | .seq p q, h, s => by
    simp [parFree] at h
    exact seqR_total (ord_total p h.1 s.1) (ord_total q h.2 s.2)
  | .par _ _, h, _ => by simp [parFree] at h
  | .rule _ p, h, s => seqR_total (ord_total p h s) fun ⟨⟩ ⟨⟩ h => absurd rfl h

/-! ### Positions relative to a focus under composition (transport lemmas) -/

section W
variable [DecidableEq α] [DecidableEq β]
  (lp : α → α → Bool) (lq : β → β → Bool) (x : α) (y : β)

theorem rel_seqR_inl : rel (seqR lp lq) (.inl x) = Sum.elim (rel lp x) fun _ => .future :=
  funext fun | .inl i => by by_cases h : i = x <;> simp [rel, seqR, h] | .inr _ => by simp [rel, seqR]

theorem rel_seqR_inr : rel (seqR lp lq) (.inr y) = Sum.elim (fun _ => .past) (rel lq y) :=
  funext fun | .inl _ => by simp [rel, seqR] | .inr j => by by_cases h : j = y <;> simp [rel, seqR, h]

theorem rel_parR_inl : rel (parR lp lq) (.inl x) = Sum.elim (rel lp x) fun _ => .concurrent :=
  funext fun | .inl i => by by_cases h : i = x <;> simp [rel, parR, h] | .inr _ => by simp [rel, parR]

theorem rel_parR_inr : rel (parR lp lq) (.inr y) = Sum.elim (fun _ => .concurrent) (rel lq y) :=
  funext fun | .inl _ => by simp [rel, parR] | .inr j => by by_cases h : j = y <;> simp [rel, parR, h]
end W

/-! ### Causal splits -/

/-- a causal split: a shape and a focus; every other position is past, future or concurrent -/
abbrev CausalSplitT (t : SP) : Type := Σ s : Shape t, Pos t s

abbrev causalF (t : SP) : Fam Rel := ⟨CausalSplitT t, fun d => Pos t d.1, fun d => rel (ord t d.1) d.2⟩
/-- shapes with every position carrying one relation -/
abbrev allR (t : SP) (l : Rel) : Fam Rel := Fam.const (Shape t) (Pos t) l

/-- weight `(past, active, future, concurrent)` -/
def wCausal {t : SP} (d : CausalSplitT t) : Rel → Nat := wt (rel (ord t d.1) d.2)

variable (p q : SP)

def causalSeq : CausalSplitT (.seq p q) ≃ CausalSplitT p × Shape q ⊕ Shape p × CausalSplitT q :=
  (Equiv.sigmaSumDistrib _ _).trans ((sigmaFst (B := Shape q) fun a : Shape p => Pos p a).sumCongr
    (sigmaSnd (A := Shape p) fun b : Shape q => Pos q b))

def causalPar : CausalSplitT (.par p q) ≃ CausalSplitT p × Shape q ⊕ Shape p × CausalSplitT q :=
  (Equiv.sigmaSumDistrib _ _).trans ((sigmaFst (B := Shape q) fun a : Shape p => Pos p a).sumCongr
    (sigmaSnd (A := Shape p) fun b : Shape q => Pos q b))


/-- **seq, as a natural isomorphism:** `∂p · q(future) + p(past) · ∂q` (McBride's trichotomy) -/
def causalSeqL :
    LIso (((causalF p).prod (allR q .future)).sum ((allR p .past).prod (causalF q))) (causalF (.seq p q)) where
  e := (causalSeq p q).symm
  π | .inl (⟨_, _⟩, _) => Equiv.refl _ | .inr (_, ⟨_, _⟩) => Equiv.refl _
  lab_eq
    | .inl (⟨a, x⟩, b), i => congrFun (rel_seqR_inl (ord p a) (ord q b) x) i
    | .inr (a, ⟨b, y⟩), i => congrFun (rel_seqR_inr (ord p a) (ord q b) y) i

/-- **par, as a natural isomorphism:** `∂p · q(concurrent) + p(concurrent) · ∂q` -/
def causalParL : LIso (((causalF p).prod (allR q .concurrent)).sum ((allR p .concurrent).prod (causalF q)))
    (causalF (.par p q)) where
  e := (causalPar p q).symm
  π | .inl (⟨_, _⟩, _) => Equiv.refl _ | .inr (_, ⟨_, _⟩) => Equiv.refl _
  lab_eq
    | .inl (⟨a, x⟩, b), i => congrFun (rel_parR_inl (ord p a) (ord q b) x) i
    | .inr (a, ⟨b, y⟩), i => congrFun (rel_parR_inr (ord p a) (ord q b) y) i

theorem causalSeq_w (d : CausalSplitT p) (b : Shape q) (a : Shape p) (e : CausalSplitT q) :
    wCausal ((causalSeq p q).symm (.inl (d, b))) = wCausal d + Pi.single .future (sz b) ∧
      wCausal ((causalSeq p q).symm (.inr (a, e))) = Pi.single .past (sz a) + wCausal e :=
  ⟨((causalSeqL p q).wt_eq (.inl (d, b))).trans ((wt_sum _ _).trans (congrArg _ (wt_const _))),
    ((causalSeqL p q).wt_eq (.inr (a, e))).trans ((wt_sum _ _).trans (congrArg (· + _) (wt_const _)))⟩

theorem causalPar_w (d : CausalSplitT p) (b : Shape q) (a : Shape p) (e : CausalSplitT q) :
    wCausal ((causalPar p q).symm (.inl (d, b))) = wCausal d + Pi.single .concurrent (sz b) ∧
      wCausal ((causalPar p q).symm (.inr (a, e))) = Pi.single .concurrent (sz a) + wCausal e :=
  ⟨((causalParL p q).wt_eq (.inl (d, b))).trans ((wt_sum _ _).trans (congrArg _ (wt_const _))),
    ((causalParL p q).wt_eq (.inr (a, e))).trans ((wt_sum _ _).trans (congrArg (· + _) (wt_const _)))⟩

/-- **Substitution over shapes:** a dissection is a causal split with its concurrent
region replaced by a configuration of that region. -/
def substT (t : SP) : DissT t ≃ Σ d : CausalSplitT t, Config (concR (ord t d.1) d.2) :=
  (Equiv.sigmaCongrRight fun s => subst (ord_strict t s)).trans (Equiv.sigmaAssoc _).symm

/-- the substitution over shapes as labelled families -/
abbrev substTF (t : SP) : Fam Prog :=
  ⟨Σ d : CausalSplitT t, Config (concR (ord t d.1) d.2), fun e => Pos t e.1.1,
    fun e => substLab e.1.2 e.2⟩

/-- **Substitution over shapes, as a natural isomorphism** -/
def substTL (t : SP) : LIso (substTF t) (dissF t) where
  e := (substT t).symm
  π | ⟨⟨_, _⟩, _⟩ => Equiv.refl _
  lab_eq | ⟨⟨s, f⟩, E⟩, i => congrFun (subst_lab (ord_strict t s) f E) i

end Hopfkin.Dissect
