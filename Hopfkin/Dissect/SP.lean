-- P17, A1/A2/A6a: series-parallel types. A type `t` has shapes; each shape has a finite poset of
-- positions (`seq`: left before right; `par`: no cross order; `rule r p`: premises, then a root).
-- The composition rules lift from the generic layer fibrewise over shapes.
import Hopfkin.Dissect.Poset

namespace Hopfkin.Dissect

inductive SP where
  | K
  | I
  | sum (p q : SP)
  | seq (p q : SP)
  | par (p q : SP)
  | rule (r : Nat) (p : SP)
  deriving DecidableEq, Repr

def Shape : SP → Type
  | .K => Unit
  | .I => Unit
  | .sum p q => Shape p ⊕ Shape q
  | .seq p q => Shape p × Shape q
  | .par p q => Shape p × Shape q
  | .rule _ p => Shape p

def Pos : (t : SP) → Shape t → Type
  | .K, _ => Empty
  | .I, _ => Unit
  | .sum p _, .inl a => Pos p a
  | .sum _ q, .inr b => Pos q b
  | .seq p q, s => Pos p s.1 ⊕ Pos q s.2
  | .par p q, s => Pos p s.1 ⊕ Pos q s.2
  | .rule _ p, s => Pos p s ⊕ Unit

/-- the order on positions -/
def ord : (t : SP) → (s : Shape t) → Pos t s → Pos t s → Bool
  | .K, _ => fun _ _ => false
  | .I, _ => fun _ _ => false
  | .sum p _, .inl a => ord p a
  | .sum _ q, .inr b => ord q b
  | .seq p q, s => seqR (ord p s.1) (ord q s.2)
  | .par p q, s => parR (ord p s.1) (ord q s.2)
  | .rule _ p, s => seqR (ord p s) (fun _ _ : Unit => false)

instance instFintypeShape : (t : SP) → Fintype (Shape t)
  | .K => inferInstanceAs (Fintype Unit)
  | .I => inferInstanceAs (Fintype Unit)
  | .sum p q => letI := instFintypeShape p; letI := instFintypeShape q
      inferInstanceAs (Fintype (Shape p ⊕ Shape q))
  | .seq p q => letI := instFintypeShape p; letI := instFintypeShape q
      inferInstanceAs (Fintype (Shape p × Shape q))
  | .par p q => letI := instFintypeShape p; letI := instFintypeShape q
      inferInstanceAs (Fintype (Shape p × Shape q))
  | .rule _ p => instFintypeShape p

instance instDecEqShape : (t : SP) → DecidableEq (Shape t)
  | .K => inferInstanceAs (DecidableEq Unit)
  | .I => inferInstanceAs (DecidableEq Unit)
  | .sum p q => letI := instDecEqShape p; letI := instDecEqShape q
      inferInstanceAs (DecidableEq (Shape p ⊕ Shape q))
  | .seq p q => letI := instDecEqShape p; letI := instDecEqShape q
      inferInstanceAs (DecidableEq (Shape p × Shape q))
  | .par p q => letI := instDecEqShape p; letI := instDecEqShape q
      inferInstanceAs (DecidableEq (Shape p × Shape q))
  | .rule _ p => instDecEqShape p

instance instFintypePos : (t : SP) → (s : Shape t) → Fintype (Pos t s)
  | .K, _ => inferInstanceAs (Fintype Empty)
  | .I, _ => inferInstanceAs (Fintype Unit)
  | .sum p _, .inl a => instFintypePos p a
  | .sum _ q, .inr b => instFintypePos q b
  | .seq p q, s => letI := instFintypePos p s.1; letI := instFintypePos q s.2
      inferInstanceAs (Fintype (Pos p s.1 ⊕ Pos q s.2))
  | .par p q, s => letI := instFintypePos p s.1; letI := instFintypePos q s.2
      inferInstanceAs (Fintype (Pos p s.1 ⊕ Pos q s.2))
  | .rule _ p, s => letI := instFintypePos p s; inferInstanceAs (Fintype (Pos p s ⊕ Unit))

instance instDecEqPos : (t : SP) → (s : Shape t) → DecidableEq (Pos t s)
  | .K, _ => inferInstanceAs (DecidableEq Empty)
  | .I, _ => inferInstanceAs (DecidableEq Unit)
  | .sum p _, .inl a => instDecEqPos p a
  | .sum _ q, .inr b => instDecEqPos q b
  | .seq p q, s => letI := instDecEqPos p s.1; letI := instDecEqPos q s.2
      inferInstanceAs (DecidableEq (Pos p s.1 ⊕ Pos q s.2))
  | .par p q, s => letI := instDecEqPos p s.1; letI := instDecEqPos q s.2
      inferInstanceAs (DecidableEq (Pos p s.1 ⊕ Pos q s.2))
  | .rule _ p, s => letI := instDecEqPos p s; inferInstanceAs (DecidableEq (Pos p s ⊕ Unit))

section Fin
variable {α : Type*} [Fintype α] [DecidableEq α] (lt : α → α → Bool)

instance (D : α → Bool) : Decidable (DownClosed lt D) := by unfold DownClosed; infer_instance
instance : Fintype (Config lt) := by unfold Config; infer_instance
instance : DecidableEq (Config lt) := by unfold Config; infer_instance
instance : Fintype (Diss lt) := by unfold Diss Enabled; infer_instance
instance : DecidableEq (Diss lt) := by unfold Diss; infer_instance
end Fin

/-- progress states of a type: a shape and a configuration of its positions -/
abbrev ConfigT (t : SP) : Type := Σ s : Shape t, Config (ord t s)
/-- dissections of a type -/
abbrev DissT (t : SP) : Type := Σ s : Shape t, Diss (ord t s)

instance (t : SP) : Fintype (ConfigT t) := by unfold ConfigT; infer_instance
instance (t : SP) : Fintype (DissT t) := by unfold DissT; infer_instance

/-! ### Reindexing sigma types over product and sum shapes -/

def sigmaProd {A B : Type} (F : A → Type) (G : B → Type) :
    (Σ s : A × B, F s.1 × G s.2) ≃ (Σ a, F a) × (Σ b, G b) where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), (y.1.2, y.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def sigmaFst {A B : Type} (F : A → Type) : (Σ s : A × B, F s.1) ≃ (Σ a, F a) × B where
  toFun x := (⟨x.1.1, x.2⟩, x.1.2)
  invFun y := ⟨(y.1.1, y.2), y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def sigmaSnd {A B : Type} (G : B → Type) : (Σ s : A × B, G s.2) ≃ A × (Σ b, G b) where
  toFun x := (x.1.1, ⟨x.1.2, x.2⟩)
  invFun y := ⟨(y.1, y.2.1), y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def sigmaSumBase {A B : Type} (F : A ⊕ B → Type) :
    (Σ s : A ⊕ B, F s) ≃ (Σ a, F (.inl a)) ⊕ (Σ b, F (.inr b)) where
  toFun
    | ⟨.inl a, x⟩ => .inl ⟨a, x⟩
    | ⟨.inr b, x⟩ => .inr ⟨b, x⟩
  invFun
    | .inl ⟨a, x⟩ => ⟨.inl a, x⟩
    | .inr ⟨b, x⟩ => ⟨.inr b, x⟩
  left_inv | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl
  right_inv | .inl ⟨_, _⟩ => rfl | .inr ⟨_, _⟩ => rfl

/-! ### The rules (A2, A6a) -/

variable (p q : SP)

/-- `σ(p + q) = σp + σq` -/
def configSum : ConfigT (.sum p q) ≃ ConfigT p ⊕ ConfigT q := sigmaSumBase _
/-- `∂(p + q) = ∂p + ∂q` -/
def dissSum : DissT (.sum p q) ≃ DissT p ⊕ DissT q := sigmaSumBase _

/-- `σ(p ∥ q) = σp · σq` -/
def configParT : ConfigT (.par p q) ≃ ConfigT p × ConfigT q :=
  (Equiv.sigmaCongrRight fun s : Shape p × Shape q => configPar (ord p s.1) (ord q s.2)).trans (sigmaProd (fun a : Shape p => Config (ord p a)) fun b : Shape q => Config (ord q b))

/-- `∂(p ∥ q) = ∂p · σq + σp · ∂q` -/
def dissParT : DissT (.par p q) ≃ DissT p × ConfigT q ⊕ ConfigT p × DissT q :=
  (Equiv.sigmaCongrRight fun s : Shape p × Shape q => dissPar (ord p s.1) (ord q s.2)).trans <|
    (Equiv.sigmaSumDistrib _ _).trans ((sigmaProd (fun a : Shape p => Diss (ord p a)) fun b : Shape q => Config (ord q b)).sumCongr
      (sigmaProd (fun a : Shape p => Config (ord p a)) fun b : Shape q => Diss (ord q b)))

/-- `∂(p ; q) = ∂p · q(j) + p(c) · ∂q` -/
def dissSeqT : DissT (.seq p q) ≃ DissT p × Shape q ⊕ Shape p × DissT q :=
  (Equiv.sigmaCongrRight fun s : Shape p × Shape q => dissSeq (ord p s.1) (ord q s.2)).trans <|
    (Equiv.sigmaSumDistrib _ _).trans ((sigmaFst (B := Shape q) fun a : Shape p => Diss (ord p a)).sumCongr
      (sigmaSnd (A := Shape p) fun b : Shape q => Diss (ord q b)))

/-- right parts with something done -/
abbrev ConfigNET (q : SP) : Type := Σ b : Shape q, ConfigNE (ord q b)

/-- `σ(p ; q) = σp · q(j) + p(c) · (σq − q(j))` -/
noncomputable def configSeqT : ConfigT (.seq p q) ≃ ConfigT p × Shape q ⊕ Shape p × ConfigNET q :=
  (Equiv.sigmaCongrRight fun s : Shape p × Shape q => configSeq (ord p s.1) (ord q s.2)).trans <|
    (Equiv.sigmaSumDistrib _ _).trans ((sigmaFst (B := Shape q) fun a : Shape p => Config (ord p a)).sumCongr
      (sigmaSnd (A := Shape p) fun b : Shape q => ConfigNE (ord q b)))

/-- **Loday–Ronco:** `σ(p ; q) + p(c)·q(j) = σp · q(j) + p(c) · σq` -/
noncomputable def configSeqLRT :
    ConfigT (.seq p q) ⊕ Shape p × Shape q ≃ ConfigT p × Shape q ⊕ Shape p × ConfigT q :=
  ((Equiv.refl _).sumCongr ((Equiv.prodPUnit (Shape p × Shape q)).symm.trans
      (Equiv.sigmaEquivProd (Shape p × Shape q) Unit).symm)).trans <|
    (Equiv.sigmaSumDistrib (fun s : Shape p × Shape q => Config (ord (.seq p q) s))
      fun _ => Unit).symm.trans <|
    (Equiv.sigmaCongrRight fun s : Shape p × Shape q => configSeqLR (ord p s.1) (ord q s.2)).trans <|
    (Equiv.sigmaSumDistrib _ _).trans ((sigmaFst (B := Shape q) fun a : Shape p => Config (ord p a)).sumCongr
      (sigmaSnd (A := Shape p) fun b : Shape q => Config (ord q b)))

/-- the root alone, with something done, is the root done -/
def neRoot : ConfigNE (fun _ _ : Unit => false) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨⟨fun _ => true, fun _ _ _ _ => rfl⟩, ⟨(), rfl⟩⟩
  left_inv B := by
    obtain ⟨⟨B, hB⟩, ⟨⟨⟩, h⟩⟩ := B
    exact Subtype.ext (Subtype.ext (funext fun ⟨⟩ => h.symm))
  right_inv _ := rfl

/-- **A6a, the B₊ cocycle law.** A progress state of `rule r p` either has the root pending and the
premises in any progress state (`σp · j`), or has everything done (`p(c) · c`). -/
noncomputable def configRule (r : Nat) : ConfigT (.rule r p) ≃ ConfigT p ⊕ Shape p :=
  (Equiv.sigmaCongrRight fun s : Shape p => (configSeq (ord p s) (fun _ _ : Unit => false)).trans
      ((Equiv.refl _).sumCongr neRoot)).trans <|
    (Equiv.sigmaSumDistrib _ _).trans ((Equiv.refl _).sumCongr (Equiv.sigmaUnique _ _ |>.trans
      (Equiv.refl _)))

end Hopfkin.Dissect
