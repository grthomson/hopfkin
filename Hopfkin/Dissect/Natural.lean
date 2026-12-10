-- P17 step 0b/0c over SP. Each rule of A2/A6a as a label-preserving isomorphism of labelled
-- families, hence (`LIso.toNat`) a natural isomorphism of polynomial functors in the
-- done/active/pending types; its weight law `(done, active, pending)` is a corollary.
import Hopfkin.Dissect.SP
import Hopfkin.Dissect.Functor

namespace Hopfkin.Dissect

/-- number of positions of a shape -/
def sz {t : SP} (s : Shape t) : Nat := Fintype.card (Pos t s)

/-! ### Families -/

abbrev confF (t : SP) : Fam Prog := ⟨ConfigT t, fun x => Pos t x.1, fun x => statC x.2⟩
abbrev dissF (t : SP) : Fam Prog := ⟨DissT t, fun x => Pos t x.1, fun x => statD x.2⟩
abbrev neF (t : SP) : Fam Prog := ⟨ConfigNET t, fun x => Pos t x.1, fun x => statC x.2.1⟩
/-- shapes with every position carrying one label: `t(d)`, `t(p)` -/
abbrev allF (t : SP) (l : Prog) : Fam Prog := Fam.const (Shape t) (Pos t) l

/-- weights, as label counts -/
def wC {t : SP} (x : ConfigT t) : Prog → Nat := wt (statC x.2)
def wD {t : SP} (x : DissT t) : Prog → Nat := wt (statD x.2)
def wNE {t : SP} (x : ConfigNET t) : Prog → Nat := wt (statC x.2.1)

variable (p q : SP)

/-! ### The rules as label-preserving isomorphisms (assembling a composite from its parts) -/

/-- `σ(p + q) = σp + σq` -/
def configSumL : LIso ((confF p).sum (confF q)) (confF (.sum p q)) where
  e := (configSum p q).symm
  π | .inl ⟨_, _⟩ => Equiv.refl _ | .inr ⟨_, _⟩ => Equiv.refl _
  lab_eq | .inl ⟨_, _⟩, _ => rfl | .inr ⟨_, _⟩, _ => rfl

/-- `∂(p + q) = ∂p + ∂q` -/
def dissSumL : LIso ((dissF p).sum (dissF q)) (dissF (.sum p q)) where
  e := (dissSum p q).symm
  π | .inl ⟨_, _⟩ => Equiv.refl _ | .inr ⟨_, _⟩ => Equiv.refl _
  lab_eq | .inl ⟨_, _⟩, _ => rfl | .inr ⟨_, _⟩, _ => rfl

/-- `σ(p ∥ q) = σp · σq` -/
def configParL : LIso ((confF p).prod (confF q)) (confF (.par p q)) where
  e := (configParT p q).symm
  π | (⟨_, _⟩, ⟨_, _⟩) => Equiv.refl _
  lab_eq | (⟨_, _⟩, ⟨_, _⟩), .inl _ => rfl | (⟨_, _⟩, ⟨_, _⟩), .inr _ => rfl

/-- `∂(p ∥ q) = ∂p · σq + σp · ∂q` -/
def dissParL : LIso (((dissF p).prod (confF q)).sum ((confF p).prod (dissF q))) (dissF (.par p q)) where
  e := (dissParT p q).symm
  π | .inl (⟨_, _⟩, ⟨_, _⟩) => Equiv.refl _ | .inr (⟨_, _⟩, ⟨_, _⟩) => Equiv.refl _
  lab_eq
    | .inl (⟨_, ⟨⟨D, f⟩, _⟩⟩, ⟨_, ⟨B, _⟩⟩), i =>
      (statD_inl (Sum.elim D B) f i).trans (by rcases i with i | i <;> rfl)
    | .inr (⟨_, ⟨A, _⟩⟩, ⟨_, ⟨⟨E, g⟩, _⟩⟩), i =>
      (statD_inr (Sum.elim A E) g i).trans (by rcases i with i | i <;> rfl)

/-- `∂(p ; q) = ∂p · q(p) + p(d) · ∂q` (McBride's result, mechanised here) -/
def dissSeqL : LIso (((dissF p).prod (allF q .pending)).sum ((allF p .done).prod (dissF q)))
    (dissF (.seq p q)) where
  e := (dissSeqT p q).symm
  π | .inl (⟨_, _⟩, _) => Equiv.refl _ | .inr (_, ⟨_, _⟩) => Equiv.refl _
  lab_eq
    | .inl (⟨_, ⟨⟨_, f⟩, _⟩⟩, _), i => (statD_inl _ f i).trans (by rcases i with i | i <;> rfl)
    | .inr (_, ⟨_, ⟨⟨_, g⟩, _⟩⟩), i => (statD_inr _ g i).trans (by rcases i with i | i <;> rfl)

/-- `σ(p ; q) = σp · q(p) + p(d) · (σq − q(p))` (Loday–Ronco, subtraction form) -/
noncomputable def configSeqL :
    LIso (((confF p).prod (allF q .pending)).sum ((allF p .done).prod (neF q))) (confF (.seq p q)) where
  e := (configSeqT p q).symm
  π | .inl (⟨_, _⟩, _) => Equiv.refl _ | .inr (_, ⟨_, _⟩) => Equiv.refl _
  lab_eq
    | .inl (⟨_, _⟩, _), .inl _ => rfl | .inl (⟨_, _⟩, _), .inr _ => rfl
    | .inr (_, ⟨_, _⟩), .inl _ => rfl | .inr (_, ⟨_, _⟩), .inr _ => rfl

/-- the empty configuration -/
def emptyC (b : Shape q) : Config (ord q b) := ⟨fun _ => false, fun _ _ _ h => by simp at h⟩

/-- `σq = (σq − q(p)) + q(p)`: something done, or nothing -/
def neSplitT : ConfigNET q ⊕ Shape q ≃ ConfigT q where
  toFun | .inl x => ⟨x.1, x.2.1⟩ | .inr b => ⟨b, emptyC q b⟩
  invFun x := if h : ∃ y, x.2.1 y = true then .inl ⟨x.1, ⟨x.2, h⟩⟩ else .inr x.1
  left_inv
    | .inl ⟨_, ⟨_, h⟩⟩ => by simp [h]
    | .inr _ => by simp [emptyC]
  right_inv x := by
    by_cases h : ∃ y, x.2.1 y = true
    · simp [h]
    · simp only [h, dif_neg, not_false_eq_true]
      push_neg at h
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun y => by simpa [emptyC] using (h y).symm)))

def neSplitL : LIso ((neF q).sum (allF q .pending)) (confF q) where
  e := neSplitT q
  π | .inl ⟨_, _⟩ => Equiv.refl _ | .inr _ => Equiv.refl _
  lab_eq | .inl ⟨_, _⟩, _ => rfl | .inr _, _ => rfl

/-- **Loday–Ronco, additive form, as a natural isomorphism:**
`σ(p ; q) + p(d)·q(p) ≅ σp · q(p) + p(d) · σq` -/
noncomputable def configSeqLRN :
    NatIso ((confF (.seq p q)).sum ((allF p .done).prod (allF q .pending)))
      (((confF p).prod (allF q .pending)).sum ((allF p .done).prod (confF q))) :=
  ((configSeqL p q).toNat.symm.sumCongr (NatIso.refl _)).trans <|
    (NatIso.sumAssoc _ _ _).trans <|
    ((NatIso.refl _).sumCongr (LIso.distrib _ _ _).toNat).trans <|
    (NatIso.refl _).sumCongr ((NatIso.refl _).prodCongr (neSplitL q).toNat)

/-- root pending, premises in any configuration: `σp · p` -/
abbrev rootPendF : Fam Prog :=
  ⟨ConfigT p, fun x => Pos p x.1 ⊕ Unit, fun x => Sum.elim (statC x.2) fun _ => .pending⟩
/-- everything done: `p(d) · d` -/
abbrev rootDoneF : Fam Prog := Fam.const (Shape p) (fun a => Pos p a ⊕ Unit) .done

/-- **A6a, the B₊ cocycle law, as a natural isomorphism** -/
noncomputable def configRuleL (r : Nat) :
    LIso ((rootPendF p).sum (rootDoneF p)) (confF (.rule r p)) where
  e := (configRule p r).symm
  π | .inl ⟨_, _⟩ => Equiv.refl _ | .inr _ => Equiv.refl _
  lab_eq
    | .inl ⟨_, _⟩, .inl _ => rfl | .inl ⟨_, _⟩, .inr _ => rfl
    | .inr _, .inl _ => rfl | .inr _, .inr _ => rfl

/-! ### Weight laws `(done, active, pending)`: corollaries of the isomorphisms -/

theorem configParT_w (x : ConfigT p) (y : ConfigT q) :
    wC ((configParT p q).symm (x, y)) = wC x + wC y :=
  ((configParL p q).wt_eq (x, y)).trans (wt_sum _ _)

theorem dissParT_w (d : DissT p) (y : ConfigT q) (x : ConfigT p) (e : DissT q) :
    wD ((dissParT p q).symm (.inl (d, y))) = wD d + wC y ∧
      wD ((dissParT p q).symm (.inr (x, e))) = wC x + wD e :=
  ⟨((dissParL p q).wt_eq (.inl (d, y))).trans (wt_sum _ _),
    ((dissParL p q).wt_eq (.inr (x, e))).trans (wt_sum _ _)⟩

theorem dissSeqT_w (d : DissT p) (b : Shape q) (a : Shape p) (e : DissT q) :
    wD ((dissSeqT p q).symm (.inl (d, b))) = wD d + Pi.single .pending (sz b) ∧
      wD ((dissSeqT p q).symm (.inr (a, e))) = Pi.single .done (sz a) + wD e :=
  ⟨((dissSeqL p q).wt_eq (.inl (d, b))).trans ((wt_sum _ _).trans (congrArg _ (wt_const _))),
    ((dissSeqL p q).wt_eq (.inr (a, e))).trans ((wt_sum _ _).trans (congrArg (· + _) (wt_const _)))⟩

theorem configSeqT_w (x : ConfigT p) (b : Shape q) (a : Shape p) (y : ConfigNET q) :
    wC ((configSeqT p q).symm (.inl (x, b))) = wC x + Pi.single .pending (sz b) ∧
      wC ((configSeqT p q).symm (.inr (a, y))) = Pi.single .done (sz a) + wNE y :=
  ⟨((configSeqL p q).wt_eq (.inl (x, b))).trans ((wt_sum _ _).trans (congrArg _ (wt_const _))),
    ((configSeqL p q).wt_eq (.inr (a, y))).trans ((wt_sum _ _).trans (congrArg (· + _) (wt_const _)))⟩

theorem configRule_w (r : Nat) (x : ConfigT p) (a : Shape p) :
    wC ((configRule p r).symm (.inl x)) = wC x + Pi.single .pending 1 ∧
      wC ((configRule p r).symm (.inr a)) = Pi.single .done (sz a + 1) := by
  refine ⟨((configRuleL p r).wt_eq (.inl x)).trans ((wt_sum _ _).trans (congrArg _ ?_)),
    (@LIso.wt_eq _ _ _ _ (configRuleL p r) (.inr a) (inferInstanceAs (Fintype (Pos p a ⊕ Unit))) _).trans ?_⟩
  · rw [wt_const, Fintype.card_unit]
  · exact (wt_const (α := Pos p a ⊕ Unit) _).trans (by rw [Fintype.card_sum, Fintype.card_unit]; rfl)

end Hopfkin.Dissect
