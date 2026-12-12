-- P17, consolidation check (b): the many-hole chain rule at the level of payload functors.
-- For an order q, `G q (D,A,P)` is the payload functor F_q (a state with a payload of the right
-- kind at each position), and `Tau q (D,A,P) s` its part whose block class (`cls`) is s. So
-- τ_q = (Tau q · .done, Tau q · .active, Tau q · .pending) is an endofunctor of triples of types.
--   * `compPay`:   F_{p∘q} ≃ F_p ∘ τ_q  (blocks nonempty), from `compCell`;
--   * `compTau`:   τ_{p∘q} s ≃ the part of F_p ∘ τ_q whose class is s;
--   * `chainRule`: τ_{p∘q} ≃ τ_p ∘ τ_q for a uniform block q (any number of running events).
-- Naturality in (D,A,P) holds by construction (payloads are moved, never inspected); it is not
-- stated separately.
import Hopfkin.Dissect.Classifier

namespace Hopfkin.Dissect

/-- the payload functor F_q: states of q with a payload at each position -/
abbrev G {β : Type} (lq : β → β → Bool) (D A P : Type) : Type :=
  Σ c : Cell lq, ∀ x, Pay D A P (c.1 x)

/-- τ_q at status s: payload states of q whose block class is s -/
abbrev Tau {β : Type} [Fintype β] (lq : β → β → Bool) (D A P : Type) (s : Prog) : Type :=
  {g : G lq D A P // cls g.1.1 = s}

variable {α : Type} {β : α → Type} [DecidableEq α] [Fintype α] [∀ i, Fintype (β i)]
  {lp : α → α → Bool} {lq : ∀ i, β i → β i → Bool} {D A P : Type}

theorem cls_pending_iff {γ : Type} [Fintype γ] [Nonempty γ] (b : γ → Prog) :
    cls b = .pending ↔ ∀ x, b x = .pending := by
  obtain ⟨y⟩ := ‹Nonempty γ›
  unfold cls; split_ifs with h1 h2
  · simp only [false_iff, not_forall]; exact ⟨y, by simp [h1 y]⟩
  · simp [h2]
  · simp [h2]

omit [DecidableEq α] in
/-- the class of a composite labelling is the class of its block classes -/
theorem cls_lex (hne : ∀ i, Nonempty (β i)) (c : (Σ i, β i) → Prog) :
    cls c = cls fun i => cls (blk c i) := by
  have hd : (∀ u, c u = .done) ↔ ∀ i, cls (blk c i) = .done := by
    simp only [cls_eq_done, blk, Sigma.forall]
  have hp : (∀ u, c u = .pending) ↔ ∀ i, cls (blk c i) = .pending := by
    simp only [fun i => @cls_pending_iff _ _ (hne i) (blk c i), blk, Sigma.forall]
  rw [show cls c = if ∀ u, c u = .done then .done else if ∀ u, c u = .pending then .pending
      else .active from rfl,
    show (cls fun i => cls (blk c i)) = if ∀ i, cls (blk c i) = .done then .done
      else if ∀ i, cls (blk c i) = .pending then .pending else .active from rfl]
  simp only [hd, hp]

/-- block payload states whose classes form a state of p -/
def compPay₁ (hne : ∀ i, Nonempty (β i)) :
    G (lexR lp lq) D A P ≃ {g : ∀ i, G (lq i) D A P // IsCell lp fun i => cls (g i).1.1} where
  toFun g := ⟨fun i => ⟨⟨blk g.1.1 i, ((isCell_lex_iff hne _).1 g.1.2).1 i⟩, fun x => g.2 ⟨i, x⟩⟩,
    ((isCell_lex_iff hne _).1 g.1.2).2⟩
  invFun h := ⟨⟨fun u => (h.1 u.1).1.1 u.2, (isCell_lex_iff hne _).2 ⟨fun i => (h.1 i).1.2, h.2⟩⟩,
    fun u => (h.1 u.1).2 u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- regroup by the state of p -/
def compPayR :
    {g : ∀ i, G (lq i) D A P // IsCell lp fun i => cls (g i).1.1} ≃
      Σ c : Cell lp, {g : ∀ i, G (lq i) D A P // ∀ i, cls (g i).1.1 = c.1 i} where
  toFun g := ⟨⟨_, g.2⟩, ⟨g.1, fun _ => rfl⟩⟩
  invFun h := ⟨h.2.1, by
    rw [show (fun i => cls (h.2.1 i).1.1) = h.1.1 from funext h.2.2]; exact h.1.2⟩
  left_inv _ := rfl
  right_inv h := Sigma.subtype_ext (Subtype.ext (funext h.2.2)) rfl

def compPay₂ :
    {g : ∀ i, G (lq i) D A P // IsCell lp fun i => cls (g i).1.1} ≃
      Σ c : Cell lp, ∀ i, Tau (lq i) D A P (c.1 i) :=
  compPayR.trans (Equiv.sigmaCongrRight fun c =>
    Equiv.subtypePiEquivPi (p := fun i (b : G (lq i) D A P) => cls b.1.1 = c.1 i))

/-- **F_{p∘q} ≃ F_p ∘ τ_q** (blocks nonempty) -/
def compPay (hne : ∀ i, Nonempty (β i)) :
    G (lexR lp lq) D A P ≃ Σ c : Cell lp, ∀ i, Tau (lq i) D A P (c.1 i) :=
  (compPay₁ hne).trans compPay₂

omit [Fintype α] in
theorem compPay_cls (hne : ∀ i, Nonempty (β i)) (g : G (lexR lp lq) D A P) :
    ((compPay hne g).1.1 = fun i => cls (blk g.1.1 i)) := rfl

/-- **τ_{p∘q} at s**: payload states of the composite with class s -/
def compTau (hne : ∀ i, Nonempty (β i)) (s : Prog) :
    Tau (lexR lp lq) D A P s ≃ {h : Σ c : Cell lp, ∀ i, Tau (lq i) D A P (c.1 i) // cls h.1.1 = s} :=
  (compPay hne).subtypeEquiv fun g => by rw [compPay_cls, ← cls_lex hne]

/-- τ_q read as a payload family -/
def tauPay {γ : Type} [Fintype γ] (lq : γ → γ → Bool) :
    ∀ s, Tau lq D A P s ≃ Pay (Tau lq D A P .done) (Tau lq D A P .active) (Tau lq D A P .pending) s
  | .done => Equiv.refl _
  | .active => Equiv.refl _
  | .pending => Equiv.refl _

/-- **Many-hole chain rule**: τ_{p∘q} ≃ τ_p ∘ τ_q, for a uniform nonempty block q -/
def chainRule {γ : Type} [Fintype γ] [Nonempty γ] (lp : α → α → Bool) (lq : γ → γ → Bool)
    (s : Prog) :
    Tau (lexR (β := fun _ => γ) lp fun _ => lq) D A P s ≃
      Tau lp (Tau lq D A P .done) (Tau lq D A P .active) (Tau lq D A P .pending) s :=
  (compTau (fun _ => inferInstance) s).trans
    ((Equiv.sigmaCongrRight fun (c : Cell lp) =>
      Equiv.piCongrRight fun i => tauPay (D := D) (A := A) (P := P) lq (c.1 i)).subtypeEquiv
      fun _ => Iff.rfl)

end Hopfkin.Dissect
