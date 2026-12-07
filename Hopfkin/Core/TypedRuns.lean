-- Normalisation discharges the "rerun terminates" hypotheses of Thms 2a and 3 for typed programs.
import Hopfkin.Core.Normalise
import Hopfkin.Core.PlugDiamond

namespace Hopfkin

variable {Δ : Nat → Ty}

/-- filling holes with closed fillers of the holes' types preserves typing -/
theorem HasType.plug {G : Nat → Option Tm} (hG : ∀ w d, G w = some d → HasType Δ Ctx.empty d (Δ w))
    {Γ : Ctx} {t : Tm} {A : Ty} (h : HasType Δ Γ t A) : HasType Δ Γ (Hopfkin.plug G t) A := by
  induction h with
  | const => exact .const
  | var hx => exact .var hx
  | pair _ _ iha ihb => exact .pair iha ihb
  | box _ ih => exact .box ih
  | letbox _ _ iht ihu => exact .letbox iht ihu
  | ite _ _ iht ihu => exact .ite iht ihu
  | @hole Γ₀ w i =>
    simp only [Hopfkin.plug]
    split
    · next d hd => exact ((hG w d hd).mapNames _).closed_any Γ₀
    · exact .hole
  | fam => exact .fam
  | eff _ ih => exact .eff ih
  | rep _ ih => exact .rep ih
  | lam _ ih => exact .lam ih
  | app _ _ ihf iha => exact .app ihf iha
  | beta _ _ iha ihs => exact .beta iha ihs
  | opn _ ih => exact .opn ih

/-- **Thm 2a for typed programs.** The rerun exists (normalisation), and resuming the partial
run reaches its value with a trace-equivalent log. -/
theorem resume_plug_typed (E : EffCtx) {G : Nat → Option Tm} (hG : GoodFill E G)
    (hGt : ∀ w d, G w = some d → HasType Δ Ctx.empty d (Δ w)) {t : Tm} {A : Ty}
    (ht : HasType Δ Ctx.empty t A) (ho : HolesOK (Covers G) t) {n : Nat} {r : Tm} {lp : List Nat}
    (hp : eval E n t = some (r, lp)) :
    ∃ m v lf, eval E m (plug G t) = some (v, lf) ∧
      ∃ m₁ lr, eval E m₁ (plug G r) = some (v, lr) ∧ TraceEq E.indep (lp ++ lr) lf := by
  obtain ⟨m, v, lf, hf⟩ := normalise E Δ (ht.plug hGt)
  exact ⟨m, v, lf, hf, resume_plug E G hG n ho hp m hf⟩

/-- **Thm 3 (diamond) for typed programs.** All five runs exist; both fill orders end in the
rerun's value with logs trace-equivalent to the rerun's. -/
theorem diamond_typed (E : EffCtx) {F₁ F₂ : Nat → Option Tm} (hF₁ : GoodFill E F₁)
    (hF₂ : GoodFill E F₂) (hF₁t : ∀ w d, F₁ w = some d → HasType Δ Ctx.empty d (Δ w))
    (hF₂t : ∀ w d, F₂ w = some d → HasType Δ Ctx.empty d (Δ w))
    (hdis : ∀ w, F₁ w = none ∨ F₂ w = none) {t : Tm} {A : Ty} (ht : HasType Δ Ctx.empty t A)
    (hcov : HolesOK (fun w => Covers F₁ w ∨ Covers F₂ w) t)
    {n : Nat} {r : Tm} {lp : List Nat} (h0 : eval E n t = some (r, lp)) :
    ∃ v lf l₁ l₁₂ l₂ l₂₁, (∃ m, eval E m (plug F₂ (plug F₁ t)) = some (v, lf)) ∧
      (∃ n₁ r₁ n₁₂, eval E n₁ (plug F₁ r) = some (r₁, l₁) ∧
        eval E n₁₂ (plug F₂ r₁) = some (v, l₁₂)) ∧
      (∃ n₂ r₂ n₂₁, eval E n₂ (plug F₂ r) = some (r₂, l₂) ∧
        eval E n₂₁ (plug F₁ r₂) = some (v, l₂₁)) ∧
      TraceEq E.indep (lp ++ l₁ ++ l₁₂) lf ∧ TraceEq E.indep (lp ++ l₂ ++ l₂₁) lf := by
  have hr := preservation E (noΦ Δ) n ht h0
  obtain ⟨n₁, r₁, l₁, h₁⟩ := normalise E Δ (hr.plug hF₁t)
  obtain ⟨n₁₂, r₁₂, l₁₂, h₁₂⟩ := normalise E Δ
    ((preservation E (noΦ Δ) n₁ (hr.plug hF₁t) h₁).plug hF₂t)
  obtain ⟨n₂, r₂, l₂, h₂⟩ := normalise E Δ (hr.plug hF₂t)
  obtain ⟨n₂₁, r₂₁, l₂₁, h₂₁⟩ := normalise E Δ
    ((preservation E (noΦ Δ) n₂ (hr.plug hF₂t) h₂).plug hF₁t)
  obtain ⟨m, v, lf, hf⟩ := normalise E Δ ((ht.plug hF₁t).plug hF₂t)
  obtain ⟨e₁, e₂, t₁, t₂⟩ := diamond E hF₁ hF₂ hdis hcov h0 h₁ h₁₂ h₂ h₂₁ hf
  subst e₁; subst e₂
  exact ⟨_, lf, l₁, l₁₂, l₂, l₂₁, ⟨m, hf⟩, ⟨n₁, r₁, n₁₂, h₁, h₁₂⟩, ⟨n₂, r₂, n₂₁, h₂, h₂₁⟩, t₁, t₂⟩

end Hopfkin
