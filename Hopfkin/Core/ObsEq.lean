-- Observational equivalence of partial states, and Thm 3 at the level of states.
import Hopfkin.Core.Nested

namespace Hopfkin

/-- Observational equivalence of two partial states of `t` (each a partial result with the log
it has fired): under every good filling that completes `t` and whose rerun terminates, both
resume to the rerun's value, with trace-equivalent total logs. -/
def ObsEq (E : EffCtx) (t : Tm) (r₁ : Tm) (l₁ : List Nat) (r₂ : Tm) (l₂ : List Nat) : Prop :=
  ∀ G, GoodFill E G → HolesOK (Covers G) t → ∀ m v lf, eval E m (plug G t) = some (v, lf) →
    ∃ m₁ lr₁ m₂ lr₂, eval E m₁ (plug G r₁) = some (v, lr₁) ∧
      eval E m₂ (plug G r₂) = some (v, lr₂) ∧ TraceEq E.indep (l₁ ++ lr₁) (l₂ ++ lr₂)

/-- independence of effect labels is symmetric -/
def SymmIndep (E : EffCtx) : Prop := ∀ a b, E.indep a b = E.indep b a

theorem obsEq_of_resumeOK {E : EffCtx} (hI : SymmIndep E) {t r₁ r₂ : Tm} {l₁ l₂ : List Nat}
    (h₁ : ResumeOK E t r₁ l₁) (h₂ : ResumeOK E t r₂ l₂) : ObsEq E t r₁ l₁ r₂ l₂ := by
  intro G hG ho m v lf hf
  obtain ⟨m₁, a₁, e₁, t₁⟩ := h₁.2 G hG ho m v lf hf
  obtain ⟨m₂, a₂, e₂, t₂⟩ := h₂.2 G hG ho m v lf hf
  exact ⟨m₁, a₁, m₂, a₂, e₁, e₂, t₁.trans' (t₂.symm' hI)⟩

theorem ObsEq.symm {E : EffCtx} (hI : SymmIndep E) {t r₁ r₂ : Tm} {l₁ l₂ : List Nat}
    (h : ObsEq E t r₁ l₁ r₂ l₂) : ObsEq E t r₂ l₂ r₁ l₁ := by
  intro G hG ho m v lf hf
  obtain ⟨m₁, a₁, m₂, a₂, e₁, e₂, t₁⟩ := h G hG ho m v lf hf
  exact ⟨m₂, a₂, m₁, a₁, e₂, e₁, t₁.symm' hI⟩

theorem ObsEq.trans {E : EffCtx} {t r₁ r₂ r₃ : Tm} {l₁ l₂ l₃ : List Nat}
    (h₁ : ObsEq E t r₁ l₁ r₂ l₂) (h₂ : ObsEq E t r₂ l₂ r₃ l₃) : ObsEq E t r₁ l₁ r₃ l₃ := by
  intro G hG ho m v lf hf
  obtain ⟨m₁, a₁, m₂, a₂, e₁, e₂, t₁⟩ := h₁ G hG ho m v lf hf
  obtain ⟨m₂', a₂', m₃, a₃, e₂', e₃, t₂⟩ := h₂ G hG ho m v lf hf
  have hd := eval_det E e₂ e₂'
  simp only [Prod.mk.injEq, true_and] at hd
  subst hd
  exact ⟨m₁, a₁, m₃, a₃, e₁, e₃, t₁.trans' t₂⟩

/-! ## Combining fills -/

theorem nestedGood_plugAfter {E : EffCtx} {F₁ F₂ : Nat → Option Tm} (hF₁ : NestedGood E F₁)
    (hF₂ : NestedGood E F₂) : NestedGood E (plugAfter F₂ F₁) := by
  intro w x hx
  simp only [plugAfter] at hx
  rcases h1 : F₁ w with _ | d₁
  · rw [h1] at hx; exact hF₂ w x hx
  · rw [h1] at hx
    simp only [Option.some.injEq] at hx; subst hx
    obtain ⟨hcl, hho, hb, hne⟩ := hF₁ w d₁ h1
    refine ⟨fun y => ?_, holesOK_plug_gen hho (fun _ _ _ => trivial)
        (fun w' d hw' hd => (hF₂ w' d hd).2.1),
      fun e he => hb e (footAll_plug_n (fun w' d hd => (hF₂ w' d hd).2.2.1) d₁ e he), hne⟩
    rw [occ_plug (fun w' d hd => (hF₂ w' d hd).1)]; exact hcl y

/-- independent fillings (disjoint holes, neither filler containing the other's holes) commute -/
theorem plugAfter_indep {F₁ F₂ : Nat → Option Tm} (hdis : ∀ w, F₁ w = none ∨ F₂ w = none)
    (h12 : ∀ w d, F₁ w = some d → ∀ w' ∈ holeNames d, F₂ w' = none)
    (h21 : ∀ w d, F₂ w = some d → ∀ w' ∈ holeNames d, F₁ w' = none) :
    plugAfter F₂ F₁ = plugAfter F₁ F₂ := by
  funext w
  simp only [plugAfter]
  rcases h1 : F₁ w with _ | d₁ <;> rcases h2 : F₂ w with _ | d₂
  · rfl
  · simp [plug_none (h21 w d₂ h2)]
  · simp [plug_none (h12 w d₁ h1)]
  · rcases hdis w with h | h <;> simp_all

/-! ## Thm 3 at the level of states -/

/-- **Thm 3 (combined fill, nested).** Filling `F₁` and resuming, then filling `F₂` and resuming,
is observationally equivalent to filling the combined `F₁ ⊕ F₂` (`plugAfter F₂ F₁`: `F₂`
applied inside `F₁`'s fillers, transported to their instances) at once and resuming. `F₂` may
fill holes introduced by `F₁`'s fillers. -/
theorem fill_fill_obsEq (E : EffCtx) (hI : SymmIndep E) {F₁ F₂ : Nat → Option Tm}
    (hF₁ : NestedGood E F₁) (hF₂ : NestedGood E F₂) {t : Tm}
    {n : Nat} {r : Tm} {lp : List Nat} (h0 : eval E n t = some (r, lp))
    {n₁ : Nat} {r₁ : Tm} {l₁ : List Nat} (h₁ : eval E n₁ (plug F₁ r) = some (r₁, l₁))
    {n₁₂ : Nat} {r₁₂ : Tm} {l₁₂ : List Nat} (h₁₂ : eval E n₁₂ (plug F₂ r₁) = some (r₁₂, l₁₂))
    {nc : Nat} {rc : Tm} {lc : List Nat}
    (hc : eval E nc (plug (plugAfter F₂ F₁) r) = some (rc, lc)) :
    ObsEq E (plug F₂ (plug F₁ t)) r₁₂ (lp ++ l₁ ++ l₁₂) rc (lp ++ lc) := by
  have A := resumeOK_fill_nested E (resumeOK_fill_nested E (resumeOK_eval E h0) hF₁ h₁) hF₂ h₁₂
  have C := resumeOK_fill_nested E (resumeOK_eval E h0) (nestedGood_plugAfter hF₁ hF₂) hc
  rw [← plug_plug] at C
  exact obsEq_of_resumeOK hI A C

/-- **Thm 3 (diamond between states).** For independent fillings `F₁`, `F₂`, the two orders of
fill-and-resume reach observationally equivalent states of the same program. No completeness
is assumed: the states may still have holes. -/
theorem diamond_state (E : EffCtx) (hI : SymmIndep E) {F₁ F₂ : Nat → Option Tm}
    (hF₁ : NestedGood E F₁) (hF₂ : NestedGood E F₂) (hdis : ∀ w, F₁ w = none ∨ F₂ w = none)
    (h12 : ∀ w d, F₁ w = some d → ∀ w' ∈ holeNames d, F₂ w' = none)
    (h21 : ∀ w d, F₂ w = some d → ∀ w' ∈ holeNames d, F₁ w' = none) {t : Tm}
    {n : Nat} {r : Tm} {lp : List Nat} (h0 : eval E n t = some (r, lp))
    {n₁ : Nat} {r₁ : Tm} {l₁ : List Nat} (h₁ : eval E n₁ (plug F₁ r) = some (r₁, l₁))
    {n₁₂ : Nat} {r₁₂ : Tm} {l₁₂ : List Nat} (h₁₂ : eval E n₁₂ (plug F₂ r₁) = some (r₁₂, l₁₂))
    {n₂ : Nat} {r₂ : Tm} {l₂ : List Nat} (h₂ : eval E n₂ (plug F₂ r) = some (r₂, l₂))
    {n₂₁ : Nat} {r₂₁ : Tm} {l₂₁ : List Nat} (h₂₁ : eval E n₂₁ (plug F₁ r₂) = some (r₂₁, l₂₁)) :
    ObsEq E (plug F₂ (plug F₁ t)) r₁₂ (lp ++ l₁ ++ l₁₂) r₂₁ (lp ++ l₂ ++ l₂₁) := by
  have A := resumeOK_fill_nested E (resumeOK_fill_nested E (resumeOK_eval E h0) hF₁ h₁) hF₂ h₁₂
  have B := resumeOK_fill_nested E (resumeOK_fill_nested E (resumeOK_eval E h0) hF₂ h₂) hF₁ h₂₁
  have hcomm : plug F₁ (plug F₂ t) = plug F₂ (plug F₁ t) := by
    rw [plug_plug, plug_plug, plugAfter_indep hdis h12 h21]
  rw [hcomm] at B
  exact obsEq_of_resumeOK hI A B

end Hopfkin
