-- Thm 3: resume after a partial fill is a correct partial run; diamond for fill-and-resume.
import Hopfkin.Core.PlugResumeThm

namespace Hopfkin

/-! ## Holes under partial fills -/

theorem plug_complete {G : Nat → Option Tm} {d : Tm} (h : Complete d) : plug G d = d := by
  induction d <;> simp_all [Complete, plug]

theorem plug_empty (t : Tm) : plug (fun _ => none) t = t := plug_none fun _ _ => rfl

theorem complete_holesOK {p : Nat → Prop} {d : Tm} (h : Complete d) : HolesOK p d := by
  induction d <;> simp_all [Complete, HolesOK]

/-- a hole surviving a partial fill was a hole of the original, not filled by it -/
theorem holesOK_plug_inv {F : Nat → Option Tm} {p : Nat → Prop} {t : Tm}
    (h : HolesOK p (plug F t)) : HolesOK (fun w => Covers F w ∨ p w) t := by
  induction t with
  | hole w i =>
    show Covers F w ∨ p w
    rcases hw : F w with _ | d
    · simp [plug, hw, HolesOK] at h; exact Or.inr h
    · exact Or.inl ⟨d, hw⟩
  | fam w i => simp [plug, HolesOK] at h
  | _ => simp_all [plug, HolesOK]

/-- after a partial fill with hole-free fillers, the remaining holes are the unfilled ones -/
theorem holesOK_plug_fwd {F : Nat → Option Tm} {p : Nat → Prop}
    (hFc : ∀ w d, F w = some d → Complete d) {t : Tm}
    (h : HolesOK (fun w => Covers F w ∨ p w) t) : HolesOK p (plug F t) := by
  induction t with
  | hole w i =>
    rcases hw : F w with _ | d
    · simp only [plug, hw]
      rcases h with ⟨d, hd⟩ | h
      · rw [hw] at hd; cases hd
      · exact h
    · simp only [plug, hw, transport, mapNames_complete (hFc w d hw)]
      exact complete_holesOK (hFc w d hw)
  | _ => simp_all [plug, HolesOK]

/-! ## Correct partial runs, and their closure under fill-and-resume -/

/-- `r` (having fired `lp`) is a correct partial run of `t`: it has no holes `t` lacks, and for
every good filling completing `t`, resuming `r` agrees with the rerun up to trace equivalence. -/
def ResumeOK (E : EffCtx) (t r : Tm) (lp : List Nat) : Prop :=
  (∀ p : Nat → Prop, HolesOK p t → HolesOK p r) ∧
  ∀ G, GoodFill E G → HolesOK (Covers G) t → ∀ m v lf, eval E m (plug G t) = some (v, lf) →
    ∃ m₁ lr, eval E m₁ (plug G r) = some (v, lr) ∧ TraceEq E.indep (lp ++ lr) lf

/-- a partial run is a correct partial run (Thm 2a, parallel form) -/
theorem resumeOK_eval (E : EffCtx) {n : Nat} {t r : Tm} {lp : List Nat}
    (h : eval E n t = some (r, lp)) : ResumeOK E t r lp :=
  ⟨fun _ hp => eval_holesOK E n hp h, fun G hG ho m _ _ hf => resume_plug E G hG n ho h m hf⟩

/-- **Composition (the key step of Thm 3).** Filling a correct partial run and resuming gives
a correct partial run of the filled program. Algebra doing work: two-stage filling is one
filling with the combined map (`plug_plug`). -/
theorem resumeOK_fill (E : EffCtx) {t r : Tm} {lp : List Nat} (h : ResumeOK E t r lp)
    {F : Nat → Option Tm} (hF : GoodFill E F) {n : Nat} {r₂ : Tm} {l₁ : List Nat}
    (h₂ : eval E n (plug F r) = some (r₂, l₁)) : ResumeOK E (plug F t) r₂ (lp ++ l₁) := by
  have hFc : ∀ w d, F w = some d → Complete d := fun w d hw => (hF w d hw).1
  refine ⟨fun p hp => ?_, fun G hG hoG m v lf hf => ?_⟩
  · exact eval_holesOK E n (holesOK_plug_fwd hFc (h.1 _ (holesOK_plug_inv hp))) h₂
  · have hHgood : GoodFill E (plugAfter G F) := by
      intro w d hw
      simp only [plugAfter] at hw
      rcases hFw : F w with _ | d'
      · rw [hFw] at hw; exact hG w d hw
      · rw [hFw] at hw
        simp only [Option.some.injEq] at hw
        rw [← hw, plug_complete (hF w d' hFw).1]; exact hF w d' hFw
    have hoH : HolesOK (Covers (plugAfter G F)) t := by
      refine holesOK_mono ?_ (holesOK_plug_inv hoG)
      intro w hw
      rcases hFw : F w with _ | d'
      · rcases hw with ⟨d, hd⟩ | ⟨d, hd⟩
        · rw [hFw] at hd; cases hd
        · exact ⟨d, by simp [plugAfter, hFw, hd]⟩
      · exact ⟨plug G d', by simp [plugAfter, hFw]⟩
    have hf' : eval E m (plug (plugAfter G F) t) = some (v, lf) := by rw [← plug_plug]; exact hf
    obtain ⟨m₁, lr, h1, t1⟩ := h.2 _ hHgood hoH m v lf hf'
    rw [← plug_plug] at h1
    have hoT : HolesOK (Covers G) (plug F r) :=
      holesOK_plug_fwd hFc (h.1 _ (holesOK_plug_inv hoG))
    obtain ⟨m₂, lr₂, h2, t2⟩ := resume_plug E G hG n hoT h₂ m₁ h1
    exact ⟨m₂, lr₂, h2, by
      simpa only [List.append_assoc] using ((TraceEq.refl' E.indep lp).append t2).trans' t1⟩

/-- a correct partial run of a hole-free program that has finished is the rerun's value, and
its log is trace-equivalent to the rerun's -/
theorem resumeOK_final (E : EffCtx) {T r : Tm} {lp : List Nat} (h : ResumeOK E T r lp)
    (hT : HolesOK (fun _ => False) T) (hdone : Done r) {m : Nat} {v : Tm} {lf : List Nat}
    (hf : eval E m T = some (v, lf)) : r = v ∧ TraceEq E.indep lp lf := by
  have hG : GoodFill E (fun _ => none) := fun w d h => by simp at h
  have hoT : HolesOK (Covers (fun _ => none)) T := holesOK_mono (fun _ h => h.elim) hT
  have hf' : eval E m (plug (fun _ => none) T) = some (v, lf) := by rw [plug_empty]; exact hf
  obtain ⟨m₁, lr, h1, t1⟩ := h.2 _ hG hoT m v lf hf'
  rw [plug_empty] at h1
  obtain ⟨hv, rfl⟩ := done_eval E m₁ hdone h1
  exact ⟨hv.symm, by simpa using t1⟩

theorem plugAfter_comm {F₁ F₂ : Nat → Option Tm} (h1c : ∀ w d, F₁ w = some d → Complete d)
    (h2c : ∀ w d, F₂ w = some d → Complete d) (hdis : ∀ w, F₁ w = none ∨ F₂ w = none) :
    plugAfter F₂ F₁ = plugAfter F₁ F₂ := by
  funext w
  simp only [plugAfter]
  rcases h1 : F₁ w with _ | d₁ <;> rcases h2 : F₂ w with _ | d₂
  · rfl
  · simp [plug_complete (h2c w d₂ h2)]
  · simp [plug_complete (h1c w d₁ h1)]
  · rcases hdis w with h | h <;> simp_all

/-! ## Thm 3 -/

/-- **Thm 3 (diamond for fill-and-resume).** From a partial run `(r, lp)` of `t`, fill `F₁` and
resume then fill `F₂` and resume, or the other way round. The fillings are good (effectful
holes, closed hole-free fillers within bound), fill disjoint holes, and together complete `t`.
If the rerun of the completed program gives `(v, lf)`, both orders end in `v`, each having
fired a log trace-equivalent to `lf`. -/
theorem diamond (E : EffCtx) {F₁ F₂ : Nat → Option Tm} (hF₁ : GoodFill E F₁)
    (hF₂ : GoodFill E F₂) (hdis : ∀ w, F₁ w = none ∨ F₂ w = none) {t : Tm}
    (hcov : HolesOK (fun w => Covers F₁ w ∨ Covers F₂ w) t)
    {n : Nat} {r : Tm} {lp : List Nat} (h0 : eval E n t = some (r, lp))
    {n₁ : Nat} {r₁ : Tm} {l₁ : List Nat} (h₁ : eval E n₁ (plug F₁ r) = some (r₁, l₁))
    {n₁₂ : Nat} {r₁₂ : Tm} {l₁₂ : List Nat} (h₁₂ : eval E n₁₂ (plug F₂ r₁) = some (r₁₂, l₁₂))
    {n₂ : Nat} {r₂ : Tm} {l₂ : List Nat} (h₂ : eval E n₂ (plug F₂ r) = some (r₂, l₂))
    {n₂₁ : Nat} {r₂₁ : Tm} {l₂₁ : List Nat} (h₂₁ : eval E n₂₁ (plug F₁ r₂) = some (r₂₁, l₂₁))
    {m : Nat} {v : Tm} {lf : List Nat} (hf : eval E m (plug F₂ (plug F₁ t)) = some (v, lf)) :
    r₁₂ = v ∧ r₂₁ = v ∧ TraceEq E.indep (lp ++ l₁ ++ l₁₂) lf ∧
      TraceEq E.indep (lp ++ l₂ ++ l₂₁) lf := by
  have h1c : ∀ w d, F₁ w = some d → Complete d := fun w d h => (hF₁ w d h).1
  have h2c : ∀ w d, F₂ w = some d → Complete d := fun w d h => (hF₂ w d h).1
  have hcov' : HolesOK (fun w => Covers F₂ w ∨ Covers F₁ w) t :=
    holesOK_mono (fun _ h => h.symm) hcov
  have hcomm : plug F₁ (plug F₂ t) = plug F₂ (plug F₁ t) := by
    rw [plug_plug, plug_plug, plugAfter_comm h1c h2c hdis]
  -- path A: F₁ then F₂
  have A0 := resumeOK_eval E h0
  have A1 := resumeOK_fill E A0 hF₁ h₁
  have A2 := resumeOK_fill E A1 hF₂ h₁₂
  have hTA : HolesOK (fun _ => False) (plug F₂ (plug F₁ t)) :=
    holesOK_plug_fwd h2c (holesOK_mono (fun _ h => Or.inl h) (holesOK_plug_fwd h1c hcov))
  have hdA : Done r₁₂ :=
    (eval_done E n₁₂ (complete_plug h2c (A1.1 _ (holesOK_plug_fwd h1c hcov))) h₁₂).1
  obtain ⟨hvA, tA⟩ := resumeOK_final E A2 hTA hdA hf
  -- path B: F₂ then F₁
  have B0 := resumeOK_eval E h0
  have B1 := resumeOK_fill E B0 hF₂ h₂
  have B2 := resumeOK_fill E B1 hF₁ h₂₁
  have hTB : HolesOK (fun _ => False) (plug F₁ (plug F₂ t)) :=
    holesOK_plug_fwd h1c (holesOK_mono (fun _ h => Or.inl h) (holesOK_plug_fwd h2c hcov'))
  have hdB : Done r₂₁ :=
    (eval_done E n₂₁ (complete_plug h1c (B1.1 _ (holesOK_plug_fwd h2c hcov'))) h₂₁).1
  obtain ⟨hvB, tB⟩ := resumeOK_final E B2 hTB hdB (by rw [hcomm]; exact hf)
  exact ⟨hvA, hvB, by simpa [List.append_assoc] using tA, by simpa [List.append_assoc] using tB⟩

end Hopfkin
