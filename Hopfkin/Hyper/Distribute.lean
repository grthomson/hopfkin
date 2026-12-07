-- Parallel evaluation by distribution, base case: components at active positions.
import Hopfkin.Hyper.MixLemmas
import Hopfkin.Core.Idem

namespace Hopfkin

/-- what the trunk run with component results can fire: trunk labels or component labels -/
theorem foot_plugV (E : EffCtx) (comp trunk : Nat → Prop) {F V : Nat → Option Tm}
    (hV : ∀ w c, F w = some c → ∃ v, V w = some v ∧ ∀ e ∈ footAll E v, comp e) :
    ∀ {t : Tm}, Active F t → (∀ e ∈ footAll E.noBounds t, trunk e) →
      ∀ g ∈ footAll E (plug V t), trunk g ∨ comp g := by
  intro t ht
  induction ht with
  | @hole w i c hc =>
    intro _ g hg
    obtain ⟨v, hv, hc'⟩ := hV w c hc
    simp only [plug, hv, transport, footAll_mapNames] at hg
    exact Or.inr (hc' g hg)
  | done hc =>
    intro htr g hg
    rw [plug_complete hc, footAll_noBounds hc] at hg
    exact Or.inl (htr g hg)
  | pair _ _ iha ihb =>
    intro htr g hg
    simp only [plug, footAll, List.mem_append] at hg
    rcases hg with hg | hg
    · exact iha (fun e he => htr e (by simp [footAll, he])) g hg
    · exact ihb (fun e he => htr e (by simp [footAll, he])) g hg
  | letbox _ hu ih =>
    intro htr g hg
    simp only [plug, plug_complete hu, footAll, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ih (fun e he => htr e (by simp [footAll, he])) g hg
    · rw [footAll_noBounds hu] at hg; exact Or.inl (htr g (by simp [footAll, hg]))
  | app _ _ ihf iha =>
    intro htr g hg
    simp only [plug, footAll, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ihf (fun e he => htr e (by simp [footAll, he])) g hg
    · exact iha (fun e he => htr e (by simp [footAll, he])) g hg
  | beta hs _ ih =>
    intro htr g hg
    simp only [plug, plug_complete hs, footAll, List.mem_append] at hg
    rcases hg with hg | hg
    · rw [footAll_noBounds hs] at hg; exact Or.inl (htr g (by simp [footAll, hg]))
    · exact ih (fun e he => htr e (by simp [footAll, he])) g hg
  | opn _ ih =>
    intro htr g hg
    simp only [plug, footAll] at hg
    exact ih (fun e he => htr e (by simpa [footAll] using he)) g hg
  | @eff k _ _ ih =>
    intro htr g hg
    simp only [plug, footAll, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact Or.inl (htr g (by simp [footAll]))
    · exact ih (fun e he => htr e (by simp [footAll, he])) g hg

section Replace

variable (E : EffCtx) (comp trunk : Nat → Prop)
  (hind : ∀ x y, comp y → (comp x ∨ trunk x) → E.indep x y = true)
  {F V : Nat → Option Tm} {logs : Nat → List Nat}
  (hF : ∀ w c, F w = some c → Complete c ∧ (∀ e ∈ footAll E c, comp e) ∧
    ∃ v n, V w = some v ∧ eval E n c = some (v, logs w))

include hF in
theorem comp_logs {t : Tm} (ht : Active F t) : ∀ y ∈ (holeNames t).flatMap logs, comp y := by
  intro y hy
  obtain ⟨w, hw, hyw⟩ := List.mem_flatMap.mp hy
  obtain ⟨c, hc⟩ := ht.filled w hw
  obtain ⟨_, hown, v, n, _, hev⟩ := hF w c hc
  exact hown y ((eval_foot E n hev).1 y hyw)

include hF in
theorem trunk_logs {t : Tm} (ht : Active F t) (htr : ∀ e ∈ footAll E.noBounds t, trunk e)
    {m : Nat} {r : Tm} {L : List Nat} (h : eval E m (plug V t) = some (r, L)) :
    ∀ y ∈ L, comp y ∨ trunk y := by
  have hV : ∀ w c, F w = some c → ∃ v, V w = some v ∧ ∀ e ∈ footAll E v, comp e := by
    intro w c hc
    obtain ⟨_, hown, v, n, hv, hev⟩ := hF w c hc
    exact ⟨v, hv, fun e he => hown e ((eval_foot E n hev).2 e he)⟩
  intro y hy
  exact (foot_plugV E comp trunk hV ht htr y ((eval_foot E m h).1 y hy)).symm

include hind in
theorem swap_blocks {X Y : List Nat} (hX : ∀ x ∈ X, comp x ∨ trunk x) (hY : ∀ y ∈ Y, comp y) :
    TraceEq E.indep (X ++ Y) (Y ++ X) :=
  TraceEq.comm_blocks fun x hx y hy => hind x y (hY y hy) (hX x hx)

include hind hF in
/-- **Replacement (base case of distribution).** With components in active positions, evaluating
the trunk with the components' code is, up to moving the components' logs to the front, the
trunk evaluated on the components' results. A component placed at several positions runs once
per position (its logs repeat). Hypothesis (Mix): component events commute with trunk events
and with each other. -/
theorem eval_replace : ∀ {t : Tm}, Active F t → (∀ e ∈ footAll E.noBounds t, trunk e) →
      ∀ {m : Nat} {r : Tm} {L : List Nat}, eval E m (plug F t) = some (r, L) →
        ∃ m' L', eval E m' (plug V t) = some (r, L') ∧
          TraceEq E.indep L ((holeNames t).flatMap logs ++ L') := by
  have hFc : ∀ w c, F w = some c → Complete c := fun w c h => (hF w c h).1
  intro t ht
  induction ht with
  | @hole w i c hc =>
    intro _ m r L h
    obtain ⟨hcc, _, v, n, hv, hev⟩ := hF w c hc
    simp only [plug, hc, transport, mapNames_complete hcc] at h
    have hd := eval_det E h hev
    simp only [Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    have hvc := (eval_done E n hcc hev).2
    obtain ⟨m', hm'⟩ := eval_idem E n hev
    refine ⟨m', [], ?_, by simpa [holeNames] using TraceEq.refl' E.indep (logs w)⟩
    simp only [plug, hv, transport, mapNames_complete hvc]; exact hm'
  | done hc =>
    intro _ m r L h
    rw [plug_complete hc] at h
    refine ⟨m, L, by rw [plug_complete hc]; exact h, ?_⟩
    simpa [complete_holeNames hc] using TraceEq.refl' E.indep L
  | @pair a b ha hb iha ihb =>
    intro htr m r L h
    have htra : ∀ e ∈ footAll E.noBounds a, trunk e := fun e he => htr e (by simp [footAll, he])
    have htrb : ∀ e ∈ footAll E.noBounds b, trunk e := fun e he => htr e (by simp [footAll, he])
    cases m with
    | zero => simp [eval, evalG] at h
    | succ m =>
    rcases h₁ : eval E m (plug F a) with _ | ⟨ra, la⟩
    · simp [plug, eval, evalG, h₁] at h
    rcases h₂ : eval E m (plug F b) with _ | ⟨rb, lb⟩
    · simp [plug, eval, evalG, h₁, h₂] at h
    obtain ⟨ma, la', ha', ta⟩ := iha htra h₁
    obtain ⟨mb, lb', hb', tb⟩ := ihb htrb h₂
    have hra := eval_done E m (ha.complete hFc) h₁
    obtain ⟨rfl, rfl, hV⟩ := cont_pair E (pend_done E hra.1) h h₁ h₂ ha' hb'
    refine ⟨_, la' ++ lb', hV, ?_⟩
    have hsw := swap_blocks E comp trunk hind (X := la') (Y := (holeNames b).flatMap logs)
      (trunk_logs E comp trunk hF ha htra ha') (comp_logs E comp hF hb)
    simp only [holeNames, List.flatMap_append, List.append_assoc]
    refine (ta.append tb).trans' ?_
    simpa only [List.append_assoc] using
      (TraceEq.refl' E.indep _).append (hsw.append (TraceEq.refl' E.indep lb'))
  | @letbox c x t₀ u ht₀ hu ih =>
    intro htr m r L h
    simp only [holeNames, complete_holeNames hu, List.append_nil]
    have htr₀ : ∀ e ∈ footAll E.noBounds t₀, trunk e := fun e he => htr e (by simp [footAll, he])
    cases m with
    | zero => simp [eval, evalG] at h
    | succ m =>
    simp only [plug, plug_complete hu] at h ⊢
    rcases h₁ : eval E m (plug F t₀) with _ | ⟨r', l₁⟩
    · simp [eval, evalG, h₁] at h
    obtain ⟨m₂, l₁', h₂, t₁⟩ := ih htr₀ h₁
    obtain ⟨m', L₂, rfl, hV⟩ := cont_letbox E h h₁ h₂
    exact ⟨m', l₁' ++ L₂, hV, by
      simpa only [List.append_assoc] using t₁.append (TraceEq.refl' E.indep L₂)⟩
  | @app f a hf ha ihf iha =>
    intro htr m r L h
    have htrf : ∀ e ∈ footAll E.noBounds f, trunk e := fun e he => htr e (by simp [footAll, he])
    have htra : ∀ e ∈ footAll E.noBounds a, trunk e := fun e he => htr e (by simp [footAll, he])
    cases m with
    | zero => simp [eval, evalG] at h
    | succ m =>
    rcases h₁ : eval E m (plug F f) with _ | ⟨rf, lf⟩
    · simp [plug, eval, evalG, h₁] at h
    rcases h₂ : eval E m (plug F a) with _ | ⟨ra, la⟩
    · simp [plug, eval, evalG, h₁, h₂] at h
    obtain ⟨mf, lf', hf', tf⟩ := ihf htrf h₁
    obtain ⟨ma, la', ha', ta⟩ := iha htra h₂
    have hrf := eval_done E m (hf.complete hFc) h₁
    obtain ⟨m', L₂, rfl, hV⟩ := cont_app E (pend_done E hrf.1) h h₁ h₂ hf' ha'
    refine ⟨m', lf' ++ la' ++ L₂, hV, ?_⟩
    have hsw := swap_blocks E comp trunk hind (X := lf') (Y := (holeNames a).flatMap logs)
      (trunk_logs E comp trunk hF hf htrf hf') (comp_logs E comp hF ha)
    simp only [holeNames, List.flatMap_append, List.append_assoc]
    refine (tf.append (ta.append (TraceEq.refl' E.indep L₂))).trans' ?_
    simpa only [List.append_assoc] using
      (TraceEq.refl' E.indep _).append (hsw.append (TraceEq.refl' E.indep (la' ++ L₂)))
  | @beta x s a hs ha ih =>
    intro htr m r L h
    simp only [holeNames, complete_holeNames hs, List.nil_append]
    have htra : ∀ e ∈ footAll E.noBounds a, trunk e := fun e he => htr e (by simp [footAll, he])
    cases m with
    | zero => simp [eval, evalG] at h
    | succ m =>
    simp only [plug, plug_complete hs] at h ⊢
    rcases h₁ : eval E m (plug F a) with _ | ⟨ra, la⟩
    · simp [eval, evalG, h₁] at h
    obtain ⟨m₂, la', h₂, t₁⟩ := ih htra h₁
    obtain ⟨m', L₂, rfl, hV⟩ := cont_beta E h h₁ h₂
    exact ⟨m', la' ++ L₂, hV, by
      simpa only [List.append_assoc] using t₁.append (TraceEq.refl' E.indep L₂)⟩
  | @opn t₀ ht₀ ih =>
    intro htr m r L h
    simp only [holeNames]
    cases m with
    | zero => simp [eval, evalG] at h
    | succ m =>
    simp only [plug] at h ⊢
    rcases h₁ : eval E m (plug F t₀) with _ | ⟨r', l₁⟩
    · simp [eval, evalG, h₁] at h
    obtain ⟨m₂, l₁', h₂, t₁⟩ := ih (fun e he => htr e (by simpa [footAll] using he)) h₁
    obtain ⟨m', L₂, rfl, hV⟩ := cont_opn E h h₁ h₂
    exact ⟨m', l₁' ++ L₂, hV, by
      simpa only [List.append_assoc] using t₁.append (TraceEq.refl' E.indep L₂)⟩
  | @eff k t₀ ht₀ ih =>
    intro htr m r L h
    simp only [holeNames]
    have htr₀ : ∀ e ∈ footAll E.noBounds t₀, trunk e := fun e he => htr e (by simp [footAll, he])
    cases m with
    | zero => simp [eval, evalG] at h
    | succ m =>
    simp only [plug] at h ⊢
    rcases h₁ : eval E m (plug F t₀) with _ | ⟨r', l₁⟩
    · simp [eval, evalG, h₁] at h
    simp only [eval, evalG, h₁, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨m₂, l₁', h₂, t₁⟩ := ih htr₀ h₁
    have hV : eval E (m₂ + 1) (.eff k (plug V t₀)) = some (r', k :: l₁') := by
      simp only [eval, evalG, h₂]
    refine ⟨m₂ + 1, k :: l₁', hV, ?_⟩
    have hk : trunk k := htr k (by simp [footAll])
    have hsw : TraceEq E.indep ([k] ++ (holeNames t₀).flatMap logs)
        ((holeNames t₀).flatMap logs ++ [k]) :=
      swap_blocks E comp trunk hind (fun x hx => by simp at hx; subst hx; exact Or.inr hk)
        (comp_logs E comp hF ht₀)
    have := ((TraceEq.refl' E.indep [k]).append t₁).trans
      (by simpa only [List.append_assoc] using hsw.append (TraceEq.refl' E.indep l₁'))
    simpa using this

end Replace

end Hopfkin
