-- T0 (b): well-typed evaluation fails only for lack of fuel, and stops only at holes.
import Hopfkin.Core.TypeSafety
import Hopfkin.Core.ResumeLemmas

namespace Hopfkin

/-- **Progress modulo fuel.** A closed well-typed term never goes wrong: if evaluation with
fuel `n+1` fails, then some recursive evaluation at fuel `n` of a closed well-typed term
failed. Iterating, every failure bottoms out at fuel `0` — none comes from an unbound variable,
a let-box or `open` of a non-box, or an application of a non-function. -/
theorem no_wrong (E : EffCtx) {Δ : Nat → Ty} {Φ : Nat → Inst → Option Tm}
    (hΦ : ∀ u i d, Φ u i = some d → HasType Δ Ctx.empty d (Δ u)) (n : Nat) {t : Tm} {A : Ty}
    (ht : HasType Δ Ctx.empty t A) (h : evalG E Φ (n + 1) t = none) :
    ∃ t' A', HasType Δ Ctx.empty t' A' ∧ evalG E Φ n t' = none := by
  cases ht with
  | const => simp [evalG] at h
  | var hx => simp [Ctx.empty] at hx
  | box => simp [evalG] at h
  | lam => simp [evalG] at h
  | hole => simp [evalG] at h
  | pair ha hb =>
    simp only [evalG] at h
    split at h
    · next hra => exact ⟨_, _, ha, hra⟩
    · next ra la hra =>
      split at h
      · next hrb => exact ⟨_, _, hb, hrb⟩
      · split at h <;> cases h
  | @letbox _ b x t₀ u A₀ _ ht₀ hu =>
    simp only [evalG] at h
    split at h
    · next hr => exact ⟨_, _, ht₀, hr⟩
    · next r' l₁ hr =>
      have ⟨hr', sr⟩ := typed_result E hΦ n ht₀ hr
      split at h
      · next w hw =>
        rw [unbox_eq_some] at hw; subst hw
        split at h
        · cases h
        · next hv =>
          cases hr' with
          | box hw =>
            exact ⟨_, _, HasType.substG (x := x) (st := bsite b) hw hu Ctx.empty 0 rfl, hv⟩
      · next hw =>
        split at h
        · split at h
          · split at h
            · cases h
            · next hv =>
              exact ⟨_, _, HasType.substG (x := x) (st := bsite b) (.opn hr') hu Ctx.empty 0 rfl,
                hv⟩
          · cases h
        · next hi =>
          exfalso
          rcases canonical_box hr' sr with ⟨w, rfl⟩ | hi'
          · simp [unbox] at hw
          · exact hi hi'
  | @app _ f a A₀ _ hf ha =>
    simp only [evalG] at h
    split at h
    · next hrf => exact ⟨_, _, hf, hrf⟩
    · next rf lf hrf =>
      have ⟨hf', sf⟩ := typed_result E hΦ n hf hrf
      split at h
      · next hra => exact ⟨_, _, ha, hra⟩
      · next ra la hra =>
        have ha' := (typed_result E hΦ n ha hra).1
        split at h
        · split at h
          · next x s hx =>
            rw [unlam_eq_some] at hx; subst hx
            split at h
            · split at h
              · next hv =>
                cases hf' with
                | lam hs' =>
                  exact ⟨_, _, HasType.substG (x := x) (st := lsite) ha' hs' Ctx.empty 0 rfl, hv⟩
              · cases h
            · cases h
          · next hx =>
            split at h
            · cases h
            · next hi =>
              exfalso
              rcases canonical_arr hf' sf with ⟨y, s, rfl⟩ | hi'
              · simp [unlam] at hx
              · exact hi hi'
        · cases h
  | @beta _ x s a A₀ _ ha hs =>
    simp only [evalG] at h
    split at h
    · next hra => exact ⟨_, _, ha, hra⟩
    · next ra la hra =>
      have ha' := (typed_result E hΦ n ha hra).1
      split at h
      · split at h
        · next hv => exact ⟨_, _, HasType.substG (x := x) (st := lsite) ha' hs Ctx.empty 0 rfl, hv⟩
        · cases h
      · cases h
  | opn ht₀ =>
    simp only [evalG] at h
    split at h
    · next hr => exact ⟨_, _, ht₀, hr⟩
    · next r' l₁ hr =>
      have ⟨hr', sr⟩ := typed_result E hΦ n ht₀ hr
      split at h
      · next w hw =>
        rw [unbox_eq_some] at hw; subst hw
        split at h
        · cases h
        · next hv => cases hr' with | box hw => exact ⟨_, _, hw, hv⟩
      · next hw =>
        split at h
        · cases h
        · next hi =>
          exfalso
          rcases canonical_box hr' sr with ⟨w, rfl⟩ | hi'
          · simp [unbox] at hw
          · exact hi hi'
  | @ite _ c t₀ u₀ _ ht₀ hu₀ =>
    simp only [evalG] at h
    exact ⟨_, _, by cases c <;> simpa, h⟩
  | @fam _ u i =>
    simp only [evalG] at h
    split at h
    · next d hd => exact ⟨_, _, (hΦ u i d hd).mapNames _, h⟩
    · cases h
  | eff ht₀ =>
    simp only [evalG] at h
    split at h
    · cases h
    · next hv => exact ⟨_, _, ht₀, hv⟩
  | rep ht₀ =>
    simp only [evalG] at h
    exact ⟨_, _, ht₀.copies, h⟩

/-- **Stuck only on holes.** An indeterminate result, or one with pending effects, contains a
hole or an unfilled placeholder. (Untyped: ill-typed stuck terms already fail.) -/
theorem stuck_on_holes (E : EffCtx) (Φ : Nat → Inst → Option Tm) :
    ∀ (n : Nat) {t r : Tm} {l : List Nat}, evalG E Φ n t = some (r, l) →
      (isIndet r = true ∨ pend E r ≠ []) → ¬ Complete r
  | 0, _, _, _, h => by simp [evalG] at h
  | n + 1, t, r, l, h => by
    cases t with
    | const k => simp only [evalG] at h; cases h; intro hp; simp [isIndet, pend] at hp
    | var x => simp [evalG] at h
    | box t => simp only [evalG] at h; cases h; intro hp; simp [isIndet, pend] at hp
    | lam x t => simp only [evalG] at h; cases h; intro hp; simp [isIndet, pend] at hp
    | hole u i => simp only [evalG] at h; cases h; intro _ hc; simp [Complete] at hc
    | pair a c =>
      simp only [evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := stuck_on_holes E Φ n ha
        split at h
        · cases h
        · next rb lb hb =>
          have ihb := stuck_on_holes E Φ n hb
          split at h
          · cases h
            intro hp hc
            simp only [Complete] at hc
            rcases hp with hp | hp
            · simp [isIndet] at hp
            · by_cases h1 : pend E ra = []
              · simp only [pend, h1, List.nil_append] at hp; exact ihb (Or.inr hp) hc.2
              · exact iha (Or.inr h1) hc.1
          · next hm =>
            cases h
            intro _ hc
            simp only [Complete] at hc
            exact iha (Or.inr fun h0 => hm (by rw [h0]; exact mayRunAhead_nil E lb)) hc.1
    | letbox b x t s =>
      simp only [evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := stuck_on_holes E Φ n ht
        split at h
        · split at h
          · next v l₂ hs => cases h; exact stuck_on_holes E Φ n hs
          · cases h
        · split at h
          · next hi =>
            split at h
            · split at h
              · next v l₂ hs => cases h; exact stuck_on_holes E Φ n hs
              · cases h
            · cases h; intro _ hc; simp only [Complete] at hc; exact iht (Or.inl hi) hc.1
          · cases h
    | app f a =>
      simp only [evalG] at h
      split at h
      · cases h
      · next rf lf hf =>
        have ihf := stuck_on_holes E Φ n hf
        split at h
        · cases h
        · next ra la ha =>
          have iha := stuck_on_holes E Φ n ha
          split at h
          · split at h
            · split at h
              · split at h
                · cases h
                · next v lb hs => cases h; exact stuck_on_holes E Φ n hs
              · next hp =>
                cases h; intro _ hc; simp only [Complete] at hc
                exact iha (Or.inr (by simpa using hp)) hc.2
            · split at h
              · next hi => cases h; intro _ hc; simp only [Complete] at hc; exact ihf (Or.inl hi) hc.1
              · cases h
          · next hm =>
            cases h; intro _ hc; simp only [Complete] at hc
            exact ihf (Or.inr fun h0 => hm (by rw [h0]; exact mayRunAhead_nil E la)) hc.1
    | beta x s a =>
      simp only [evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := stuck_on_holes E Φ n ha
        split at h
        · split at h
          · cases h
          · next v lb hs => cases h; exact stuck_on_holes E Φ n hs
        · next hp =>
          cases h; intro _ hc; simp only [Complete] at hc
          exact iha (Or.inr (by simpa using hp)) hc.2
    | opn t =>
      simp only [evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := stuck_on_holes E Φ n ht
        split at h
        · split at h
          · next v l' hv => cases h; exact stuck_on_holes E Φ n hv
          · cases h
        · split at h
          · next hi => cases h; intro _ hc; simp only [Complete] at hc; exact iht (Or.inl hi) hc
          · cases h
    | ite c t u => simp only [evalG] at h; exact stuck_on_holes E Φ n h
    | fam u i =>
      simp only [evalG] at h
      split at h
      · exact stuck_on_holes E Φ n h
      · cases h; intro _ hc; simp [Complete] at hc
    | eff k t =>
      simp only [evalG] at h
      split at h
      · next v l' hv => cases h; exact stuck_on_holes E Φ n hv
      · cases h
    | rep b k x t => simp only [evalG] at h; exact stuck_on_holes E Φ n h

end Hopfkin
