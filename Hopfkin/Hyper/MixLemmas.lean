-- Hypersequent layer, PL track (Mix only): active positions, continuation and ownership lemmas.
import Hopfkin.Hyper.Prune
import Hopfkin.Core.ResumeLemmas
import Hopfkin.Core.EvalFacts
import Hopfkin.Core.Nested

namespace Hopfkin

/-- Every hole of `t` is filled by `F` and sits in an active position: evaluated exactly once,
unconditionally (not under a box, λ, binder body, `rep` or branch). Everything else is
complete code. These are the positions a component may occupy in a trunk. -/
inductive Active (F : Nat → Option Tm) : Tm → Prop
  | hole {w : Nat} {i : Inst} {c : Tm} : F w = some c → Active F (.hole w i)
  | done {t : Tm} : Complete t → Active F t
  | pair {a b : Tm} : Active F a → Active F b → Active F (.pair a b)
  | letbox {b x : Nat} {t u : Tm} : Active F t → Complete u → Active F (.letbox b x t u)
  | app {f a : Tm} : Active F f → Active F a → Active F (.app f a)
  | beta {x : Nat} {s a : Tm} : Complete s → Active F a → Active F (.beta x s a)
  | opn {t : Tm} : Active F t → Active F (.opn t)
  | eff {k : Nat} {t : Tm} : Active F t → Active F (.eff k t)

/-- the effect context with no hole bounds: `footAll E.noBounds t` lists the labels `t` itself
may fire, ignoring what its holes may fire -/
def EffCtx.noBounds (E : EffCtx) : EffCtx := ⟨fun _ => [], E.indep⟩

theorem complete_holeNames {t : Tm} (h : Complete t) : holeNames t = [] := by
  induction t <;> simp_all [Complete, holeNames]

theorem footAll_noBounds {E : EffCtx} {t : Tm} (h : Complete t) :
    footAll E t = footAll E.noBounds t := by
  induction t <;> simp_all [Complete, footAll]

theorem Active.filled {F : Nat → Option Tm} {t : Tm} (h : Active F t) :
    ∀ w ∈ holeNames t, ∃ c, F w = some c := by
  induction h with
  | @hole w _ c hc => intro w' hw; simp [holeNames] at hw; subst hw; exact ⟨c, hc⟩
  | done hc => intro w hw; simp [complete_holeNames hc] at hw
  | pair _ _ iha ihb =>
    intro w hw; simp only [holeNames, List.mem_append] at hw
    rcases hw with hw | hw
    · exact iha w hw
    · exact ihb w hw
  | letbox _ hu ih =>
    intro w hw; simp only [holeNames, List.mem_append, complete_holeNames hu] at hw
    simp at hw; exact ih w hw
  | app _ _ ihf iha =>
    intro w hw; simp only [holeNames, List.mem_append] at hw
    rcases hw with hw | hw
    · exact ihf w hw
    · exact iha w hw
  | beta hs _ ih =>
    intro w hw; simp only [holeNames, List.mem_append, complete_holeNames hs] at hw
    simp at hw; exact ih w hw
  | opn _ ih => intro w hw; exact ih w hw
  | eff _ ih => intro w hw; exact ih w hw

/-- filling the active holes with complete code completes the term -/
theorem Active.complete {F : Nat → Option Tm} (hF : ∀ w c, F w = some c → Complete c) {t : Tm}
    (h : Active F t) : Complete (plug F t) := by
  induction h with
  | @hole w i c hc =>
    simp only [plug, hc, transport, mapNames_complete (hF w c hc)]; exact hF w c hc
  | done hc => rw [plug_complete hc]; exact hc
  | pair _ _ iha ihb => exact ⟨iha, ihb⟩
  | letbox _ hu ih => simp only [plug, plug_complete hu]; exact ⟨ih, hu⟩
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | beta hs _ ih => simp only [plug, plug_complete hs]; exact ⟨hs, ih⟩
  | opn _ ih => exact ih
  | eff _ ih => exact ih

/-! ## Continuations: an evaluation step depends on a sub-evaluation only through its result -/

section Cont
variable (E : EffCtx)

theorem cont_letbox {m m₂ b x : Nat} {T T' u r r' : Tm} {L l₁ l₁' : List Nat}
    (h : eval E (m + 1) (.letbox b x T u) = some (r, L)) (h₁ : eval E m T = some (r', l₁))
    (h₂ : eval E m₂ T' = some (r', l₁')) :
    ∃ m' L₂, L = l₁ ++ L₂ ∧ eval E m' (.letbox b x T' u) = some (r, l₁' ++ L₂) := by
  have e₂ := eval_le E (Nat.le_max_right m m₂) h₂
  simp only [eval, evalG, h₁] at h
  split at h
  · split at h
    · next v l₂ hs =>
      cases h
      refine ⟨max m m₂ + 1, l₂, rfl, ?_⟩
      simp only [eval, evalG, e₂, *, eval_le E (Nat.le_max_left m m₂) hs]
    · cases h
  · split at h
    · split at h
      · split at h
        · next v l₂ hs =>
          cases h
          refine ⟨max m m₂ + 1, l₂, rfl, ?_⟩
          simp only [eval, evalG, e₂, *, ↓reduceIte, eval_le E (Nat.le_max_left m m₂) hs]
        · cases h
      · cases h
        refine ⟨max m m₂ + 1, [], by simp, ?_⟩
        simp only [eval, evalG, e₂, *, ↓reduceIte, List.append_nil, Bool.false_eq_true]
    · cases h

theorem cont_beta {m m₂ x : Nat} {s A A' r ra : Tm} {L la la' : List Nat}
    (h : eval E (m + 1) (.beta x s A) = some (r, L)) (h₁ : eval E m A = some (ra, la))
    (h₂ : eval E m₂ A' = some (ra, la')) :
    ∃ m' L₂, L = la ++ L₂ ∧ eval E m' (.beta x s A') = some (r, la' ++ L₂) := by
  have e₂ := eval_le E (Nat.le_max_right m m₂) h₂
  simp only [eval, evalG, h₁] at h
  split at h
  · split at h
    · cases h
    · next v lb hs =>
      cases h
      refine ⟨max m m₂ + 1, lb, rfl, ?_⟩
      simp only [eval, evalG, e₂, *, ↓reduceIte, eval_le E (Nat.le_max_left m m₂) hs]
  · cases h
    refine ⟨max m m₂ + 1, [], by simp, ?_⟩
    simp only [eval, evalG, e₂, *, ↓reduceIte, List.append_nil, Bool.false_eq_true]

theorem cont_opn {m m₂ : Nat} {T T' r r' : Tm} {L l₁ l₁' : List Nat}
    (h : eval E (m + 1) (.opn T) = some (r, L)) (h₁ : eval E m T = some (r', l₁))
    (h₂ : eval E m₂ T' = some (r', l₁')) :
    ∃ m' L₂, L = l₁ ++ L₂ ∧ eval E m' (.opn T') = some (r, l₁' ++ L₂) := by
  have e₂ := eval_le E (Nat.le_max_right m m₂) h₂
  simp only [eval, evalG, h₁] at h
  split at h
  · split at h
    · next v l₂ hs =>
      cases h
      refine ⟨max m m₂ + 1, l₂, rfl, ?_⟩
      simp only [eval, evalG, e₂, *, eval_le E (Nat.le_max_left m m₂) hs]
    · cases h
  · split at h
    · cases h
      refine ⟨max m m₂ + 1, [], by simp, ?_⟩
      simp only [eval, evalG, e₂, *, ↓reduceIte, List.append_nil]
    · cases h

theorem cont_eff {m m₂ k : Nat} {T T' r : Tm} {L l₁ l₁' : List Nat}
    (h : eval E (m + 1) (.eff k T) = some (r, L)) (h₁ : eval E m T = some (r, l₁))
    (h₂ : eval E m₂ T' = some (r, l₁')) :
    L = k :: l₁ ∧ eval E (m₂ + 1) (.eff k T') = some (r, k :: l₁') := by
  simp only [eval, evalG, h₁] at h
  cases h
  exact ⟨rfl, by simp only [eval, evalG, h₂]⟩

/-- pairs of results with nothing pending (no blocking) -/
theorem cont_pair {m ma mb : Nat} {a b a' b' r ra rb : Tm} {L la lb la' lb' : List Nat}
    (hra : pend E ra = [])
    (h : eval E (m + 1) (.pair a b) = some (r, L)) (h₁ : eval E m a = some (ra, la))
    (h₂ : eval E m b = some (rb, lb)) (h₁' : eval E ma a' = some (ra, la'))
    (h₂' : eval E mb b' = some (rb, lb')) :
    r = .pair ra rb ∧ L = la ++ lb ∧
      eval E (max ma mb + 1) (.pair a' b') = some (.pair ra rb, la' ++ lb') := by
  simp only [eval, evalG, h₁, h₂, hra, mayRunAhead_nil, ↓reduceIte] at h
  cases h
  refine ⟨rfl, rfl, ?_⟩
  simp only [eval, evalG, eval_le E (Nat.le_max_left ma mb) h₁',
    eval_le E (Nat.le_max_right ma mb) h₂', hra, mayRunAhead_nil, ↓reduceIte]

/-- applications whose callee result has nothing pending -/
theorem cont_app {m mf ma : Nat} {f a f' a' r rf ra : Tm} {L lf la lf' la' : List Nat}
    (hrf : pend E rf = [])
    (h : eval E (m + 1) (.app f a) = some (r, L)) (h₁ : eval E m f = some (rf, lf))
    (h₂ : eval E m a = some (ra, la)) (h₁' : eval E mf f' = some (rf, lf'))
    (h₂' : eval E ma a' = some (ra, la')) :
    ∃ m' L₂, L = lf ++ la ++ L₂ ∧ eval E m' (.app f' a') = some (r, lf' ++ la' ++ L₂) := by
  have e₁ := eval_le E (Nat.le_max_left (max mf ma) m) (eval_le E (Nat.le_max_left mf ma) h₁')
  have e₂ := eval_le E (Nat.le_max_left (max mf ma) m) (eval_le E (Nat.le_max_right mf ma) h₂')
  simp only [eval, evalG, h₁, h₂, hrf, mayRunAhead_nil, ↓reduceIte] at h
  split at h
  · split at h
    · split at h
      · cases h
      · next v lb hs =>
        cases h
        refine ⟨max (max mf ma) m + 1, lb, rfl, ?_⟩
        simp only [eval, evalG, e₁, e₂, hrf, mayRunAhead_nil, ↓reduceIte, *,
          eval_le E (Nat.le_max_right (max mf ma) m) hs]
    · cases h
      refine ⟨max (max mf ma) m + 1, [], by simp, ?_⟩
      simp only [eval, evalG, e₁, e₂, hrf, mayRunAhead_nil, ↓reduceIte, *, List.append_nil,
        Bool.false_eq_true]
  · split at h
    · cases h
      refine ⟨max (max mf ma) m + 1, [], by simp, ?_⟩
      simp only [eval, evalG, e₁, e₂, hrf, mayRunAhead_nil, ↓reduceIte, *, List.append_nil]
    · cases h

end Cont

/-! ## Ownership: Mix as a distributed alphabet -/

/-- what the trunk run with component results can fire: trunk labels, or labels owned by a
component placed in it -/
theorem own_plugV (E : EffCtx) (own : Nat → Option Nat) {F V : Nat → Option Tm}
    (hV : ∀ w c, F w = some c → ∃ v, V w = some v ∧ ∀ e ∈ footAll E v, own e = some w) :
    ∀ {t : Tm}, Active F t → (∀ e ∈ footAll E.noBounds t, own e = none) →
      ∀ g ∈ footAll E (plug V t), own g = none ∨ ∃ w ∈ holeNames t, own g = some w := by
  intro t ht
  induction ht with
  | @hole w i c hc =>
    intro _ g hg
    obtain ⟨v, hv, hown⟩ := hV w c hc
    simp only [plug, hv, transport, footAll_mapNames] at hg
    exact Or.inr ⟨w, by simp [holeNames], hown g hg⟩
  | done hc =>
    intro htr g hg
    rw [plug_complete hc, footAll_noBounds hc] at hg
    exact Or.inl (htr g hg)
  | pair _ _ iha ihb =>
    intro htr g hg
    simp only [plug, footAll, List.mem_append] at hg
    rcases hg with hg | hg
    · rcases iha (fun e he => htr e (by simp [footAll, he])) g hg with h | ⟨w, hw, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, by simp [holeNames, hw], h⟩
    · rcases ihb (fun e he => htr e (by simp [footAll, he])) g hg with h | ⟨w, hw, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, by simp [holeNames, hw], h⟩
  | letbox _ hu ih =>
    intro htr g hg
    simp only [plug, plug_complete hu, footAll, List.mem_append] at hg
    rcases hg with hg | hg
    · rcases ih (fun e he => htr e (by simp [footAll, he])) g hg with h | ⟨w, hw, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, by simp [holeNames, hw], h⟩
    · rw [footAll_noBounds hu] at hg; exact Or.inl (htr g (by simp [footAll, hg]))
  | app _ _ ihf iha =>
    intro htr g hg
    simp only [plug, footAll, List.mem_append] at hg
    rcases hg with hg | hg
    · rcases ihf (fun e he => htr e (by simp [footAll, he])) g hg with h | ⟨w, hw, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, by simp [holeNames, hw], h⟩
    · rcases iha (fun e he => htr e (by simp [footAll, he])) g hg with h | ⟨w, hw, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, by simp [holeNames, hw], h⟩
  | beta hs _ ih =>
    intro htr g hg
    simp only [plug, plug_complete hs, footAll, List.mem_append] at hg
    rcases hg with hg | hg
    · rw [footAll_noBounds hs] at hg; exact Or.inl (htr g (by simp [footAll, hg]))
    · rcases ih (fun e he => htr e (by simp [footAll, he])) g hg with h | ⟨w, hw, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, by simp [holeNames, hw], h⟩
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

end Hopfkin
