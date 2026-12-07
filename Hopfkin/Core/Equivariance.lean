-- Evaluation is equivariant under adding a duplication site to every instance name
-- (algebra doing work: sites commute because instance names are sets, `Finset.insert_comm`).
import Hopfkin.Core.Idem
import Hopfkin.Core.InstancesLemmas

namespace Hopfkin

theorem tag_tag (p q : Site) (w : Tm) : tag p (tag q w) = tag q (tag p w) := by
  induction w <;> simp_all [tag, Inst.add, Finset.insert_comm]

theorem tag_tagC (p : Site) (c : List Site) : ∀ w, tag p (tagC c w) = tagC c (tag p w) := by
  induction c with
  | nil => intro w; rfl
  | cons q c ih =>
    intro w
    show tag p (tagC c (tag q w)) = tagC c (tag q (tag p w))
    rw [ih, tag_tag]

theorem tag_substG (p : Site) {x : Nat} {st : Nat → List Site} {w : Tm} :
    ∀ (s : Tm) (k : Nat), tag p (substG x st w k s) = substG x st (tag p w) k (tag p s) := by
  intro s
  induction s with
  | var y => intro k; by_cases h : x = y <;> simp [substG, tag, h, tag_tagC]
  | letbox c y t u iht ihu =>
    intro k; by_cases h : x = y
    · subst h; simp [substG, tag, iht]
    · simp [substG, tag, h, iht, ihu, occ_tag]
  | rep c n y t ih => intro k; by_cases h : x = y <;> simp [substG, tag, h, ih]
  | lam y t ih => intro k; by_cases h : x = y <;> simp [substG, tag, h, ih]
  | beta y s a ihs iha =>
    intro k; by_cases h : x = y
    · subst h; simp [substG, tag, iha]
    · simp [substG, tag, h, ihs, iha, occ_tag]
  | _ => intro k; simp_all [substG, tag, occ_tag]

theorem unbox_tag (p : Site) (r : Tm) : unbox (tag p r) = (unbox r).map (tag p) := by
  cases r <;> rfl

theorem unlam_tag (p : Site) (r : Tm) :
    unlam (tag p r) = (unlam r).map (fun q => (q.1, tag p q.2)) := by
  cases r <;> rfl

theorem isIndet_tag (p : Site) (r : Tm) : isIndet (tag p r) = isIndet r := by
  cases r <;> rfl

theorem pend_tag (E : EffCtx) (p : Site) (t : Tm) : pend E (tag p t) = pend E t := by
  induction t <;> simp_all [pend, tag, footAll, footAll_tag]

theorem tag_tuple (p : Site) : ∀ ts : List Tm, tag p (tuple ts) = tuple (ts.map (tag p))
  | [] => rfl
  | t :: ts => by simp [tuple, tag, tag_tuple p ts]

theorem tag_copies (p : Site) (b k x : Nat) (t : Tm) :
    tag p (tuple (repCopies b k x t)) = tuple (repCopies b k x (tag p t)) := by
  rw [tag_tuple]
  simp only [repCopies, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, tag_tag p (b, i), tag_substG]
  rfl

/-- **Equivariance.** Adding a site to every instance name commutes with evaluation. -/
theorem eval_tag (E : EffCtx) (p : Site) : ∀ (n : Nat) {t r : Tm} {l : List Nat},
    eval E n t = some (r, l) → eval E n (tag p t) = some (tag p r, l)
  | 0, _, _, _, h => by simp [eval, evalG] at h
  | n + 1, t, r, l, h => by
    cases t with
    | var x => simp [eval, evalG] at h
    | pair a c =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        split at h
        · cases h
        · next rb lb hb =>
          have ha' := eval_tag E p n ha
          have hb' := eval_tag E p n hb
          split at h
          · next hm =>
            cases h; simp only [tag, eval, evalG, ha', hb', pend_tag, hm, ↓reduceIte]
          · next hm =>
            cases h; simp only [tag, eval, evalG, ha', hb', pend_tag, hm]; rfl
    | letbox b x t s =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have ht' := eval_tag E p n ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h
            have hs' := eval_tag E p n hs
            rw [tag_substG] at hs'
            simp only [tag, eval, evalG, ht', unbox] at hs' ⊢
            simp only [hs']
          · cases h
        · next hw =>
          split at h
          · next hi =>
            split at h
            · next he =>
              split at h
              · next v l₂ hs =>
                cases h
                have hs' := eval_tag E p n hs
                rw [tag_substG] at hs'
                simp only [tag, eval, evalG, ht', unbox_tag, hw, isIndet_tag, hi, footAll_tag, he,
                  Option.map_none, ↓reduceIte] at hs' ⊢
                simp only [hs']
              · cases h
            · next he =>
              cases h
              simp only [tag, eval, evalG, ht', unbox_tag, hw, isIndet_tag, hi, footAll_tag, he,
                Option.map_none, Bool.false_eq_true, ↓reduceIte]
          · cases h
    | app f a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next rf lf hf =>
        have hf' := eval_tag E p n hf
        split at h
        · cases h
        · next ra la ha =>
          have ha' := eval_tag E p n ha
          split at h
          · next hm =>
            split at h
            · next x s hl =>
              rw [unlam_eq_some] at hl; subst hl
              have hm' : mayRunAhead E (pend E (Tm.lam x (tag p s))) la = true := by
                simpa [pend] using hm
              split at h
              · next he =>
                split at h
                · cases h
                · next v lb hs =>
                  cases h
                  have hs' := eval_tag E p n hs
                  rw [tag_substG] at hs'
                  simp only [tag, eval, evalG, hf', ha', pend_tag, hm', unlam, he, ↓reduceIte]
                    at hs' ⊢
                  simp only [hs']
              · next he =>
                cases h
                simp only [tag, eval, evalG, hf', ha', pend_tag, hm', unlam, he, Bool.false_eq_true,
                  ↓reduceIte]
            · next hl =>
              split at h
              · next hi =>
                cases h
                simp only [tag, eval, evalG, hf', ha', pend_tag, hm, unlam_tag, hl, isIndet_tag, hi,
                  Option.map_none, ↓reduceIte]
              · cases h
          · next hm =>
            cases h; simp only [tag, eval, evalG, hf', ha', pend_tag, hm]; rfl
    | beta x s a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have ha' := eval_tag E p n ha
        split at h
        · next he =>
          split at h
          · cases h
          · next v lb hs =>
            cases h
            have hs' := eval_tag E p n hs
            rw [tag_substG] at hs'
            simp only [tag, eval, evalG, ha', pend_tag, he, ↓reduceIte] at hs' ⊢
            simp only [hs']
        · next he => cases h; simp only [tag, eval, evalG, ha', pend_tag, he]; rfl
    | opn t =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have ht' := eval_tag E p n ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l' hv =>
            cases h
            have hv' := eval_tag E p n hv
            simp only [tag, eval, evalG, ht', unbox] at hv' ⊢
            simp only [hv']
          · cases h
        · next hw =>
          split at h
          · next hi =>
            cases h
            simp only [tag, eval, evalG, ht', unbox_tag, hw, isIndet_tag, hi, Option.map_none,
              ↓reduceIte]
          · cases h
    | ite c t s =>
      simp only [eval, evalG] at h
      cases c <;> simp only [tag, eval, evalG, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
        exact eval_tag E p n h
    | eff k t =>
      simp only [eval, evalG] at h
      split at h
      · next v l' hv => cases h; simp only [tag, eval, evalG, eval_tag E p n hv]
      · cases h
    | rep b k x t =>
      simp only [eval, evalG] at h
      have := eval_tag E p n h
      rw [tag_copies] at this
      simp only [tag, eval, evalG]; exact this
    | const k => simp only [eval, evalG] at h; cases h; rfl
    | box t => simp only [eval, evalG] at h; cases h; rfl
    | lam x t => simp only [eval, evalG] at h; cases h; rfl
    | hole u i => simp only [eval, evalG] at h; cases h; rfl
    | fam u i => simp only [eval, evalG] at h; cases h; rfl

theorem eval_tagC (E : EffCtx) (c : List Site) : ∀ {n : Nat} {t r : Tm} {l : List Nat},
    eval E n t = some (r, l) → eval E n (tagC c t) = some (tagC c r, l) := by
  induction c with
  | nil => intro n t r l h; exact h
  | cons p c ih => intro n t r l h; exact ih (eval_tag E p n h)

end Hopfkin
