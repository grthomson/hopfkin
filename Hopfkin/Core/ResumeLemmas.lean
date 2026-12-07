-- Infrastructure for Thm 2a: complete programs, and fill commuting with substitution.
import Hopfkin.Core.Fill
import Hopfkin.Core.Trace

namespace Hopfkin

/-! ## Definitions -/

/-- no holes and no family placeholders -/
def Complete : Tm → Prop
  | .hole _ _       => False
  | .fam _ _        => False
  | .pair a b       => Complete a ∧ Complete b
  | .box t          => Complete t
  | .letbox _ _ t u => Complete t ∧ Complete u
  | .ite _ t u      => Complete t ∧ Complete u
  | .eff _ t        => Complete t
  | .rep _ _ _ t    => Complete t
  | .lam _ t        => Complete t
  | .app f a        => Complete f ∧ Complete a
  | .beta _ s a     => Complete s ∧ Complete a
  | .opn t          => Complete t
  | _               => True

/-- the only holes are named `u`; no family placeholders -/
def OnlyHole (u : Nat) : Tm → Prop
  | .hole w _       => w = u
  | .fam _ _        => False
  | .pair a b       => OnlyHole u a ∧ OnlyHole u b
  | .box t          => OnlyHole u t
  | .letbox _ _ t s => OnlyHole u t ∧ OnlyHole u s
  | .ite _ t s      => OnlyHole u t ∧ OnlyHole u s
  | .eff _ t        => OnlyHole u t
  | .rep _ _ _ t    => OnlyHole u t
  | .lam _ t        => OnlyHole u t
  | .app f a        => OnlyHole u f ∧ OnlyHole u a
  | .beta _ s a     => OnlyHole u s ∧ OnlyHole u a
  | .opn t          => OnlyHole u t
  | _               => True

/-- completed values -/
def Done : Tm → Prop
  | .const _  => True
  | .pair a b => Done a ∧ Done b
  | .box _    => True
  | .lam _ _  => True
  | _         => False

/-! ## Complete programs never block or get stuck -/

theorem pend_done (E : EffCtx) {v : Tm} (h : Done v) : pend E v = [] := by
  induction v <;> simp_all [Done, pend]

theorem isIndet_done {v : Tm} (h : Done v) : isIndet v = false := by
  cases v <;> simp_all [Done, isIndet]

theorem mayRunAhead_nil (E : EffCtx) (l : List Nat) : mayRunAhead E [] l = true := by
  simp [mayRunAhead]

theorem complete_tag {w : Tm} (h : Complete w) (p : Site) : Complete (tag p w) := by
  induction w <;> simp_all [Complete, tag]

theorem complete_tagC (c : List Site) : ∀ {w}, Complete w → Complete (tagC c w) := by
  induction c with
  | nil => intro w h; exact h
  | cons p c ih => intro w h; exact ih (complete_tag h p)

theorem complete_subst {x : Nat} {st : Nat → List Site} {w : Tm} (hw : Complete w) :
    ∀ {s : Tm} (k : Nat), Complete s → Complete (substG x st w k s) := by
  intro s
  induction s with
  | var y => intro k _; simp only [substG]; split
             · exact complete_tagC _ hw
             · trivial
  | _ => simp_all [substG, Complete] <;> (intros; split <;> simp_all)

theorem complete_tuple : ∀ {ts : List Tm}, (∀ t ∈ ts, Complete t) → Complete (tuple ts)
  | [], _ => trivial
  | t :: ts, h => ⟨h t (by simp), complete_tuple fun s hs => h s (by simp [hs])⟩

theorem complete_copies {b k x : Nat} {t : Tm} (h : Complete t) :
    Complete (tuple (repCopies b k x t)) := by
  apply complete_tuple
  intro c hc
  simp only [repCopies, List.mem_map] at hc
  obtain ⟨i, _, rfl⟩ := hc
  exact complete_tag (complete_subst (w := .const i) trivial 0 h) _

/-- **Complete programs evaluate to completed values** (never blocked, never stuck). -/
theorem eval_done (E : EffCtx) : ∀ (n : Nat) {t v : Tm} {l : List Nat},
    Complete t → eval E n t = some (v, l) → Done v ∧ Complete v
  | 0, _, _, _, _, h => by simp [eval, evalG] at h
  | n + 1, t, v, l, hc, h => by
    cases t with
    | pair a c =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := eval_done E n hc.1 ha
        split at h
        · cases h
        · next rb lb hb =>
          have ihb := eval_done E n hc.2 hb
          rw [pend_done E iha.1, mayRunAhead_nil] at h
          cases h; exact ⟨⟨iha.1, ihb.1⟩, iha.2, ihb.2⟩
    | letbox b x t s =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := eval_done E n hc.1 ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v' l₂ hs => cases h; exact eval_done E n (complete_subst (w := w) iht.2 0 hc.2) hs
          · cases h
        · rw [isIndet_done iht.1] at h; cases h
    | app f a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next rf lf hf =>
        have ihf := eval_done E n hc.1 hf
        split at h
        · cases h
        · next ra la ha =>
          have iha := eval_done E n hc.2 ha
          rw [pend_done E ihf.1, mayRunAhead_nil] at h
          simp only [↓reduceIte] at h
          split at h
          · next x s hl =>
            rw [unlam_eq_some] at hl; subst hl
            rw [pend_done E iha.1] at h
            simp only [List.isEmpty_nil, ↓reduceIte] at h
            split at h
            · cases h
            · next v' lb hb =>
              cases h; exact eval_done E n (complete_subst (w := ra) (s := s) iha.2 0 ihf.2) hb
          · rw [isIndet_done ihf.1] at h; cases h
    | beta x s a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := eval_done E n hc.2 ha
        rw [pend_done E iha.1] at h
        simp only [List.isEmpty_nil, ↓reduceIte] at h
        split at h
        · cases h
        · next v' lb hb =>
          cases h; exact eval_done E n (complete_subst iha.2 0 hc.1) hb
    | opn t =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := eval_done E n (t := t) hc ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v' l₂ hs => cases h; exact eval_done E n (t := w) iht.2 hs
          · cases h
        · rw [isIndet_done iht.1] at h; cases h
    | ite c t s => cases c <;> exact eval_done E n (by simp_all [Complete]) h
    | eff e t =>
      simp only [eval, evalG] at h; split at h
      · next v' l' ht => cases h; exact eval_done E n (t := t) hc ht
      · cases h
    | rep b k x t => exact eval_done E n (t := tuple (repCopies b k x t)) (complete_copies hc) h
    | hole _ _ => exact hc.elim
    | fam _ _ => exact hc.elim
    | var _ => simp [eval, evalG] at h
    | const k => simp [eval, evalG] at h; rw [← h.1]; exact ⟨trivial, trivial⟩
    | box t => simp [eval, evalG] at h; rw [← h.1]; exact ⟨trivial, hc⟩
    | lam x t => simp [eval, evalG] at h; rw [← h.1]; exact ⟨trivial, hc⟩

/-! ## Fill commutes with substitution and tagging (closed, hole-free filler) -/

section Filler
variable {u : Nat} {d : Tm} (hd : Complete d) (hdc : Closed d)

omit hdc in
include hd in
theorem mapNames_complete (f : Inst → Inst) : mapNames f d = d := by
  induction d <;> simp_all [Complete, mapNames]

omit hdc in
include hd in
theorem tag_complete (p : Site) : tag p d = d := by
  induction d <;> simp_all [Complete, tag]

omit hdc in
include hd in
theorem fill_tag (p : Site) (w : Tm) :
    fillUniform u d (tag p w) = tag p (fillUniform u d w) := by
  induction w with
  | hole w i =>
    by_cases h : w = u <;> simp [fillUniform, tag, h, transport, mapNames_complete hd,
      tag_complete hd]
  | _ => simp_all [fillUniform, tag]

omit hdc in
include hd in
theorem fill_tagC (c : List Site) : ∀ w,
    fillUniform u d (tagC c w) = tagC c (fillUniform u d w) := by
  induction c with
  | nil => intro w; rfl
  | cons p c ih => intro w; simp only [tagC, List.foldl_cons] at *; rw [ih, fill_tag hd]

theorem substG_occ_zero {x : Nat} {st : Nat → List Site} {w : Tm} :
    ∀ {s : Tm} (k : Nat), occ x s = 0 → substG x st w k s = s := by
  intro s
  induction s with
  | var y => intro k h; by_cases hxy : x = y <;> simp_all [occ, substG]
  | letbox c y t s iht ihs =>
    intro k h; simp only [occ, Nat.add_eq_zero_iff] at h
    by_cases hxy : x = y <;> simp_all [substG]
  | beta y s a ihs iha =>
    intro k h; simp only [occ, Nat.add_eq_zero_iff] at h
    by_cases hxy : x = y <;> simp_all [substG]
  | rep c n y t ih => intro k h; by_cases hxy : x = y <;> simp_all [occ, substG]
  | lam y t ih => intro k h; by_cases hxy : x = y <;> simp_all [occ, substG]
  | _ => intro k h; simp_all [occ, substG, Nat.add_eq_zero_iff]

theorem occ_mapNames (f : Inst → Inst) (x : Nat) (t : Tm) : occ x (mapNames f t) = occ x t := by
  induction t <;> simp_all [occ, mapNames]

omit hd in
include hdc in
theorem occ_fill (x : Nat) (s : Tm) : occ x (fillUniform u d s) = occ x s := by
  induction s with
  | hole w i =>
    by_cases h : w = u
    · simp [fillUniform, h, transport, occ_mapNames, hdc x, occ]
    · simp [fillUniform, h]
  | _ => simp_all [fillUniform, occ]

include hd hdc in
theorem fill_substG {x : Nat} {st : Nat → List Site} (w : Tm) : ∀ (s : Tm) (k : Nat),
    fillUniform u d (substG x st w k s) =
      substG x st (fillUniform u d w) k (fillUniform u d s) := by
  intro s
  induction s with
  | var y => intro k; by_cases h : x = y <;> simp [substG, fillUniform, h, fill_tagC hd]
  | hole w' i =>
    intro k
    by_cases h : w' = u
    · simp [substG, fillUniform, h, transport, mapNames_complete hd, substG_occ_zero k (hdc x)]
    · simp [substG, fillUniform, h]
  | letbox c y t s iht ihs =>
    intro k; by_cases h : x = y
    · subst h; simp [substG, fillUniform, iht, occ_fill hdc]
    · simp [substG, fillUniform, h, iht, ihs, occ_fill hdc]
  | beta y s a ihs iha =>
    intro k; by_cases h : x = y
    · subst h; simp [substG, fillUniform, iha, occ_fill hdc]
    · simp [substG, fillUniform, h, ihs, iha, occ_fill hdc]
  | rep c n y t ih => intro k; by_cases h : x = y <;> simp [substG, fillUniform, h, ih]
  | lam y t ih => intro k; by_cases h : x = y <;> simp [substG, fillUniform, h, ih]
  | _ => simp_all [substG, fillUniform, occ_fill hdc]

theorem fill_tuple (ts : List Tm) :
    fillUniform u d (tuple ts) = tuple (ts.map (fillUniform u d)) := by
  induction ts <;> simp_all [tuple, fillUniform]

include hd hdc in
theorem fill_copies (b k x : Nat) (t : Tm) :
    fillUniform u d (tuple (repCopies b k x t)) = tuple (repCopies b k x (fillUniform u d t)) := by
  rw [fill_tuple]
  simp [repCopies, Function.comp_def, fill_tag hd, fill_substG hd hdc, fillUniform]

omit hdc in
include hd in
theorem complete_fill {t : Tm} (ht : OnlyHole u t) : Complete (fillUniform u d t) := by
  have hm : ∀ f, Complete (mapNames f d) := fun f => by rw [mapNames_complete hd]; exact hd
  induction t <;> simp_all [OnlyHole, Complete, fillUniform, transport]

end Filler

/-! ## `OnlyHole` is preserved by evaluation -/

theorem onlyHole_tag {u : Nat} {w : Tm} (h : OnlyHole u w) (p : Site) : OnlyHole u (tag p w) := by
  induction w <;> simp_all [OnlyHole, tag]

theorem onlyHole_tagC {u : Nat} (c : List Site) : ∀ {w}, OnlyHole u w → OnlyHole u (tagC c w) := by
  induction c with
  | nil => intro w h; exact h
  | cons p c ih => intro w h; exact ih (onlyHole_tag h p)

theorem onlyHole_subst {u x : Nat} {st : Nat → List Site} {w : Tm} (hw : OnlyHole u w) :
    ∀ {s : Tm} (k : Nat), OnlyHole u s → OnlyHole u (substG x st w k s) := by
  intro s
  induction s with
  | var y => intro k _; simp only [substG]; split
             · exact onlyHole_tagC _ hw
             · trivial
  | _ => simp_all [substG, OnlyHole] <;> (intros; split <;> simp_all)

theorem onlyHole_tuple {u : Nat} : ∀ {ts : List Tm}, (∀ t ∈ ts, OnlyHole u t) →
    OnlyHole u (tuple ts)
  | [], _ => trivial
  | t :: ts, h => ⟨h t (by simp), onlyHole_tuple fun s hs => h s (by simp [hs])⟩

theorem onlyHole_copies {u b k x : Nat} {t : Tm} (h : OnlyHole u t) :
    OnlyHole u (tuple (repCopies b k x t)) := by
  apply onlyHole_tuple
  intro c hc
  simp only [repCopies, List.mem_map] at hc
  obtain ⟨i, _, rfl⟩ := hc
  exact onlyHole_tag (onlyHole_subst (w := .const i) trivial 0 h) _

theorem eval_onlyHole (E : EffCtx) (u : Nat) : ∀ (n : Nat) {t r : Tm} {l : List Nat},
    OnlyHole u t → eval E n t = some (r, l) → OnlyHole u r
  | 0, _, _, _, _, h => by simp [eval, evalG] at h
  | n + 1, t, r, l, ho, h => by
    cases t with
    | pair a c =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        split at h
        · cases h
        · next rb lb hb =>
          have iha := eval_onlyHole E u n ho.1 ha
          split at h
          · cases h; exact ⟨iha, eval_onlyHole E u n ho.2 hb⟩
          · cases h; exact ⟨iha, ho.2⟩
    | letbox b x t s =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := eval_onlyHole E u n ho.1 ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs => cases h; exact eval_onlyHole E u n (onlyHole_subst (w := w) iht 0 ho.2) hs
          · cases h
        · split at h
          · split at h
            · split at h
              · next v l₂ hs =>
                cases h
                exact eval_onlyHole E u n (onlyHole_subst (w := .opn r') iht 0 ho.2) hs
              · cases h
            · cases h; exact ⟨iht, ho.2⟩
          · cases h
    | app f a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next rf lf hf =>
        have ihf := eval_onlyHole E u n ho.1 hf
        split at h
        · cases h
        · next ra la ha =>
          have iha := eval_onlyHole E u n ho.2 ha
          split at h
          · split at h
            · next x s hl =>
              rw [unlam_eq_some] at hl; subst hl
              split at h
              · split at h
                · cases h
                · next v lb hb =>
                  cases h; exact eval_onlyHole E u n (onlyHole_subst (w := ra) (s := s) iha 0 ihf) hb
              · cases h; exact ⟨ihf, iha⟩
            · split at h
              · cases h; exact ⟨ihf, iha⟩
              · cases h
          · cases h; exact ⟨ihf, ho.2⟩
    | beta x s a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := eval_onlyHole E u n ho.2 ha
        split at h
        · split at h
          · cases h
          · next v lb hb =>
            cases h; exact eval_onlyHole E u n (onlyHole_subst iha 0 ho.1) hb
        · cases h; exact ⟨ho.1, iha⟩
    | opn t =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := eval_onlyHole E u n (t := t) ho ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs => cases h; exact eval_onlyHole E u n (t := w) iht hs
          · cases h
        · split at h
          · cases h; exact iht
          · cases h
    | ite c t s => cases c <;> exact eval_onlyHole E u n (by simp_all [OnlyHole]) h
    | eff e t =>
      simp only [eval, evalG] at h; split at h
      · next v l' ht => cases h; exact eval_onlyHole E u n (t := t) ho ht
      · cases h
    | rep b k x t => exact eval_onlyHole E u n (t := tuple (repCopies b k x t)) (onlyHole_copies ho) h
    | _ => simp [eval, evalG] at h <;> (try rw [← h.1]) <;> exact ho

end Hopfkin
