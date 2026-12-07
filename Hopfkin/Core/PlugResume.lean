-- Thm 2a generalised to parallel fills (`plug G`): infrastructure.
import Hopfkin.Core.Plug
import Hopfkin.Core.ResumeThm

namespace Hopfkin

/-! ## Definitions -/

/-- every hole's name satisfies `p`; no family placeholders -/
def HolesOK (p : Nat → Prop) : Tm → Prop
  | .hole w _       => p w
  | .fam _ _        => False
  | .pair a b       => HolesOK p a ∧ HolesOK p b
  | .box t          => HolesOK p t
  | .letbox _ _ t s => HolesOK p t ∧ HolesOK p s
  | .ite _ t s      => HolesOK p t ∧ HolesOK p s
  | .eff _ t        => HolesOK p t
  | .rep _ _ _ t    => HolesOK p t
  | .lam _ t        => HolesOK p t
  | .app f a        => HolesOK p f ∧ HolesOK p a
  | .beta _ s a     => HolesOK p s ∧ HolesOK p a
  | .opn t          => HolesOK p t
  | _               => True

/-- some hole's name satisfies `p` -/
def HasHoleP (p : Nat → Prop) : Tm → Prop
  | .hole w _       => p w
  | .pair a b       => HasHoleP p a ∨ HasHoleP p b
  | .box t          => HasHoleP p t
  | .letbox _ _ t s => HasHoleP p t ∨ HasHoleP p s
  | .ite _ t s      => HasHoleP p t ∨ HasHoleP p s
  | .eff _ t        => HasHoleP p t
  | .rep _ _ _ t    => HasHoleP p t
  | .lam _ t        => HasHoleP p t
  | .app f a        => HasHoleP p f ∨ HasHoleP p a
  | .beta _ s a     => HasHoleP p s ∨ HasHoleP p a
  | .opn t          => HasHoleP p t
  | _               => False

/-- `G` fills hole `w` -/
def Covers (G : Nat → Option Tm) (w : Nat) : Prop := ∃ d, G w = some d

/-- A good (effectful, hole-free) filling: every filled hole has a nonempty effect bound and
receives a closed, hole-free filler that respects it. -/
def GoodFill (E : EffCtx) (G : Nat → Option Tm) : Prop :=
  ∀ w d, G w = some d →
    Complete d ∧ Closed d ∧ (∀ e ∈ footAll E d, e ∈ E.bound w) ∧ E.bound w ≠ []

/-! ## Hole predicates are preserved -/

theorem holesOK_mono {p q : Nat → Prop} (hpq : ∀ w, p w → q w) {t : Tm} (h : HolesOK p t) :
    HolesOK q t := by
  induction t <;> simp_all [HolesOK]

theorem holesOK_tag {p : Nat → Prop} {w : Tm} (h : HolesOK p w) (s : Site) : HolesOK p (tag s w) := by
  induction w <;> simp_all [HolesOK, tag]

theorem holesOK_tagC {p : Nat → Prop} (c : List Site) : ∀ {w}, HolesOK p w → HolesOK p (tagC c w) := by
  induction c with
  | nil => intro w h; exact h
  | cons s c ih => intro w h; exact ih (holesOK_tag h s)

theorem holesOK_subst {p : Nat → Prop} {x : Nat} {st : Nat → List Site} {w : Tm}
    (hw : HolesOK p w) : ∀ {s : Tm} (k : Nat), HolesOK p s → HolesOK p (substG x st w k s) := by
  intro s
  induction s with
  | var y => intro k _; simp only [substG]; split
             · exact holesOK_tagC _ hw
             · trivial
  | _ => simp_all [substG, HolesOK] <;> (intros; split <;> simp_all)

theorem holesOK_tuple {p : Nat → Prop} : ∀ {ts : List Tm}, (∀ t ∈ ts, HolesOK p t) →
    HolesOK p (tuple ts)
  | [], _ => trivial
  | t :: ts, h => ⟨h t (by simp), holesOK_tuple fun s hs => h s (by simp [hs])⟩

theorem holesOK_copies {p : Nat → Prop} {b k x : Nat} {t : Tm} (h : HolesOK p t) :
    HolesOK p (tuple (repCopies b k x t)) := by
  apply holesOK_tuple
  intro c hc
  simp only [repCopies, List.mem_map] at hc
  obtain ⟨i, _, rfl⟩ := hc
  exact holesOK_tag (holesOK_subst (w := .const i) trivial 0 h) _

theorem eval_holesOK (E : EffCtx) {p : Nat → Prop} : ∀ (n : Nat) {t r : Tm} {l : List Nat},
    HolesOK p t → eval E n t = some (r, l) → HolesOK p r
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
          have iha := eval_holesOK E n ho.1 ha
          split at h
          · cases h; exact ⟨iha, eval_holesOK E n ho.2 hb⟩
          · cases h; exact ⟨iha, ho.2⟩
    | letbox b x t s =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := eval_holesOK E n ho.1 ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs => cases h; exact eval_holesOK E n (holesOK_subst (w := w) iht 0 ho.2) hs
          · cases h
        · split at h
          · split at h
            · split at h
              · next v l₂ hs =>
                cases h
                exact eval_holesOK E n (holesOK_subst (w := .opn r') iht 0 ho.2) hs
              · cases h
            · cases h; exact ⟨iht, ho.2⟩
          · cases h
    | app f a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next rf lf hf =>
        have ihf := eval_holesOK E n ho.1 hf
        split at h
        · cases h
        · next ra la ha =>
          have iha := eval_holesOK E n ho.2 ha
          split at h
          · split at h
            · next x s hl =>
              rw [unlam_eq_some] at hl; subst hl
              split at h
              · split at h
                · cases h
                · next v lb hb =>
                  cases h; exact eval_holesOK E n (holesOK_subst (w := ra) (s := s) iha 0 ihf) hb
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
        have iha := eval_holesOK E n ho.2 ha
        split at h
        · split at h
          · cases h
          · next v lb hb => cases h; exact eval_holesOK E n (holesOK_subst iha 0 ho.1) hb
        · cases h; exact ⟨ho.1, iha⟩
    | opn t =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := eval_holesOK E n (t := t) ho ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs => cases h; exact eval_holesOK E n (t := w) iht hs
          · cases h
        · split at h
          · cases h; exact iht
          · cases h
    | ite c t s => cases c <;> exact eval_holesOK E n (by simp_all [HolesOK]) h
    | eff e t =>
      simp only [eval, evalG] at h; split at h
      · next v l' ht => cases h; exact eval_holesOK E n (t := t) ho ht
      · cases h
    | rep b k x t => exact eval_holesOK E n (t := tuple (repCopies b k x t)) (holesOK_copies ho) h
    | _ => simp [eval, evalG] at h <;> (try rw [← h.1]) <;> exact ho

/-! ## Parallel fill with closed, hole-free fillers -/

section Fillers
variable {G : Nat → Option Tm} (hGc : ∀ w d, G w = some d → Complete d)
  (hGcl : ∀ w d, G w = some d → Closed d)

include hGc in
theorem complete_plug {t : Tm} (ht : HolesOK (Covers G) t) : Complete (plug G t) := by
  induction t with
  | hole w i =>
    obtain ⟨d, hd⟩ := ht
    simp only [plug, hd, transport, mapNames_complete (hGc w d hd)]; exact hGc w d hd
  | _ => simp_all [HolesOK, Complete, plug]

include hGc in
theorem plug_tag (s : Site) (w : Tm) : plug G (tag s w) = tag s (plug G w) := by
  induction w with
  | hole w i =>
    rcases h : G w with _ | d
    · simp [plug, tag, h]
    · simp [plug, tag, h, transport, mapNames_complete (hGc w d h), tag_complete (hGc w d h)]
  | _ => simp_all [plug, tag]

include hGc in
theorem plug_tagC (c : List Site) : ∀ w, plug G (tagC c w) = tagC c (plug G w) := by
  induction c with
  | nil => intro w; rfl
  | cons s c ih => intro w; simp only [tagC, List.foldl_cons] at *; rw [ih, plug_tag hGc]

include hGcl in
theorem occ_plug (x : Nat) (s : Tm) : occ x (plug G s) = occ x s := by
  induction s with
  | hole w i =>
    rcases h : G w with _ | d
    · simp [plug, h]
    · simp [plug, h, transport, occ_mapNames, hGcl w d h x, occ]
  | _ => simp_all [plug, occ]

include hGc hGcl in
theorem plug_substG {x : Nat} {st : Nat → List Site} (w : Tm) : ∀ (s : Tm) (k : Nat),
    plug G (substG x st w k s) = substG x st (plug G w) k (plug G s) := by
  intro s
  induction s with
  | var y => intro k; by_cases h : x = y <;> simp [substG, plug, h, plug_tagC hGc]
  | hole w' i =>
    intro k
    rcases h : G w' with _ | d
    · simp [substG, plug, h]
    · simp [substG, plug, h, transport, mapNames_complete (hGc w' d h),
        substG_occ_zero k (hGcl w' d h x)]
  | letbox c y t s iht ihs =>
    intro k; by_cases h : x = y
    · subst h; simp [substG, plug, iht]
    · simp [substG, plug, h, iht, ihs, occ_plug hGcl]
  | beta y s a ihs iha =>
    intro k; by_cases h : x = y
    · subst h; simp [substG, plug, iha]
    · simp [substG, plug, h, ihs, iha, occ_plug hGcl]
  | rep c n y t ih => intro k; by_cases h : x = y <;> simp [substG, plug, h, ih]
  | lam y t ih => intro k; by_cases h : x = y <;> simp [substG, plug, h, ih]
  | _ => simp_all [substG, plug, occ_plug hGcl]

omit hGc hGcl in
theorem plug_tuple (ts : List Tm) : plug G (tuple ts) = tuple (ts.map (plug G)) := by
  induction ts <;> simp_all [tuple, plug]

include hGc hGcl in
theorem plug_copies (b k x : Nat) (t : Tm) :
    plug G (tuple (repCopies b k x t)) = tuple (repCopies b k x (plug G t)) := by
  rw [plug_tuple]
  simp [repCopies, Function.comp_def, plug_tag hGc, plug_substG hGc hGcl, plug]

end Fillers

theorem done_plug {G : Nat → Option Tm} {v : Tm} (h : Done v) : Done (plug G v) := by
  induction v <;> simp_all [Done, plug]

/-! ## Respecting the bounds: filling never enlarges the footprint -/

section Respect
variable {E : EffCtx} {G : Nat → Option Tm} (hGc : ∀ w d, G w = some d → Complete d)
  (hGb : ∀ w d, G w = some d → ∀ e ∈ footAll E d, e ∈ E.bound w)
include hGc hGb

theorem footAll_plug (t : Tm) : ∀ e ∈ footAll E (plug G t), e ∈ footAll E t := by
  induction t with
  | hole w i =>
    intro e he
    rcases h : G w with _ | d
    · simpa [plug, h] using he
    · simp [plug, h, transport, mapNames_complete (hGc w d h)] at he
      simpa [footAll] using hGb w d h e he
  | pair a b iha ihb => simpa [plug, footAll] using mem_append_imp iha ihb
  | letbox c x a b iha ihb => simpa [plug, footAll] using mem_append_imp iha ihb
  | ite c a b iha ihb => simpa [plug, footAll] using mem_append_imp iha ihb
  | app a b iha ihb => simpa [plug, footAll] using mem_append_imp iha ihb
  | beta x a b iha ihb => simpa [plug, footAll] using mem_append_imp iha ihb
  | box t ih => simpa [plug, footAll] using ih
  | rep b k x t ih => simpa [plug, footAll] using ih
  | lam x t ih => simpa [plug, footAll] using ih
  | opn t ih => simpa [plug, footAll] using ih
  | eff k t ih =>
    intro e he; simp only [plug, footAll, List.mem_cons] at he ⊢; exact he.imp id (ih e)
  | _ => simp [plug, footAll]

theorem pend_plug (t : Tm) : ∀ e ∈ pend E (plug G t), e ∈ pend E t := by
  induction t with
  | hole w i =>
    intro e he
    rcases h : G w with _ | d
    · simpa [plug, h] using he
    · simp [plug, h, transport, mapNames_complete (hGc w d h)] at he
      simpa [pend, footAll] using hGb w d h e (pend_sub_footAll E d e he)
  | pair a b iha ihb =>
    intro e he; simp only [plug, pend, List.mem_append] at he ⊢
    exact he.imp (iha e) (ihb e)
  | box t _ => simp [plug, pend]
  | lam x t _ => simp [plug, pend]
  | const _ => simp [plug, pend]
  | var _ => simp [plug, pend]
  | _ => intro e he; simpa [pend] using footAll_plug hGc hGb _ e (by simpa [pend] using he)

end Respect

/-! ## Residuals contain a hole -/

theorem hasHoleP_foot (E : EffCtx) {p : Nat → Prop} (hp : ∀ w, p w → E.bound w ≠ []) :
    ∀ (t : Tm), HasHoleP p t → footAll E t ≠ [] := by
  intro t
  induction t with
  | hole w i => intro h; simpa [footAll] using hp w h
  | pair a b iha ihb =>
    intro h; simp only [HasHoleP] at h; simp only [footAll, ne_eq, List.append_eq_nil_iff]
    rcases h with h | h
    · exact fun hh => iha h hh.1
    · exact fun hh => ihb h hh.2
  | letbox c x a b iha ihb =>
    intro h; simp only [HasHoleP] at h; simp only [footAll, ne_eq, List.append_eq_nil_iff]
    rcases h with h | h
    · exact fun hh => iha h hh.1
    · exact fun hh => ihb h hh.2
  | ite c a b iha ihb =>
    intro h; simp only [HasHoleP] at h; simp only [footAll, ne_eq, List.append_eq_nil_iff]
    rcases h with h | h
    · exact fun hh => iha h hh.1
    · exact fun hh => ihb h hh.2
  | app a b iha ihb =>
    intro h; simp only [HasHoleP] at h; simp only [footAll, ne_eq, List.append_eq_nil_iff]
    rcases h with h | h
    · exact fun hh => iha h hh.1
    · exact fun hh => ihb h hh.2
  | beta x a b iha ihb =>
    intro h; simp only [HasHoleP] at h; simp only [footAll, ne_eq, List.append_eq_nil_iff]
    rcases h with h | h
    · exact fun hh => iha h hh.1
    · exact fun hh => ihb h hh.2
  | box t ih => exact ih
  | rep b k x t ih => exact ih
  | lam x t ih => exact ih
  | opn t ih => exact ih
  | eff k t _ => intro _; simp [footAll]
  | _ => intro h; exact h.elim

/-- with every hole effectful, every indeterminate or pending partial result contains a hole,
and a partial result with nothing pending is a completed value -/
theorem eval_shapeP (E : EffCtx) {p : Nat → Prop} (hp : ∀ w, p w → E.bound w ≠ []) :
    ∀ (n : Nat) {t r : Tm} {l : List Nat}, HolesOK p t → eval E n t = some (r, l) →
      (isIndet r = true → HasHoleP p r) ∧ (pend E r ≠ [] → HasHoleP p r) ∧
        (pend E r = [] → Done r)
  | 0, _, _, _, _, h => by simp [eval, evalG] at h
  | n + 1, t, r, l, ho, h => by
    have rs : ∀ {R : Tm}, pend E R = footAll E R → HasHoleP p R →
        (isIndet R = true → HasHoleP p R) ∧ (pend E R ≠ [] → HasHoleP p R) ∧
          (pend E R = [] → Done R) :=
      fun hpR hh => ⟨fun _ => hh, fun _ => hh, fun h0 => absurd (hpR ▸ h0) (hasHoleP_foot E hp _ hh)⟩
    cases t with
    | pair a c =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := eval_shapeP E hp n ho.1 ha
        split at h
        · cases h
        · next rc lc hc =>
          have ihc := eval_shapeP E hp n ho.2 hc
          split at h
          · cases h
            refine ⟨by simp [isIndet], fun hq => ?_, fun hq => ?_⟩
            · simp only [pend, ne_eq, List.append_eq_nil_iff, not_and_or] at hq
              exact hq.imp iha.2.1 ihc.2.1
            · simp only [pend, List.append_eq_nil_iff] at hq
              exact ⟨iha.2.2 hq.1, ihc.2.2 hq.2⟩
          · next hm =>
            cases h
            have hpa := ne_nil_of_not_mayRunAhead hm
            refine ⟨by simp [isIndet], fun _ => Or.inl (iha.2.1 hpa), fun hq => ?_⟩
            simp only [pend, List.append_eq_nil_iff] at hq; exact absurd hq.1 hpa
    | letbox b x t s =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := eval_shapeP E hp n ho.1 ht
        have hot := eval_holesOK E n ho.1 ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs =>
            cases h; exact eval_shapeP E hp n (holesOK_subst (w := w) hot 0 ho.2) hs
          · cases h
        · split at h
          · next hi =>
            split at h
            · next he =>
              exfalso; exact hasHoleP_foot E hp _ (iht.1 hi) (List.isEmpty_iff.mp he)
            · cases h; exact rs (by simp [pend]) (Or.inl (iht.1 hi))
          · cases h
    | app f a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next rf lf hf =>
        have ihf := eval_shapeP E hp n ho.1 hf
        have hof := eval_holesOK E n ho.1 hf
        split at h
        · cases h
        · next ra la ha =>
          have iha := eval_shapeP E hp n ho.2 ha
          have hoa := eval_holesOK E n ho.2 ha
          split at h
          · split at h
            · next x s hl =>
              rw [unlam_eq_some] at hl; subst hl
              split at h
              · split at h
                · cases h
                · next v lb hb =>
                  cases h
                  exact eval_shapeP E hp n (holesOK_subst (w := ra) (s := s) hoa 0 hof) hb
              · next he =>
                cases h
                have hpa : pend E ra ≠ [] := fun h0 => he (by simp [h0])
                exact rs (by simp [pend]) (Or.inr (iha.2.1 hpa))
            · split at h
              · next hi => cases h; exact rs (by simp [pend]) (Or.inl (ihf.1 hi))
              · cases h
          · next hm =>
            cases h
            exact rs (by simp [pend]) (Or.inl (ihf.2.1 (ne_nil_of_not_mayRunAhead hm)))
    | beta x s a =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := eval_shapeP E hp n ho.2 ha
        have hoa := eval_holesOK E n ho.2 ha
        split at h
        · split at h
          · cases h
          · next v lb hb => cases h; exact eval_shapeP E hp n (holesOK_subst hoa 0 ho.1) hb
        · next he =>
          cases h
          have hpa : pend E ra ≠ [] := fun h0 => he (by simp [h0])
          exact rs (by simp [pend]) (Or.inr (iha.2.1 hpa))
    | opn t =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := eval_shapeP E hp n (t := t) ho ht
        have hot := eval_holesOK E n (t := t) ho ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs => cases h; exact eval_shapeP E hp n (t := w) hot hs
          · cases h
        · split at h
          · next hi => cases h; exact rs (by simp [pend]) (iht.1 hi)
          · cases h
    | ite c t s => cases c <;> exact eval_shapeP E hp n (by simp_all [HolesOK]) h
    | eff e t =>
      simp only [eval, evalG] at h; split at h
      · next v l' ht => cases h; exact eval_shapeP E hp n (t := t) ho ht
      · cases h
    | rep b k x t =>
      exact eval_shapeP E hp n (t := tuple (repCopies b k x t)) (holesOK_copies ho) h
    | hole w i =>
      simp [eval, evalG] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun _ => ho, fun _ => ho, fun hq => ?_⟩
      simp [pend, footAll] at hq; exact absurd hq (hp w ho)
    | fam _ _ => exact ho.elim
    | var _ => simp [eval, evalG] at h
    | const _ =>
      simp [eval, evalG] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [isIndet], by simp [pend], fun _ => trivial⟩
    | box _ =>
      simp [eval, evalG] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [isIndet], by simp [pend], fun _ => trivial⟩
    | lam _ _ =>
      simp [eval, evalG] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [isIndet], by simp [pend], fun _ => trivial⟩

end Hopfkin
