-- Per-instance fills with nested fillers: term invariants and evaluation facts.
import Hopfkin.Core.PerInstanceThm

namespace Hopfkin

/-- the holes are named in `K`; family placeholders occur only at names in `D` -/
def HoleFam (K : Nat → Bool) (D : Nat → Prop) : Tm → Prop
  | .hole w _       => K w = true
  | .fam w _        => D w
  | .pair a b       => HoleFam K D a ∧ HoleFam K D b
  | .box t          => HoleFam K D t
  | .letbox _ _ t s => HoleFam K D t ∧ HoleFam K D s
  | .ite _ t s      => HoleFam K D t ∧ HoleFam K D s
  | .eff _ t        => HoleFam K D t
  | .rep _ _ _ t    => HoleFam K D t
  | .lam _ t        => HoleFam K D t
  | .app f a        => HoleFam K D f ∧ HoleFam K D a
  | .beta _ s a     => HoleFam K D s ∧ HoleFam K D a
  | .opn t          => HoleFam K D t
  | _               => True

/-- no holes; family placeholders occur only at names in `D` -/
def FamIn (D : Nat → Prop) : Tm → Prop
  | .hole _ _       => False
  | .fam w _        => D w
  | .pair a b       => FamIn D a ∧ FamIn D b
  | .box t          => FamIn D t
  | .letbox _ _ t s => FamIn D t ∧ FamIn D s
  | .ite _ t s      => FamIn D t ∧ FamIn D s
  | .eff _ t        => FamIn D t
  | .rep _ _ _ t    => FamIn D t
  | .lam _ t        => FamIn D t
  | .app f a        => FamIn D f ∧ FamIn D a
  | .beta _ s a     => FamIn D s ∧ FamIn D a
  | .opn t          => FamIn D t
  | _               => True

/-- defer every hole named in `K` to a placeholder -/
def deferB (K : Nat → Bool) : Tm → Tm
  | .hole w i       => if K w then .fam w i else .hole w i
  | .pair a b       => .pair (deferB K a) (deferB K b)
  | .box t          => .box (deferB K t)
  | .letbox b x t s => .letbox b x (deferB K t) (deferB K s)
  | .ite c t s      => .ite c (deferB K t) (deferB K s)
  | .eff k t        => .eff k (deferB K t)
  | .rep b k x t    => .rep b k x (deferB K t)
  | .lam x t        => .lam x (deferB K t)
  | .app g a        => .app (deferB K g) (deferB K a)
  | .beta x s a     => .beta x (deferB K s) (deferB K a)
  | .opn t          => .opn (deferB K t)
  | t               => t

/-! ## Deferring commutes with copying, substitution and transport -/

section
variable {K : Nat → Bool}

theorem deferB_eq_defer (u : Nat) (t : Tm) : deferB (· == u) t = defer u t := by
  induction t with
  | hole w i => by_cases h : w = u <;> simp [deferB, defer, h]
  | _ => simp_all [deferB, defer]

theorem deferB_tag (p : Site) (w : Tm) : deferB K (tag p w) = tag p (deferB K w) := by
  induction w with
  | hole w i => by_cases h : K w = true <;> simp [deferB, tag, h]
  | _ => simp_all [deferB, tag]

theorem deferB_tagC (c : List Site) : ∀ w, deferB K (tagC c w) = tagC c (deferB K w) := by
  induction c with
  | nil => intro w; rfl
  | cons p c ih => intro w; simp only [tagC, List.foldl_cons] at *; rw [ih, deferB_tag]

theorem occ_deferB (x : Nat) (s : Tm) : occ x (deferB K s) = occ x s := by
  induction s with
  | hole w i => by_cases h : K w = true <;> simp [deferB, occ, h]
  | _ => simp_all [deferB, occ]

theorem deferB_substG {x : Nat} {st : Nat → List Site} {w : Tm} : ∀ (s : Tm) (j : Nat),
    deferB K (substG x st w j s) = substG x st (deferB K w) j (deferB K s) := by
  intro s
  induction s with
  | var y => intro j; by_cases h : x = y <;> simp [substG, deferB, h, deferB_tagC]
  | hole w' i => intro j; by_cases h : K w' = true <;> simp [substG, deferB, h]
  | letbox c y t s iht ihs =>
    intro j; by_cases h : x = y
    · subst h; simp [substG, deferB, iht]
    · simp [substG, deferB, h, iht, ihs, occ_deferB]
  | beta y s a ihs iha =>
    intro j; by_cases h : x = y
    · subst h; simp [substG, deferB, iha]
    · simp [substG, deferB, h, ihs, iha, occ_deferB]
  | rep c n y t ih => intro j; by_cases h : x = y <;> simp [substG, deferB, h, ih]
  | lam y t ih => intro j; by_cases h : x = y <;> simp [substG, deferB, h, ih]
  | _ => simp_all [substG, deferB, occ_deferB]

theorem deferB_tuple (ts : List Tm) : deferB K (tuple ts) = tuple (ts.map (deferB K)) := by
  induction ts <;> simp_all [tuple, deferB]

theorem deferB_copies (b n x : Nat) (t : Tm) :
    deferB K (tuple (repCopies b n x t)) = tuple (repCopies b n x (deferB K t)) := by
  rw [deferB_tuple]
  simp [repCopies, Function.comp_def, deferB_tag, deferB_substG, deferB]

theorem done_deferB {v : Tm} (h : Done v) : Done (deferB K v) := by
  induction v <;> simp_all [Done, deferB]

theorem footAll_deferB (E : EffCtx) (t : Tm) : footAll E (deferB K t) = footAll E t := by
  induction t with
  | hole w i => by_cases h : K w = true <;> simp [deferB, footAll, h]
  | _ => simp_all [deferB, footAll]

theorem pend_deferB (E : EffCtx) (t : Tm) : pend E (deferB K t) = pend E t := by
  induction t with
  | hole w i => by_cases h : K w = true <;> simp [deferB, pend, footAll, h]
  | pair a b iha ihb => simp [deferB, pend, iha, ihb]
  | box _ _ => simp [deferB, pend]
  | lam _ _ _ => simp [deferB, pend]
  | const _ => simp [deferB, pend]
  | var _ => simp [deferB, pend]
  | fam _ _ => simp [deferB, pend]
  | _ => simp [deferB, pend, footAll, footAll_deferB]

theorem pend_deferB_le {E : EffCtx} (t : Tm) : ∀ e ∈ pend E (deferB K t), e ∈ pend E t := by
  rw [pend_deferB]; exact fun _ h => h

/-- deferring commutes with transport -/
theorem deferB_transport (i : Inst) (d : Tm) :
    deferB K (transport i d) = transport i (deferB K d) := by
  unfold transport
  induction d with
  | hole w j => by_cases h : K w = true <;> simp [deferB, mapNames, h]
  | _ => simp_all [deferB, mapNames]

end

/-! ## Term lemmas -/

section
variable {K : Nat → Bool} {D : Nat → Prop}

theorem holeFam_of_onlyHole {k : Nat} (hk : K k = true) {t : Tm} (h : OnlyHole k t) :
    HoleFam K D t := by
  induction t <;> simp_all [OnlyHole, HoleFam]

theorem holeFam_tag {w : Tm} (h : HoleFam K D w) (p : Site) : HoleFam K D (tag p w) := by
  induction w <;> simp_all [HoleFam, tag]

theorem holeFam_tagC (c : List Site) : ∀ {w}, HoleFam K D w → HoleFam K D (tagC c w) := by
  induction c with
  | nil => intro w h; exact h
  | cons p c ih => intro w h; exact ih (holeFam_tag h p)

theorem holeFam_subst {x : Nat} {st : Nat → List Site} {w : Tm} (hw : HoleFam K D w) :
    ∀ {s : Tm} (j : Nat), HoleFam K D s → HoleFam K D (substG x st w j s) := by
  intro s
  induction s with
  | var y => intro j _; simp only [substG]; split
             · exact holeFam_tagC _ hw
             · trivial
  | _ => simp_all [substG, HoleFam] <;> (intros; split <;> simp_all)

theorem holeFam_tuple : ∀ {ts : List Tm}, (∀ t ∈ ts, HoleFam K D t) → HoleFam K D (tuple ts)
  | [], _ => trivial
  | t :: ts, h => ⟨h t (by simp), holeFam_tuple fun s hs => h s (by simp [hs])⟩

theorem holeFam_copies {b n x : Nat} {t : Tm} (h : HoleFam K D t) :
    HoleFam K D (tuple (repCopies b n x t)) := by
  apply holeFam_tuple
  intro c hc
  simp only [repCopies, List.mem_map] at hc
  obtain ⟨i, _, rfl⟩ := hc
  exact holeFam_tag (holeFam_subst (w := .const i) trivial 0 h) _

theorem holeFam_transport (i : Inst) {d : Tm} (h : HoleFam K D d) : HoleFam K D (transport i d) := by
  unfold transport; induction d <;> simp_all [HoleFam, mapNames]

theorem famIn_of_complete {d : Tm} (h : Complete d) : FamIn D d := by
  induction d <;> simp_all [Complete, FamIn]

theorem famIn_mono {D' : Nat → Prop} (hD : ∀ w, D w → D' w) {t : Tm} (h : FamIn D t) :
    FamIn D' t := by
  induction t <;> simp_all [FamIn]

theorem famIn_tag {w : Tm} (h : FamIn D w) (p : Site) : FamIn D (tag p w) := by
  induction w <;> simp_all [FamIn, tag]

theorem famIn_tagC (c : List Site) : ∀ {w}, FamIn D w → FamIn D (tagC c w) := by
  induction c with
  | nil => intro w h; exact h
  | cons p c ih => intro w h; exact ih (famIn_tag h p)

theorem famIn_subst {x : Nat} {st : Nat → List Site} {w : Tm} (hw : FamIn D w) :
    ∀ {s : Tm} (j : Nat), FamIn D s → FamIn D (substG x st w j s) := by
  intro s
  induction s with
  | var y => intro j _; simp only [substG]; split
             · exact famIn_tagC _ hw
             · trivial
  | _ => simp_all [substG, FamIn] <;> (intros; split <;> simp_all)

theorem famIn_tuple : ∀ {ts : List Tm}, (∀ t ∈ ts, FamIn D t) → FamIn D (tuple ts)
  | [], _ => trivial
  | t :: ts, h => ⟨h t (by simp), famIn_tuple fun s hs => h s (by simp [hs])⟩

theorem famIn_copies {b n x : Nat} {t : Tm} (h : FamIn D t) :
    FamIn D (tuple (repCopies b n x t)) := by
  apply famIn_tuple
  intro c hc
  simp only [repCopies, List.mem_map] at hc
  obtain ⟨i, _, rfl⟩ := hc
  exact famIn_tag (famIn_subst (w := .const i) trivial 0 h) _

theorem famIn_transport (i : Inst) {d : Tm} (h : FamIn D d) : FamIn D (transport i d) := by
  unfold transport; induction d <;> simp_all [FamIn, mapNames]

/-- deferring the holes in `K` turns their copies into placeholders -/
theorem famIn_deferB {t : Tm} (h : HoleFam K D t) :
    FamIn (fun w => D w ∨ K w = true) (deferB K t) := by
  induction t with
  | hole w i => simp only [HoleFam] at h; simp [deferB, FamIn, h]
  | _ => simp_all [HoleFam, FamIn, deferB]

end

/-- two holes `u`, `v`: after deferring `u`, the holes are `v`'s and the placeholders `u`'s -/
theorem holeFam_defer_uv {u v : Nat} {r : Tm}
    (h : HoleFam (fun w => w == u || w == v) (fun _ => False) r) :
    HoleFam (· == v) (· = u) (defer u r) := by
  induction r with
  | hole w i =>
    simp only [HoleFam] at h
    by_cases hw : w = u
    · simp [defer, HoleFam, hw]
    · simp_all [defer, HoleFam]
  | _ => simp_all [HoleFam, defer]

theorem deferB_defer (u v : Nat) (r : Tm) :
    deferB (· == v) (defer u r) = deferB (fun w => w == u || w == v) r := by
  induction r with
  | hole w i => by_cases hu : w = u <;> by_cases hv : w = v <;> simp_all [deferB, defer]
  | _ => simp_all [deferB, defer]

/-! ## Evaluation facts -/

/-- runs of hole-free programs whose placeholders all have fillers end in completed values -/
theorem evalG_famIn_done (E : EffCtx) {J : Nat → Inst → Option Tm} {DJ : Nat → Prop}
    (hJtot : ∀ w, DJ w → ∀ i, ∃ d, J w i = some d)
    (hJ : ∀ w i d, J w i = some d → FamIn DJ d) : ∀ (n : Nat) {t v : Tm} {l : List Nat},
    FamIn DJ t → evalG E J n t = some (v, l) → Done v ∧ FamIn DJ v
  | 0, _, _, _, _, h => by simp [evalG] at h
  | n + 1, t, v, l, hc, h => by
    cases t with
    | pair a c =>
      simp only [evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := evalG_famIn_done E hJtot hJ n hc.1 ha
        split at h
        · cases h
        · next rb lb hb =>
          have ihb := evalG_famIn_done E hJtot hJ n hc.2 hb
          rw [pend_done E iha.1, mayRunAhead_nil] at h
          cases h; exact ⟨⟨iha.1, ihb.1⟩, iha.2, ihb.2⟩
    | letbox b x t s =>
      simp only [evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := evalG_famIn_done E hJtot hJ n hc.1 ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v' l₂ hs =>
            cases h; exact evalG_famIn_done E hJtot hJ n (famIn_subst (w := w) iht.2 0 hc.2) hs
          · cases h
        · rw [isIndet_done iht.1] at h; cases h
    | app f a =>
      simp only [evalG] at h
      split at h
      · cases h
      · next rf lf hf =>
        have ihf := evalG_famIn_done E hJtot hJ n hc.1 hf
        split at h
        · cases h
        · next ra la ha =>
          have iha := evalG_famIn_done E hJtot hJ n hc.2 ha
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
              cases h
              exact evalG_famIn_done E hJtot hJ n (famIn_subst (w := ra) (s := s) iha.2 0 ihf.2) hb
          · rw [isIndet_done ihf.1] at h; cases h
    | beta x s a =>
      simp only [evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := evalG_famIn_done E hJtot hJ n hc.2 ha
        rw [pend_done E iha.1] at h
        simp only [List.isEmpty_nil, ↓reduceIte] at h
        split at h
        · cases h
        · next v' lb hb =>
          cases h; exact evalG_famIn_done E hJtot hJ n (famIn_subst iha.2 0 hc.1) hb
    | opn t =>
      simp only [evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := evalG_famIn_done E hJtot hJ n (t := t) hc ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v' l₂ hs => cases h; exact evalG_famIn_done E hJtot hJ n (t := w) iht.2 hs
          · cases h
        · rw [isIndet_done iht.1] at h; cases h
    | ite c t s => cases c <;> exact evalG_famIn_done E hJtot hJ n (by simp_all [FamIn]) h
    | eff e t =>
      simp only [evalG] at h; split at h
      · next v' l' ht => cases h; exact evalG_famIn_done E hJtot hJ n (t := t) hc ht
      · cases h
    | rep b k x t =>
      exact evalG_famIn_done E hJtot hJ n (t := tuple (repCopies b k x t)) (famIn_copies hc) h
    | hole _ _ => exact hc.elim
    | fam w i =>
      simp only [FamIn] at hc
      obtain ⟨d, hd⟩ := hJtot w hc i
      simp only [evalG, hd] at h
      exact evalG_famIn_done E hJtot hJ n (famIn_transport i (hJ w i d hd)) h
    | var _ => simp [evalG] at h
    | const k => simp [evalG] at h; rw [← h.1]; exact ⟨trivial, trivial⟩
    | box t => simp [evalG] at h; rw [← h.1]; exact ⟨trivial, hc⟩
    | lam x t => simp [evalG] at h; rw [← h.1]; exact ⟨trivial, hc⟩

/-- a run with a family whose fillers keep the invariant keeps it -/
theorem evalG_holeFam (E : EffCtx) {Ψ : Nat → Inst → Option Tm} {K : Nat → Bool} {D : Nat → Prop}
    (hΨ : ∀ w i d, Ψ w i = some d → HoleFam K D d) : ∀ (n : Nat) {t r : Tm} {l : List Nat},
    HoleFam K D t → evalG E Ψ n t = some (r, l) → HoleFam K D r
  | 0, _, _, _, _, h => by simp [evalG] at h
  | n + 1, t, r, l, ho, h => by
    cases t with
    | pair a c =>
      simp only [evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        split at h
        · cases h
        · next rb lb hb =>
          have iha := evalG_holeFam E hΨ n ho.1 ha
          split at h
          · cases h; exact ⟨iha, evalG_holeFam E hΨ n ho.2 hb⟩
          · cases h; exact ⟨iha, ho.2⟩
    | letbox b x t s =>
      simp only [evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := evalG_holeFam E hΨ n ho.1 ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs => cases h; exact evalG_holeFam E hΨ n (holeFam_subst (w := w) iht 0 ho.2) hs
          · cases h
        · split at h
          · split at h
            · split at h
              · next v l₂ hs =>
                cases h
                exact evalG_holeFam E hΨ n (holeFam_subst (w := .opn r') iht 0 ho.2) hs
              · cases h
            · cases h; exact ⟨iht, ho.2⟩
          · cases h
    | app f a =>
      simp only [evalG] at h
      split at h
      · cases h
      · next rf lf hf =>
        have ihf := evalG_holeFam E hΨ n ho.1 hf
        split at h
        · cases h
        · next ra la ha =>
          have iha := evalG_holeFam E hΨ n ho.2 ha
          split at h
          · split at h
            · next x s hl =>
              rw [unlam_eq_some] at hl; subst hl
              split at h
              · split at h
                · cases h
                · next v lb hb =>
                  cases h; exact evalG_holeFam E hΨ n (holeFam_subst (w := ra) (s := s) iha 0 ihf) hb
              · cases h; exact ⟨ihf, iha⟩
            · split at h
              · cases h; exact ⟨ihf, iha⟩
              · cases h
          · cases h; exact ⟨ihf, ho.2⟩
    | beta x s a =>
      simp only [evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := evalG_holeFam E hΨ n ho.2 ha
        split at h
        · split at h
          · cases h
          · next v lb hb =>
            cases h; exact evalG_holeFam E hΨ n (holeFam_subst iha 0 ho.1) hb
        · cases h; exact ⟨ho.1, iha⟩
    | opn t =>
      simp only [evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := evalG_holeFam E hΨ n (t := t) ho ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs => cases h; exact evalG_holeFam E hΨ n (t := w) iht hs
          · cases h
        · split at h
          · cases h; exact iht
          · cases h
    | ite c t s => cases c <;> exact evalG_holeFam E hΨ n (by simp_all [HoleFam]) h
    | eff e t =>
      simp only [evalG] at h; split at h
      · next v l' ht => cases h; exact evalG_holeFam E hΨ n (t := t) ho ht
      · cases h
    | rep b k x t => exact evalG_holeFam E hΨ n (t := tuple (repCopies b k x t)) (holeFam_copies ho) h
    | fam w i =>
      simp only [evalG] at h
      split at h
      · next d hd => exact evalG_holeFam E hΨ n (holeFam_transport i (hΨ w i d hd)) h
      · cases h; exact ho
    | _ => simp [evalG] at h <;> (try rw [← h.1]) <;> exact ho

end Hopfkin
