-- Nested holes: partial fills whose fillers contain holes (named by transport).
import Hopfkin.Core.PlugDiamond

namespace Hopfkin

/-- A good partial filling, possibly nested: each filled hole has a nonempty effect bound and
receives a closed filler that may contain holes (but no family placeholders) and whose
footprint, including its own holes' bounds, lies within the bound. -/
def NestedGood (E : EffCtx) (F : Nat → Option Tm) : Prop :=
  ∀ w d, F w = some d → Closed d ∧ HolesOK (fun _ => True) d ∧
    (∀ e ∈ footAll E d, e ∈ E.bound w) ∧ E.bound w ≠ []

theorem GoodFill.nested {E : EffCtx} {F : Nat → Option Tm} (h : GoodFill E F) :
    NestedGood E F :=
  fun w d hw => ⟨(h w d hw).2.1, complete_holesOK (h w d hw).1, (h w d hw).2.2.1, (h w d hw).2.2.2⟩

/-! ## Hole names under fills -/

theorem holesOK_of_names {p q : Nat → Prop} {t : Tm} (h : HolesOK p t)
    (hq : ∀ w ∈ holeNames t, q w) : HolesOK q t := by
  induction t <;> simp_all [HolesOK, holeNames]

theorem holesOK_names {p : Nat → Prop} {t : Tm} (h : HolesOK p t) : ∀ w ∈ holeNames t, p w := by
  induction t with
  | hole w i => intro w' hw; simp [holeNames] at hw; subst hw; exact h
  | pair a b iha ihb =>
    intro w hw; simp only [holeNames, List.mem_append] at hw; exact hw.elim (iha h.1 w) (ihb h.2 w)
  | letbox c x a b iha ihb =>
    intro w hw; simp only [holeNames, List.mem_append] at hw; exact hw.elim (iha h.1 w) (ihb h.2 w)
  | ite c a b iha ihb =>
    intro w hw; simp only [holeNames, List.mem_append] at hw; exact hw.elim (iha h.1 w) (ihb h.2 w)
  | app a b iha ihb =>
    intro w hw; simp only [holeNames, List.mem_append] at hw; exact hw.elim (iha h.1 w) (ihb h.2 w)
  | beta x a b iha ihb =>
    intro w hw; simp only [holeNames, List.mem_append] at hw; exact hw.elim (iha h.1 w) (ihb h.2 w)
  | box a ih => exact ih h
  | eff k a ih => exact ih h
  | rep b k x a ih => exact ih h
  | lam x a ih => exact ih h
  | opn a ih => exact ih h
  | _ => intro w hw; simp [holeNames] at hw

theorem holesOK_mapNames {q : Nat → Prop} (f : Inst → Inst) (d : Tm) :
    HolesOK q (mapNames f d) ↔ HolesOK q d := by
  induction d <;> simp_all [HolesOK, mapNames]

theorem footAll_mapNames (E : EffCtx) (f : Inst → Inst) (d : Tm) :
    footAll E (mapNames f d) = footAll E d := by
  induction d <;> simp_all [footAll, mapNames]

theorem plug_congr {A B : Nat → Option Tm} {t : Tm} (h : ∀ w ∈ holeNames t, A w = B w) :
    plug A t = plug B t := by
  induction t with
  | hole w i => simp [plug, h w (by simp [holeNames])]
  | _ => simp_all [plug, holeNames]

/-- at a hole of `t`, a fill either inserts a filler (whose holes then occur in `plug F t`) or
leaves the hole in place -/
theorem holesOK_plug_at {F : Nat → Option Tm} {q : Nat → Prop} {t : Tm}
    (h : HolesOK q (plug F t)) : ∀ w ∈ holeNames t,
      (∀ d, F w = some d → HolesOK q d) ∧ (F w = none → q w) := by
  induction t with
  | hole w' i =>
    intro w hw
    simp only [holeNames, List.mem_singleton] at hw; subst hw
    constructor
    · intro d hd; simp only [plug, hd, transport] at h; exact (holesOK_mapNames _ _).mp h
    · intro hd; simpa [plug, hd, HolesOK] using h
  | pair a b iha ihb =>
    intro w hw; simp only [holeNames, List.mem_append] at hw
    rcases hw with hw | hw
    · exact iha h.1 w hw
    · exact ihb h.2 w hw
  | letbox c x a b iha ihb =>
    intro w hw; simp only [holeNames, List.mem_append] at hw
    rcases hw with hw | hw
    · exact iha h.1 w hw
    · exact ihb h.2 w hw
  | ite c a b iha ihb =>
    intro w hw; simp only [holeNames, List.mem_append] at hw
    rcases hw with hw | hw
    · exact iha h.1 w hw
    · exact ihb h.2 w hw
  | app a b iha ihb =>
    intro w hw; simp only [holeNames, List.mem_append] at hw
    rcases hw with hw | hw
    · exact iha h.1 w hw
    · exact ihb h.2 w hw
  | beta x a b iha ihb =>
    intro w hw; simp only [holeNames, List.mem_append] at hw
    rcases hw with hw | hw
    · exact iha h.1 w hw
    · exact ihb h.2 w hw
  | box a ih => exact ih h
  | eff k a ih => exact ih h
  | rep b k x a ih => exact ih h
  | lam x a ih => exact ih h
  | opn a ih => exact ih h
  | _ => intro w hw; simp [holeNames] at hw

theorem holesOK_plug_gen {F : Nat → Option Tm} {P q : Nat → Prop} {x : Tm} (hx : HolesOK P x)
    (h1 : ∀ w, P w → F w = none → q w) (h2 : ∀ w d, P w → F w = some d → HolesOK q d) :
    HolesOK q (plug F x) := by
  induction x with
  | hole w i =>
    rcases hw : F w with _ | d
    · simp only [plug, hw]; exact h1 w hx hw
    · simp only [plug, hw, transport]; exact (holesOK_mapNames _ _).mpr (h2 w d hx hw)
  | _ => simp_all [plug, HolesOK]

theorem footAll_plug_n {E : EffCtx} {F : Nat → Option Tm}
    (hb : ∀ w d, F w = some d → ∀ e ∈ footAll E d, e ∈ E.bound w) (t : Tm) :
    ∀ e ∈ footAll E (plug F t), e ∈ footAll E t := by
  induction t with
  | hole w i =>
    intro e he
    rcases h : F w with _ | d
    · simpa [plug, h] using he
    · simp only [plug, h, transport, footAll_mapNames] at he
      simpa [footAll] using hb w d h e he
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

/-- restrict a filling to the hole names of `t` -/
def restrictTo (t : Tm) (A : Nat → Option Tm) : Nat → Option Tm :=
  fun w => if w ∈ holeNames t then A w else none

/-! ## Composition with nested partial fills -/

/-- **Composition, nested.** Filling a correct partial run with a (possibly nested) good
partial filling and resuming gives a correct partial run of the filled program. Holes inside
the fillers are named by transport, as a rerun names them. -/
theorem resumeOK_fill_nested (E : EffCtx) {t r : Tm} {lp : List Nat} (h : ResumeOK E t r lp)
    {F : Nat → Option Tm} (hF : NestedGood E F) {n : Nat} {r₂ : Tm} {l₁ : List Nat}
    (h₂ : eval E n (plug F r) = some (r₂, l₁)) : ResumeOK E (plug F t) r₂ (lp ++ l₁) := by
  -- the holes of `plug F r` satisfy whatever the holes of `plug F t` satisfy
  have transfer : ∀ q : Nat → Prop, HolesOK q (plug F t) → HolesOK q (plug F r) := by
    intro q hq
    have hself : HolesOK (fun w => w ∈ holeNames t) t :=
      holesOK_of_names (holesOK_plug_inv hq) (fun w hw => hw)
    exact holesOK_plug_gen (h.1 _ hself)
      (fun w hw hFw => (holesOK_plug_at hq w hw).2 hFw)
      (fun w d hw hFw => (holesOK_plug_at hq w hw).1 d hFw)
  refine ⟨fun p hp => eval_holesOK E n (transfer p hp) h₂, fun G hG hoG m v lf hf => ?_⟩
  have hGc : ∀ w d, G w = some d → Complete d := fun w d h => (hG w d h).1
  have hGcl : ∀ w d, G w = some d → Closed d := fun w d h => (hG w d h).2.1
  have hGb : ∀ w d, G w = some d → ∀ e ∈ footAll E d, e ∈ E.bound w :=
    fun w d h => (hG w d h).2.2.1
  have hself : HolesOK (fun w => w ∈ holeNames t) t :=
    holesOK_of_names (holesOK_plug_inv hoG) (fun w hw => hw)
  have hnr : ∀ w ∈ holeNames r, w ∈ holeNames t := holesOK_names (h.1 _ hself)
  let H := restrictTo t (plugAfter G F)
  have hHt : plug H t = plug (plugAfter G F) t :=
    plug_congr fun w hw => by simp [H, restrictTo, hw]
  have hHr : plug H r = plug (plugAfter G F) r :=
    plug_congr fun w hw => by simp [H, restrictTo, hnr w hw]
  have hHgood : GoodFill E H := by
    intro w x hx
    simp only [H, restrictTo] at hx
    split at hx
    · next hw =>
      simp only [plugAfter] at hx
      rcases hFw : F w with _ | d
      · rw [hFw] at hx; exact hG w x hx
      · rw [hFw] at hx
        simp only [Option.some.injEq] at hx; subst hx
        obtain ⟨hdcl, -, hdb, hne⟩ := hF w d hFw
        refine ⟨complete_plug hGc ((holesOK_plug_at hoG w hw).1 d hFw), fun y => ?_,
          fun e he => hdb e (footAll_plug hGc hGb d e he), hne⟩
        rw [occ_plug hGcl]; exact hdcl y
    · cases hx
  have hoH : HolesOK (Covers H) t := by
    refine holesOK_of_names hself fun w hw => ?_
    rcases hFw : F w with _ | d
    · obtain ⟨x, hx⟩ := (holesOK_plug_at hoG w hw).2 hFw
      exact ⟨x, by simp [H, restrictTo, hw, plugAfter, hFw, hx]⟩
    · exact ⟨plug G d, by simp [H, restrictTo, hw, plugAfter, hFw]⟩
  have hf' : eval E m (plug H t) = some (v, lf) := by rw [hHt, ← plug_plug]; exact hf
  obtain ⟨m₁, lr, h1, t1⟩ := h.2 H hHgood hoH m v lf hf'
  rw [hHr, ← plug_plug] at h1
  obtain ⟨m₂, lr₂, h2, t2⟩ := resume_plug E G hG n (transfer _ hoG) h₂ m₁ h1
  exact ⟨m₂, lr₂, h2, by
    simpa only [List.append_assoc] using ((TraceEq.refl' E.indep lp).append t2).trans' t1⟩

end Hopfkin
