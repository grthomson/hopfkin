-- P17, A5 (Δ4): the bridge to hopfkin. A term's effect events are the events of its rerun log;
-- their dependence order (`logOrd`) is a finite strict order, not necessarily series-parallel.
-- Thm 2a (`resume_effectful`) and its per-instance form (`resume_family`): the resumed log
-- `lp ++ lr` is a linear extension of the rerun's order, and the partial run's events `lp` form
-- a configuration of it. Conversely every configuration is a sound checkpoint (`IsDownset`).
import Hopfkin.Dissect.DepOrder
import Hopfkin.Core.ResumeThm
import Hopfkin.Core.PerInstanceThm

namespace Hopfkin.Dissect

open Hopfkin List

/-- the dependence order of the events (positions) of a log -/
noncomputable abbrev logOrd (I : Nat → Nat → Bool) (l : List Nat) :
    Fin l.length → Fin l.length → Bool :=
  depB I l.get

/-- **A5, term → order.** The dependence order of the effect events of `t`: the events of its
in-place rerun (`evalG` with family `Φ`, fuel `m`), below each other along chains of earlier,
non-commuting effects (`E.indep`). `none` if the rerun does not finish within the fuel. -/
noncomputable def termOrd (E : EffCtx) (Φ : Nat → Inst → Option Tm) (m : Nat) (t : Tm) :
    Option (Σ k, Fin k → Fin k → Bool) :=
  (evalG E Φ m t).map fun r => ⟨r.2.length, logOrd E.indep r.2⟩

theorem logOrd_strict (I : Nat → Nat → Bool) (l : List Nat) : IsStrict (logOrd I l) :=
  depB_strict

/-- every log trace-equivalent to `l` lists `l`'s events as a linear extension of `logOrd` -/
theorem log_linExt {I : Nat → Nat → Bool} {l l' : List Nat} (h : TraceEq I l l') :
    ∃ w, LinExt I l.get w ∧ w.map l.get = l' :=
  traceEq_linExt (by rwa [map_get_finRange])

/-- the events of a sound checkpoint form a configuration of `logOrd` -/
theorem checkpoint_logConfig {I : Nat → Nat → Bool} (hI : ∀ a b, I a b = I b a)
    {p s l : List Nat} (h : TraceEq I (p ++ s) l) :
    ∃ D : Config (logOrd I l), ∃ wp : List (Fin l.length),
      wp.map l.get = p ∧ wp.Nodup ∧ ∀ x, x ∈ wp ↔ D.1 x = true :=
  checkpoint_config hI (by rwa [map_get_finRange])

/-- every configuration of `logOrd` is a sound checkpoint -/
theorem logConfig_checkpoint {I : Nat → Nat → Bool} (hI : ∀ a b, I a b = I b a)
    (l : List Nat) (D : Config (logOrd I l)) :
    IsDownset I (((finRange l.length).filter D.1).map l.get) l := by
  have := config_checkpoint hI D
  rwa [map_get_finRange] at this

/-- what Thm 2a delivers, read through the order: `lp ++ lr` is a linear extension, and `lp`'s
events form a configuration -/
theorem resumed_order {I : Nat → Nat → Bool} (hI : ∀ a b, I a b = I b a)
    {lp lr lf : List Nat} (h : TraceEq I (lp ++ lr) lf) :
    (∃ w, LinExt I lf.get w ∧ w.map lf.get = lp ++ lr) ∧
      ∃ D : Config (logOrd I lf), ∃ wp : List (Fin lf.length),
        wp.map lf.get = lp ∧ wp.Nodup ∧ ∀ x, x ∈ wp ↔ D.1 x = true :=
  ⟨log_linExt (TraceEq.symm' hI h), checkpoint_logConfig hI h⟩

/-- **Thm 2a through the dependence order.** With the hypotheses of `resume_effectful` and a
symmetric independence: resuming gives the rerun's value, with a log `lp ++ lr` that is a
linear extension of the rerun's dependence order, and the partial run's events are a
configuration of that order. -/
theorem resume_effectful_order (E : EffCtx) (hI : ∀ a b, E.indep a b = E.indep b a) (u : Nat)
    (d : Tm) (hd : Complete d) (hdc : Closed d) (hb : ∀ e ∈ footAll E d, e ∈ E.bound u)
    (hne : E.bound u ≠ []) (n : Nat) {t r : Tm} {lp : List Nat} (ho : OnlyHole u t)
    (hp : eval E n t = some (r, lp)) (m : Nat) {v : Tm} {lf : List Nat}
    (hf : eval E m (fillUniform u d t) = some (v, lf)) :
    ∃ m₁ lr, eval E m₁ (fillUniform u d r) = some (v, lr) ∧
      (∃ w, LinExt E.indep lf.get w ∧ w.map lf.get = lp ++ lr) ∧
      ∃ D : Config (logOrd E.indep lf), ∃ wp : List (Fin lf.length),
        wp.map lf.get = lp ∧ wp.Nodup ∧ ∀ x, x ∈ wp ↔ D.1 x = true := by
  obtain ⟨m₁, lr, he, ht⟩ := resume_effectful E u d hd hdc hb hne n ho hp m hf
  exact ⟨m₁, lr, he, resumed_order hI ht⟩

/-- **Thm 2a, per-instance, through the dependence order** (hypotheses of `resume_family`) -/
theorem resume_family_order (E : EffCtx) (hI : ∀ a b, E.indep a b = E.indep b a) (u : Nat)
    (F : Inst → Tm) (hFc : ∀ i, Complete (F i)) (hFcl : ∀ i, Closed (F i))
    (hb : ∀ i, ∀ e ∈ footAll E (F i), e ∈ E.bound u) (hne : E.bound u ≠ []) (n : Nat)
    {t r : Tm} {lp : List Nat} (ho : OnlyHole u t) (hp : eval E n t = some (r, lp)) (m : Nat)
    {v : Tm} {lf : List Nat} (hf : evalG E (famOf u F) m (defer u t) = some (v, lf)) :
    ∃ m₁ lr, evalG E (famOf u F) m₁ (defer u r) = some (v, lr) ∧
      (∃ w, LinExt E.indep lf.get w ∧ w.map lf.get = lp ++ lr) ∧
      ∃ D : Config (logOrd E.indep lf), ∃ wp : List (Fin lf.length),
        wp.map lf.get = lp ∧ wp.Nodup ∧ ∀ x, x ∈ wp ↔ D.1 x = true := by
  obtain ⟨m₁, lr, he, ht⟩ := resume_family E u F hFc hFcl hb hne n ho hp m hf
  exact ⟨m₁, lr, he, resumed_order hI ht⟩

end Hopfkin.Dissect
