-- Negative results about effects and filling (N3, N5, N6), each with a minimal counterexample.
import Hopfkin.Core.Fill
import Hopfkin.Core.Trace

namespace Hopfkin

/-- one hole copied twice: `letbox x = box(?u) in (x, x)` -/
def dup2 : Tm := number (.letbox 0 0 (.box (.hole 0 ∅)) (.pair (.var 0) (.var 0)))

/-- **N3. The naive extension of Hazel's commutativity to effects is false.** Running a filler
once per hole name and sharing its value (memoised resume) fires an effectful filler once,
whereas a rerun fires it once per instance. -/
theorem N3_memoised_resume_ne_rerun :
    (resumeShared E₀ 40 0 (.eff 5 (.const 1)) dup2).map (·.2) = some [5] ∧
    (freshUniform E₀ 40 0 (.eff 5 (.const 1)) dup2).map (·.2) = some [5, 5] := by
  decide

/-- an effect context with real dependence: labels 2 and 3 share a footprint; hole 0's
filler may fire 5 -/
def Edep : EffCtx := ⟨fun u => if u = 0 then [5] else [], fun a b => !(a = 2 && b = 3 || a = 3 && b = 2)⟩
/-- the same, but treating every pair as independent: unrestricted evaluation around holes -/
def Eunres : EffCtx := ⟨Edep.bound, fun _ _ => true⟩

/-- `(letbox x = ?u in eff 2 0, eff 3 0)`: the left component waits for the hole (its body
fires 2 after the filler), the right fires 3 -/
def n5 : Tm := number (.pair (.letbox 0 0 (.hole 0 ∅) (.eff 2 (.const 0))) (.eff 3 (.const 0)))
def n5Filler : Tm := .eff 5 (.box (.const 0))

/-- **N5. Unrestricted evaluation around holes reorders effects relative to a rerun.** Running
ahead past the stuck component fires 3 before 2; the rerun fires 2 before 3; 2 and 3 are
dependent, so no reordering of independent events reconciles the logs. With the effect bound
(`Edep`) the partial run blocks instead, and resume plus rerun agree. -/
theorem N5_unrestricted_reorders :
    (evalThen Eunres 40 n5 (fillUniform 0 n5Filler)).map (·.2) = some [3, 5, 2] ∧
    (eval Edep 40 (fillUniform 0 n5Filler n5)).map (·.2) = some [5, 2, 3] ∧
    ¬ TraceEq Edep.indep [3, 5, 2] [5, 2, 3] ∧
    (evalThen Edep 40 n5 (fillUniform 0 n5Filler)).map (·.2) = some [5, 2, 3] := by
  refine ⟨by decide, by decide, fun h => ?_, by decide⟩
  have := TraceEq.proj (a := 2) (b := 3) (by decide) (by decide) h
  simp at this

/-- naive uniform fill: the filler is inserted without transport to the instance -/
def fillNaive (u : Nat) (d : Tm) : Tm → Tm := mapHoles fun w _ => if w = u then some d else none
where
  /-- replace holes according to `f`, leaving everything else -/
  mapHoles (f : Nat → Inst → Option Tm) : Tm → Tm
    | .hole w i       => (f w i).getD (.hole w i)
    | .pair a b       => .pair (mapHoles f a) (mapHoles f b)
    | .box t          => .box (mapHoles f t)
    | .letbox b x t s => .letbox b x (mapHoles f t) (mapHoles f s)
    | .ite c t s      => .ite c (mapHoles f t) (mapHoles f s)
    | .eff k t        => .eff k (mapHoles f t)
    | .rep b k x t    => .rep b k x (mapHoles f t)
    | .lam x t        => .lam x (mapHoles f t)
    | .app g a        => .app (mapHoles f g) (mapHoles f a)
    | .beta x s a     => .beta x (mapHoles f s) (mapHoles f a)
    | .opn t          => .opn (mapHoles f t)
    | t               => t

/-- **N6. Fill-and-resume without key transport misnames nested holes.** Filling `?u` with
`(?v, 1)` and resuming names both copies of `?v` ∅ (they collide), whereas a rerun names them
{(0,0)} and {(0,1)}; with transport (`fillUniform`) resume and rerun agree. -/
theorem N6_transport_needed :
    (evalThen E₀ 40 dup2 (fillNaive 0 (.pair (.hole 1 ∅) (.const 1)))).map (instances 1 ·.1) =
      some [∅, ∅] ∧
    (eval E₀ 40 (fillUniform 0 (.pair (.hole 1 ∅) (.const 1)) dup2)).map (instances 1 ·.1) =
      some [{(0, 0)}, {(0, 1)}] ∧
    (evalThen E₀ 40 dup2 (fillUniform 0 (.pair (.hole 1 ∅) (.const 1)))).map
      (instances 1 ·.1) = some [{(0, 0)}, {(0, 1)}] := by
  decide

end Hopfkin
