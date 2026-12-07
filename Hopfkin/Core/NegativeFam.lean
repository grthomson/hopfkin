-- N8: with positional keys, per-instance families are applied to the wrong copies.
import Hopfkin.Core.Alt
import Hopfkin.Core.Fill

namespace Hopfkin

/-- `evalWith` with an in-place family: a placeholder `fam u i` runs `Φ u i` when reached -/
def evalFam (eagerBox : Bool) (add : Site → Inst → Inst) (Φ : Nat → Inst → Option Tm) :
    Nat → Tm → Option Tm
  | 0, _ => none
  | _ + 1, .const k => some (.const k)
  | _ + 1, .var _ => none
  | n + 1, .pair a b =>
      match evalFam eagerBox add Φ n a, evalFam eagerBox add Φ n b with
      | some va, some vb => some (.pair va vb)
      | _, _ => none
  | n + 1, .box t =>
      if eagerBox then (evalFam eagerBox add Φ n t).map .box else some (.box t)
  | n + 1, .letbox b x t u =>
      match evalFam eagerBox add Φ n t with
      | some (.box w) => evalFam eagerBox add Φ n (substWith add x b w 0 u)
      | _ => none
  | n + 1, .ite c t u => evalFam eagerBox add Φ n (if c then t else u)
  | _ + 1, .hole u i => some (.hole u i)
  | n + 1, .fam u i =>
      match Φ u i with
      | some d => evalFam eagerBox add Φ n d
      | none => some (.fam u i)
  | n + 1, .eff _ t => evalFam eagerBox add Φ n t
  | _ + 1, .lam x t => some (.lam x t)
  | n + 1, .beta x s a =>
      match evalFam eagerBox add Φ n a with
      | some va => evalFam eagerBox add Φ n (lsubstWith x va s)
      | none => none
  | n + 1, .app f a =>
      match evalFam eagerBox add Φ n f, evalFam eagerBox add Φ n a with
      | some (.lam x s), some va => evalFam eagerBox add Φ n (lsubstWith x va s)
      | _, _ => none
  | n + 1, .opn t =>
      match evalFam eagerBox add Φ n t with
      | some (.box w) => evalFam eagerBox add Φ n w
      | _ => none
  | n + 1, .rep b k x t =>
      evalFam eagerBox add Φ n
        (tuple ((List.range k).map fun i => tagWith add (b, i) (substWith add x b (.const i) 0 t)))

/-- the N8 witness: a hole copied by two nested let-boxes, its copies filled by a family -/
def n8 : Tm := defer 0 (number (.letbox 0 0
  (.box (.letbox 0 1 (.box (.hole 0 ∅)) (.pair (.var 1) (.var 1)))) (.pair (.var 0) (.var 0))))

/-- a family that records which key it was called with (by planting it on a marker hole) -/
def n8Family : Nat → Inst → Option Tm := fun w i => if w = 0 then some (.hole 9 i) else none

/-- **N8. With positional keys, per-instance families are applied to the wrong copies.** The
in-place reference run inner-first and outer-first (the order in which a rerun and a resume
meet a hole's duplication sites differs exactly like this, e.g. when a partial run copied a
stuck scrutinee before its filler ran) calls the family with different keys at the same copy
under positional names, so different copies receive different fillers. With site-keyed names
the family is called identically. -/
theorem N8_positional_families :
    (evalFam false Inst.addPos n8Family 40 n8).map (instances 9) ≠
      (evalFam true Inst.addPos n8Family 40 n8).map (instances 9) ∧
    (evalFam false Inst.add n8Family 40 n8).map (instances 9) =
      (evalFam true Inst.add n8Family 40 n8).map (instances 9) := by
  decide

end Hopfkin
