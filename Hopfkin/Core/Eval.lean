-- Copy-tagging substitution and fuelled evaluation with an effect log
import Hopfkin.Core.Syntax

namespace Hopfkin

/-- `subst x w k s`: replace the free occurrences of `x` in `s` by copies of `w`. The `j`-th
occurrence (counting from `k`, in the traversal order of `occ`) receives `tag (x, j) w`:
its instances record duplication site (x, j). Both branches of a conditional get disjoint
occurrence indices, so names are branch-tagged. -/
def subst (x : Nat) (w : Tm) : Nat → Tm → Tm
  | k, .var y        => if x = y then tag (x, k) w else .var y
  | k, .pair a b     => .pair (subst x w k a) (subst x w (k + occ x a) b)
  | k, .box t        => .box (subst x w k t)
  | k, .letbox y t u =>
      .letbox y (subst x w k t) (if x = y then u else subst x w (k + occ x t) u)
  | k, .ite b t u    => .ite b (subst x w k t) (subst x w (k + occ x t) u)
  | k, .eff e t      => .eff e (subst x w k t)
  | _, t             => t

/-- Fuelled evaluation, returning a value and the effect log.
`box` is eager: its contents are evaluated once, and `letbox` copies the resulting value.
So effects inside a box run once, not once per copy (needed for Theorem 3). -/
def eval : Nat → Tm → Option (Tm × List Nat)
  | 0, _ => none
  | _ + 1, .const k => some (.const k, [])
  | _ + 1, .var _ => none
  | n + 1, .pair a b =>
      match eval n a, eval n b with
      | some (va, la), some (vb, lb) => some (.pair va vb, la ++ lb)
      | _, _ => none
  | n + 1, .box t =>
      match eval n t with
      | some (v, l) => some (.box v, l)
      | none => none
  | n + 1, .letbox x t u =>
      match eval n t with
      | some (.box w, l₁) =>
          match eval n (subst x w 0 u) with
          | some (r, l₂) => some (r, l₁ ++ l₂)
          | none => none
      | _ => none
  | n + 1, .ite b t u => eval n (if b then t else u)
  | _ + 1, .hole u i => some (.hole u i, [])
  | _ + 1, .fam u i => some (.fam u i, [])
  | n + 1, .eff k t =>
      match eval n t with
      | some (v, l) => some (v, k :: l)
      | none => none

end Hopfkin
