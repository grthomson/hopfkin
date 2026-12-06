-- Operational semantics: copy-tagging substitution and fuelled big-step evaluation
import Hopfkin.Core.Syntax

namespace Hopfkin

/-- `subst x b w k s`: replace the free occurrences of `x` (bound at the let-box with node
id `b`) in `s` by copies of `w`. The `j`-th occurrence (counting from `k`, in the traversal
order of `occ`) receives `tag (b, j) w`: its instances record duplication site (b, j). Both
branches of a conditional get disjoint occurrence indices, so names are branch-tagged.
Erasing the tags gives ordinary capture-free substitution of a closed value. -/
def subst (x b : Nat) (w : Tm) : Nat → Tm → Tm
  | k, .var y          => if x = y then tag (b, k) w else .var y
  | k, .pair a c       => .pair (subst x b w k a) (subst x b w (k + occ x a) c)
  | k, .box t          => .box (subst x b w k t)
  | k, .letbox c y t u =>
      .letbox c y (subst x b w k t) (if x = y then u else subst x b w (k + occ x t) u)
  | k, .ite c t u      => .ite c (subst x b w k t) (subst x b w (k + occ x t) u)
  | k, .eff e t        => .eff e (subst x b w k t)
  | k, .rep c n t      => .rep c n (subst x b w k t)
  | _, t               => t

/-- Fuelled big-step call-by-value evaluation, returning a value and the effect log.
`box` is eager: its contents are evaluated once, and `letbox` copies the resulting value.
So effects inside a box run once, not once per copy. -/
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
  | n + 1, .letbox b x t u =>
      match eval n t with
      | some (.box w, l₁) =>
          match eval n (subst x b w 0 u) with
          | some (r, l₂) => some (r, l₁ ++ l₂)
          | none => none
      | _ => none
  | n + 1, .ite c t u => eval n (if c then t else u)
  | _ + 1, .hole u i => some (.hole u i, [])
  | _ + 1, .fam u i => some (.fam u i, [])
  | n + 1, .eff k t =>
      match eval n t with
      | some (v, l) => some (v, k :: l)
      | none => none
  | n + 1, .rep b k t =>
      -- the body runs k times; `eval` is deterministic, so every run gives the same value and
      -- log: evaluate once, replicate the log, and tag copy i with iteration site (b, i)
      if k = 0 then some (.const 0, []) else
      match eval n t with
      | some (v, l) =>
          some (tuple ((List.range k).map fun i => tag (b, i) v), (List.replicate k l).flatten)
      | none => none

end Hopfkin
