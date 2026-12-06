-- Rejected designs, kept executable so the negative results (NegativeThm.lean) can refer to
-- them. Nothing here is part of the calculus; the semantics is `eval` in Eval.lean.
import Hopfkin.Core.Fill

namespace Hopfkin

/-- Naive static set: the copy count of a let-box is the syntactic occurrence count `occ`,
with one flat site per occurrence (no promotion). -/
def staticNaive (u : Nat) : Tm → List Inst
  | .pair a b       => staticNaive u a ++ staticNaive u b
  | .box t          => staticNaive u t
  | .letbox b y t s =>
      cross (staticNaive u t) ((List.range (occ y s)).map fun j => [(b, j)]) ++ staticNaive u s
  | .ite _ t s      => staticNaive u t ++ staticNaive u s
  | .hole w i       => if w = u then [i] else []
  | .eff _ t        => staticNaive u t
  | .rep b k t      => cross (staticNaive u t) (iters b k)
  | _               => []

/-- Positional naming: append the site in the order duplications happen. -/
def Inst.addPos (p : Site) (i : Inst) : Inst := i ++ [p]

/-- `tag` with a pluggable naming discipline -/
def tagWith (add : Site → Inst → Inst) (p : Site) : Tm → Tm
  | .pair a b       => .pair (tagWith add p a) (tagWith add p b)
  | .box t          => .box (tagWith add p t)
  | .letbox b x t u => .letbox b x (tagWith add p t) (tagWith add p u)
  | .ite c t u      => .ite c (tagWith add p t) (tagWith add p u)
  | .hole u i       => .hole u (add p i)
  | .fam u i        => .fam u (add p i)
  | .eff k t        => .eff k (tagWith add p t)
  | .rep b k t      => .rep b k (tagWith add p t)
  | t               => t

/-- `subst` with a pluggable naming discipline -/
def substWith (add : Site → Inst → Inst) (x b : Nat) (w : Tm) : Nat → Tm → Tm
  | k, .var y          => if x = y then tagWith add (b, k) w else .var y
  | k, .pair a c       => .pair (substWith add x b w k a) (substWith add x b w (k + occ x a) c)
  | k, .box t          => .box (substWith add x b w k t)
  | k, .letbox c y t u =>
      .letbox c y (substWith add x b w k t)
        (if x = y then u else substWith add x b w (k + occ x t) u)
  | k, .ite c t u      => .ite c (substWith add x b w k t) (substWith add x b w (k + occ x t) u)
  | k, .eff e t        => .eff e (substWith add x b w k t)
  | k, .rep c n t      => .rep c n (substWith add x b w k t)
  | _, t               => t

/-- Evaluation under a strategy and a naming discipline. `lazyBox = false` is inner-first
(the semantics, `eval`); `lazyBox = true` is outer-first: box contents are copied as code and
evaluated per copy. The two agree on values of pure terms; they differ in the order in which
a hole meets its duplication sites. -/
def evalWith (lazyBox : Bool) (add : Site → Inst → Inst) : Nat → Tm → Option (Tm × List Nat)
  | 0, _ => none
  | _ + 1, .const k => some (.const k, [])
  | _ + 1, .var _ => none
  | n + 1, .pair a b =>
      match evalWith lazyBox add n a, evalWith lazyBox add n b with
      | some (va, la), some (vb, lb) => some (.pair va vb, la ++ lb)
      | _, _ => none
  | n + 1, .box t =>
      if lazyBox then some (.box t, []) else
      match evalWith lazyBox add n t with
      | some (v, l) => some (.box v, l)
      | none => none
  | n + 1, .letbox b x t u =>
      match evalWith lazyBox add n t with
      | some (.box w, l₁) =>
          match evalWith lazyBox add n (substWith add x b w 0 u) with
          | some (r, l₂) => some (r, l₁ ++ l₂)
          | none => none
      | _ => none
  | n + 1, .ite c t u => evalWith lazyBox add n (if c then t else u)
  | _ + 1, .hole u i => some (.hole u i, [])
  | _ + 1, .fam u i => some (.fam u i, [])
  | n + 1, .eff k t =>
      match evalWith lazyBox add n t with
      | some (v, l) => some (v, k :: l)
      | none => none
  | n + 1, .rep b k t =>
      if k = 0 then some (.const 0, []) else
      match evalWith lazyBox add n t with
      | some (v, l) =>
          some (tuple ((List.range k).map fun i => tagWith add (b, i) v),
            (List.replicate k l).flatten)
      | none => none

-- sanity: inner-first with site-keyed names reproduces the semantics
#guard evalWith false Inst.add 20 cex == eval 20 cex
#guard evalWith false Inst.add 20 shadow == eval 20 shadow

end Hopfkin
