-- Rejected designs, kept executable so the negative results (NegativeThm.lean) can refer to
-- them. Nothing here is part of the calculus; the semantics is `eval` in Eval.lean.
import Hopfkin.Core.Instances
import Mathlib.Logic.Equiv.Nat
import Mathlib.Data.Finset.Card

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
  | .rep b k _ t    => cross (staticNaive u t) (iters b k)
  | .lam _ t        => staticNaive u t
  | .app f a        => staticNaive u f ++ staticNaive u a
  | .beta _ s a     => staticNaive u s ++ staticNaive u a
  | .opn t          => staticNaive u t
  | _               => []

/-- Positional naming: the site is appended at the next position. An ordered path is stored
as its graph {(position, code of site)}, so it fits the same `Finset` type faithfully. -/
def Inst.addPos (p : Site) (i : Inst) : Inst := insert (i.card, Nat.pair p.1 p.2) i

/-- `tag` with a pluggable naming discipline -/
def tagWith (add : Site → Inst → Inst) (p : Site) : Tm → Tm
  | .pair a b       => .pair (tagWith add p a) (tagWith add p b)
  | .box t          => .box (tagWith add p t)
  | .letbox b x t u => .letbox b x (tagWith add p t) (tagWith add p u)
  | .ite c t u      => .ite c (tagWith add p t) (tagWith add p u)
  | .hole u i       => .hole u (add p i)
  | .fam u i        => .fam u (add p i)
  | .eff k t        => .eff k (tagWith add p t)
  | .rep b k x t    => .rep b k x (tagWith add p t)
  | .lam x t        => .lam x (tagWith add p t)
  | .app f a        => .app (tagWith add p f) (tagWith add p a)
  | .beta x s a     => .beta x (tagWith add p s) (tagWith add p a)
  | .opn t          => .opn (tagWith add p t)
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
  | k, .rep c n y t    => .rep c n y (if x = y then t else substWith add x b w k t)
  | k, .lam y t        => .lam y (if x = y then t else substWith add x b w k t)
  | k, .app f a        => .app (substWith add x b w k f) (substWith add x b w (k + occ x f) a)
  | k, .beta y s a     =>
      .beta y (if x = y then s else substWith add x b w k s)
        (substWith add x b w (k + (if x = y then 0 else occ x s)) a)
  | k, .opn t          => .opn (substWith add x b w k t)
  | _, t               => t

/-- linear substitution (no copy, no site) -/
def lsubstWith (x : Nat) (w : Tm) : Tm → Tm := substWith (fun _ i => i) x 0 w 0

/-- Pure evaluation under a strategy and a naming discipline (no holes are filled, nothing
blocks). `eagerBox = false` is the semantics: boxes are suspensions, so a hole meets the
outer copy site before the inner one. `eagerBox = true` evaluates box contents at
construction (inner-first). On pure terms both give the same values up to names. -/
def evalWith (eagerBox : Bool) (add : Site → Inst → Inst) : Nat → Tm → Option Tm
  | 0, _ => none
  | _ + 1, .const k => some (.const k)
  | _ + 1, .var _ => none
  | n + 1, .pair a b =>
      match evalWith eagerBox add n a, evalWith eagerBox add n b with
      | some va, some vb => some (.pair va vb)
      | _, _ => none
  | n + 1, .box t =>
      if eagerBox then (evalWith eagerBox add n t).map .box else some (.box t)
  | n + 1, .letbox b x t u =>
      match evalWith eagerBox add n t with
      | some (.box w) => evalWith eagerBox add n (substWith add x b w 0 u)
      | _ => none
  | n + 1, .ite c t u => evalWith eagerBox add n (if c then t else u)
  | _ + 1, .hole u i => some (.hole u i)
  | _ + 1, .fam u i => some (.fam u i)
  | n + 1, .eff _ t => evalWith eagerBox add n t
  | _ + 1, .lam x t => some (.lam x t)
  | n + 1, .beta x s a =>
      match evalWith eagerBox add n a with
      | some va => evalWith eagerBox add n (lsubstWith x va s)
      | none => none
  | n + 1, .app f a =>
      match evalWith eagerBox add n f, evalWith eagerBox add n a with
      | some (.lam x s), some va => evalWith eagerBox add n (lsubstWith x va s)
      | _, _ => none
  | n + 1, .opn t =>
      match evalWith eagerBox add n t with
      | some (.box w) => evalWith eagerBox add n w
      | _ => none
  | n + 1, .rep b k x t =>
      evalWith eagerBox add n
        (tuple ((List.range k).map fun i => tagWith add (b, i) (substWith add x b (.const i) 0 t)))

-- sanity: suspensions with site-keyed names reproduce the semantics
#guard evalWith false Inst.add 30 cex == (eval E₀ 30 cex).map (·.1)
#guard evalWith false Inst.add 30 shadow == (eval E₀ 30 shadow).map (·.1)

end Hopfkin
