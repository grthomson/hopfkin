-- Operational semantics: copy-tagging substitution and fuelled evaluation around holes,
-- with effect-bounded holes (running ahead only across independent effects).
import Hopfkin.Core.Syntax

namespace Hopfkin

/-- `subst x b w k s`: replace the free occurrences of `x` (bound at the let-box with node
id `b`) in `s` by copies of the closed code `w`. The `j`-th occurrence (counting from `k`, in
the traversal order of `occ`) receives `tag (b, j) w`. Both branches of a conditional get
disjoint occurrence indices, so names are branch-tagged. Erasing the tags gives ordinary
substitution of closed code. -/
def subst (x b : Nat) (w : Tm) : Nat → Tm → Tm
  | k, .var y          => if x = y then tag (b, k) w else .var y
  | k, .pair a c       => .pair (subst x b w k a) (subst x b w (k + occ x a) c)
  | k, .box t          => .box (subst x b w k t)
  | k, .letbox c y t u =>
      .letbox c y (subst x b w k t) (if x = y then u else subst x b w (k + occ x t) u)
  | k, .ite c t u      => .ite c (subst x b w k t) (subst x b w (k + occ x t) u)
  | k, .eff e t        => .eff e (subst x b w k t)
  | k, .rep c n y t    => .rep c n y (if x = y then t else subst x b w k t)
  | _, t               => t

/-- the k copies run by `rep b k x t`: copy i has index x := i and iteration site (b, i) -/
def repCopies (b k x : Nat) (t : Tm) : List Tm :=
  (List.range k).map fun i => tag (b, i) (subst x b (.const i) 0 t)

/-- Effect context: each hole name's footprint bound (labels its fillers may fire), and
independence of effect labels (symmetric; independent events commute). -/
structure EffCtx where
  bound : Nat → List Nat
  indep : Nat → Nat → Bool

/-- every label that evaluating (or filling and evaluating) a term could fire -/
def footAll (E : EffCtx) : Tm → List Nat
  | .pair a b       => footAll E a ++ footAll E b
  | .box t          => footAll E t
  | .letbox _ _ t u => footAll E t ++ footAll E u
  | .ite _ t u      => footAll E t ++ footAll E u
  | .hole u _       => E.bound u
  | .fam u _        => E.bound u
  | .eff k t        => k :: footAll E t
  | .rep _ _ _ t    => footAll E t
  | _               => []

/-- Pending footprint of a partial result: what resuming it may still fire. A box fires
nothing where it stands; holes contribute their bound; stuck or blocked code everything. -/
def pend (E : EffCtx) : Tm → List Nat
  | .pair a b => pend E a ++ pend E b
  | .box _    => []
  | .const _  => []
  | .var _    => []
  | t         => footAll E t

/-- events `l` may fire ahead of pending work with footprint `f` iff all are independent -/
def mayRunAhead (E : EffCtx) (f l : List Nat) : Bool :=
  l.all fun e => f.all fun g => E.indep e g

/-- the contents of a box value -/
def unbox : Tm → Option Tm
  | .box w => some w
  | _      => none

theorem unbox_eq_some {r w : Tm} : unbox r = some w ↔ r = .box w := by
  cases r <;> simp [unbox]

/-- a let-box scrutinee that is not yet a box, but may become one after filling -/
def isStuck : Tm → Bool
  | .hole _ _       => true
  | .fam _ _        => true
  | .letbox _ _ _ _ => true
  | _               => false

/-- Fuelled big-step evaluation around holes, returning a partial result and the log of the
effects fired. Boxes are suspensions: `box t` is a value and `letbox` substitutes the
suspended code, so the contents run once per copy, where the copy is used. A let-box whose
scrutinee is stuck stays as a residual (its body depends on the hole). In a pair, the right
component may run ahead of an incomplete left one only across independent effects;
otherwise it is left unevaluated. `rep` evaluates the tuple of its copies. -/
def eval (E : EffCtx) : Nat → Tm → Option (Tm × List Nat)
  | 0, _ => none
  | _ + 1, .const k => some (.const k, [])
  | _ + 1, .var _ => none
  | n + 1, .pair a b =>
      match eval E n a with
      | none => none
      | some (ra, la) =>
          match eval E n b with
          | none => none
          | some (rb, lb) =>
              if mayRunAhead E (pend E ra) lb then some (.pair ra rb, la ++ lb)
              else some (.pair ra b, la)
  | _ + 1, .box t => some (.box t, [])
  | n + 1, .letbox b x t u =>
      match eval E n t with
      | none => none
      | some (r, l₁) =>
          match unbox r with
          | some w =>
              match eval E n (subst x b w 0 u) with
              | some (v, l₂) => some (v, l₁ ++ l₂)
              | none => none
          | none => if isStuck r then some (.letbox b x r u, l₁) else none
  | n + 1, .ite c t u => eval E n (if c then t else u)
  | _ + 1, .hole u i => some (.hole u i, [])
  | _ + 1, .fam u i => some (.fam u i, [])
  | n + 1, .eff k t =>
      match eval E n t with
      | some (v, l) => some (v, k :: l)
      | none => none
  | n + 1, .rep b k x t => eval E n (tuple (repCopies b k x t))

/-- the default context: no hole may fire anything, all effects independent -/
def E₀ : EffCtx := ⟨fun _ => [], fun _ _ => true⟩

end Hopfkin
