-- Operational semantics: copy-tagging substitution and fuelled evaluation around holes,
-- with effect-bounded holes (running ahead only across independent effects).
import Hopfkin.Core.Syntax

namespace Hopfkin

/-- the sites an occurrence of a let-box binder `b` adds: occurrence j is site (b, j) -/
def bsite (b : Nat) : Nat → List Site := fun j => [(b, j)]
/-- a linear λ makes no copy: its occurrence adds no site -/
def lsite : Nat → List Site := fun _ => []

/-- `substG x st w k s`: replace the free occurrences of `x` in `s` by copies of closed code
`w`; the `j`-th occurrence (counting from `k`, in the order of `occ`) receives `w` tagged with
the sites `st j`. Both branches of a conditional get disjoint occurrence indices. Erasing the
tags gives ordinary substitution of closed code. -/
def substG (x : Nat) (st : Nat → List Site) (w : Tm) : Nat → Tm → Tm
  | k, .var y          => if x = y then tagC (st k) w else .var y
  | k, .pair a c       => .pair (substG x st w k a) (substG x st w (k + occ x a) c)
  | k, .box t          => .box (substG x st w k t)
  | k, .letbox c y t u =>
      .letbox c y (substG x st w k t) (if x = y then u else substG x st w (k + occ x t) u)
  | k, .ite c t u      => .ite c (substG x st w k t) (substG x st w (k + occ x t) u)
  | k, .eff e t        => .eff e (substG x st w k t)
  | k, .rep c n y t    => .rep c n y (if x = y then t else substG x st w k t)
  | k, .lam y t        => .lam y (if x = y then t else substG x st w k t)
  | k, .app f a        => .app (substG x st w k f) (substG x st w (k + occ x f) a)
  | k, .beta y s a     =>
      .beta y (if x = y then s else substG x st w k s)
        (substG x st w (k + (if x = y then 0 else occ x s)) a)
  | k, .opn t          => .opn (substG x st w k t)
  | _, t               => t

/-- let-box substitution: occurrence j of `x` bound at node `b` gets site (b, j) -/
abbrev subst (x b : Nat) (w : Tm) : Nat → Tm → Tm := substG x (bsite b) w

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
  | .lam _ t        => footAll E t
  | .app f a        => footAll E f ++ footAll E a
  | .beta _ s a     => footAll E s ++ footAll E a
  | .opn t          => footAll E t
  | _               => []

/-- Pending footprint of a partial result: what resuming it may still fire. Boxes and
functions fire nothing where they stand; holes contribute their bound; stuck or blocked code
everything. -/
def pend (E : EffCtx) : Tm → List Nat
  | .pair a b => pend E a ++ pend E b
  | .box _    => []
  | .lam _ _  => []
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

/-- the parameter and body of a function value -/
def unlam : Tm → Option (Nat × Tm)
  | .lam x s => some (x, s)
  | _        => none

theorem unlam_eq_some {r : Tm} {x : Nat} {s : Tm} : unlam r = some (x, s) ↔ r = .lam x s := by
  cases r <;> simp [unlam]

/-- indeterminate results: not a value, but may become one after filling -/
def isIndet : Tm → Bool
  | .hole _ _       => true
  | .fam _ _        => true
  | .opn _          => true
  | .app _ _        => true
  | .beta _ _ _     => true
  | .letbox _ _ _ _ => true
  | _               => false

/-- Fuelled big-step evaluation around holes, returning a partial result and the log of the
effects fired.
* Boxes are suspensions: `box t` is a value; `letbox` substitutes the suspended code, so the
  contents run once per copy, where the copy is used.
* A let-box with an indeterminate scrutinee `r` continues with `x` bound to copies of
  `open r` when nothing in `r` can fire (Hazel's liveness); otherwise it stays residual,
  since running the body would duplicate `r`'s pending effects.
* In a pair or application, later evaluation may run ahead of incomplete earlier work only
  across independent effects; otherwise it is left unevaluated.
* A function is applied only to an argument with an empty pending footprint (same rule as the
  let-box): substituting an argument whose holes may still fire effects would move or duplicate
  those effects relative to a rerun. With pure holes this is Hazel's β with indeterminates.
* `rep` evaluates the tuple of its copies.
* A family placeholder `fam u i` runs `Φ u i` (transported to instance `i`) when it is reached,
  if the family `Φ` provides one: the in-place reference for per-instance filling. Without a
  family (`eval`) it is an inert value. -/
def evalG (E : EffCtx) (Φ : Nat → Inst → Option Tm) : Nat → Tm → Option (Tm × List Nat)
  | 0, _ => none
  | _ + 1, .const k => some (.const k, [])
  | _ + 1, .var _ => none
  | n + 1, .pair a b =>
      match evalG E Φ n a with
      | none => none
      | some (ra, la) =>
          match evalG E Φ n b with
          | none => none
          | some (rb, lb) =>
              if mayRunAhead E (pend E ra) lb then some (.pair ra rb, la ++ lb)
              else some (.pair ra b, la)
  | _ + 1, .box t => some (.box t, [])
  | _ + 1, .lam x t => some (.lam x t, [])
  | n + 1, .letbox b x t u =>
      match evalG E Φ n t with
      | none => none
      | some (r, l₁) =>
          match unbox r with
          | some w =>
              match evalG E Φ n (subst x b w 0 u) with
              | some (v, l₂) => some (v, l₁ ++ l₂)
              | none => none
          | none =>
              if isIndet r then
                if (footAll E r).isEmpty then
                  match evalG E Φ n (subst x b (.opn r) 0 u) with
                  | some (v, l₂) => some (v, l₁ ++ l₂)
                  | none => none
                else some (.letbox b x r u, l₁)
              else none
  | n + 1, .app f a =>
      match evalG E Φ n f with
      | none => none
      | some (rf, lf) =>
          match evalG E Φ n a with
          | none => none
          | some (ra, la) =>
              if mayRunAhead E (pend E rf) la then
                match unlam rf with
                | some (x, s) =>
                    if (pend E ra).isEmpty then
                      match evalG E Φ n (substG x lsite ra 0 s) with
                      | none => none
                      | some (v, lb) => some (v, lf ++ la ++ lb)
                    else some (.app rf ra, lf ++ la)
                | none => if isIndet rf then some (.app rf ra, lf ++ la) else none
              else some (.app rf a, lf)
  | n + 1, .beta x s a =>
      match evalG E Φ n a with
      | none => none
      | some (ra, la) =>
          if (pend E ra).isEmpty then
            match evalG E Φ n (substG x lsite ra 0 s) with
            | none => none
            | some (v, lb) => some (v, la ++ lb)
          else some (.beta x s ra, la)
  | n + 1, .opn t =>
      match evalG E Φ n t with
      | none => none
      | some (r, l) =>
          match unbox r with
          | some w =>
              match evalG E Φ n w with
              | some (v, l') => some (v, l ++ l')
              | none => none
          | none => if isIndet r then some (.opn r, l) else none
  | n + 1, .ite c t u => evalG E Φ n (if c then t else u)
  | _ + 1, .hole u i => some (.hole u i, [])
  | n + 1, .fam u i =>
      match Φ u i with
      | some d => evalG E Φ n (transport i d)
      | none => some (.fam u i, [])
  | n + 1, .eff k t =>
      match evalG E Φ n t with
      | some (v, l) => some (v, k :: l)
      | none => none
  | n + 1, .rep b k x t => evalG E Φ n (tuple (repCopies b k x t))

/-- evaluation without a family: placeholders are inert values -/
abbrev eval (E : EffCtx) : Nat → Tm → Option (Tm × List Nat) := evalG E (fun _ _ => none)

/-- the default context: no hole may fire anything, all effects independent -/
def E₀ : EffCtx := ⟨fun _ => [], fun _ _ => true⟩

end Hopfkin
