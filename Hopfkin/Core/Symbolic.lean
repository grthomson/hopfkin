-- Symbolic grades: `rep` counts as polynomials in size variables (definitions and checks).
-- The core (`eval`) only ever sees concrete counts; sizes are substituted by `instantiate`.
import Hopfkin.Core.Instances

namespace Hopfkin

/-- polynomials in size variables, with natural coefficients -/
inductive Poly where
  | const (n : Nat)
  | var   (z : Nat)
  | add   (p q : Poly)
  | mul   (p q : Poly)
  deriving Repr, DecidableEq

def Poly.eval (ρ : Nat → Nat) : Poly → Nat
  | .const n => n
  | .var z   => ρ z
  | .add p q => p.eval ρ + q.eval ρ
  | .mul p q => p.eval ρ * q.eval ρ

/-- size annotation: the iteration count of each `rep` node (by node id), as a polynomial -/
abbrev Sizes := Nat → Poly

/-- substitute a size assignment `ρ`: each `rep b _ t` runs `(sz b).eval ρ` times -/
def instantiate (sz : Sizes) (ρ : Nat → Nat) : Tm → Tm
  | .pair a b       => .pair (instantiate sz ρ a) (instantiate sz ρ b)
  | .box t          => .box (instantiate sz ρ t)
  | .letbox b x t u => .letbox b x (instantiate sz ρ t) (instantiate sz ρ u)
  | .ite c t u      => .ite c (instantiate sz ρ t) (instantiate sz ρ u)
  | .eff k t        => .eff k (instantiate sz ρ t)
  | .rep b _ x t    => .rep b ((sz b).eval ρ) x (instantiate sz ρ t)
  | .lam x t        => .lam x (instantiate sz ρ t)
  | .app f a        => .app (instantiate sz ρ f) (instantiate sz ρ a)
  | .beta x s a     => .beta x (instantiate sz ρ s) (instantiate sz ρ a)
  | .opn t          => .opn (instantiate sz ρ t)
  | t               => t

/-- symbolic grade: `grade`, with each `rep` multiplying by its size polynomial -/
def sgrade (sz : Sizes) (x : Nat) : Tm → Poly
  | .var y          => if x = y then .const 1 else .const 0
  | .pair a b       => .add (sgrade sz x a) (sgrade sz x b)
  | .box t          => sgrade sz x t
  | .letbox _ y t u =>
      .add (.mul (sgrade sz x t) (sgrade sz y u)) (if x = y then .const 0 else sgrade sz x u)
  | .ite _ t u      => .add (sgrade sz x t) (sgrade sz x u)
  | .eff _ t        => sgrade sz x t
  | .rep b _ y t    => if x = y then .const 0 else .mul (sz b) (sgrade sz x t)
  | .lam y t        => if x = y then .const 0 else sgrade sz x t
  | .beta y s a     =>
      .add (.mul (sgrade sz x a) (sgrade sz y s)) (if x = y then .const 0 else sgrade sz x s)
  | .app f a        => .add (sgrade sz x f) (sgrade sz x a)
  | .opn t          => sgrade sz x t
  | _               => .const 0

/-- symbolic size of the static instance set of hole `u` -/
def scount (sz : Sizes) (u : Nat) : Tm → Poly
  | .pair a b       => .add (scount sz u a) (scount sz u b)
  | .box t          => scount sz u t
  | .letbox _ y t s => .add (.mul (scount sz u t) (sgrade sz y s)) (scount sz u s)
  | .ite _ t s      => .add (scount sz u t) (scount sz u s)
  | .hole w _       => if w = u then .const 1 else .const 0
  | .eff _ t        => scount sz u t
  | .rep b _ _ t    => .mul (scount sz u t) (sz b)
  | .lam _ t        => scount sz u t
  | .beta y s a     => .add (.mul (scount sz u a) (sgrade sz y s)) (scount sz u s)
  | .app f a        => .add (scount sz u f) (scount sz u a)
  | .opn t          => scount sz u t
  | _               => .const 0

/-! ### Executable checks -/

/-- `letbox x = box(?u) in rep[z] ((x, x))`: the hole gets 2z instances -/
private def symEx : Tm :=
  number (.letbox 0 0 (.box (.hole 0 ∅)) (.rep 0 0 9 (.pair (.var 0) (.var 0))))
private def symSz : Sizes := fun b => if b = 1 then .var 0 else .const 0

#guard [0, 1, 2, 5, 9].all fun z =>
  (eval E₀ 80 (instantiate symSz (fun _ => z) symEx)).map (instances 0 ·.1 |>.length)
    == some ((scount symSz 0 symEx).eval (fun _ => z))
#guard (scount symSz 0 symEx).eval (fun _ => 5) == 10

end Hopfkin
