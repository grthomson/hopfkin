-- Graded holes: syntax, grades, holes with site-keyed instance names
import Mathlib.Data.Finset.Basic

namespace Hopfkin

/-- A duplication site: (node id, index). For a let-box binder the index is the occurrence of
the bound variable in its body; for a `rep` node it is the iteration. Nodes are identified by
syntactic position (`number`), not by variable name. -/
abbrev Site := Nat × Nat

/-- Instance name: the set of duplication sites an instance passed through. A set, so names do
not depend on the order in which sites were added (N2). -/
abbrev Inst := Finset Site

/-- add a site to an instance name -/
def Inst.add (p : Site) (i : Inst) : Inst := insert p i

/-- add the sites of a copy chain -/
def Inst.union (i : Inst) (c : List Site) : Inst := c.foldl (fun acc p => Inst.add p acc) i

inductive Tm where
  | const  (k : Nat)
  | var    (x : Nat)
  | pair   (a b : Tm)
  | box    (t : Tm)                -- a suspension: contents run once per copy, when used
  | letbox (b x : Nat) (t u : Tm)  -- b: binder node id (see `number`); grade of x in u: `grade x u`
  | ite    (c : Bool) (t u : Tm)
  | hole   (u : Nat) (i : Inst)    -- a source hole has `i = ∅` (one instance, no sites)
  | fam    (u : Nat) (i : Inst)    -- lazy per-instance filler placeholder
  | eff    (k : Nat) (t : Tm)      -- logs k, then continues
  | rep    (b k x : Nat) (t : Tm)  -- map-like: copy i runs t with index x := i; result: k-tuple
  | lam    (x : Nat) (t : Tm)      -- linear function (graded functions: λ over boxes)
  | app    (f a : Tm)              -- application of a computed (unknown) callee
  | beta   (x : Nat) (s a : Tm)    -- `(λx. s) a`: application of a known callee
  | opn    (t : Tm)                -- the contents of `t` once it is a box (indeterminate until then)
  deriving DecidableEq

/-- k-tuples as right-nested pairs ending in `const 0` -/
def tuple : List Tm → Tm
  | [] => .const 0
  | v :: vs => .pair v (tuple vs)

/-- Numbering pass: give every let-box and `rep` a distinct node id (preorder), from `n`.
Returns the numbered term and the next free id. -/
def numberFrom : Nat → Tm → Tm × Nat
  | n, .pair a b =>
      let (a', n₁) := numberFrom n a
      let (b', n₂) := numberFrom n₁ b
      (.pair a' b', n₂)
  | n, .box t => let (t', n₁) := numberFrom n t; (.box t', n₁)
  | n, .letbox _ x t u =>
      let (t', n₁) := numberFrom (n + 1) t
      let (u', n₂) := numberFrom n₁ u
      (.letbox n x t' u', n₂)
  | n, .ite c t u =>
      let (t', n₁) := numberFrom n t
      let (u', n₂) := numberFrom n₁ u
      (.ite c t' u', n₂)
  | n, .eff k t => let (t', n₁) := numberFrom n t; (.eff k t', n₁)
  | n, .rep _ k x t => let (t', n₁) := numberFrom (n + 1) t; (.rep n k x t', n₁)
  | n, .lam x t => let (t', n₁) := numberFrom n t; (.lam x t', n₁)
  | n, .app f a =>
      let (f', n₁) := numberFrom n f
      let (a', n₂) := numberFrom n₁ a
      (.app f' a', n₂)
  | n, .beta x s a =>
      let (s', n₁) := numberFrom n s
      let (a', n₂) := numberFrom n₁ a
      (.beta x s' a', n₂)
  | n, .opn t => let (t', n₁) := numberFrom n t; (.opn t', n₁)
  | n, t => (t, n)

def number (t : Tm) : Tm := (numberFrom 0 t).1

/-- Syntactic count of free occurrences of `x`. This is NOT the grade; it numbers
occurrences (the index of a binder site). -/
def occ (x : Nat) : Tm → Nat
  | .var y          => if x = y then 1 else 0
  | .pair a b       => occ x a + occ x b
  | .box t          => occ x t
  | .letbox _ y t u => occ x t + (if x = y then 0 else occ x u)
  | .ite _ t u      => occ x t + occ x u
  | .eff _ t        => occ x t
  | .rep _ _ y t    => if x = y then 0 else occ x t
  | .lam y t        => if x = y then 0 else occ x t
  | .app f a        => occ x f + occ x a
  | .beta y s a     => (if x = y then 0 else occ x s) + occ x a
  | .opn t          => occ x t
  | _               => 0

/-- Grade of `x`, as graded typing computes it: promotion scales the context's grades. An
occurrence inside the bound term of `letbox y = t in u` counts `grade y u` times, inside a
`rep` body k times, and inside the argument of a known callee `(λy. s) a` `grade y s` times.
For an unknown callee the grade comes from its type (T0), not from this function. -/
def grade (x : Nat) : Tm → Nat
  | .var y              => if x = y then 1 else 0
  | .pair a b           => grade x a + grade x b
  | .box t              => grade x t
  | .letbox _ y t u     => grade x t * grade y u + (if x = y then 0 else grade x u)
  | .ite _ t u          => grade x t + grade x u
  | .eff _ t            => grade x t
  | .rep _ k y t        => if x = y then 0 else k * grade x t
  | .lam y t            => if x = y then 0 else grade x t
  | .beta y s a         => grade x a * grade y s + (if x = y then 0 else grade x s)
  | .app f a            => grade x f + grade x a
  | .opn t              => grade x t
  | _                   => 0

/-- add duplication site `p` to the name of every hole and family placeholder -/
def tag (p : Site) : Tm → Tm
  | .const k        => .const k
  | .var x          => .var x
  | .pair a b       => .pair (tag p a) (tag p b)
  | .box t          => .box (tag p t)
  | .letbox b x t u => .letbox b x (tag p t) (tag p u)
  | .ite c t u      => .ite c (tag p t) (tag p u)
  | .hole u i       => .hole u (i.add p)
  | .fam u i        => .fam u (i.add p)
  | .eff k t        => .eff k (tag p t)
  | .rep b k x t    => .rep b k x (tag p t)
  | .lam x t        => .lam x (tag p t)
  | .app f a        => .app (tag p f) (tag p a)
  | .beta x s a     => .beta x (tag p s) (tag p a)
  | .opn t          => .opn (tag p t)

/-- apply `f` to every instance name in a term -/
def mapNames (f : Inst → Inst) : Tm → Tm
  | .pair a b       => .pair (mapNames f a) (mapNames f b)
  | .box t          => .box (mapNames f t)
  | .letbox b x t u => .letbox b x (mapNames f t) (mapNames f u)
  | .ite c t u      => .ite c (mapNames f t) (mapNames f u)
  | .hole u i       => .hole u (f i)
  | .fam u i        => .fam u (f i)
  | .eff k t        => .eff k (mapNames f t)
  | .rep b k x t    => .rep b k x (mapNames f t)
  | .lam x t        => .lam x (mapNames f t)
  | .app g a        => .app (mapNames f g) (mapNames f a)
  | .beta x s a     => .beta x (mapNames f s) (mapNames f a)
  | .opn t          => .opn (mapNames f t)
  | t               => t

/-- key transport (nest δ): a filler placed at instance `i` inherits `i`'s sites, so holes
inside the filler are named as a rerun would name them -/
def transport (i : Inst) (d : Tm) : Tm := mapNames (· ∪ i) d

/-- add every site of a chain -/
def tagC (c : List Site) (w : Tm) : Tm := c.foldl (fun t p => tag p t) w

/-- values: evaluated data; boxes and functions are values whatever their bodies -/
def IsVal : Tm → Prop
  | .const _  => True
  | .pair a b => IsVal a ∧ IsVal b
  | .box _    => True
  | .lam _ _  => True
  | .hole _ _ => True
  | .fam _ _  => True
  | _         => False

/-- no free variables -/
def Closed (t : Tm) : Prop := ∀ y, occ y t = 0

/-- conditional-free terms -/
def NoIte : Tm → Prop
  | .pair a b       => NoIte a ∧ NoIte b
  | .box t          => NoIte t
  | .letbox _ _ t u => NoIte t ∧ NoIte u
  | .ite _ _ _      => False
  | .eff _ t        => NoIte t
  | .rep _ _ _ t    => NoIte t
  | .lam _ t        => NoIte t
  | .app f a        => NoIte f ∧ NoIte a
  | .beta _ s a     => NoIte s ∧ NoIte a
  | .opn t          => NoIte t
  | _               => True

/-- Known callees: no application of a computed function (only `beta`). Exact static
prediction of instance *names* needs this; counts survive for unknown callees via types (T0). -/
def Known : Tm → Prop
  | .pair a b         => Known a ∧ Known b
  | .box t            => Known t
  | .letbox _ _ t u   => Known t ∧ Known u
  | .ite _ t u        => Known t ∧ Known u
  | .eff _ t          => Known t
  | .rep _ _ _ t      => Known t
  | .lam _ t          => Known t
  | .beta _ s a       => Known s ∧ Known a
  | .app _ _          => False
  | .opn t            => Known t
  | _                 => True

end Hopfkin
