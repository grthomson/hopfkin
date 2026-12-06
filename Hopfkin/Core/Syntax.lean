-- Graded holes: syntax, grades, holes with site-keyed instance names
namespace Hopfkin

/-- A duplication site: (node id of the let-box binder, index of the binder's occurrence in
its body). Binders are identified by syntactic position (`number`), not by variable name. -/
abbrev Site := Nat × Nat

/-- Instance name: the set of duplication sites an instance passed through, kept as a
sorted duplicate-free list so that names do not depend on the order sites were added. -/
abbrev Inst := List Site

def siteLt (p q : Site) : Bool := p.1 < q.1 || (p.1 == q.1 && p.2 < q.2)

/-- add a site to an instance name (ordered insertion, no duplicates) -/
def Inst.add (p : Site) : Inst → Inst
  | [] => [p]
  | q :: qs => if p = q then q :: qs else if siteLt p q then p :: q :: qs else q :: Inst.add p qs

/-- add the sites of a copy chain, in order -/
def Inst.union (i : Inst) (c : List Site) : Inst := c.foldl (fun acc p => Inst.add p acc) i

inductive Tm where
  | const  (k : Nat)
  | var    (x : Nat)
  | pair   (a b : Tm)
  | box    (t : Tm)
  | letbox (b x : Nat) (t u : Tm)  -- b: binder node id (see `number`); grade of x in u: `grade x u`
  | ite    (c : Bool) (t u : Tm)
  | hole   (u : Nat) (i : Inst)    -- a source hole has `i = []` (one instance, no sites)
  | fam    (u : Nat) (i : Inst)    -- lazy per-instance filler placeholder
  | eff    (k : Nat) (t : Tm)      -- logs k, then continues
  | rep    (b k : Nat) (t : Tm)    -- run the body k times (map-like); b: node id; result: k-tuple
  deriving Repr, DecidableEq

/-- k-tuples as right-nested pairs ending in `const 0` -/
def tuple : List Tm → Tm
  | [] => .const 0
  | v :: vs => .pair v (tuple vs)

/-- Numbering pass: give every let-box a distinct node id (preorder), starting from `n`.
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
  | n, .rep _ k t => let (t', n₁) := numberFrom (n + 1) t; (.rep n k t', n₁)
  | n, t => (t, n)

def number (t : Tm) : Tm := (numberFrom 0 t).1

/-- Syntactic count of free occurrences of `x`. This is NOT the grade; it is used only to
number occurrences (the second component of a site). -/
def occ (x : Nat) : Tm → Nat
  | .var y          => if x = y then 1 else 0
  | .pair a b       => occ x a + occ x b
  | .box t          => occ x t
  | .letbox _ y t u => occ x t + (if x = y then 0 else occ x u)
  | .ite _ t u      => occ x t + occ x u
  | .eff _ t        => occ x t
  | .rep _ _ t      => occ x t
  | _               => 0

/-- Grade of `x`, as graded typing computes it: promotion scales the context's grades, so an
occurrence inside the bound term of `letbox y = t in u` counts `grade y u` times. Equivalently,
the sum over occurrences of the product of the multiplicities of the enclosing boxes. -/
def grade (x : Nat) : Tm → Nat
  | .var y          => if x = y then 1 else 0
  | .pair a b       => grade x a + grade x b
  | .box t          => grade x t
  | .letbox _ y t u => grade x t * grade y u + (if x = y then 0 else grade x u)
  | .ite _ t u      => grade x t + grade x u
  | .eff _ t        => grade x t
  | .rep _ k t      => k * grade x t
  | _               => 0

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
  | .rep b k t      => .rep b k (tag p t)

/-- values: closed normal forms; holes are values (evaluation around holes) -/
def IsVal : Tm → Prop
  | .const _  => True
  | .pair a b => IsVal a ∧ IsVal b
  | .box t    => IsVal t
  | .hole _ _ => True
  | .fam _ _  => True
  | _         => False

/-- conditional-free terms -/
def NoIte : Tm → Prop
  | .pair a b       => NoIte a ∧ NoIte b
  | .box t          => NoIte t
  | .letbox _ _ t u => NoIte t ∧ NoIte u
  | .ite _ _ _      => False
  | .eff _ t        => NoIte t
  | .rep _ _ t      => NoIte t
  | _               => True

end Hopfkin
