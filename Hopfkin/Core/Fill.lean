-- Filling: uniform and per-instance, fresh and resume (executable; theorems in FillThm.lean)
import Hopfkin.Core.Instances

namespace Hopfkin

/-- uniform fill [[d/u]]: every instance of hole `u` receives the same filler `d` -/
def fillUniform (u : Nat) (d : Tm) : Tm → Tm
  | .hole w i       => if w = u then d else .hole w i
  | .pair a b       => .pair (fillUniform u d a) (fillUniform u d b)
  | .box t          => .box (fillUniform u d t)
  | .letbox b x t s => .letbox b x (fillUniform u d t) (fillUniform u d s)
  | .ite c t s      => .ite c (fillUniform u d t) (fillUniform u d s)
  | .eff k t        => .eff k (fillUniform u d t)
  | .rep b k t      => .rep b k (fillUniform u d t)
  | t               => t

/-- per-instance fill [[F/u]]: instance `i` of hole `u` receives `F i` -/
def fillFamily (u : Nat) (F : Inst → Tm) : Tm → Tm
  | .hole w i       => if w = u then F i else .hole w i
  | .pair a b       => .pair (fillFamily u F a) (fillFamily u F b)
  | .box t          => .box (fillFamily u F t)
  | .letbox b x t s => .letbox b x (fillFamily u F t) (fillFamily u F s)
  | .ite c t s      => .ite c (fillFamily u F t) (fillFamily u F s)
  | .eff k t        => .eff k (fillFamily u F t)
  | .rep b k t      => .rep b k (fillFamily u F t)
  | t               => t

/-- defer hole `u` to a lazy family placeholder (named and copied exactly like the hole) -/
def defer (u : Nat) : Tm → Tm
  | .hole w i       => if w = u then .fam w i else .hole w i
  | .pair a b       => .pair (defer u a) (defer u b)
  | .box t          => .box (defer u t)
  | .letbox b x t s => .letbox b x (defer u t) (defer u s)
  | .ite c t s      => .ite c (defer u t) (defer u s)
  | .eff k t        => .eff k (defer u t)
  | .rep b k t      => .rep b k (defer u t)
  | t               => t

/-- force the lazy family `F` at every placeholder of `u` -/
def force (u : Nat) (F : Inst → Tm) : Tm → Tm
  | .fam w i        => if w = u then F i else .fam w i
  | .pair a b       => .pair (force u F a) (force u F b)
  | .box t          => .box (force u F t)
  | .letbox b x t s => .letbox b x (force u F t) (force u F s)
  | .ite c t s      => .ite c (force u F t) (force u F s)
  | .eff k t        => .eff k (force u F t)
  | .rep b k t      => .rep b k (force u F t)
  | t               => t

/-- evaluate, transform the value, continue evaluating; logs concatenate -/
def evalThen (n : Nat) (t : Tm) (g : Tm → Tm) : Option (Tm × List Nat) :=
  match eval n t with
  | some (v, l₁) =>
      match eval n (g v) with
      | some (r, l₂) => some (r, l₁ ++ l₂)
      | none => none
  | none => none

/-- fresh: fill the source, then evaluate from scratch -/
def freshUniform (n u : Nat) (d t : Tm) := eval n (fillUniform u d t)
/-- naive resume (Hazel's operation): evaluate around the hole, fill every instance, resume -/
def resumeUniform (n u : Nat) (d t : Tm) := evalThen n t (fillUniform u d)

/-- shared resume: run the filler once (if any instance exists), plug its value everywhere -/
def resumeShared (n u : Nat) (d t : Tm) : Option (Tm × List Nat) :=
  match eval n t with
  | some (v, l₁) =>
      if instances u v = [] then some (v, l₁) else
      match eval n d with
      | some (dv, ld) =>
          match eval n (fillUniform u dv v) with
          | some (r, l₂) => some (r, l₁ ++ ld ++ l₂)
          | none => none
      | none => none
  | none => none

/-- per-instance resume: evaluate around the hole, give each instance its own filler -/
def resumeFamily (n u : Nat) (F : Inst → Tm) (t : Tm) := evalThen n t (fillFamily u F)
/-- per-instance fresh: defer the hole to a lazy family, evaluate, force at the end -/
def freshFamily (n u : Nat) (F : Inst → Tm) (t : Tm) := evalThen n (defer u t) (force u F)

/-! ### Executable checks -/

private def dup : Tm := number (.letbox 0 0 (.box (.hole 0 [])) (.pair (.var 0) (.var 0)))
private def dEff : Tm := .eff 5 (.const 1)
private def c1 : Tm := .const 1

-- pure (copyable) filler: resume = fresh (Hazel's theorem)
#guard resumeUniform 20 0 c1 dup == freshUniform 20 0 c1 dup

-- effectful filler: naive resume fires the effect |I(u)| = 2 times, fresh once (Thm 4a)
#guard resumeUniform 20 0 dEff dup == some (.pair c1 c1, [5, 5])
#guard freshUniform 20 0 dEff dup == some (.pair c1 c1, [5])
-- shared resume agrees with fresh
#guard resumeShared 20 0 dEff dup == freshUniform 20 0 dEff dup

-- nested duplication (cex): 2 instances, same picture
#guard (resumeUniform 20 0 dEff cex).map (·.2) == some [5, 5]
#guard (freshUniform 20 0 dEff cex).map (·.2) == some [5]
#guard resumeShared 20 0 dEff cex == freshUniform 20 0 dEff cex

-- weakening: fresh runs the filler although its value is discarded; resume never reaches it
private def weak : Tm := number (.letbox 0 0 (.box (.hole 0 [])) (.const 7))
#guard (freshUniform 20 0 dEff weak).map (·.2) == some [5]
#guard (resumeShared 20 0 dEff weak).map (·.2) == some []

-- per-instance: each instance gets its own filler, each runs once; resume = fresh (Thm 4b)
private def siteCode (i : Inst) : Nat := i.foldl (fun acc p => acc * 10 + p.2 + 1) 0
private def F (i : Inst) : Tm := .eff (siteCode i) (.const (siteCode i))
#guard resumeFamily 20 0 F dup == some (.pair (.const 1) (.const 2), [1, 2])
#guard resumeFamily 20 0 F dup == freshFamily 20 0 F dup
#guard resumeFamily 20 0 F cex == freshFamily 20 0 F cex
#guard resumeFamily 20 0 F shadow == freshFamily 20 0 F shadow
#guard (resumeFamily 20 0 F shadow).map (·.2.length) == some 4

end Hopfkin
