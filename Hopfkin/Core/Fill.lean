-- Filling: uniform and per-instance, fresh and resume (executable; theorems: step 3)
import Hopfkin.Core.Instances

namespace Hopfkin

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

/-- uniform fill [[d/u]]: every instance of hole `u` receives the same filler `d`, transported
to that instance -/
def fillUniform (u : Nat) (d : Tm) : Tm → Tm
  | .hole w i       => if w = u then transport i d else .hole w i
  | .pair a b       => .pair (fillUniform u d a) (fillUniform u d b)
  | .box t          => .box (fillUniform u d t)
  | .letbox b x t s => .letbox b x (fillUniform u d t) (fillUniform u d s)
  | .ite c t s      => .ite c (fillUniform u d t) (fillUniform u d s)
  | .eff k t        => .eff k (fillUniform u d t)
  | .rep b k x t    => .rep b k x (fillUniform u d t)
  | .lam x t        => .lam x (fillUniform u d t)
  | .app g a        => .app (fillUniform u d g) (fillUniform u d a)
  | .beta x s a     => .beta x (fillUniform u d s) (fillUniform u d a)
  | .opn t          => .opn (fillUniform u d t)
  | t               => t

/-- Per-instance fill [[F/u]]: instance `i` of hole `u` receives `F i`. `F` is a recording
keyed by site key (e.g. an agent's answers), read identically by resume and rerun. -/
def fillFamily (u : Nat) (F : Inst → Tm) : Tm → Tm
  | .hole w i       => if w = u then F i else .hole w i
  | .pair a b       => .pair (fillFamily u F a) (fillFamily u F b)
  | .box t          => .box (fillFamily u F t)
  | .letbox b x t s => .letbox b x (fillFamily u F t) (fillFamily u F s)
  | .ite c t s      => .ite c (fillFamily u F t) (fillFamily u F s)
  | .eff k t        => .eff k (fillFamily u F t)
  | .rep b k x t    => .rep b k x (fillFamily u F t)
  | .lam x t        => .lam x (fillFamily u F t)
  | .app g a        => .app (fillFamily u F g) (fillFamily u F a)
  | .beta x s a     => .beta x (fillFamily u F s) (fillFamily u F a)
  | .opn t          => .opn (fillFamily u F t)
  | t               => t

/-- defer hole `u` to a lazy family placeholder (named and copied exactly like the hole) -/
def defer (u : Nat) : Tm → Tm
  | .hole w i       => if w = u then .fam w i else .hole w i
  | .pair a b       => .pair (defer u a) (defer u b)
  | .box t          => .box (defer u t)
  | .letbox b x t s => .letbox b x (defer u t) (defer u s)
  | .ite c t s      => .ite c (defer u t) (defer u s)
  | .eff k t        => .eff k (defer u t)
  | .rep b k x t    => .rep b k x (defer u t)
  | .lam x t        => .lam x (defer u t)
  | .app g a        => .app (defer u g) (defer u a)
  | .beta x s a     => .beta x (defer u s) (defer u a)
  | .opn t          => .opn (defer u t)
  | t               => t

/-- force the lazy family `F` at every placeholder of `u` -/
def force (u : Nat) (F : Inst → Tm) : Tm → Tm
  | .fam w i        => if w = u then F i else .fam w i
  | .pair a b       => .pair (force u F a) (force u F b)
  | .box t          => .box (force u F t)
  | .letbox b x t s => .letbox b x (force u F t) (force u F s)
  | .ite c t s      => .ite c (force u F t) (force u F s)
  | .eff k t        => .eff k (force u F t)
  | .rep b k x t    => .rep b k x (force u F t)
  | .lam x t        => .lam x (force u F t)
  | .app g a        => .app (force u F g) (force u F a)
  | .beta x s a     => .beta x (force u F s) (force u F a)
  | .opn t          => .opn (force u F t)
  | t               => t

/-- partial run, transform the partial result, resume; logs concatenate -/
def evalThen (E : EffCtx) (n : Nat) (t : Tm) (g : Tm → Tm) : Option (Tm × List Nat) :=
  match eval E n t with
  | some (r, l₁) =>
      match eval E n (g r) with
      | some (v, l₂) => some (v, l₁ ++ l₂)
      | none => none
  | none => none

/-- rerun: fill the source, then evaluate from scratch -/
def freshUniform (E : EffCtx) (n u : Nat) (d t : Tm) := eval E n (fillUniform u d t)
/-- fill-and-resume: run around the hole, fill every instance, resume -/
def resumeUniform (E : EffCtx) (n u : Nat) (d t : Tm) := evalThen E n t (fillUniform u d)
/-- per-instance resume -/
def resumeFamily (E : EffCtx) (n u : Nat) (F : Inst → Tm) (t : Tm) :=
  evalThen E n t (fillFamily u F)
/-- per-instance rerun: defer the hole to a lazy family, run, force at the end -/
def freshFamily (E : EffCtx) (n u : Nat) (F : Inst → Tm) (t : Tm) :=
  evalThen E n (defer u t) (force u F)

/-- Memoised resume by hole name (a naive design): run the filler once, plug its value into
every instance. Kept for the negative result N3. -/
def resumeShared (E : EffCtx) (n u : Nat) (d t : Tm) : Option (Tm × List Nat) :=
  match eval E n t with
  | some (r, l₁) =>
      match eval E n d with
      | some (dv, ld) =>
          match eval E n (fillUniform u dv r) with
          | some (v, l₂) => some (v, l₁ ++ ld ++ l₂)
          | none => none
      | none => none
  | none => none

/-! ### Executable checks (E₀: all effects independent, empty bounds) -/

private def dup : Tm := number (.letbox 0 0 (.box (.hole 0 ∅)) (.pair (.var 0) (.var 0)))
private def dEff : Tm := .eff 5 (.const 1)

-- with suspensions, uniform fill fires the filler once per instance in resume AND rerun
#guard (resumeUniform E₀ 30 0 dEff dup).map (·.2) == some [5, 5]
#guard (freshUniform E₀ 30 0 dEff dup).map (·.2) == some [5, 5]
-- memoising by hole name fires it once: differs from rerun (N3 candidate)
#guard (resumeShared E₀ 30 0 dEff dup).map (·.2) == some [5]

-- per-instance: each instance gets its own recorded filler, each runs once
private def code (i : Inst) : Nat := if (0, 1) ∈ i then 2 else 1
private def F (i : Inst) : Tm := .eff (code i) (.const (code i))
#guard resumeFamily E₀ 30 0 F dup == some (.pair (.const 1) (.const 2), [1, 2])
#guard resumeFamily E₀ 30 0 F dup == freshFamily E₀ 30 0 F dup
#guard resumeFamily E₀ 30 0 F cex == freshFamily E₀ 30 0 F cex

-- nested hole: a filler containing ?v. With transport, resume names ?v's copies as a rerun
-- does: {(0,0)} and {(0,1)}
private def dNest : Tm := .pair (.hole 1 ∅) (.const 1)
#guard (resumeUniform E₀ 30 0 dNest dup).map (instances 1 ·.1) ==
  (freshUniform E₀ 30 0 dNest dup).map (instances 1 ·.1)
#guard (resumeUniform E₀ 30 0 dNest dup).map (instances 1 ·.1) == some [{(0, 0)}, {(0, 1)}]

end Hopfkin
