-- Graded T0: grades in the types, exact usage accounting, the graded substitution lemma.
import Hopfkin.Core.Types
import Mathlib.Tactic.Ring

namespace Hopfkin

/-- Graded types. `□_q A`: a suspension opened `q` times. `A →_r B`: a function using its
argument `r` times (Granule's `A^r → B`). Boxes are suspensions, so the grade is paid where a
box is opened (let-box) and where an argument is passed, not at box introduction. -/
inductive GTy where
  | base
  | prod (a b : GTy)
  | box (q : Nat) (a : GTy)
  | arr (r : Nat) (a b : GTy)
  deriving DecidableEq

def gtupTy : Nat → GTy → GTy
  | 0, _ => .base
  | k + 1, A => .prod A (gtupTy k A)

abbrev GCtx := Nat → Option GTy
def GCtx.upd (Γ : GCtx) (x : Nat) (A : GTy) : GCtx := fun y => if y = x then some A else Γ y
def GCtx.empty : GCtx := fun _ => none

theorem GCtx.upd_same (Γ : GCtx) (x : Nat) (A B : GTy) : (Γ.upd x A).upd x B = Γ.upd x B := by
  funext y; by_cases h : y = x <;> simp [GCtx.upd, h]

theorem GCtx.upd_comm (Γ : GCtx) {x y : Nat} (h : x ≠ y) (A B : GTy) :
    (Γ.upd x A).upd y B = (Γ.upd y B).upd x A := by
  funext z
  simp only [GCtx.upd]
  by_cases hy : z = y
  · subst hy; simp [Ne.symm h]
  · by_cases hx : z = x
    · subst hx; simp [h]
    · simp [hy, hx]

/-! ## Usage vectors (how many times each variable is used) -/

abbrev Use := Nat → Nat
def Use.zero : Use := fun _ => 0
def Use.one (x : Nat) : Use := fun y => if y = x then 1 else 0
def Use.add (γ δ : Use) : Use := fun y => γ y + δ y
def Use.smul (q : Nat) (γ : Use) : Use := fun y => q * γ y
def Use.del (γ : Use) (x : Nat) : Use := fun y => if y = x then 0 else γ y

@[simp] theorem Use.zero_apply (y : Nat) : Use.zero y = 0 := rfl
@[simp] theorem Use.add_apply (γ δ : Use) (y : Nat) : Use.add γ δ y = γ y + δ y := rfl
@[simp] theorem Use.smul_apply (q : Nat) (γ : Use) (y : Nat) : Use.smul q γ y = q * γ y := rfl
@[simp] theorem Use.del_self (γ : Use) (x : Nat) : γ.del x x = 0 := by simp [Use.del]
theorem Use.del_ne (γ : Use) {x y : Nat} (h : y ≠ x) : γ.del x y = γ y := by simp [Use.del, h]
@[simp] theorem Use.one_self (x : Nat) : Use.one x x = 1 := by simp [Use.one]
theorem Use.one_ne {x y : Nat} (h : y ≠ x) : Use.one x y = 0 := by simp [Use.one, h]

/-- pointwise equality of usage vectors, by cases on the variables involved -/
macro "use_eq" : tactic =>
  `(tactic| (funext z
             simp only [Use.add, Use.smul, Use.del, Use.one, Use.zero]
             repeat' split
             all_goals (try subst_vars)
             all_goals (try simp_all)
             all_goals (try ring)))

/-- **Graded typing.** `GHasType Δ u Γ t A γ c`: `t` has graded type `A`, uses each variable
`y` exactly `γ y` times, and its grade for hole `u` (the number of instances of `?u` it accounts
for) is `c`. Binders demand that the bound variable's usage equal its grade. A conditional sums
its branches, like the static instance set (direction.md §3). -/
inductive GHasType (Δ : Nat → GTy) (u : Nat) : GCtx → Tm → GTy → Use → Nat → Prop
  | const {Γ : GCtx} {k : Nat} : GHasType Δ u Γ (.const k) .base Use.zero 0
  | var {Γ : GCtx} {x : Nat} {A : GTy} : Γ x = some A → GHasType Δ u Γ (.var x) A (Use.one x) 0
  | pair {Γ : GCtx} {a b : Tm} {A B : GTy} {γa γb : Use} {ca cb : Nat} :
      GHasType Δ u Γ a A γa ca → GHasType Δ u Γ b B γb cb →
      GHasType Δ u Γ (.pair a b) (.prod A B) (Use.add γa γb) (ca + cb)
  | box {Γ : GCtx} {t : Tm} {q : Nat} {A : GTy} {γ : Use} {c : Nat} :
      GHasType Δ u Γ t A γ c → GHasType Δ u Γ (.box t) (.box q A) γ c
  | letbox {Γ : GCtx} {b x : Nat} {t s : Tm} {q : Nat} {A B : GTy} {γt γs : Use} {ct cs : Nat} :
      GHasType Δ u Γ t (.box q A) γt ct → GHasType Δ u (Γ.upd x A) s B γs cs → γs x = q →
      GHasType Δ u Γ (.letbox b x t s) B (Use.add (Use.smul q γt) (γs.del x)) (q * ct + cs)
  | ite {Γ : GCtx} {c : Bool} {t s : Tm} {A : GTy} {γt γs : Use} {ct cs : Nat} :
      GHasType Δ u Γ t A γt ct → GHasType Δ u Γ s A γs cs →
      GHasType Δ u Γ (.ite c t s) A (Use.add γt γs) (ct + cs)
  | hole {Γ : GCtx} {w : Nat} {i : Inst} :
      GHasType Δ u Γ (.hole w i) (Δ w) Use.zero (if w = u then 1 else 0)
  | fam {Γ : GCtx} {w : Nat} {i : Inst} : GHasType Δ u Γ (.fam w i) (Δ w) Use.zero 0
  | eff {Γ : GCtx} {k : Nat} {t : Tm} {A : GTy} {γ : Use} {c : Nat} :
      GHasType Δ u Γ t A γ c → GHasType Δ u Γ (.eff k t) A γ c
  | rep {Γ : GCtx} {b k x : Nat} {t : Tm} {A : GTy} {γ : Use} {c : Nat} :
      GHasType Δ u (Γ.upd x .base) t A γ c →
      GHasType Δ u Γ (.rep b k x t) (gtupTy k A) (Use.smul k (γ.del x)) (k * c)
  | lam {Γ : GCtx} {x : Nat} {t : Tm} {r : Nat} {A B : GTy} {γ : Use} {c : Nat} :
      GHasType Δ u (Γ.upd x A) t B γ c → γ x = r →
      GHasType Δ u Γ (.lam x t) (.arr r A B) (γ.del x) c
  | app {Γ : GCtx} {f a : Tm} {r : Nat} {A B : GTy} {γf γa : Use} {cf ca : Nat} :
      GHasType Δ u Γ f (.arr r A B) γf cf → GHasType Δ u Γ a A γa ca →
      GHasType Δ u Γ (.app f a) B (Use.add γf (Use.smul r γa)) (cf + r * ca)
  | beta {Γ : GCtx} {x : Nat} {s a : Tm} {r : Nat} {A B : GTy} {γa γs : Use} {ca cs : Nat} :
      GHasType Δ u Γ a A γa ca → GHasType Δ u (Γ.upd x A) s B γs cs → γs x = r →
      GHasType Δ u Γ (.beta x s a) B (Use.add (Use.smul r γa) (γs.del x)) (r * ca + cs)
  | opn {Γ : GCtx} {t : Tm} {q : Nat} {A : GTy} {γ : Use} {c : Nat} :
      GHasType Δ u Γ t (.box q A) γ c → GHasType Δ u Γ (.opn t) A γ c

namespace GHasType

variable {Δ : Nat → GTy} {u : Nat}

theorem cast {Γ : GCtx} {t : Tm} {A : GTy} {γ γ' : Use} {c c' : Nat}
    (h : GHasType Δ u Γ t A γ c) (hγ : γ = γ') (hc : c = c') : GHasType Δ u Γ t A γ' c' :=
  hγ ▸ hc ▸ h

theorem weaken {Γ : GCtx} {t : Tm} {A : GTy} {γ : Use} {c : Nat} (h : GHasType Δ u Γ t A γ c) :
    ∀ {Γ' : GCtx}, (∀ y B, Γ y = some B → Γ' y = some B) → GHasType Δ u Γ' t A γ c := by
  have upd_mono : ∀ {Γ Γ' : GCtx} (x : Nat) (C : GTy), (∀ y B, Γ y = some B → Γ' y = some B) →
      ∀ y B, Γ.upd x C y = some B → Γ'.upd x C y = some B := by
    intro Γ Γ' x C hΓ y B hy
    by_cases h : y = x <;> simp_all [GCtx.upd]
  induction h with
  | const => intro _ _; exact .const
  | var hx => intro _ hΓ; exact .var (hΓ _ _ hx)
  | pair _ _ iha ihb => intro _ hΓ; exact .pair (iha hΓ) (ihb hΓ)
  | box _ ih => intro _ hΓ; exact .box (ih hΓ)
  | letbox _ _ hq iht ihs => intro _ hΓ; exact .letbox (iht hΓ) (ihs (upd_mono _ _ hΓ)) hq
  | ite _ _ iht ihs => intro _ hΓ; exact .ite (iht hΓ) (ihs hΓ)
  | hole => intro _ _; exact .hole
  | fam => intro _ _; exact .fam
  | eff _ ih => intro _ hΓ; exact .eff (ih hΓ)
  | rep _ ih => intro _ hΓ; exact .rep (ih (upd_mono _ _ hΓ))
  | lam _ hr ih => intro _ hΓ; exact .lam (ih (upd_mono _ _ hΓ)) hr
  | app _ _ ihf iha => intro _ hΓ; exact .app (ihf hΓ) (iha hΓ)
  | beta _ _ hr iha ihs => intro _ hΓ; exact .beta (iha hΓ) (ihs (upd_mono _ _ hΓ)) hr
  | opn _ ih => intro _ hΓ; exact .opn (ih hΓ)

/-- only variables in the context are used -/
theorem use_ctx {Γ : GCtx} {t : Tm} {A : GTy} {γ : Use} {c : Nat} (h : GHasType Δ u Γ t A γ c) :
    ∀ y, Γ y = none → γ y = 0 := by
  induction h with
  | @var Γ₀ x A₀ hx =>
    intro y hy
    apply Use.one_ne
    intro e; subst e; rw [hx] at hy; cases hy
  | pair _ _ iha ihb => intro y hy; simp [iha y hy, ihb y hy]
  | @letbox Γ₀ b x t s q A₀ B₀ γt γs ct cs _ _ _ iht ihs =>
    intro y hy
    by_cases hyx : y = x
    · subst hyx; simp [iht _ hy]
    · simp [iht y hy, Use.del_ne _ hyx, ihs y (by simp [GCtx.upd, hyx, hy])]
  | ite _ _ iht ihs => intro y hy; simp [iht y hy, ihs y hy]
  | eff _ ih => intro y hy; exact ih y hy
  | box _ ih => intro y hy; exact ih y hy
  | opn _ ih => intro y hy; exact ih y hy
  | @rep Γ₀ b k x t A₀ γ₀ c₀ _ ih =>
    intro y hy
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [Use.del_ne _ hyx, ih y (by simp [GCtx.upd, hyx, hy])]
  | @lam Γ₀ x t r A₀ B₀ γ₀ c₀ _ _ ih =>
    intro y hy
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [Use.del_ne _ hyx, ih y (by simp [GCtx.upd, hyx, hy])]
  | app _ _ ihf iha => intro y hy; simp [ihf y hy, iha y hy]
  | @beta Γ₀ x s a r A₀ B₀ γa γs ca cs _ _ _ iha ihs =>
    intro y hy
    by_cases hyx : y = x
    · subst hyx; simp [iha _ hy]
    · simp [iha y hy, Use.del_ne _ hyx, ihs y (by simp [GCtx.upd, hyx, hy])]
  | _ => intro _ _; rfl

theorem tag {Γ : GCtx} {w : Tm} {A : GTy} {γ : Use} {c : Nat} (h : GHasType Δ u Γ w A γ c)
    (p : Site) : GHasType Δ u Γ (Hopfkin.tag p w) A γ c := by
  induction h with
  | const => exact .const
  | var hx => exact .var hx
  | pair _ _ iha ihb => exact .pair iha ihb
  | box _ ih => exact .box ih
  | letbox _ _ hq iht ihs => exact .letbox iht ihs hq
  | ite _ _ iht ihs => exact .ite iht ihs
  | hole => exact .hole
  | fam => exact .fam
  | eff _ ih => exact .eff ih
  | rep _ ih => exact .rep ih
  | lam _ hr ih => exact .lam ih hr
  | app _ _ ihf iha => exact .app ihf iha
  | beta _ _ hr iha ihs => exact .beta iha ihs hr
  | opn _ ih => exact .opn ih

theorem tagC {Γ : GCtx} {A : GTy} {γ : Use} {c : Nat} (l : List Site) :
    ∀ {w : Tm}, GHasType Δ u Γ w A γ c → GHasType Δ u Γ (Hopfkin.tagC l w) A γ c := by
  induction l with
  | nil => intro w h; exact h
  | cons p l ih => intro w h; exact ih (h.tag p)

end GHasType

end Hopfkin
