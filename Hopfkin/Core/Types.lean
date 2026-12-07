-- T0: types for the λ-core with holes, and the substitution lemma.
import Hopfkin.Core.Eval

namespace Hopfkin

/-- simple types: base data, products, boxes (□A), functions -/
inductive Ty where
  | base
  | prod (a b : Ty)
  | box (a : Ty)
  | arr (a b : Ty)
  deriving DecidableEq

/-- the type of a k-tuple of `A`s (right-nested pairs ending in a base constant) -/
def tupTy : Nat → Ty → Ty
  | 0, _ => .base
  | k + 1, A => .prod A (tupTy k A)

/-- variable contexts -/
abbrev Ctx := Nat → Option Ty

def Ctx.upd (Γ : Ctx) (x : Nat) (A : Ty) : Ctx := fun y => if y = x then some A else Γ y

def Ctx.empty : Ctx := fun _ => none

/-- Typing, relative to a hole context `Δ` (each hole name's type). Holes and placeholders
have their hole's type; box contents and λ bodies are typed in the extended context. -/
inductive HasType (Δ : Nat → Ty) : Ctx → Tm → Ty → Prop
  | const {Γ : Ctx} {k : Nat} : HasType Δ Γ (.const k) .base
  | var {Γ : Ctx} {x : Nat} {A : Ty} : Γ x = some A → HasType Δ Γ (.var x) A
  | pair {Γ : Ctx} {a b : Tm} {A B : Ty} :
      HasType Δ Γ a A → HasType Δ Γ b B → HasType Δ Γ (.pair a b) (.prod A B)
  | box {Γ : Ctx} {t : Tm} {A : Ty} : HasType Δ Γ t A → HasType Δ Γ (.box t) (.box A)
  | letbox {Γ : Ctx} {b x : Nat} {t u : Tm} {A B : Ty} :
      HasType Δ Γ t (.box A) → HasType Δ (Γ.upd x A) u B → HasType Δ Γ (.letbox b x t u) B
  | ite {Γ : Ctx} {c : Bool} {t u : Tm} {A : Ty} :
      HasType Δ Γ t A → HasType Δ Γ u A → HasType Δ Γ (.ite c t u) A
  | hole {Γ : Ctx} {u : Nat} {i : Inst} : HasType Δ Γ (.hole u i) (Δ u)
  | fam {Γ : Ctx} {u : Nat} {i : Inst} : HasType Δ Γ (.fam u i) (Δ u)
  | eff {Γ : Ctx} {k : Nat} {t : Tm} {A : Ty} : HasType Δ Γ t A → HasType Δ Γ (.eff k t) A
  | rep {Γ : Ctx} {b k x : Nat} {t : Tm} {A : Ty} :
      HasType Δ (Γ.upd x .base) t A → HasType Δ Γ (.rep b k x t) (tupTy k A)
  | lam {Γ : Ctx} {x : Nat} {t : Tm} {A B : Ty} :
      HasType Δ (Γ.upd x A) t B → HasType Δ Γ (.lam x t) (.arr A B)
  | app {Γ : Ctx} {f a : Tm} {A B : Ty} :
      HasType Δ Γ f (.arr A B) → HasType Δ Γ a A → HasType Δ Γ (.app f a) B
  | beta {Γ : Ctx} {x : Nat} {s a : Tm} {A B : Ty} :
      HasType Δ Γ a A → HasType Δ (Γ.upd x A) s B → HasType Δ Γ (.beta x s a) B
  | opn {Γ : Ctx} {t : Tm} {A : Ty} : HasType Δ Γ t (.box A) → HasType Δ Γ (.opn t) A

/-! ## Contexts -/

theorem Ctx.upd_same (Γ : Ctx) (x : Nat) (A B : Ty) : (Γ.upd x A).upd x B = Γ.upd x B := by
  funext y; by_cases h : y = x <;> simp [Ctx.upd, h]

theorem Ctx.upd_comm (Γ : Ctx) {x y : Nat} (h : x ≠ y) (A B : Ty) :
    (Γ.upd x A).upd y B = (Γ.upd y B).upd x A := by
  funext z
  simp only [Ctx.upd]
  by_cases hy : z = y
  · subst hy; simp [Ne.symm h]
  · by_cases hx : z = x
    · subst hx; simp [h]
    · simp [hy, hx]

/-! ## Weakening, tagging, substitution -/

theorem HasType.weaken {Δ : Nat → Ty} {Γ : Ctx} {t : Tm} {A : Ty} (h : HasType Δ Γ t A) :
    ∀ {Γ' : Ctx}, (∀ y B, Γ y = some B → Γ' y = some B) → HasType Δ Γ' t A := by
  have upd_mono : ∀ {Γ Γ' : Ctx} (x : Nat) (C : Ty), (∀ y B, Γ y = some B → Γ' y = some B) →
      ∀ y B, Γ.upd x C y = some B → Γ'.upd x C y = some B := by
    intro Γ Γ' x C hΓ y B hy
    by_cases h : y = x <;> simp_all [Ctx.upd]
  induction h with
  | const => intro _ _; exact .const
  | var hx => intro _ hΓ; exact .var (hΓ _ _ hx)
  | pair _ _ iha ihb => intro _ hΓ; exact .pair (iha hΓ) (ihb hΓ)
  | box _ ih => intro _ hΓ; exact .box (ih hΓ)
  | letbox _ _ iht ihu => intro _ hΓ; exact .letbox (iht hΓ) (ihu (upd_mono _ _ hΓ))
  | ite _ _ iht ihu => intro _ hΓ; exact .ite (iht hΓ) (ihu hΓ)
  | hole => intro _ _; exact .hole
  | fam => intro _ _; exact .fam
  | eff _ ih => intro _ hΓ; exact .eff (ih hΓ)
  | rep _ ih => intro _ hΓ; exact .rep (ih (upd_mono _ _ hΓ))
  | lam _ ih => intro _ hΓ; exact .lam (ih (upd_mono _ _ hΓ))
  | app _ _ ihf iha => intro _ hΓ; exact .app (ihf hΓ) (iha hΓ)
  | beta _ _ iha ihs => intro _ hΓ; exact .beta (iha hΓ) (ihs (upd_mono _ _ hΓ))
  | opn _ ih => intro _ hΓ; exact .opn (ih hΓ)

theorem HasType.closed_any {Δ : Nat → Ty} {t : Tm} {A : Ty} (h : HasType Δ Ctx.empty t A)
    (Γ : Ctx) : HasType Δ Γ t A :=
  h.weaken fun _ _ hy => by simp [Ctx.empty] at hy

theorem HasType.tag {Δ : Nat → Ty} {Γ : Ctx} {w : Tm} {A : Ty} (h : HasType Δ Γ w A)
    (p : Site) : HasType Δ Γ (Hopfkin.tag p w) A := by
  induction h with
  | const => exact .const
  | var hx => exact .var hx
  | pair _ _ iha ihb => exact .pair iha ihb
  | box _ ih => exact .box ih
  | letbox _ _ iht ihu => exact .letbox iht ihu
  | ite _ _ iht ihu => exact .ite iht ihu
  | hole => exact .hole
  | fam => exact .fam
  | eff _ ih => exact .eff ih
  | rep _ ih => exact .rep ih
  | lam _ ih => exact .lam ih
  | app _ _ ihf iha => exact .app ihf iha
  | beta _ _ iha ihs => exact .beta iha ihs
  | opn _ ih => exact .opn ih

theorem HasType.tagC {Δ : Nat → Ty} {Γ : Ctx} {A : Ty} (c : List Site) :
    ∀ {w : Tm}, HasType Δ Γ w A → HasType Δ Γ (Hopfkin.tagC c w) A := by
  induction c with
  | nil => intro w h; exact h
  | cons p c ih => intro w h; exact ih (h.tag p)

/-- **Substitution lemma.** Substituting closed code of type `A` for a variable of type `A`
preserves typing (whatever sites the copies are tagged with). -/
theorem HasType.substG {Δ : Nat → Ty} {x : Nat} {st : Nat → List Site} {w : Tm} {A : Ty}
    (hw : HasType Δ Ctx.empty w A) :
    ∀ {Γ' : Ctx} {s : Tm} {B : Ty}, HasType Δ Γ' s B →
      ∀ (Γ : Ctx) (k : Nat), Γ' = Γ.upd x A → HasType Δ Γ (Hopfkin.substG x st w k s) B := by
  intro Γ' s B h
  induction h with
  | const => intro _ _ _; exact .const
  | @var Γ₀ y C hy =>
    intro Γ k hΓ; subst hΓ
    by_cases hxy : x = y
    · subst hxy
      simp only [Ctx.upd, ↓reduceIte, Option.some.injEq] at hy; subst hy
      simp only [Hopfkin.substG, ↓reduceIte]; exact (hw.closed_any Γ).tagC _
    · simp only [Hopfkin.substG, hxy, ↓reduceIte]
      exact .var (by simpa [Ctx.upd, Ne.symm hxy] using hy)
  | pair _ _ iha ihb => intro Γ k hΓ; exact .pair (iha Γ k hΓ) (ihb Γ _ hΓ)
  | box _ ih => intro Γ k hΓ; exact .box (ih Γ k hΓ)
  | @letbox Γ₀ c y t u C D _ hu iht ihu =>
    intro Γ k hΓ
    refine .letbox (iht Γ k hΓ) ?_
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]; subst hΓ; subst hxy
      rwa [Ctx.upd_same] at hu
    · simp only [hxy, ↓reduceIte]
      exact ihu (Γ.upd y C) _ (by rw [hΓ, Ctx.upd_comm Γ hxy])
  | ite _ _ iht ihu => intro Γ k hΓ; exact .ite (iht Γ k hΓ) (ihu Γ _ hΓ)
  | hole => intro _ _ _; exact .hole
  | fam => intro _ _ _; exact .fam
  | eff _ ih => intro Γ k hΓ; exact .eff (ih Γ k hΓ)
  | @rep Γ₀ c n y t C ht ih =>
    intro Γ k hΓ
    refine .rep ?_
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]; subst hΓ; subst hxy
      rwa [Ctx.upd_same] at ht
    · simp only [hxy, ↓reduceIte]
      exact ih (Γ.upd y .base) _ (by rw [hΓ, Ctx.upd_comm Γ hxy])
  | @lam Γ₀ y t C D ht ih =>
    intro Γ k hΓ
    refine .lam ?_
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]; subst hΓ; subst hxy
      rwa [Ctx.upd_same] at ht
    · simp only [hxy, ↓reduceIte]
      exact ih (Γ.upd y C) _ (by rw [hΓ, Ctx.upd_comm Γ hxy])
  | app _ _ ihf iha => intro Γ k hΓ; exact .app (ihf Γ k hΓ) (iha Γ _ hΓ)
  | @beta Γ₀ y s a C D _ hs iha ihs =>
    intro Γ k hΓ
    refine .beta (iha Γ _ hΓ) ?_
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]; subst hΓ; subst hxy
      rwa [Ctx.upd_same] at hs
    · simp only [hxy, ↓reduceIte]
      exact ihs (Γ.upd y C) _ (by rw [hΓ, Ctx.upd_comm Γ hxy])
  | opn _ ih => intro Γ k hΓ; exact .opn (ih Γ k hΓ)

theorem HasType.tuple {Δ : Nat → Ty} {Γ : Ctx} {A : Ty} :
    ∀ {ts : List Tm}, (∀ t ∈ ts, HasType Δ Γ t A) → HasType Δ Γ (Hopfkin.tuple ts) (tupTy ts.length A)
  | [], _ => .const
  | t :: ts, h => .pair (h t (by simp)) (HasType.tuple fun s hs => h s (by simp [hs]))

theorem HasType.copies {Δ : Nat → Ty} {Γ : Ctx} {b k x : Nat} {t : Tm} {A : Ty}
    (h : HasType Δ (Γ.upd x .base) t A) : HasType Δ Γ (Hopfkin.tuple (repCopies b k x t)) (tupTy k A) := by
  have := HasType.tuple (Δ := Δ) (Γ := Γ) (A := A) (ts := repCopies b k x t) (by
    intro c hc
    simp only [repCopies, List.mem_map] at hc
    obtain ⟨i, _, rfl⟩ := hc
    exact (HasType.substG (st := bsite b) (w := .const i) .const h Γ 0 rfl).tag _)
  simpa [repCopies] using this

end Hopfkin
