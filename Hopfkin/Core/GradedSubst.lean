-- Graded T0: the graded substitution lemma (grades add linearly under substitution).
import Hopfkin.Core.Graded

namespace Hopfkin

namespace GHasType

variable {Δ : Nat → GTy} {u : Nat}

/-- **Graded substitution.** Substituting closed code `w` (hole grade `cw`) for a variable used
`γ x` times removes `x` from the usage and adds `γ x · cw` to the hole grade, whatever sites the
copies are tagged with. -/
theorem substG {x : Nat} {st : Nat → List Site} {w : Tm} {A : GTy} {γw : Use} {cw : Nat}
    (hw : GHasType Δ u GCtx.empty w A γw cw) :
    ∀ {Γ' : GCtx} {s : Tm} {B : GTy} {γ : Use} {c : Nat}, GHasType Δ u Γ' s B γ c →
      ∀ (Γ : GCtx) (k : Nat), Γ' = Γ.upd x A →
        GHasType Δ u Γ (Hopfkin.substG x st w k s) B (γ.del x) (c + γ x * cw) := by
  intro Γ' s B γ c h
  induction h with
  | const => intro _ _ _; exact GHasType.const.cast (by use_eq) (by simp)
  | @var Γ₀ y C hy =>
    intro Γ k hΓ; subst hΓ
    by_cases hxy : x = y
    · subst hxy
      simp only [GCtx.upd, ↓reduceIte, Option.some.injEq] at hy; subst hy
      simp only [Hopfkin.substG, ↓reduceIte]
      have hz : ∀ y, γw y = 0 := fun y => hw.use_ctx y rfl
      exact ((hw.weaken (fun _ _ h => by simp [GCtx.empty] at h)).tagC _).cast
        (by funext z; by_cases hzx : z = x <;> simp [Use.del, Use.one, hz, hzx]) (by simp)
    · simp only [Hopfkin.substG, hxy, ↓reduceIte]
      exact (GHasType.var (by simpa [GCtx.upd, Ne.symm hxy] using hy)).cast (by use_eq)
        (by simp [Use.one_ne hxy])
  | pair _ _ iha ihb =>
    intro Γ k hΓ
    exact (GHasType.pair (iha Γ k hΓ) (ihb Γ _ hΓ)).cast (by use_eq)
      (by simp only [Use.add_apply]; ring)
  | box _ ih => intro Γ k hΓ; exact .box (ih Γ k hΓ)
  | @letbox Γ₀ c y t s q C D γt γs ct cs _ hs hq iht ihs =>
    intro Γ k hΓ
    by_cases hxy : x = y
    · simp only [Hopfkin.substG, if_pos hxy]
      have ht' := iht Γ k hΓ
      subst hΓ; subst hxy
      rw [GCtx.upd_same] at hs
      exact (GHasType.letbox ht' hs hq).cast (by use_eq)
        (by simp only [Use.add_apply, Use.smul_apply, Use.del_self]; ring)
    · simp only [Hopfkin.substG, if_neg hxy]
      have hs' := ihs (Γ.upd y C) (k + occ x t) (by rw [hΓ, GCtx.upd_comm Γ hxy])
      exact (GHasType.letbox (iht Γ k hΓ) hs' (by rw [Use.del_ne _ (Ne.symm hxy)]; exact hq)).cast
        (by use_eq) (by simp only [Use.add_apply, Use.smul_apply, Use.del_ne _ hxy]; ring)
  | ite _ _ iht ihs =>
    intro Γ k hΓ
    exact (GHasType.ite (iht Γ k hΓ) (ihs Γ _ hΓ)).cast (by use_eq)
      (by simp only [Use.add_apply]; ring)
  | hole => intro _ _ _; exact GHasType.hole.cast (by use_eq) (by simp)
  | fam => intro _ _ _; exact GHasType.fam.cast (by use_eq) (by simp)
  | eff _ ih => intro Γ k hΓ; exact .eff (ih Γ k hΓ)
  | @rep Γ₀ c n y t C γ₀ c₀ ht ih =>
    intro Γ k hΓ
    by_cases hxy : x = y
    · simp only [Hopfkin.substG, if_pos hxy]
      subst hΓ; subst hxy
      rw [GCtx.upd_same] at ht
      exact (GHasType.rep ht).cast (by use_eq) (by simp)
    · simp only [Hopfkin.substG, if_neg hxy]
      have ht' := ih (Γ.upd y .base) k (by rw [hΓ, GCtx.upd_comm Γ hxy])
      exact (GHasType.rep ht').cast (by use_eq)
        (by simp only [Use.smul_apply, Use.del_ne _ hxy]; ring)
  | @lam Γ₀ y t r C D γ₀ c₀ ht hr ih =>
    intro Γ k hΓ
    by_cases hxy : x = y
    · simp only [Hopfkin.substG, if_pos hxy]
      subst hΓ; subst hxy
      rw [GCtx.upd_same] at ht
      exact (GHasType.lam ht hr).cast (by use_eq) (by simp)
    · simp only [Hopfkin.substG, if_neg hxy]
      have ht' := ih (Γ.upd y C) k (by rw [hΓ, GCtx.upd_comm Γ hxy])
      exact (GHasType.lam ht' (by rw [Use.del_ne _ (Ne.symm hxy)]; exact hr)).cast (by use_eq)
        (by simp only [Use.del_ne _ hxy])
  | app _ _ ihf iha =>
    intro Γ k hΓ
    exact (GHasType.app (ihf Γ k hΓ) (iha Γ _ hΓ)).cast (by use_eq)
      (by simp only [Use.add_apply, Use.smul_apply]; ring)
  | @beta Γ₀ y s a r C D γa γs ca cs ha hs hr iha ihs =>
    intro Γ k hΓ
    by_cases hxy : x = y
    · simp only [Hopfkin.substG, if_pos hxy]
      have ha' := iha Γ (k + 0) hΓ
      subst hΓ; subst hxy
      rw [GCtx.upd_same] at hs
      exact (GHasType.beta ha' hs hr).cast (by use_eq)
        (by simp only [Use.add_apply, Use.smul_apply, Use.del_self]; ring)
    · simp only [Hopfkin.substG, if_neg hxy]
      have hs' := ihs (Γ.upd y C) k (by rw [hΓ, GCtx.upd_comm Γ hxy])
      exact (GHasType.beta (iha Γ _ hΓ) hs' ((Use.del_ne _ (Ne.symm hxy)).trans hr)).cast
        (by use_eq) (by simp only [Use.add_apply, Use.smul_apply, Use.del_ne _ hxy]; ring)
  | opn _ ih => intro Γ k hΓ; exact .opn (ih Γ k hΓ)

theorem tuple {Γ : GCtx} {A : GTy} {γ : Use} {c : Nat} :
    ∀ {ts : List Tm}, (∀ t ∈ ts, GHasType Δ u Γ t A γ c) →
      GHasType Δ u Γ (Hopfkin.tuple ts) (gtupTy ts.length A) (Use.smul ts.length γ) (ts.length * c)
  | [], _ => GHasType.const.cast (by funext z; simp) (by simp)
  | t :: ts, h =>
    (GHasType.pair (h t (by simp)) (GHasType.tuple fun s hs => h s (by simp [hs]))).cast
      (by funext z; simp only [Use.add_apply, Use.smul_apply, List.length_cons]; ring)
      (by simp only [List.length_cons]; ring)

theorem copies {Γ : GCtx} {b k x : Nat} {t : Tm} {A : GTy} {γ : Use} {c : Nat}
    (h : GHasType Δ u (Γ.upd x .base) t A γ c) :
    GHasType Δ u Γ (Hopfkin.tuple (repCopies b k x t)) (gtupTy k A) (Use.smul k (γ.del x))
      (k * c) := by
  have := GHasType.tuple (Δ := Δ) (u := u) (Γ := Γ) (A := A) (γ := γ.del x) (c := c)
    (ts := repCopies b k x t) (by
    intro d hd
    simp only [repCopies, List.mem_map] at hd
    obtain ⟨i, _, rfl⟩ := hd
    exact ((GHasType.substG (st := bsite b) (w := .const i) GHasType.const h Γ 0 rfl).cast rfl
      (by simp)).tag _)
  simpa [repCopies] using this

end GHasType

end Hopfkin
