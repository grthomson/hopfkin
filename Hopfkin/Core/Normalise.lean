-- T0 (normalisation): every closed well-typed term evaluates with enough fuel (Tait).
import Hopfkin.Core.Reducible

namespace Hopfkin

variable (E : EffCtx) (Δ : Nat → Ty)

/-- **Fundamental lemma.** A well-typed term, tagged with any sites and closed by reducible
terms, is reducible. -/
theorem fundamental {Γ : Ctx} {t : Tm} {A : Ty} (ht : HasType Δ Γ t A) :
    ∀ (c : List Site) (σ : List Bnd), Closes E Δ (pairs σ) Γ → Red E Δ A (close σ (tagC c t)) := by
  induction ht with
  | const =>
    intro c σ _
    rw [tagC_const, close_const]
    exact red_const E Δ _
  | @var Γ₀ z A₀ hz =>
    intro c σ hσ
    rw [tagC_var]
    obtain ⟨hn, he, hc⟩ := hσ
    have hz' := hc z A₀ hz
    rw [map_fst_pairs] at hz' hn
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz'
    obtain ⟨B, hB, hred⟩ := he b.vw (List.mem_map_of_mem hb)
    have hBA : B = A₀ := Option.some.inj (hB.symm.trans hz)
    subst hBA
    have hcl : ∀ b' ∈ σ, Closed b'.w := fun b' hb' => by
      obtain ⟨_, _, hr⟩ := he b'.vw (List.mem_map_of_mem hb')
      exact hr.1.closed
    obtain ⟨c', hc'⟩ := close_var σ hcl hn b hb
    rw [hc']
    exact red_tagC E Δ c' hred
  | @pair Γ₀ a b A₀ B₀ ha hb iha ihb =>
    intro c σ hσ
    have hty := typed_close E Δ ((HasType.pair ha hb).tagC c) hσ
    rw [tagC_pair] at hty ⊢
    obtain ⟨σ', hp, hcl⟩ := close_pair σ (tagC c a) (tagC c b)
    rw [hcl] at hty ⊢
    obtain ⟨_, n₁, _, _, h₁, _⟩ := iha c σ hσ
    obtain ⟨_, n₂, _, _, h₂, _⟩ := ihb c σ' (by rw [hp]; exact hσ)
    obtain ⟨v, l, hv⟩ := halts_pair E h₁ h₂
    exact ⟨hty, _, v, l, hv, trivial⟩
  | @box Γ₀ t₀ A₀ ht₀ ih =>
    intro c σ hσ
    have hty := typed_close E Δ ((HasType.box ht₀).tagC c) hσ
    rw [tagC_box, close_box] at hty ⊢
    refine ⟨hty, 1, _, _, rfl, ?_⟩
    intro w hw; cases hw
    exact ih c σ hσ
  | @letbox Γ₀ b y t₀ u A₀ B₀ ht₀ hu iht ihu =>
    intro c σ hσ
    have hty := typed_close E Δ ((HasType.letbox (b := b) ht₀ hu).tagC c) hσ
    rw [tagC_letbox] at hty ⊢
    obtain ⟨σ', hp, hcl⟩ := close_letbox σ b y (tagC c t₀) (tagC c u)
    rw [hcl] at hty ⊢
    have hX := iht c σ hσ
    have ⟨_, n₁, r, l₁, h₁, hV⟩ := hX
    obtain ⟨hr, hrr, m, hm⟩ := red_result E Δ hX h₁
    have hbody : ∀ w, Red E Δ A₀ w → ∃ n v l,
        eval E n (subst y b w 0 (close σ' (tagC c u))) = some (v, l) ∧ V E Δ B₀ v := by
      intro w hw
      have := ihu c (σ' ++ [⟨y, bsite b, w, 0⟩])
        (by rw [pairs_append, hp]; exact closes_bind E Δ hσ hw)
      rw [close_append] at this
      exact this.2
    refine ⟨hty, ?_⟩
    rcases canonical_box hr.1 hrr with ⟨w, rfl⟩ | hi
    · obtain ⟨n₂, v, l₂, h₂, hv⟩ := hbody w (hV w rfl)
      refine ⟨max n₁ n₂ + 1, v, l₁ ++ l₂, ?_, hv⟩
      simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h₁, unbox,
        eval_le E (Nat.le_max_right _ _) h₂]
    · have hu' : unbox r = none := by cases r <;> simp_all [isIndet, unbox]
      by_cases he : (footAll E r).isEmpty = true
      · obtain ⟨n₂, v, l₂, h₂, hv⟩ := hbody (.opn r) (red_opn E Δ hr.1 ⟨m, hm⟩ hi)
        refine ⟨max n₁ n₂ + 1, v, l₁ ++ l₂, ?_, hv⟩
        simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h₁, hu', hi, he, ↓reduceIte,
          eval_le E (Nat.le_max_right _ _) h₂]
      · refine ⟨n₁ + 1, _, l₁, ?_, V_neutral E Δ (r := .letbox b y r (close σ' (tagC c u))) rfl⟩
        simp only [eval, evalG, h₁, hu', hi, he, ↓reduceIte, Bool.false_eq_true]
  | @ite Γ₀ q t₀ u₀ A₀ ht₀ hu₀ iht ihu =>
    intro c σ hσ
    have hty := typed_close E Δ ((HasType.ite (c := q) ht₀ hu₀).tagC c) hσ
    rw [tagC_ite] at hty ⊢
    obtain ⟨σ', hp, hcl⟩ := close_ite σ q (tagC c t₀) (tagC c u₀)
    rw [hcl] at hty ⊢
    refine ⟨hty, ?_⟩
    cases q
    · obtain ⟨_, n, v, l, h, hv⟩ := ihu c σ' (by rw [hp]; exact hσ)
      exact ⟨n + 1, v, l, by simpa [eval, evalG] using h, hv⟩
    · obtain ⟨_, n, v, l, h, hv⟩ := iht c σ hσ
      exact ⟨n + 1, v, l, by simpa [eval, evalG] using h, hv⟩
  | @hole Γ₀ u i =>
    intro c σ hσ
    have hty := typed_close E Δ ((HasType.hole (Γ := Γ₀) (u := u) (i := i)).tagC c) hσ
    rw [tagC_hole, close_hole] at hty ⊢
    exact ⟨hty, 1, _, _, rfl, V_neutral E Δ rfl⟩
  | @fam Γ₀ u i =>
    intro c σ hσ
    have hty := typed_close E Δ ((HasType.fam (Γ := Γ₀) (u := u) (i := i)).tagC c) hσ
    rw [tagC_fam, close_fam] at hty ⊢
    exact ⟨hty, 1, _, _, rfl, V_neutral E Δ rfl⟩
  | @eff Γ₀ k t₀ A₀ ht₀ ih =>
    intro c σ hσ
    have hty := typed_close E Δ ((HasType.eff (k := k) ht₀).tagC c) hσ
    rw [tagC_eff, close_eff] at hty ⊢
    obtain ⟨_, n, v, l, h, hv⟩ := ih c σ hσ
    exact ⟨hty, n + 1, v, k :: l, by simp only [eval, evalG, h], hv⟩
  | @rep Γ₀ b k y t₀ A₀ ht₀ ih =>
    intro c σ hσ
    have hty := typed_close E Δ ((HasType.rep (b := b) (k := k) ht₀).tagC c) hσ
    rw [tagC_rep] at hty ⊢
    obtain ⟨σ', hp, hcl⟩ := close_rep σ b k y (tagC c t₀)
    rw [hcl] at hty ⊢
    have hcopy : ∀ d ∈ repCopies b k y (close σ' (tagC c t₀)), ∃ n v l, eval E n d = some (v, l) := by
      intro d hd
      simp only [repCopies, List.mem_map] at hd
      obtain ⟨i, _, rfl⟩ := hd
      have := ih c (σ' ++ [⟨y, bsite b, .const i, 0⟩])
        (by rw [pairs_append, hp]; exact closes_bind E Δ hσ (red_const E Δ i))
      rw [close_append] at this
      obtain ⟨_, n, v, l, h, _⟩ := red_tag E Δ this (b, i)
      exact ⟨n, v, l, h⟩
    obtain ⟨n, v, l, h⟩ := halts_tuple E hcopy
    refine ⟨hty, n + 1, v, l, by simp only [eval, evalG]; exact h, ?_⟩
    cases k <;> exact trivial
  | @lam Γ₀ y t₀ A₀ B₀ ht₀ ih =>
    intro c σ hσ
    have hty := typed_close E Δ ((HasType.lam ht₀).tagC c) hσ
    rw [tagC_lam] at hty ⊢
    obtain ⟨σ', hp, hcl⟩ := close_lam σ y (tagC c t₀)
    rw [hcl] at hty ⊢
    refine ⟨hty, 1, _, _, rfl, ?_⟩
    intro x s hs c' a ha
    cases hs
    have hcl' : substG y lsite a 0 (tagC c' (close σ' (tagC c t₀))) =
        close (σ'.map (Bnd.tg c') ++ [⟨y, lsite, a, 0⟩]) (tagC (c ++ c') t₀) := by
      rw [close_append, tagC_close, tagC_tagC]; rfl
    rw [hcl']
    exact ih (c ++ c') _ (by
      rw [pairs_append, pairs_tg, hp, ← unbind_map]
      exact closes_bind E Δ (closes_tg E Δ hσ c') ha)
  | @app Γ₀ f a A₀ B₀ hf ha ihf iha =>
    intro c σ hσ
    have hty := typed_close E Δ ((HasType.app hf ha).tagC c) hσ
    rw [tagC_app] at hty ⊢
    obtain ⟨σ', hp, hcl⟩ := close_app σ (tagC c f) (tagC c a)
    rw [hcl] at hty ⊢
    have hF := ihf c σ hσ
    have hA := iha c σ' (by rw [hp]; exact hσ)
    have ⟨_, n₁, rf, lf, h₁, hVf⟩ := hF
    have ⟨_, n₂, ra, la, h₂, _⟩ := hA
    obtain ⟨hrf, hrfr, _, _⟩ := red_result E Δ hF h₁
    obtain ⟨hra, _, _, _⟩ := red_result E Δ hA h₂
    have e₁ := eval_le E (Nat.le_max_left n₁ n₂) h₁
    have e₂ := eval_le E (Nat.le_max_right n₁ n₂) h₂
    refine ⟨hty, ?_⟩
    by_cases hm : mayRunAhead E (pend E rf) la = true
    · rcases canonical_arr hrf.1 hrfr with ⟨x, s, rfl⟩ | hi
      · by_cases he : (pend E ra).isEmpty = true
        · obtain ⟨_, n₃, v, lb, h₃, hv⟩ := hVf x s rfl [] ra hra
          have h₃' : eval E n₃ (substG x lsite ra 0 s) = some (v, lb) := h₃
          refine ⟨max (max n₁ n₂) n₃ + 1, v, lf ++ la ++ lb, ?_, hv⟩
          simp only [eval, evalG, eval_le E (Nat.le_max_left _ n₃) e₁,
            eval_le E (Nat.le_max_left _ n₃) e₂, hm, unlam, he, ↓reduceIte,
            eval_le E (Nat.le_max_right (max n₁ n₂) n₃) h₃']
        · refine ⟨max n₁ n₂ + 1, _, lf ++ la, ?_, V_neutral E Δ (r := .app (.lam x s) ra) rfl⟩
          simp only [eval, evalG, e₁, e₂, hm, unlam, he, ↓reduceIte, Bool.false_eq_true]
      · have hl : unlam rf = none := by cases rf <;> simp_all [isIndet, unlam]
        refine ⟨max n₁ n₂ + 1, _, lf ++ la, ?_, V_neutral E Δ (r := .app rf ra) rfl⟩
        simp only [eval, evalG, e₁, e₂, hm, hl, hi, ↓reduceIte]
    · refine ⟨max n₁ n₂ + 1, _, lf, ?_,
        V_neutral E Δ (r := .app rf (close σ' (tagC c a))) rfl⟩
      simp only [eval, evalG, e₁, e₂, hm, ↓reduceIte, Bool.false_eq_true]
  | @beta Γ₀ y s a A₀ B₀ ha hs iha ihs =>
    intro c σ hσ
    have hty := typed_close E Δ ((HasType.beta ha hs).tagC c) hσ
    rw [tagC_beta] at hty ⊢
    obtain ⟨σ₁, σ₂, hp₁, hp₂, hcl⟩ := close_beta σ y (tagC c s) (tagC c a)
    rw [hcl] at hty ⊢
    have hA := iha c σ₂ (by rw [hp₂]; exact hσ)
    have ⟨_, n₁, ra, la, h₁, _⟩ := hA
    obtain ⟨hra, _, _, _⟩ := red_result E Δ hA h₁
    refine ⟨hty, ?_⟩
    by_cases he : (pend E ra).isEmpty = true
    · have := ihs c (σ₁ ++ [⟨y, lsite, ra, 0⟩])
        (by rw [pairs_append, hp₁]; exact closes_bind E Δ hσ hra)
      rw [close_append] at this
      obtain ⟨_, n₂, v, lb, h₂, hv⟩ := this
      have h₂' : eval E n₂ (substG y lsite ra 0 (close σ₁ (tagC c s))) = some (v, lb) := h₂
      refine ⟨max n₁ n₂ + 1, v, la ++ lb, ?_, hv⟩
      simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h₁, he, ↓reduceIte,
        eval_le E (Nat.le_max_right _ _) h₂']
    · refine ⟨n₁ + 1, _, la, ?_, V_neutral E Δ (r := .beta y (close σ₁ (tagC c s)) ra) rfl⟩
      simp only [eval, evalG, h₁, he, ↓reduceIte, Bool.false_eq_true]
  | @opn Γ₀ t₀ A₀ ht₀ ih =>
    intro c σ hσ
    have hty := typed_close E Δ ((HasType.opn ht₀).tagC c) hσ
    rw [tagC_opn, close_opn] at hty ⊢
    have hX := ih c σ hσ
    have ⟨_, n₁, r, l₁, h₁, hV⟩ := hX
    obtain ⟨hr, hrr, _, _⟩ := red_result E Δ hX h₁
    refine ⟨hty, ?_⟩
    rcases canonical_box hr.1 hrr with ⟨w, rfl⟩ | hi
    · obtain ⟨_, n₂, v, l₂, h₂, hv⟩ := hV w rfl
      refine ⟨max n₁ n₂ + 1, v, l₁ ++ l₂, ?_, hv⟩
      simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h₁, unbox,
        eval_le E (Nat.le_max_right _ _) h₂]
    · have hu' : unbox r = none := by cases r <;> simp_all [isIndet, unbox]
      refine ⟨n₁ + 1, _, l₁, ?_, V_neutral E Δ (r := .opn r) rfl⟩
      simp only [eval, evalG, h₁, hu', hi, ↓reduceIte]

/-- **Normalisation (T0).** Every closed well-typed term evaluates, with enough fuel, to a
result (a value or a residual stuck only on holes, `stuck_on_holes`). No `rerun terminates`
hypothesis is needed for well-typed programs. -/
theorem normalise {t : Tm} {A : Ty} (ht : HasType Δ Ctx.empty t A) :
    ∃ n r l, eval E n t = some (r, l) := by
  obtain ⟨_, n, r, l, h, _⟩ := fundamental E Δ ht [] []
    ⟨List.nodup_nil, by simp [pairs], fun z B h => by simp [Ctx.empty] at h⟩
  exact ⟨n, r, l, h⟩

end Hopfkin
