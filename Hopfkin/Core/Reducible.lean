-- T0 normalisation, definitions: Tait's reducibility for evaluation around holes.
import Hopfkin.Core.Close
import Hopfkin.Core.TypeSafety

namespace Hopfkin

/-- Reducible results, by recursion on types. Products have no eliminator, so any result of
product type is reducible. A box is reducible when its suspended contents are (as a term); a
function when it maps reducible arguments to reducible bodies, under any site tags. Holes and
other indeterminate results are vacuously reducible. -/
def V (E : EffCtx) (Δ : Nat → Ty) : Ty → Tm → Prop
  | .base, _ => True
  | .prod _ _, _ => True
  | .box A, r => ∀ w, r = .box w →
      HasType Δ Ctx.empty w A ∧ ∃ n v l, eval E n w = some (v, l) ∧ V E Δ A v
  | .arr A B, r => ∀ x s, r = .lam x s → ∀ (c : List Site) (a : Tm),
      (HasType Δ Ctx.empty a A ∧ ∃ n v l, eval E n a = some (v, l) ∧ V E Δ A v) →
      HasType Δ Ctx.empty (substG x lsite a 0 (tagC c s)) B ∧
        ∃ n v l, eval E n (substG x lsite a 0 (tagC c s)) = some (v, l) ∧ V E Δ B v

/-- reducible terms: closed, typed, and evaluating (with some fuel) to a reducible result -/
def Red (E : EffCtx) (Δ : Nat → Ty) (A : Ty) (t : Tm) : Prop :=
  HasType Δ Ctx.empty t A ∧ ∃ n v l, eval E n t = some (v, l) ∧ V E Δ A v

variable (E : EffCtx) (Δ : Nat → Ty)

theorem noΦ : ∀ u i d, (fun _ _ => none : Nat → Inst → Option Tm) u i = some d →
    HasType Δ Ctx.empty d (Δ u) := fun _ _ _ h => by cases h

theorem V_neutral {A : Ty} {r : Tm} (hi : isIndet r = true) : V E Δ A r := by
  cases A with
  | base => trivial
  | prod => trivial
  | box A => intro w hw; subst hw; simp [isIndet] at hi
  | arr A B => intro x s hs; subst hs; simp [isIndet] at hi

/-- results of reducible terms are reducible, normal (re-evaluate to themselves), and not redexes -/
theorem red_result {A : Ty} {t r : Tm} {l : List Nat} {n : Nat} (h : Red E Δ A t)
    (he : eval E n t = some (r, l)) :
    Red E Δ A r ∧ isRedex r = false ∧ ∃ m, eval E m r = some (r, []) := by
  obtain ⟨ht, n', v, l', hv, hV⟩ := h
  have hd := eval_det E he hv
  simp only [Prod.mk.injEq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  have tr := typed_result E (noΦ Δ) n ht he
  obtain ⟨m, hm⟩ := eval_idem E n he
  exact ⟨⟨tr.1, m, r, [], hm, hV⟩, tr.2, m, hm⟩

/-- opening an indeterminate normal result is reducible -/
theorem red_opn {A : Ty} {r : Tm} (ht : HasType Δ Ctx.empty r (.box A))
    (hm : ∃ m, eval E m r = some (r, [])) (hi : isIndet r = true) : Red E Δ A (.opn r) := by
  obtain ⟨m, hm⟩ := hm
  have hu : unbox r = none := by cases r <;> simp_all [isIndet, unbox]
  refine ⟨.opn ht, m + 1, .opn r, [], ?_, V_neutral E Δ rfl⟩
  simp only [eval, evalG] at hm ⊢
  simp only [hm, hu, hi, ↓reduceIte]

theorem red_const (i : Nat) : Red E Δ .base (.const i) := ⟨.const, 1, _, _, rfl, trivial⟩

/-- **Reducibility is invariant under site tagging** (uses equivariance of evaluation). -/
theorem tag_inv : ∀ A : Ty, (∀ (r : Tm) (p : Site), V E Δ A r → V E Δ A (tag p r)) ∧
    (∀ (t : Tm) (p : Site), Red E Δ A t → Red E Δ A (tag p t)) := by
  have lift : ∀ A : Ty, (∀ (r : Tm) (p : Site), V E Δ A r → V E Δ A (tag p r)) →
      ∀ (t : Tm) (p : Site), Red E Δ A t → Red E Δ A (tag p t) :=
    fun A hV t p ⟨ht, n, v, l, he, hv⟩ => ⟨ht.tag p, n, tag p v, l, eval_tag E p n he, hV v p hv⟩
  intro A
  induction A with
  | base => exact ⟨fun _ _ _ => trivial, lift _ fun _ _ _ => trivial⟩
  | prod A B _ _ => exact ⟨fun _ _ _ => trivial, lift _ fun _ _ _ => trivial⟩
  | box A ih =>
    have hV : ∀ (r : Tm) (p : Site), V E Δ (.box A) r → V E Δ (.box A) (tag p r) := by
      intro r p hr w hw
      cases r <;> simp [tag] at hw
      subst hw
      exact ih.2 _ p (hr _ rfl)
    exact ⟨hV, lift _ hV⟩
  | arr A B _ _ =>
    have hV : ∀ (r : Tm) (p : Site), V E Δ (.arr A B) r → V E Δ (.arr A B) (tag p r) := by
      intro r p hr x s hs c a ha
      cases r <;> simp [tag] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact hr _ _ rfl (p :: c) a ha
    exact ⟨hV, lift _ hV⟩

theorem red_tag {A : Ty} {t : Tm} (h : Red E Δ A t) (p : Site) : Red E Δ A (tag p t) :=
  (tag_inv E Δ A).2 t p h

theorem red_tagC {A : Ty} (c : List Site) : ∀ {t : Tm}, Red E Δ A t → Red E Δ A (tagC c t) := by
  induction c with
  | nil => intro t h; exact h
  | cons p c ih => intro t h; exact ih (red_tag E Δ h p)

/-! ## Closing substitutions by reducible terms -/

/-- `L` closes `Γ` by reducible terms: one binding per variable of `Γ`, of its type -/
def Closes (L : List (Nat × Tm)) (Γ : Ctx) : Prop :=
  (L.map Prod.fst).Nodup ∧ (∀ p ∈ L, ∃ B, Γ p.1 = some B ∧ Red E Δ B p.2) ∧
    (∀ z B, Γ z = some B → z ∈ L.map Prod.fst)

theorem map_fst_pairs (σ : List Bnd) : (pairs σ).map Prod.fst = σ.map Bnd.x := by
  simp [pairs, Bnd.vw]

theorem closes_bind {L : List (Nat × Tm)} {Γ : Ctx} (h : Closes E Δ L Γ) {y : Nat} {A : Ty}
    {a : Tm} (ha : Red E Δ A a) : Closes E Δ (unbind y L ++ [(y, a)]) (Γ.upd y A) := by
  obtain ⟨hn, he, hc⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, List.nodup_append_comm]
    simp only [List.map_cons, List.map_nil, List.singleton_append, List.nodup_cons]
    refine ⟨by simp [unbind], hn.sublist (List.Sublist.map _ List.filter_sublist)⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [unbind, List.mem_filter] at hp
      obtain ⟨B, hB, hr⟩ := he p hp.1
      have hpy : p.1 ≠ y := by simpa using hp.2
      exact ⟨B, by simp [Ctx.upd, hpy, hB], hr⟩
    · simp at hp; subst hp; exact ⟨A, by simp [Ctx.upd], ha⟩
  · intro z B hz
    by_cases hzy : z = y
    · simp [hzy]
    · have : Γ z = some B := by simpa [Ctx.upd, hzy] using hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hc z B this)
      simp only [List.map_append, List.mem_append]; left
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hp, by simpa using hzy⟩)

theorem closes_tg {L : List (Nat × Tm)} {Γ : Ctx} (h : Closes E Δ L Γ) (c : List Site) :
    Closes E Δ (L.map (fun p => (p.1, tagC c p.2))) Γ := by
  obtain ⟨hn, he, hc⟩ := h
  refine ⟨by simpa [List.map_map, Function.comp_def] using hn, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨B, hB, hr⟩ := he q hq
    exact ⟨B, hB, red_tagC E Δ c hr⟩
  · intro z B hz; simpa [List.map_map, Function.comp_def] using hc z B hz

theorem unbind_map (y : Nat) (c : List Site) (L : List (Nat × Tm)) :
    unbind y (L.map (fun p => (p.1, tagC c p.2))) = (unbind y L).map (fun p => (p.1, tagC c p.2)) := by
  simp [unbind, List.filter_map, Function.comp_def]

theorem typed_close {Γ : Ctx} {t : Tm} {A : Ty} {σ : List Bnd} (ht : HasType Δ Γ t A)
    (hσ : Closes E Δ (pairs σ) Γ) : HasType Δ Ctx.empty (close σ t) A := by
  obtain ⟨hn, he, hc⟩ := hσ
  rw [map_fst_pairs] at hn hc
  refine HasType.close σ ht hn (fun b hb => ?_) Ctx.empty (fun z B hz hz' => absurd (hc z B hz) hz')
  obtain ⟨B, hB, hr⟩ := he b.vw (List.mem_map_of_mem hb)
  exact ⟨B, hB, hr.1⟩

/-! ## Evaluation of tuples -/

theorem halts_pair {a b : Tm} {n₁ n₂ : Nat} {ra rb : Tm} {la lb : List Nat}
    (h₁ : eval E n₁ a = some (ra, la)) (h₂ : eval E n₂ b = some (rb, lb)) :
    ∃ v l, eval E (max n₁ n₂ + 1) (.pair a b) = some (v, l) := by
  simp only [eval, evalG, eval_le E (Nat.le_max_left _ _) h₁, eval_le E (Nat.le_max_right _ _) h₂]
  split <;> exact ⟨_, _, rfl⟩

theorem halts_tuple : ∀ {ts : List Tm}, (∀ t ∈ ts, ∃ n v l, eval E n t = some (v, l)) →
    ∃ n v l, eval E n (tuple ts) = some (v, l)
  | [], _ => ⟨1, _, _, rfl⟩
  | t :: ts, h => by
    obtain ⟨n₁, v₁, l₁, h₁⟩ := h t (by simp)
    obtain ⟨n₂, v₂, l₂, h₂⟩ := halts_tuple (ts := ts) (fun s hs => h s (by simp [hs]))
    obtain ⟨v, l, hv⟩ := halts_pair E h₁ h₂
    exact ⟨_, v, l, hv⟩

/-! ## Tags distribute over the term structure -/

section
variable (c : List Site)
theorem tagC_const (k : Nat) : tagC c (.const k) = .const k := by simp only [tagC_eq, mapNames]
theorem tagC_var (x : Nat) : tagC c (.var x) = .var x := by simp only [tagC_eq, mapNames]
theorem tagC_hole (u : Nat) (i : Inst) : tagC c (.hole u i) = .hole u (i.union c) := by
  simp only [tagC_eq, mapNames]
theorem tagC_fam (u : Nat) (i : Inst) : tagC c (.fam u i) = .fam u (i.union c) := by
  simp only [tagC_eq, mapNames]
theorem tagC_pair (a b : Tm) : tagC c (.pair a b) = .pair (tagC c a) (tagC c b) := by
  simp only [tagC_eq, mapNames]
theorem tagC_box (t : Tm) : tagC c (.box t) = .box (tagC c t) := by simp only [tagC_eq, mapNames]
theorem tagC_letbox (b x : Nat) (t u : Tm) :
    tagC c (.letbox b x t u) = .letbox b x (tagC c t) (tagC c u) := by simp only [tagC_eq, mapNames]
theorem tagC_ite (q : Bool) (t u : Tm) : tagC c (.ite q t u) = .ite q (tagC c t) (tagC c u) := by
  simp only [tagC_eq, mapNames]
theorem tagC_eff (k : Nat) (t : Tm) : tagC c (.eff k t) = .eff k (tagC c t) := by
  simp only [tagC_eq, mapNames]
theorem tagC_rep (b k x : Nat) (t : Tm) : tagC c (.rep b k x t) = .rep b k x (tagC c t) := by
  simp only [tagC_eq, mapNames]
theorem tagC_lam (x : Nat) (t : Tm) : tagC c (.lam x t) = .lam x (tagC c t) := by
  simp only [tagC_eq, mapNames]
theorem tagC_app (f a : Tm) : tagC c (.app f a) = .app (tagC c f) (tagC c a) := by
  simp only [tagC_eq, mapNames]
theorem tagC_beta (x : Nat) (s a : Tm) : tagC c (.beta x s a) = .beta x (tagC c s) (tagC c a) := by
  simp only [tagC_eq, mapNames]
theorem tagC_opn (t : Tm) : tagC c (.opn t) = .opn (tagC c t) := by simp only [tagC_eq, mapNames]
end

end Hopfkin
