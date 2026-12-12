-- P17 Δ11 A2 (hunt G5), converse half: keyed is necessary for the log map to be a coalgebra
-- morphism. `oneOne_label` (collision): two incomparable events with one label give two checkpoints
-- with equal words. `onto_gen` (cover): a non-generated cover gives a trace factorisation that is
-- no checkpoint. `keyed_iff` assembles both halves.
import Hopfkin.Dissect.KeyedTrace

namespace Hopfkin.Dissect

variable {α : Type} {lt : α → α → Bool} {I : Nat → Nat → Bool} {lab : α → Nat}

/-- a log ending at a maximal event -/
theorem isLog_snoc {w₀ : List α} (h₀ : IsRun lt w₀) {B D : α → Bool} {x : α}
    (hD : ∀ z, D z = true ↔ B z = true ∨ z = x) (hx : B x = false)
    (hmax : ∀ a, B a = true → lt x a = false) : IsLog lt D (w₀.filter B ++ [x]) := by
  refine ⟨List.nodup_append.2 ⟨h₀.nodup.filter _, List.nodup_singleton x, ?_⟩, fun z => ?_,
    List.pairwise_append.2 ⟨h₀.ext.filter _, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩⟩
  · intro a ha b hb e
    rw [List.mem_singleton] at hb; subst hb; subst e; simp [hx] at ha
  · simp [List.mem_filter, h₀.cover, hD]
  · rw [List.mem_singleton] at hb; subst hb; exact hmax a (List.mem_filter.1 ha).2

/-- a log starting at a minimal event -/
theorem isLog_cons {w₀ : List α} (h₀ : IsRun lt w₀) {R D : α → Bool} {y : α}
    (hD : ∀ z, D z = true ↔ R z = true ∨ z = y) (hy : R y = false)
    (hmin : ∀ a, R a = true → lt a y = false) : IsLog lt D (y :: w₀.filter R) := by
  refine ⟨List.nodup_cons.2 ⟨fun h => by simp [List.mem_filter, hy] at h, h₀.nodup.filter _⟩,
    fun z => ?_, List.pairwise_cons.2 ⟨fun a ha => hmin a (List.mem_filter.1 ha).2, h₀.ext.filter _⟩⟩
  simp [List.mem_filter, h₀.cover, hD, or_comm]

variable [DecidableEq α]

/-- **collision**: two incomparable events with one label give two checkpoints with equal words -/
theorem oneOne_label (hirr : ∀ x, lt x x = false)
    (htr : ∀ x y z, lt x y = true → lt y z = true → lt x z = true) {w₀ : List α}
    (h₀ : IsRun lt w₀) (h : OneOne lt I lab) :
    ∀ x y, x ≠ y → lab x = lab y → lt x y = true ∨ lt y x = true := by
  intro x y hne hl
  by_contra hc
  simp only [not_or, Bool.not_eq_true] at hc
  obtain ⟨hxy, hyx⟩ := hc
  let B : α → Bool := fun z => lt z x || lt z y
  let R : α → Bool := fun z => !(B z || z == x || z == y)
  have dc : ∀ e, (e = x ∨ e = y) → DownClosed lt (fun z => B z || z == e) := by
    intro e he a b hab hb
    simp only [B, Bool.or_eq_true, beq_iff_eq] at hb ⊢
    rcases hb with (hb | hb) | rfl
    · exact .inl (.inl (htr _ _ _ hab hb))
    · exact .inl (.inr (htr _ _ _ hab hb))
    · rcases he with rfl | rfl
      · exact .inl (.inl hab)
      · exact .inl (.inr hab)
  have hmx : ∀ a, B a = true → lt x a = false := by
    intro a ha; cases hxa : lt x a
    · rfl
    simp only [B, Bool.or_eq_true] at ha
    rcases ha with h | h
    · have := htr _ _ _ hxa h; rw [hirr] at this; cases this
    · have := htr _ _ _ hxa h; rw [hxy] at this; cases this
  have hmy : ∀ a, B a = true → lt y a = false := by
    intro a ha; cases hya : lt y a
    · rfl
    simp only [B, Bool.or_eq_true] at ha
    rcases ha with h | h
    · have := htr _ _ _ hya h; rw [hyx] at this; cases this
    · have := htr _ _ _ hya h; rw [hirr] at this; cases this
  have hRmin : ∀ e, (e = x ∨ e = y) → ∀ a, R a = true → lt a e = false := by
    intro e he a ha
    cases h : lt a e
    · rfl
    rcases he with rfl | rfl <;> simp [R, B, h] at ha
  have hRD : ∀ e e', (e = x ∧ e' = y ∨ e = y ∧ e' = x) →
      ∀ z, (!(B z || z == e)) = true ↔ R z = true ∨ z = e' := by
    rintro e e' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) z <;> by_cases hz : z = e' <;>
      simp [R, B, hz, hirr, hxy, hyx, hne, Ne.symm hne]
  have key := h _ _ (dc x (.inl rfl)) (dc y (.inr rfl))
    _ ⟨_, isLog_snoc h₀ (B := B) (fun z => by simp) (by simp [B, hirr, hxy]) hmx, rfl⟩
    _ ⟨_, isLog_snoc h₀ (B := B) (fun z => by simp) (by simp [B, hirr, hyx]) hmy, rfl⟩
    (by simp only [List.map_append, List.map_cons, List.map_nil, hl]; exact TraceEq.refl' _ _)
    _ ⟨_, isLog_cons h₀ (hRD x y (.inl ⟨rfl, rfl⟩)) (by simp [R]) (hRmin y (.inr rfl)), rfl⟩
    _ ⟨_, isLog_cons h₀ (hRD y x (.inr ⟨rfl, rfl⟩)) (by simp [R]) (hRmin x (.inl rfl)), rfl⟩
    (by simp only [List.map_cons, hl]; exact TraceEq.refl' _ _)
  have := congrFun key x
  simp [B, hirr, hxy, hne] at this

/-- **cover lemma**: if the order is not generated, some factorisation is no checkpoint -/
theorem onto_gen (hirr : ∀ x, lt x x = false)
    (htr : ∀ x y z, lt x y = true → lt y z = true → lt x z = true) (hI : ∀ a b, I a b = I b a)
    {w₀ : List α} (h₀ : IsRun lt w₀)
    (hl : ∀ x y, x ≠ y → lab x = lab y → lt x y = true ∨ lt y x = true) (h : Onto lt I lab) :
    ∀ x y, lt x y = true → Relation.TransGen (DepLt lt I lab) x y := by
  let G := Relation.TransGen (DepLt lt I lab)
  let btw : α → α → List α := fun x y => w₀.filter fun z => lt x z && lt z y
  -- a non-generated pair with fewest events between is a cover
  have cover : ∀ n x y, (btw x y).length < n → lt x y = true → ¬ G x y →
      ∃ x y, lt x y = true ∧ ¬ G x y ∧ ∀ z, lt x z = true → lt z y = false := by
    intro n
    induction n with
    | zero => intro x y hn; omega
    | succ n ih =>
      intro x y hn hxy hg
      by_cases hc : ∃ z, lt x z = true ∧ lt z y = true
      · obtain ⟨z, hxz, hzy⟩ := hc
        have hz : z ∈ btw x y := List.mem_filter.2 ⟨h₀.cover z, by simp [hxz, hzy]⟩
        have h1 : (btw x z).length < (btw x y).length :=
          length_lt_of_subset (h₀.nodup.filter _) (fun a ha => by
            simp only [btw, List.mem_filter, Bool.and_eq_true] at ha ⊢
            exact ⟨ha.1, ha.2.1, htr _ _ _ ha.2.2 hzy⟩) hz (by simp [btw, hirr])
        have h2 : (btw z y).length < (btw x y).length :=
          length_lt_of_subset (h₀.nodup.filter _) (fun a ha => by
            simp only [btw, List.mem_filter, Bool.and_eq_true] at ha ⊢
            exact ⟨ha.1, htr _ _ _ hxz ha.2.1, ha.2.2⟩) hz (by simp [btw, hirr])
        by_cases g1 : G x z
        · exact ih z y (by omega) hzy fun g2 => hg (g1.trans g2)
        · exact ih x z (by omega) hxz g1
      · push_neg at hc
        exact ⟨x, y, hxy, hg, fun z hxz => by simpa using hc z hxz⟩
  intro x y hxy
  by_contra hg
  obtain ⟨x, y, hxy, hg, hcov⟩ := cover _ x y (Nat.lt_succ_self _) hxy hg
  have hnd : ¬ DepLt lt I lab x y := fun h => hg (.single h)
  simp only [DepLt, hxy, true_and, not_or, Bool.not_eq_false] at hnd
  obtain ⟨hIxy, hne⟩ := hnd
  have hxny : x ≠ y := fun e => by subst e; simp [hirr] at hxy
  let A : α → Bool := fun z => lt z y && z != x
  let R : α → Bool := fun z => !(lt z y) && z != y
  have hdy : DownClosed lt (fun z => lt z y) := fun a b hab hb => htr _ _ _ hab hb
  have hlo : IsLog lt (fun z => lt z y) (w₀.filter A ++ [x]) :=
    isLog_snoc h₀ (fun z => by by_cases hz : z = x <;> simp [A, hz, hxy]) (by simp [A])
      fun a ha => by
        cases hxa : lt x a
        · rfl
        simp only [A, Bool.and_eq_true] at ha; simp [hcov a hxa] at ha
  have hhi : IsLog lt (fun z => !lt z y) (y :: w₀.filter R) :=
    isLog_cons h₀ (fun z => by by_cases hz : z = y <;> simp [R, hz, hirr]) (by simp [R])
      fun a ha => by simp only [R, Bool.and_eq_true, Bool.not_eq_true'] at ha; exact ha.1
  have hrun := isLog_append hdy hlo hhi
  obtain ⟨D, hD, ⟨u', ⟨wd, hwd, rfl⟩, hu'⟩, -⟩ := h _ ⟨_, hrun, rfl⟩
    ((w₀.filter A).map lab ++ [lab y]) (lab x :: (w₀.filter R).map lab)
    (Relation.ReflTransGen.single (by
      simpa using TraceStep.swap ((w₀.filter A).map lab) ((w₀.filter R).map lab) (lab y) (lab x)
        (by rw [hI]; exact hIxy)))
  have hS := isLog_snoc h₀ (B := A) (D := fun z => A z || z == y) (x := y) (fun z => by simp)
    (by simp [A, hirr]) fun a ha => by
      cases hya : lt y a
      · rfl
      simp only [A, Bool.and_eq_true] at ha; have := htr _ _ _ hya ha.1; rw [hirr] at this; cases this
  have heq := count_determines hl (fun a b _ hab hb => hD a b hab hb) (T₂ := fun z => A z || z == y)
    (fun a b hlab hab hb => by
      simp only [A, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb ⊢
      rcases hb with ⟨hb, hbx⟩ | rfl
      · exact .inl ⟨htr _ _ _ hab hb, fun e => by subst e; simp [hcov b hab] at hb⟩
      · exact .inl ⟨hab, fun e => by subst e; exact hne hlab⟩)
    hwd.nodup hS.nodup hwd.mem hS.mem (by simpa using hu'.perm)
  have hDy : D y = true := by rw [heq]; simp
  have := hD x y hxy hDy
  rw [heq] at this
  simp [A, hxny] at this

/-- **G5**: the checkpoints of an order map bijectively onto the factorisations of its trace iff
the order is keyed. With `log_factor` (well-definedness, which needs `IConsistent`; `Keyed` does
not imply it): for I-consistent orders, the log map Config → trace coalgebra is a coalgebra
morphism iff keyed. -/
theorem keyed_iff (hirr : ∀ x, lt x x = false)
    (htr : ∀ x y z, lt x y = true → lt y z = true → lt x z = true) (hI : ∀ a b, I a b = I b a)
    {w₀ : List α} (h₀ : IsRun lt w₀) : Keyed lt I lab ↔ Onto lt I lab ∧ OneOne lt I lab :=
  ⟨fun hk => ⟨keyed_onto hirr htr hI hk, keyed_oneOne hk⟩, fun ⟨ho, h1⟩ =>
    have hl := oneOne_label hirr htr h₀ h1
    ⟨hl, onto_gen hirr htr hI h₀ hl ho⟩⟩

end Hopfkin.Dissect
