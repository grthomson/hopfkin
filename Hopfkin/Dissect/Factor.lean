-- P17, Δ8 1(a): **the fold factors through the dependence order**. For an interpretation
-- satisfying the order laws (`OrderLaws`: associativity and units of `seq`/`par`, commutativity of
-- `par`, `rootM r x = seqM x (rootM r unit)`), shapes with isomorphic labelled dependence orders
-- have equal folds (`resumable_factors_pom`). The split laws alone do not suffice: CK forests
-- satisfy them but are planar (`ck_not_factor`, `Bridges/CK.lean`). Proof: structural recursion
-- on one side; the other side is cut along the image of each part (`fold_sep`, `fold_cut`).
import Hopfkin.Dissect.FactorLemmas
import Hopfkin.Dissect.FoldInst

namespace Hopfkin.Dissect

universe u
variable {M : Type u} {A : ResAlg M}

/-- a series cut splits the restriction as `seq` -/
theorem fold_cut (h : OrderLaws A) : ∀ (t : SP) (s : Shape t) (F E G : Pos t s → Bool),
    (∀ y, E y = true → F y = true) → (∀ y, G y = (F y && !E y)) →
    (∀ y z, E y = true → F z = true → E z = false → ord t s y z = true) →
    (restrict t s F).fold A = A.seqM ((restrict t s E).fold A) ((restrict t s G).fold A)
  | .K, _, _, _, _, _, _, _ => (h.seq_unit_l _).symm
  | .I, s, F, E, G, hEF, hG, _ => by
    cases hE : E ()
    · rw [fold_ext (A := A) (D := G) (D' := F) fun y => by cases y; rw [hG, hE]; simp,
        fold_empty h .I s E fun y => by cases y; exact hE, h.seq_unit_l]
    · have hF := hEF () hE
      rw [fold_empty h .I s G fun y => by cases y; rw [hG, hE, hF]; rfl,
        fold_ext (A := A) (D := F) (D' := E) fun y => by cases y; rw [hE, hF], h.seq_unit_r]
  | .sum p _, .inl a, F, E, G, hEF, hG, hc => fold_cut h p a F E G hEF hG hc
  | .sum _ q, .inr b, F, E, G, hEF, hG, hc => fold_cut h q b F E G hEF hG hc
  | .par p q, s, F, E, G, hEF, hG, hc => by
    have hpq : ∀ a b, E (.inl a) = true → F (.inr b) = true → E (.inr b) = true := fun a b ha hb => by
      by_contra hb'; have := hc _ _ ha hb (Bool.eq_false_iff.2 hb'); simp [ord, parR] at this
    have hqp : ∀ a b, E (.inr b) = true → F (.inl a) = true → E (.inl a) = true := fun a b hb ha => by
      by_contra ha'; have := hc _ _ hb ha (Bool.eq_false_iff.2 ha'); simp [ord, parR] at this
    by_cases P1 : ∀ a, E (.inl a) = false <;> by_cases P2 : ∀ b, E (.inr b) = false
    · have hE0 : ∀ y, E y = false := fun y => by rcases y with a | b; exacts [P1 a, P2 b]
      rw [fold_empty h _ s E hE0, fold_ext (A := A) (D := G) (D' := F) fun y => by rw [hG, hE0]; simp,
        h.seq_unit_l]
    · simp only [not_forall, Bool.not_eq_false] at P2
      obtain ⟨b, hb⟩ := P2
      have hF1 : ∀ a, F (.inl a) = false := fun a => Bool.eq_false_iff.2 fun ha => by
        have := hqp a b hb ha; rw [P1 a] at this; exact Bool.false_ne_true this
      show A.parM _ _ = A.seqM (A.parM _ _) (A.parM _ _)
      rw [fold_empty h p s.1 (F ∘ Sum.inl) hF1, fold_empty h p s.1 (E ∘ Sum.inl) P1,
        fold_empty h p s.1 (G ∘ Sum.inl) (fun a => by simp [Function.comp, hG, hF1 a]),
        h.par_unit_l, h.par_unit_l, h.par_unit_l]
      exact fold_cut h q s.2 _ _ _ (fun _ => hEF _) (fun _ => hG _) fun y z => hc (.inr y) (.inr z)
    · simp only [not_forall, Bool.not_eq_false] at P1
      obtain ⟨a, ha⟩ := P1
      have hF2 : ∀ b, F (.inr b) = false := fun b => Bool.eq_false_iff.2 fun hb => by
        have := hpq a b ha hb; rw [P2 b] at this; exact Bool.false_ne_true this
      show A.parM _ _ = A.seqM (A.parM _ _) (A.parM _ _)
      rw [fold_empty h q s.2 (F ∘ Sum.inr) hF2, fold_empty h q s.2 (E ∘ Sum.inr) P2,
        fold_empty h q s.2 (G ∘ Sum.inr) (fun b => by simp [Function.comp, hG, hF2 b]),
        h.par_unit, h.par_unit, h.par_unit]
      exact fold_cut h p s.1 _ _ _ (fun _ => hEF _) (fun _ => hG _) fun y z => hc (.inl y) (.inl z)
    · simp only [not_forall, Bool.not_eq_false] at P1 P2
      obtain ⟨a, ha⟩ := P1
      obtain ⟨b, hb⟩ := P2
      have hFE : ∀ y, F y = E y := fun y => Bool.eq_iff_iff.2 ⟨fun hy => by
        rcases y with a' | b'; exacts [hqp a' b hb hy, hpq a b' ha hy], hEF y⟩
      rw [fold_empty h _ s G fun y => by rw [hG, hFE]; simp, fold_ext (A := A) hFE, h.seq_unit_r]
  | .seq p q, s, F, E, G, hEF, hG, hc => by
    have hqp : ∀ a b, E (.inr b) = true → F (.inl a) = true → E (.inl a) = true := fun a b hb ha => by
      by_contra ha'; have := hc _ _ hb ha (Bool.eq_false_iff.2 ha'); simp [ord, seqR] at this
    show A.seqM _ _ = A.seqM (A.seqM _ _) (A.seqM _ _)
    by_cases P2 : ∀ b, E (.inr b) = false
    · rw [fold_cut h p s.1 (F ∘ Sum.inl) (E ∘ Sum.inl) (G ∘ Sum.inl) (fun _ => hEF _) (fun _ => hG _)
          fun y z => hc (.inl y) (.inl z),
        fold_empty h q s.2 (E ∘ Sum.inr) P2, h.seq_unit_r,
        fold_ext (A := A) (D := G ∘ Sum.inr) (D' := F ∘ Sum.inr)
          (fun b => by simp [Function.comp, hG, P2 b]), h.seq_assoc]
    · simp only [not_forall, Bool.not_eq_false] at P2
      obtain ⟨b, hb⟩ := P2
      rw [fold_cut h q s.2 (F ∘ Sum.inr) (E ∘ Sum.inr) (G ∘ Sum.inr) (fun _ => hEF _) (fun _ => hG _)
          fun y z => hc (.inr y) (.inr z),
        fold_empty h p s.1 (G ∘ Sum.inl) (fun a => by
          simp only [Function.comp, hG]; cases hF : F (.inl a); rfl; rw [hqp a b hb hF]; rfl),
        h.seq_unit_l,
        fold_ext (A := A) (D := E ∘ Sum.inl) (D' := F ∘ Sum.inl) (fun a => Bool.eq_iff_iff.2
          ⟨hEF _, hqp a b hb⟩), ← h.seq_assoc]
  | .rule r p, s, F, E, G, hEF, hG, hc => by
    cases hFr : F (.inr ())
    · have hEr : E (.inr ()) = false := Bool.eq_false_iff.2 fun he => by rw [hEF _ he] at hFr; cases hFr
      have hGr : G (.inr ()) = false := by rw [hG, hFr]; rfl
      simp only [restrict, hFr, hEr, hGr, cond_false]
      exact fold_cut h p s _ _ _ (fun _ => hEF _) (fun _ => hG _) fun y z => hc (.inl y) (.inl z)
    · cases hEr : E (.inr ())
      · have hGr : G (.inr ()) = true := by rw [hG, hFr, hEr]; rfl
        simp only [restrict, hFr, hEr, hGr, cond_true, cond_false]
        show A.rootM r _ = A.seqM _ (A.rootM r _)
        rw [fold_cut h p s (F ∘ Sum.inl) (E ∘ Sum.inl) (G ∘ Sum.inl) (fun _ => hEF _) (fun _ => hG _)
          fun y z => hc (.inl y) (.inl z), h.root_after]
      · have hFE : ∀ y, F y = E y := fun y => Bool.eq_iff_iff.2 ⟨fun hy => by
          rcases y with a | ⟨⟩
          · by_contra ha
            have := hc _ _ hEr hy (Bool.eq_false_iff.2 ha); simp [ord, seqR] at this
          · exact hEr, hEF y⟩
        rw [fold_empty h _ s G fun y => by rw [hG, hFE]; simp, fold_ext (A := A) hFE, h.seq_unit_r]

/-! ### Images of the two parts of a position set -/

section Img
variable {α β γ : Type} {F : γ → Bool} (e : α ⊕ β ≃ {y // F y = true})

/-- the image of the left part -/
noncomputable def imgL (y : γ) : Bool :=
  @decide (∃ a, (e (.inl a)).1 = y) (Classical.propDecidable _)

theorem imgL_iff {y : γ} : imgL e y = true ↔ ∃ a, (e (.inl a)).1 = y :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

theorem imgL_le (y : γ) (hy : imgL e y = true) : F y = true := by
  obtain ⟨a, rfl⟩ := (imgL_iff e).1 hy; exact (e _).2

theorem imgL_inl (a : α) : imgL e (e (.inl a)).1 = true := (imgL_iff e).2 ⟨a, rfl⟩

theorem imgL_inr (b : β) : imgL e (e (.inr b)).1 = false :=
  Bool.eq_false_iff.2 fun h => by
    obtain ⟨_, ha⟩ := (imgL_iff e).1 h
    exact Sum.inl_ne_inr (e.injective (Subtype.ext ha))

theorem eq_inr {y : γ} (hy : F y = true) (h : imgL e y = false) : ∃ b, (e (.inr b)).1 = y := by
  rcases hz : e.symm ⟨y, hy⟩ with a | b
  · have := imgL_inl e a; rw [← (e.symm_apply_eq).1 hz] at this; rw [h] at this; cases this
  · exact ⟨b, congrArg Subtype.val ((e.symm_apply_eq).1 hz).symm⟩

/-- the left part, onto its image -/
noncomputable def eL : α ≃ {y // imgL e y = true} :=
  Equiv.ofBijective (fun a => ⟨(e (.inl a)).1, imgL_inl e a⟩)
    ⟨fun a a' h => by
        have h' := congrArg Subtype.val h; simp only at h'
        exact Sum.inl_injective (e.injective (Subtype.ext h')),
      fun ⟨y, hy⟩ => by obtain ⟨a, rfl⟩ := (imgL_iff e).1 hy; exact ⟨a, rfl⟩⟩

/-- the right part, onto the rest -/
noncomputable def eR : β ≃ {y // (F y && !imgL e y) = true} :=
  Equiv.ofBijective (fun b => ⟨(e (.inr b)).1, by simp [(e _).2, imgL_inr]⟩)
    ⟨fun b b' h => by
        have h' := congrArg Subtype.val h; simp only at h'
        exact Sum.inr_injective (e.injective (Subtype.ext h')),
      fun ⟨y, hy⟩ => by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
        obtain ⟨b, rfl⟩ := eq_inr e hy.1 hy.2; exact ⟨b, rfl⟩⟩

end Img

/-! ### The theorem -/

/-- the fold of `t` equals the fold of any restriction of `t'` order-isomorphic to `t` -/
theorem factor_aux (h : OrderLaws A) : ∀ (t : SP) (s : Shape t) (t' : SP) (s' : Shape t')
    (F : Pos t' s' → Bool) (e : Pos t s ≃ {y // F y = true}),
    (∀ a b, ord t' s' (e a).1 (e b).1 = ord t s a b) → (∀ a, posLab t' s' (e a).1 = posLab t s a) →
    den A t s = (restrict t' s' F).fold A
  | .K, _, t', s', F, e, _, _ =>
    (fold_empty h t' s' F fun y => Bool.eq_false_iff.2 fun hy => (e.symm ⟨y, hy⟩).elim).symm
  | .I, _, t', s', F, e, _, hl => by
    have hF : ∀ y, F y = true ↔ y = (e ()).1 := fun y =>
      ⟨fun hy => by
        have := e.apply_symm_apply ⟨y, hy⟩
        rw [show e.symm ⟨y, hy⟩ = () from rfl] at this
        exact (congrArg Subtype.val this).symm,
       fun hy => hy ▸ (e ()).2⟩
    rw [fold_atom h t' s' F _ hF, hl ()]; rfl
  | .sum p _, .inl a, t', s', F, e, hlt, hl => factor_aux h p a t' s' F e hlt hl
  | .sum _ q, .inr b, t', s', F, e, hlt, hl => factor_aux h q b t' s' F e hlt hl
  | .par p q, s, t', s', F, e, hlt, hl => by
    let e' : Pos p s.1 ⊕ Pos q s.2 ≃ {y // F y = true} := e
    rw [fold_sep h t' s' F (imgL e') (fun y => F y && !imgL e' y) (imgL_le e') (fun _ => rfl)
      fun y z hy hz hz' => by
        obtain ⟨a, rfl⟩ := (imgL_iff e').1 hy
        obtain ⟨b, rfl⟩ := eq_inr e' hz hz'
        exact ⟨(hlt (.inl a) (.inr b)).trans rfl, (hlt (.inr b) (.inl a)).trans rfl⟩]
    show A.parM (den A p s.1) (den A q s.2) = _
    rw [factor_aux h p s.1 t' s' _ (eL e') (fun a b => hlt (.inl a) (.inl b)) (fun a => hl (.inl a)),
      factor_aux h q s.2 t' s' _ (eR e') (fun a b => hlt (.inr a) (.inr b)) (fun a => hl (.inr a))]
  | .seq p q, s, t', s', F, e, hlt, hl => by
    let e' : Pos p s.1 ⊕ Pos q s.2 ≃ {y // F y = true} := e
    rw [fold_cut h t' s' F (imgL e') (fun y => F y && !imgL e' y) (imgL_le e') (fun _ => rfl)
      fun y z hy hz hz' => by
        obtain ⟨a, rfl⟩ := (imgL_iff e').1 hy
        obtain ⟨b, rfl⟩ := eq_inr e' hz hz'
        exact (hlt (.inl a) (.inr b)).trans rfl]
    show A.seqM (den A p s.1) (den A q s.2) = _
    rw [factor_aux h p s.1 t' s' _ (eL e') (fun a b => hlt (.inl a) (.inl b)) (fun a => hl (.inl a)),
      factor_aux h q s.2 t' s' _ (eR e') (fun a b => hlt (.inr a) (.inr b)) (fun a => hl (.inr a))]
  | .rule r p, s, t', s', F, e, hlt, hl => by
    let e' : Pos p s ⊕ Unit ≃ {y // F y = true} := e
    rw [fold_cut h t' s' F (imgL e') (fun y => F y && !imgL e' y) (imgL_le e') (fun _ => rfl)
      fun y z hy hz hz' => by
        obtain ⟨a, rfl⟩ := (imgL_iff e').1 hy
        obtain ⟨b, rfl⟩ := eq_inr e' hz hz'
        exact (hlt (.inl a) (.inr b)).trans rfl]
    have hG : ∀ y, (F y && !imgL e' y) = true ↔ y = (e' (.inr ())).1 := fun y =>
      ⟨fun hy => by
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hy
        obtain ⟨⟨⟩, rfl⟩ := eq_inr e' hy.1 hy.2; rfl,
       fun hy => by subst hy; simp [(e' _).2, imgL_inr]⟩
    have hr : posLab t' s' (e' (.inr ())).1 = some r := hl (.inr ())
    show A.rootM r (den A p s) = _
    rw [h.root_seq, factor_aux h p s t' s' (imgL e') (eL e') (fun a b => hlt (.inl a) (.inl b))
      (fun a => hl (.inl a)), fold_atom h t' s' (fun y => F y && !imgL e' y) _ hG, hr]; rfl

/-- **`resumable_factors_pom`**: under the order laws, shapes with isomorphic labelled dependence
orders have equal folds -/
theorem resumable_factors_pom (h : OrderLaws A) (t : SP) (s : Shape t) (t' : SP) (s' : Shape t')
    (i : PomIso (depPom t s) (depPom t' s')) : den A t s = den A t' s' :=
  factor_aux h t s t' s' (fun _ => true) (i.e.trans (Equiv.subtypeUnivEquiv fun _ => rfl).symm)
    (fun a b => i.lt_eq a b) (fun a => i.lab_eq a)

/-- the same, through the pomset fold: the fold factors through `den pomAlg` -/
theorem resumable_factors_pom' (h : OrderLaws A) (t : SP) (s : Shape t) (t' : SP) (s' : Shape t')
    (hd : den pomAlg t s = den pomAlg t' s') : den A t s = den A t' s' := by
  rw [fold_pom, fold_pom] at hd
  obtain ⟨i⟩ := Quotient.exact hd
  exact resumable_factors_pom h t s t' s' i

/-- the order laws are satisfiable: sizes -/
theorem size_orderLaws : OrderLaws sizeAlg where
  seq_assoc := Nat.add_assoc
  seq_unit_l := Nat.zero_add
  seq_unit_r := Nat.add_zero
  par_assoc := Nat.add_assoc
  par_comm := Nat.add_comm
  par_unit := Nat.add_zero
  root_seq _ _ := rfl

end Hopfkin.Dissect
