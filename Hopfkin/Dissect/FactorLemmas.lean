-- P17, Δ8 1(a), lemmas. Under the order laws (associativity and units of `seq` and `par`,
-- commutativity of `par`, and "a root step is a step after its premises"), the fold of a
-- restriction `t|F` splits
-- * as `par` along a *separated* subset `E ⊆ F` (no order between `E` and `F ∖ E`): `fold_sep`;
-- * as `seq` along a *series cut* `E ⊆ F` (all of `E` below all of `F ∖ E`): `fold_cut`;
-- and a restriction to one position is that position's step (`fold_atom`).
import Hopfkin.Dissect.PomLaws

namespace Hopfkin.Dissect

universe u
variable {M : Type u} {A : ResAlg M}

/-- the order laws: what, beyond the split laws, makes the fold depend on the order only -/
structure OrderLaws (A : ResAlg M) : Prop where
  seq_assoc : ∀ x y z, A.seqM (A.seqM x y) z = A.seqM x (A.seqM y z)
  seq_unit_l : ∀ x, A.seqM A.unit x = x
  seq_unit_r : ∀ x, A.seqM x A.unit = x
  par_assoc : ∀ x y z, A.parM (A.parM x y) z = A.parM x (A.parM y z)
  par_comm : ∀ x y, A.parM x y = A.parM y x
  par_unit : ∀ x, A.parM x A.unit = x
  root_seq : ∀ r x, A.rootM r x = A.seqM x (A.rootM r A.unit)

theorem OrderLaws.par_unit_l (h : OrderLaws A) (x : M) : A.parM A.unit x = x :=
  (h.par_comm _ _).trans (h.par_unit x)

theorem OrderLaws.par_swap (h : OrderLaws A) (a b c d : M) :
    A.parM (A.parM a b) (A.parM c d) = A.parM (A.parM a c) (A.parM b d) := by
  rw [h.par_assoc, ← h.par_assoc b, h.par_comm b c, h.par_assoc c, ← h.par_assoc a]

theorem OrderLaws.root_after (h : OrderLaws A) (r : Nat) (a b : M) :
    A.rootM r (A.seqM a b) = A.seqM a (A.rootM r b) := by
  rw [h.root_seq, h.root_seq r b, h.seq_assoc]

/-- the value of a single step: a leaf, or a root `r` over nothing -/
def atomV (A : ResAlg M) : Option Nat → M
  | none => A.leaf
  | some r => A.rootM r A.unit

theorem fold_ext {t : SP} {s : Shape t} {D D' : Pos t s → Bool} (hD : ∀ y, D y = D' y) :
    (restrict t s D).fold A = (restrict t s D').fold A := by rw [funext hD]

theorem fold_empty (h : OrderLaws A) : ∀ (t : SP) (s : Shape t) (F : Pos t s → Bool),
    (∀ x, F x = false) → (restrict t s F).fold A = A.unit
  | .K, _, _, _ => rfl
  | .I, _, F, hF => by simp only [restrict, hF (), cond_false]; rfl
  | .sum p _, .inl a, F, hF => fold_empty h p a F hF
  | .sum _ q, .inr b, F, hF => fold_empty h q b F hF
  | .seq p q, s, F, hF => by
    show A.seqM _ _ = _
    rw [fold_empty h p s.1 (F ∘ Sum.inl) fun _ => hF _, fold_empty h q s.2 (F ∘ Sum.inr) fun _ => hF _, h.seq_unit_l]
  | .par p q, s, F, hF => by
    show A.parM _ _ = _
    rw [fold_empty h p s.1 (F ∘ Sum.inl) fun _ => hF _, fold_empty h q s.2 (F ∘ Sum.inr) fun _ => hF _, h.par_unit]
  | .rule r p, s, F, hF => by
    simp only [restrict, hF (.inr ()), cond_false]; exact fold_empty h p s (F ∘ Sum.inl) fun _ => hF _

theorem fold_atom (h : OrderLaws A) : ∀ (t : SP) (s : Shape t) (F : Pos t s → Bool) (x : Pos t s),
    (∀ y, F y = true ↔ y = x) → (restrict t s F).fold A = atomV A (posLab t s x)
  | .K, _, _, x, _ => x.elim
  | .I, _, F, (), hF => by simp only [restrict, (hF ()).2 rfl, cond_true]; rfl
  | .sum p _, .inl a, F, x, hF => fold_atom h p a F x hF
  | .sum _ q, .inr b, F, x, hF => fold_atom h q b F x hF
  | .seq p q, s, F, .inl x, hF => by
    show A.seqM _ _ = _
    rw [fold_atom h p s.1 (F ∘ Sum.inl) x fun y => (hF _).trans Sum.inl_injective.eq_iff,
      fold_empty h q s.2 (F ∘ Sum.inr) fun y => Bool.eq_false_iff.2 fun hy => Sum.inr_ne_inl ((hF _).1 hy),
      h.seq_unit_r]; rfl
  | .seq p q, s, F, .inr x, hF => by
    show A.seqM _ _ = _
    rw [fold_atom h q s.2 (F ∘ Sum.inr) x fun y => (hF _).trans Sum.inr_injective.eq_iff,
      fold_empty h p s.1 (F ∘ Sum.inl) fun y => Bool.eq_false_iff.2 fun hy => Sum.inl_ne_inr ((hF _).1 hy),
      h.seq_unit_l]; rfl
  | .par p q, s, F, .inl x, hF => by
    show A.parM _ _ = _
    rw [fold_atom h p s.1 (F ∘ Sum.inl) x fun y => (hF _).trans Sum.inl_injective.eq_iff,
      fold_empty h q s.2 (F ∘ Sum.inr) fun y => Bool.eq_false_iff.2 fun hy => Sum.inr_ne_inl ((hF _).1 hy),
      h.par_unit]; rfl
  | .par p q, s, F, .inr x, hF => by
    show A.parM _ _ = _
    rw [fold_atom h q s.2 (F ∘ Sum.inr) x fun y => (hF _).trans Sum.inr_injective.eq_iff,
      fold_empty h p s.1 (F ∘ Sum.inl) fun y => Bool.eq_false_iff.2 fun hy => Sum.inl_ne_inr ((hF _).1 hy),
      h.par_unit_l]; rfl
  | .rule r p, s, F, .inl x, hF => by
    have hr : F (.inr ()) = false := Bool.eq_false_iff.2 fun hy => Sum.inr_ne_inl ((hF _).1 hy)
    simp only [restrict, hr, cond_false]
    exact fold_atom h p s (F ∘ Sum.inl) x fun y => (hF _).trans Sum.inl_injective.eq_iff
  | .rule r p, s, F, .inr (), hF => by
    simp only [restrict, (hF _).2 rfl, cond_true]
    show A.rootM r _ = _
    rw [fold_empty h p s (F ∘ Sum.inl) fun y => Bool.eq_false_iff.2 fun hy => Sum.inl_ne_inr ((hF _).1 hy)]; rfl

/-- a separated subset splits the restriction as `par` -/
theorem fold_sep (h : OrderLaws A) : ∀ (t : SP) (s : Shape t) (F E G : Pos t s → Bool),
    (∀ y, E y = true → F y = true) → (∀ y, G y = (F y && !E y)) →
    (∀ y z, E y = true → F z = true → E z = false → ord t s y z = false ∧ ord t s z y = false) →
    (restrict t s F).fold A = A.parM ((restrict t s E).fold A) ((restrict t s G).fold A)
  | .K, _, _, _, _, _, _, _ => (h.par_unit _).symm
  | .I, s, F, E, G, hEF, hG, _ => by
    cases hE : E ()
    · rw [fold_ext (A := A) (D := G) (D' := F) fun y => by cases y; rw [hG, hE]; simp,
        fold_empty h .I s E fun y => by cases y; exact hE, h.par_unit_l]
    · have hF := hEF () hE
      rw [fold_empty h .I s G fun y => by cases y; rw [hG, hE, hF]; rfl,
        fold_ext (A := A) (D := F) (D' := E) fun y => by cases y; rw [hE, hF], h.par_unit]
  | .sum p _, .inl a, F, E, G, hEF, hG, hs => fold_sep h p a F E G hEF hG hs
  | .sum _ q, .inr b, F, E, G, hEF, hG, hs => fold_sep h q b F E G hEF hG hs
  | .par p q, s, F, E, G, hEF, hG, hs => by
    show A.parM _ _ = A.parM (A.parM _ _) (A.parM _ _)
    rw [fold_sep h p s.1 (F ∘ Sum.inl) (E ∘ Sum.inl) (G ∘ Sum.inl) (fun _ => hEF _) (fun _ => hG _)
        fun y z => hs (.inl y) (.inl z),
      fold_sep h q s.2 (F ∘ Sum.inr) (E ∘ Sum.inr) (G ∘ Sum.inr) (fun _ => hEF _) (fun _ => hG _)
        fun y z => hs (.inr y) (.inr z), h.par_swap]
  | .seq p q, s, F, E, G, hEF, hG, hs => by
    have hpq : ∀ a b, E (.inl a) = true → F (.inr b) = true → E (.inr b) = true := fun a b ha hb => by
      by_contra hb'
      have := (hs _ _ ha hb (Bool.eq_false_iff.2 hb')).1
      simp [ord, seqR] at this
    have hqp : ∀ a b, E (.inr b) = true → F (.inl a) = true → E (.inl a) = true := fun a b hb ha => by
      by_contra ha'
      have := (hs _ _ hb ha (Bool.eq_false_iff.2 ha')).2
      simp [ord, seqR] at this
    by_cases P1 : ∀ a, E (.inl a) = false <;> by_cases P2 : ∀ b, E (.inr b) = false
    · have hE0 : ∀ y, E y = false := fun y => by rcases y with a | b; exacts [P1 a, P2 b]
      rw [fold_empty h _ s E hE0, fold_ext (A := A) (D := G) (D' := F) fun y => by rw [hG, hE0]; simp,
        h.par_unit_l]
    · simp only [not_forall, Bool.not_eq_false] at P2
      obtain ⟨b, hb⟩ := P2
      have hF1 : ∀ a, F (.inl a) = false := fun a => Bool.eq_false_iff.2 fun ha => by
        have := hqp a b hb ha; rw [P1 a] at this; exact Bool.false_ne_true this
      show A.seqM _ _ = A.parM (A.seqM _ _) (A.seqM _ _)
      rw [fold_empty h p s.1 (F ∘ Sum.inl) hF1, fold_empty h p s.1 (E ∘ Sum.inl) P1,
        fold_empty h p s.1 (G ∘ Sum.inl) (fun a => by simp [Function.comp, hG, hF1 a]),
        h.seq_unit_l, h.seq_unit_l, h.seq_unit_l]
      exact fold_sep h q s.2 _ _ _ (fun _ => hEF _) (fun _ => hG _) fun y z => hs (.inr y) (.inr z)
    · simp only [not_forall, Bool.not_eq_false] at P1
      obtain ⟨a, ha⟩ := P1
      have hF2 : ∀ b, F (.inr b) = false := fun b => Bool.eq_false_iff.2 fun hb => by
        have := hpq a b ha hb; rw [P2 b] at this; exact Bool.false_ne_true this
      show A.seqM _ _ = A.parM (A.seqM _ _) (A.seqM _ _)
      rw [fold_empty h q s.2 (F ∘ Sum.inr) hF2, fold_empty h q s.2 (E ∘ Sum.inr) P2,
        fold_empty h q s.2 (G ∘ Sum.inr) (fun b => by simp [Function.comp, hG, hF2 b]),
        h.seq_unit_r, h.seq_unit_r, h.seq_unit_r]
      exact fold_sep h p s.1 _ _ _ (fun _ => hEF _) (fun _ => hG _) fun y z => hs (.inl y) (.inl z)
    · simp only [not_forall, Bool.not_eq_false] at P1 P2
      obtain ⟨a, ha⟩ := P1
      obtain ⟨b, hb⟩ := P2
      have hFE : ∀ y, F y = E y := fun y => Bool.eq_iff_iff.2 ⟨fun hy => by
        rcases y with a' | b'; exacts [hqp a' b hb hy, hpq a b' ha hy], hEF y⟩
      rw [fold_empty h _ s G fun y => by rw [hG, hFE]; simp, fold_ext (A := A) hFE, h.par_unit]
  | .rule r p, s, F, E, G, hEF, hG, hs => by
    cases hFr : F (.inr ())
    · have hEr : E (.inr ()) = false := Bool.eq_false_iff.2 fun he => by rw [hEF _ he] at hFr; cases hFr
      have hGr : G (.inr ()) = false := by rw [hG, hFr]; rfl
      simp only [restrict, hFr, hEr, hGr, cond_false]
      exact fold_sep h p s _ _ _ (fun _ => hEF _) (fun _ => hG _) fun y z => hs (.inl y) (.inl z)
    · cases hEr : E (.inr ())
      · have hE0 : ∀ y, E y = false := fun y => by
          rcases y with a | ⟨⟩
          · exact Bool.eq_false_iff.2 fun ha => by have := (hs _ _ ha hFr hEr).1; simp [ord, seqR] at this
          · exact hEr
        rw [fold_empty h _ s E hE0, fold_ext (A := A) (D := G) (D' := F) fun y => by rw [hG, hE0]; simp,
          h.par_unit_l]
      · have hFE : ∀ y, F y = E y := fun y => Bool.eq_iff_iff.2 ⟨fun hy => by
          rcases y with a | ⟨⟩
          · by_contra ha
            have := (hs _ _ hEr hy (Bool.eq_false_iff.2 ha)).2; simp [ord, seqR] at this
          · exact hEr, hEF y⟩
        rw [fold_empty h _ s G fun y => by rw [hG, hFE]; simp, fold_ext (A := A) hFE, h.par_unit]

end Hopfkin.Dissect
