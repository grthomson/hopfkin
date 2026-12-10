-- P17, Δ6, A6b″(a): pomsets satisfy the laws (bialgebra, infinitesimal, cocycle, units) on all of
-- `PomQ`; the fold of a shape is its dependence order (`fold_pom`), and the fold of a restriction
-- is the restricted dependence order (`fold_restrict_pom`). So `fold_split` reads: the splits of
-- a shape's pomset are exactly (restriction to a configuration, restriction to the rest).
import Hopfkin.Dissect.Pomset

namespace Hopfkin.Dissect

open PomQ PomIso

/-- the pomset target -/
def pomAlg : ResAlg PomQ where
  unit := mk Pom.unit
  leaf := mk (Pom.atom none)
  seqM := PomQ.seq
  parM := PomQ.par
  rootM := PomQ.root
  split := PomQ.split

theorem pom_seq_unit_l : ∀ y, PomQ.seq (mk Pom.unit) y = y := ind fun Y => sound (seqUnitL Y)
theorem pom_seq_unit_r : ∀ x, PomQ.seq x (mk Pom.unit) = x := ind fun X => sound (seqUnitR X)

theorem mk_res_true (X : Pom) : mk (X.res fun _ => true) = mk X := sound (resFull X)
theorem mk_res_false (X : Pom) : mk (X.res fun _ => false) = mk Pom.unit := sound (resEmpty X)

/-- every pomset splits as (all, nothing) -/
theorem split_full : ∀ x, PomQ.split x x (mk Pom.unit) := ind fun X =>
  (split_mk X _ _).2 ⟨⟨fun _ => true, fun _ _ _ _ => rfl⟩, (mk_res_true X).symm, (mk_res_false X).symm⟩

theorem split_atom (l : Option Nat) (d p : PomQ) : PomQ.split (mk (Pom.atom l)) d p ↔
    (d = mk (Pom.atom l) ∧ p = mk Pom.unit) ∨ (d = mk Pom.unit ∧ p = mk (Pom.atom l)) := by
  rw [split_mk]
  constructor
  · rintro ⟨⟨D, hD⟩, rfl, rfl⟩
    cases h : D ()
    · have e : D = fun _ => false := funext fun u => by cases u; exact h
      subst e; exact .inr ⟨mk_res_false _, mk_res_true _⟩
    · have e : D = fun _ => true := funext fun u => by cases u; exact h
      subst e; exact .inl ⟨mk_res_true _, mk_res_false _⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨fun _ => true, fun _ _ h => by cases h⟩, (mk_res_true _).symm, (mk_res_false _).symm⟩
    · exact ⟨⟨fun _ => false, fun _ _ h => by cases h⟩, (mk_res_false _).symm, (mk_res_true _).symm⟩

theorem pom_bialg (x y d p : PomQ) : PomQ.split (PomQ.par x y) d p ↔
    ∃ d₁ p₁ d₂ p₂, PomQ.split x d₁ p₁ ∧ PomQ.split y d₂ p₂ ∧
      d = PomQ.par d₁ d₂ ∧ p = PomQ.par p₁ p₂ := by
  induction x using ind with | _ X => ?_
  induction y using ind with | _ Y => ?_
  rw [par_mk, split_mk]
  simp only [split_mk]
  constructor
  · rintro ⟨D, rfl, rfl⟩
    exact ⟨_, _, _, _, ⟨(configPar X.lt Y.lt D).1, rfl, rfl⟩, ⟨(configPar X.lt Y.lt D).2, rfl, rfl⟩,
      sound (resPar X Y D.1), sound (resPar X Y _)⟩
  · rintro ⟨_, _, _, _, ⟨D₁, rfl, rfl⟩, ⟨D₂, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨(configPar X.lt Y.lt).symm (D₁, D₂), sound (resPar X Y (Sum.elim D₁.1 D₂.1)).symm,
      sound (resPar X Y fun a => !Sum.elim D₁.1 D₂.1 a).symm⟩

theorem pom_inf (x y d p : PomQ) : PomQ.split (PomQ.seq x y) d p ↔
    (∃ p₁, PomQ.split x d p₁ ∧ p = PomQ.seq p₁ y) ∨
      (∃ d₂, PomQ.split y d₂ p ∧ d = PomQ.seq x d₂) := by
  induction x using ind with | _ X => ?_
  induction y using ind with | _ Y => ?_
  rw [seq_mk, split_mk]
  simp only [split_mk]
  have hres : ∀ D, mk ((X.seq Y).res D) = PomQ.seq (mk (X.res (D ∘ Sum.inl)))
      (mk (Y.res (D ∘ Sum.inr))) := fun D => sound (resSeq X Y D)
  constructor
  · rintro ⟨D, rfl, rfl⟩
    rw [hres, hres]
    by_cases h : ∃ y, D.1 (.inr y) = true
    · obtain ⟨y, hy⟩ := h
      have hl : D.1 ∘ Sum.inl = fun _ => true := funext fun x => D.2 (.inl x) (.inr y) rfl hy
      have hl' : (fun a => !D.1 a) ∘ Sum.inl = fun _ => false := funext fun x => by
        simp [show D.1 (.inl x) = true from congrFun hl x]
      rw [hl, hl', mk_res_true, mk_res_false, pom_seq_unit_l]
      exact .inr ⟨_, ⟨⟨D.1 ∘ Sum.inr, dc_inr D.2⟩, rfl, rfl⟩, rfl⟩
    · push_neg at h
      have hr : D.1 ∘ Sum.inr = fun _ => false := funext fun y => by simpa using h y
      have hr' : (fun a => !D.1 a) ∘ Sum.inr = fun _ => true := funext fun y => by simpa using h y
      rw [hr, hr', mk_res_true, mk_res_false, pom_seq_unit_r]
      exact .inl ⟨_, ⟨⟨D.1 ∘ Sum.inl, dc_inl D.2⟩, rfl, rfl⟩, rfl⟩
  · rintro (⟨_, ⟨D₁, rfl, rfl⟩, rfl⟩ | ⟨_, ⟨D₂, rfl, rfl⟩, rfl⟩)
    · refine ⟨⟨Sum.elim D₁.1 fun _ => false, dc_seq_left D₁.2⟩, ?_, ?_⟩ <;> rw [hres]
      · exact (pom_seq_unit_r _).symm.trans (congrArg _ (mk_res_false Y).symm)
      · exact congrArg _ (mk_res_true Y).symm
    · refine ⟨⟨Sum.elim (fun _ => true) D₂.1, dc_seq_right D₂.2⟩, ?_, ?_⟩ <;> rw [hres]
      · exact congrArg (PomQ.seq · _) (mk_res_true X).symm
      · exact (pom_seq_unit_l _).symm.trans (congrArg (PomQ.seq · _) (mk_res_false X).symm)

theorem pom_cocycle (r : Nat) (x d p : PomQ) : PomQ.split (PomQ.root r x) d p ↔
    (∃ p₁, PomQ.split x d p₁ ∧ p = PomQ.root r p₁) ∨ (d = PomQ.root r x ∧ p = mk Pom.unit) := by
  unfold PomQ.root
  rw [pom_inf]
  constructor
  · rintro (⟨p₁, h, rfl⟩ | ⟨d₂, h, rfl⟩)
    · exact .inl ⟨p₁, h, rfl⟩
    · rcases (split_atom _ _ _).1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨mk Pom.unit, by rw [pom_seq_unit_r]; exact split_full x,
          (pom_seq_unit_l _).symm⟩
  · rintro (⟨p₁, h, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inl ⟨p₁, h, rfl⟩
    · exact .inr ⟨_, (split_atom _ _ _).2 (.inl ⟨rfl, rfl⟩), rfl⟩

/-- **pomsets satisfy all the laws**, on every value -/
theorem pom_laws (P : PomQ → Prop) : Laws pomAlg P where
  units := ⟨fun y _ => pom_seq_unit_l y, fun x _ => pom_seq_unit_r x, sound parUnit⟩
  split_unit d p := by
    show PomQ.split (mk Pom.unit) d p ↔ _
    rw [split_mk]
    constructor
    · rintro ⟨D, rfl, rfl⟩; exact ⟨sound (ofEmpty (fun a => Empty.elim a.1) Empty.elim),
        sound (ofEmpty (fun a => Empty.elim a.1) Empty.elim)⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨fun _ => false, fun x => Empty.elim x⟩, sound (ofEmpty Empty.elim fun a => Empty.elim a.1),
        sound (ofEmpty Empty.elim fun a => Empty.elim a.1)⟩
  split_leaf := split_atom none
  bialg x y _ _ := pom_bialg x y
  inf x y _ _ := pom_inf x y
  cocycle r x _ := pom_cocycle r x

/-! ### The fold of a shape is its dependence order -/

/-- labels of positions: leaves `none`, rule roots `some r` -/
def posLab : (t : SP) → (s : Shape t) → Pos t s → Option Nat
  | .K, _ => fun x => Empty.elim x
  | .I, _ => fun _ => none
  | .sum p _, .inl a => posLab p a
  | .sum _ q, .inr b => posLab q b
  | .seq p q, s => Sum.elim (posLab p s.1) (posLab q s.2)
  | .par p q, s => Sum.elim (posLab p s.1) (posLab q s.2)
  | .rule r p, s => Sum.elim (posLab p s) fun _ => some r

/-- the dependence order of a shape, as a pomset -/
def depPom (t : SP) (s : Shape t) : Pom := ⟨Pos t s, inferInstance, ord t s, posLab t s, ord_strict t s⟩

/-- **the fold of `t` is `t`'s dependence order** -/
theorem fold_pom : ∀ (t : SP) (s : Shape t), den pomAlg t s = mk (depPom t s)
  | .K, _ => rfl
  | .I, _ => rfl
  | .sum p _, .inl a => fold_pom p a
  | .sum _ q, .inr b => fold_pom q b
  | .seq p q, s => by
    show PomQ.seq (den pomAlg p s.1) (den pomAlg q s.2) = _
    rw [fold_pom p s.1, fold_pom q s.2]; rfl
  | .par p q, s => by
    show PomQ.par (den pomAlg p s.1) (den pomAlg q s.2) = _
    rw [fold_pom p s.1, fold_pom q s.2]; rfl
  | .rule r p, s => by
    show PomQ.root r (den pomAlg p s) = _
    rw [fold_pom p s]; rfl

/-- **the fold of a restriction is the restricted dependence order** -/
theorem fold_restrict_pom : ∀ (t : SP) (s : Shape t) (D : Pos t s → Bool),
    (restrict t s D).fold pomAlg = mk ((depPom t s).res D)
  | .K, _, _ => sound (ofEmpty Empty.elim fun a => Empty.elim a.1)
  | .I, _, D => by
    show SPTerm.fold pomAlg (bif D () then .leaf else .nil) = _
    cases h : D ()
    · have e : D = fun _ => false := funext fun u => by cases u; exact h
      subst e; exact (mk_res_false (Pom.atom none)).symm
    · have e : D = fun _ => true := funext fun u => by cases u; exact h
      subst e; exact (mk_res_true (Pom.atom none)).symm
  | .sum p _, .inl a, D => fold_restrict_pom p a D
  | .sum _ q, .inr b, D => fold_restrict_pom q b D
  | .seq p q, s, D => by
    show PomQ.seq (SPTerm.fold pomAlg _) (SPTerm.fold pomAlg _) = _
    rw [fold_restrict_pom p s.1, fold_restrict_pom q s.2]
    exact (sound (resSeq (depPom p s.1) (depPom q s.2) D)).symm
  | .par p q, s, D => by
    show PomQ.par (SPTerm.fold pomAlg _) (SPTerm.fold pomAlg _) = _
    rw [fold_restrict_pom p s.1, fold_restrict_pom q s.2]
    exact (sound (resPar (depPom p s.1) (depPom q s.2) D)).symm
  | .rule r p, s, D => by
    have hs := sound (resSeq (depPom p s) (Pom.atom (some r)) D)
    cases h : D (Sum.inr ())
    · simp only [restrict, h, cond_false]
      rw [fold_restrict_pom p s]
      refine Eq.trans ?_ hs.symm
      exact (sound (((PomIso.refl _).seqC (resNone (Pom.atom (some r)) (D ∘ Sum.inr)
        fun u => by cases u; exact h)).trans (seqUnitR _))).symm
    · simp only [restrict, h, cond_true]
      show PomQ.root r (SPTerm.fold pomAlg _) = _
      rw [fold_restrict_pom p s]
      refine Eq.trans ?_ hs.symm
      exact sound ((PomIso.refl _).seqC (resAll (Pom.atom (some r)) (D ∘ Sum.inr)
        fun u => by cases u; exact h).symm)

/-- **the fold theorem for pomsets**: the splits of a shape's dependence order are exactly its
restrictions to a configuration and to the rest -/
theorem pom_fold_split (t : SP) (s : Shape t) (d p : PomQ) :
    PomQ.split (mk (depPom t s)) d p ↔ ∃ D : Config (ord t s),
      d = mk ((depPom t s).res D.1) ∧ p = mk ((depPom t s).res fun x => !D.1 x) := by
  rw [← fold_pom, show PomQ.split = pomAlg.split from rfl, fold_split (pom_laws _)]
  simp only [Spl, fold_restrict_pom]
  exact Iff.rfl

end Hopfkin.Dissect
