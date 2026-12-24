/-
Counted start/finish observation, part 5: sharpness.

Futures can express the order N, fork-join programs cannot (`n_not_forkJoin`). Adding N breaks linear
independence: (a;a)∥(a;a) + (a∥a);(a∥a) and 2N have the same counted runs (`n_relation`,
`sq_programs`, and `n_runs` on timetables).
-/
import Hopfkin.Dissect.ForkJoinComplete
import Mathlib.SetTheory.Cardinal.Finite

open Classical

namespace Hopfkin.Dissect.Free
variable {Λ : Type}

/-! ### Sharpness: the order N -/

/-- four tasks `(i, false)` before `(i, true)`, and `(i, false) < (j, true)` when `c i j` -/
def sq (a : Λ) (c : Bool → Bool → Prop) : MO Λ :=
  ⟨Bool × Bool, inferInstance, fun x y => x.2 = false ∧ y.2 = true ∧ (x.1 = y.1 ∨ c x.1 y.1),
    fun _ => a, fun _ => 0, fun _ => 0⟩

/-- N: two chains and one cross relation -/
abbrev orderN (a : Λ) : MO Λ := sq a fun i _ => i = false

theorem emb_sq {K : MO Λ} {a : Λ} {c : Bool → Bool → Prop} (φ : Bool × Bool ≃ K.α) :
    Emb K (sq a c) φ ↔ Emb K (sq a fun _ _ => False) φ ∧
      ∀ i, c i (!i) → K.lt (φ (i, false)) (φ (!i, true)) := by
  constructor
  · intro h
    refine ⟨⟨fun x y hxy => h.lt x y ⟨hxy.1, hxy.2.1, hxy.2.2.imp_right False.elim⟩, h.lab, h.l, h.r⟩, ?_⟩
    exact fun i hi => h.lt (i, false) (!i, true) ⟨rfl, rfl, .inr hi⟩
  · rintro ⟨h, h'⟩
    refine ⟨?_, h.lab, h.l, h.r⟩
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨hx, hy, hij⟩
    by_cases e : i = j
    · exact h.lt _ _ ⟨hx, hy, .inl e⟩
    · have hx : x = false := hx
      have hy : y = true := hy
      have hj : j = !i := by revert e; cases i <;> cases j <;> simp
      subst hx; subst hy; subst hj
      exact h' i (hij.resolve_left e)

/-- swap the two chains -/
def flip2 : Bool × Bool ≃ Bool × Bool where
  toFun x := (!x.1, x.2)
  invFun x := (!x.1, x.2)
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro ⟨_ | _, _⟩ <;> rfl

/-- N and its mirror image -/
theorem n_flip (a : Λ) : Iso (orderN a) (sq a fun i _ => i = true) := by
  refine ⟨flip2, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  rintro ⟨i, x⟩ ⟨j, y⟩
  show (x = false ∧ y = true ∧ (i = j ∨ i = false)) ↔
    (x = false ∧ y = true ∧ ((!i) = (!j) ∨ (!i) = true))
  cases i <;> cases j <;> simp

theorem count4 {T : Type} [Finite T] (p q u v : T → Prop) (hU : ∀ t, p t ∨ q t ↔ u t)
    (hI : ∀ t, p t ∧ q t ↔ v t) : Nat.card {t // u t} + Nat.card {t // v t} =
      Nat.card {t // p t} + Nat.card {t // q t} := by
  haveI := Fintype.ofFinite T
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Eq.trans ?_ (Finset.card_union_add_card_inter _ _)
  congr 2
  · ext t; simp [hU]
  · ext t; simp [hI]

theorem E_nat (K P : MO Λ) : E K P = Nat.card {φ : P.α ≃ K.α // Emb K P φ} := by
  rw [E, Nat.card_eq_fintype_card]

/-- **N is not independent of fork-join programs**: two chains side by side, plus fork-join of both
pairs, have the same counted runs as two copies of N, on every interval-order test. -/
theorem n_relation (a : Λ) {K : MO Λ} (iK : IsInterval K.lt) :
    E K (sq a fun _ _ => False) + E K (sq a fun _ _ => True) = 2 * E K (orderN a) := by
  have hN : E K (orderN a) = E K (sq a fun i _ => i = true) := E_iso (n_flip a)
  haveI : Finite (Bool × Bool ≃ K.α) := inferInstance
  rw [Nat.two_mul]
  refine Eq.trans ?_ (congrArg (E K (orderN a) + ·) hN.symm)
  rw [E_nat, E_nat, E_nat, E_nat]
  refine count4 (T := Bool × Bool ≃ K.α) (fun φ => Emb K (orderN a) φ)
    (fun φ => Emb K (sq a fun i _ => i = true) φ) (fun φ => Emb K (sq a fun _ _ => False) φ)
    (fun φ => Emb K (sq a fun _ _ => True) φ) (fun φ => ?_) (fun φ => ?_)
  · refine Iff.trans (or_congr (emb_sq φ) (emb_sq φ)) ?_
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases iK _ _ _ _ (h.lt (false, false) (false, true) ⟨rfl, rfl, .inl rfl⟩)
        (h.lt (true, false) (true, true) ⟨rfl, rfl, .inl rfl⟩) with k | k
      · exact .inl ⟨h, fun i hi => by have hi : i = false := hi; subst hi; exact k⟩
      · exact .inr ⟨h, fun i hi => by have hi : i = true := hi; subst hi; exact k⟩
  · refine Iff.trans (and_congr (emb_sq φ) (emb_sq φ)) (Iff.trans ?_ (emb_sq φ).symm)
    constructor
    · rintro ⟨⟨h, k⟩, -, k'⟩
      exact ⟨h, fun i _ => by cases i; exacts [k _ rfl, k' _ rfl]⟩
    · rintro ⟨h, k⟩
      exact ⟨⟨h, fun i _ => k i trivial⟩, h, fun i _ => k i trivial⟩

theorem n_not_forkJoin (a : Λ) : ¬ ForkJoin (orderN a).lt := by
  intro h
  have hs : IsSPO (orderN a).lt := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, x⟩ ⟨h1, h2, -⟩
      exact Bool.false_ne_true (h1.symm.trans h2)
    · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ⟨-, h1, -⟩ ⟨h2, -⟩
      exact (Bool.false_ne_true (h2.symm.trans h1)).elim
  exact h.noN hs (a := (false, false)) (a' := (false, true)) (b := (true, true)) (b' := (true, false))
    (by simp [sq]) (by simp [sq]) (by simp [sq]) (by simp [sq])
    (by simp [sq]) (by simp [sq]) (by simp [sq]) (by simp [sq])
    (by simp [sq])

/-- the two values of `Bool` as the two tasks of a binary composite -/
def two : Bool ≃ Unit ⊕ Unit where
  toFun b := cond b (.inr ()) (.inl ())
  invFun := Sum.elim (fun _ => false) fun _ => true
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

theorem lt_two (a : Λ) (c : Prop) (x y : Bool) :
    Prog.sumLt c (Prog.act a).lt (Prog.act a).lt (two x) (two y) ↔ x = false ∧ y = true ∧ c := by
  cases x <;> cases y
  · exact ⟨fun h => h.elim, fun h => (Bool.false_ne_true h.2.1).elim⟩
  · exact ⟨fun h => ⟨rfl, rfl, h⟩, fun h => h.2.2⟩
  · exact ⟨fun h => h.elim, fun h => (Bool.false_ne_true h.1.symm).elim⟩
  · exact ⟨fun h => h.elim, fun h => (Bool.false_ne_true h.1.symm).elim⟩

/-- the other two orders in `n_relation` are the programs (a;a)∥(a;a) and (a∥a);(a∥a) -/
theorem sq_programs (a : Λ) :
    Iso (sq a fun _ _ => False) (((Prog.act a).seq (.act a)).par ((Prog.act a).seq (.act a))).mo ∧
    Iso (sq a fun _ _ => True) (((Prog.act a).par (.act a)).seq ((Prog.act a).par (.act a))).mo := by
  constructor
  · let e : Bool × Bool ≃ (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit) :=
      ⟨fun x => cond x.1 (.inr (two x.2)) (.inl (two x.2)),
        Sum.elim (fun y => (false, two.symm y)) (fun y => (true, two.symm y)),
        by rintro ⟨_ | _, x⟩ <;> simp, by rintro (x | x) <;> simp⟩
    refine ⟨e, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩
      have h := lt_two a True x y
      show (x = false ∧ y = true ∧ (i = j ∨ False)) ↔ _
      cases i <;> cases j
      · exact (by simp : _ ↔ x = false ∧ y = true ∧ True).trans h.symm
      · exact iff_of_false (by simp) id
      · exact iff_of_false (by simp) id
      · exact (by simp : _ ↔ x = false ∧ y = true ∧ True).trans h.symm
    · rintro ⟨_ | _, _ | _⟩ <;> rfl
  · let e : Bool × Bool ≃ (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit) :=
      ⟨fun x => cond x.2 (.inr (two x.1)) (.inl (two x.1)),
        Sum.elim (fun y => (two.symm y, false)) (fun y => (two.symm y, true)),
        by rintro ⟨x, _ | _⟩ <;> simp, by rintro (x | x) <;> simp⟩
    refine ⟨e, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩
      have h := lt_two a False i j
      show (x = false ∧ y = true ∧ (i = j ∨ True)) ↔ _
      cases x <;> cases y
      · exact iff_of_false (by simp) fun k => (h.1 k).2.2
      · exact iff_of_true (by simp) trivial
      · exact iff_of_false (by simp) id
      · exact iff_of_false (by simp) fun k => (h.1 k).2.2
    · rintro ⟨_ | _, _ | _⟩ <;> rfl

/-- on every timetable, the runs of (a;a)∥(a;a) and (a∥a);(a∥a) together number twice those of N -/
theorem n_runs (a : Λ) (τ : Timetable Λ) :
    runs τ (((Prog.act a).seq (.act a)).par ((Prog.act a).seq (.act a))) +
      runs τ (((Prog.act a).par (.act a)).seq ((Prog.act a).par (.act a))) = 2 * E τ.mo (orderN a) := by
  rw [runs_eq, runs_eq, ← E_iso (sq_programs a).1, ← E_iso (sq_programs a).2]
  refine n_relation a fun x y z w (h : τ.finish x ≤ τ.start y) (h' : τ.finish z ≤ τ.start w) => ?_
  show τ.finish x ≤ τ.start w ∨ τ.finish z ≤ τ.start y
  omega

end Hopfkin.Dissect.Free
#print axioms Hopfkin.Dissect.Free.n_runs
