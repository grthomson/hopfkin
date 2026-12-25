import Hopfkin.Dissect.ForkJoinComplete
import Hopfkin.Dissect.Cell
import Hopfkin.Dissect.Subst

/-!
# What an observer learns from a resumed program

A saved state is a cell of a causal order: finished, active and pending tasks. `rest` is what remains, with the
active tasks marked as already begun. `future τ` counts the ways to run what remains on a timetable `τ` whose begun
slots start at time 0, the pause. If the causal orders are fork-join, these counts are linearly independent, so they
determine what remains and which tasks are active. It rests on `free` for marked orders.
-/

open Classical

namespace Hopfkin.Dissect.Free
variable {Λ : Type}

/-- A paused program: a fork-join order with labels, and a cell of it. -/
structure Paused (Λ : Type) where
  α : Type
  fin : Fintype α
  lt : α → α → Bool
  strict : IsStrict lt
  forkJoin : ForkJoin fun x y => lt x y = true
  lab : α → Λ
  st : α → Dissect.Prog
  cell : IsCell lt st

attribute [instance] Paused.fin

/-- What remains: the tasks that have not finished. The active ones carry a left mark. -/
noncomputable def Paused.rest (P : Paused Λ) : MO Λ where
  α := {x // P.st x ≠ .done}
  fin := inferInstance
  lt x y := P.lt x.1 y.1 = true
  lab x := P.lab x.1
  l x := if P.st x.1 = .active then 1 else 0
  r _ := 0

/-- A timetable from the pause on: the begun slots were running at time 0. -/
structure Resumed (Λ : Type) extends Timetable Λ where
  begun : Fin n → Prop
  zero : ∀ i, begun i → start i = 0

/-- The number of ways to run what remains on the timetable: begun slots go to active tasks. -/
noncomputable def future (τ : Resumed Λ) (P : Paused Λ) : ℕ :=
  Fintype.card {φ : {x // P.st x ≠ .done} ≃ Fin τ.n //
    (∀ x y, P.lt x.1 y.1 = true → τ.finish (φ x) ≤ τ.start (φ y)) ∧ (∀ x, τ.lab (φ x) = P.lab x.1) ∧
      ∀ x, τ.begun (φ x) ↔ P.st x.1 = .active}

noncomputable def Resumed.mo (τ : Resumed Λ) : MO Λ :=
  ⟨Fin τ.n, inferInstance, fun x y => τ.finish x ≤ τ.start y, τ.lab,
    fun x => if τ.begun x then 1 else 0, fun _ => 0⟩

theorem mark_iff {p q : Prop} [Decidable p] [Decidable q] : ((if p then 1 else 0 : ℕ) = if q then 1 else 0) ↔ (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem future_eq (τ : Resumed Λ) (P : Paused Λ) : future τ P = E τ.mo P.rest :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ =>
    ⟨fun h => ⟨h.1, h.2.1, fun x => mark_iff.2 (h.2.2 x), fun _ => rfl⟩,
      fun h => ⟨h.lt, h.lab, fun x => mark_iff.1 (h.l x)⟩⟩)

theorem Paused.fine (P : Paused Λ) : Fine P.rest := by
  refine ⟨⟨⟨fun x h => ?_, fun x y z h k => P.strict.2 _ _ _ h k⟩, fun x y h => ⟨rfl, ?_⟩⟩,
    P.forkJoin.restrict Subtype.val Subtype.val_injective⟩
  · exact Bool.false_ne_true ((P.strict.1 x.1).symm.trans h)
  · refine if_neg fun hy => x.2 ?_
    exact P.cell x.1 y.1 h (by rw [hy]; decide)

/-- Every marked interval order that can observe a paused program is a timetable from the pause on. -/
theorem exists_resumed {K : MO Λ} (gK : Good K) (iK : IsInterval K.lt)
    (h0 : ∀ x, (K.l x = 0 ∨ K.l x = 1) ∧ K.r x = 0) : ∃ τ : Resumed Λ, Iso K τ.mo := by
  obtain ⟨τ, e, he, hl, -, -⟩ := exists_timetable (K := ⟨K.α, K.fin, K.lt, K.lab, fun _ => 0, fun _ => 0⟩)
    ⟨gK.spo, fun _ _ _ => ⟨rfl, rfl⟩⟩ iK fun _ => ⟨rfl, rfl⟩
  let b : Fin τ.n → Prop := fun i => K.l (e.symm i) = 1
  refine ⟨{ n := τ.n, start := fun i => if b i then 0 else τ.start i, finish := τ.finish,
            pos := fun i => ?_, lab := τ.lab, begun := b, zero := fun i h => if_pos h }, e, fun x y => ?_, hl,
          fun x => ?_, fun x => (h0 x).2.symm⟩
  · by_cases h : b i
    · simp only [if_pos h]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) (τ.pos i)
    · simp only [if_neg h]; exact τ.pos i
  · change K.lt x y ↔ τ.finish (e x) ≤ if b (e y) then 0 else τ.start (e y)
    by_cases h : b (e y)
    · have h1 : K.l y = 1 := by simpa [b] using h
      rw [if_pos h]
      constructor
      · intro hxy; exact absurd (gK.ends _ _ hxy).2 (by omega)
      · intro k; have := τ.pos (e x); omega
    · rw [if_neg h]; exact he x y
  · have q : K.l (e.symm (e x)) = K.l x := congrArg K.l (e.symm_apply_apply x)
    simp only [Resumed.mo, b]
    rcases (h0 x).1 with h | h
    · rw [h]; exact if_neg fun k => by omega
    · rw [h]; exact if_pos (q.trans h)

theorem resumed_tests {ι : Type} [Fintype ι] (c : ι → ℤ) (P : ι → Paused Λ)
    (h : ∀ τ : Resumed Λ, ∑ i, c i * (future τ (P i) : ℤ) = 0) (K : MO Λ) (gK : Good K)
    (iK : IsInterval K.lt) : ∑ i, c i * (E K (P i).rest : ℤ) = 0 := by
  by_cases h0 : ∀ x, (K.l x = 0 ∨ K.l x = 1) ∧ K.r x = 0
  · obtain ⟨τ, hτ⟩ := exists_resumed gK iK h0
    rw [← h τ]
    exact Finset.sum_congr rfl fun i _ => by rw [future_eq, E_isoK hτ]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have : E K (P i).rest = 0 := by
      by_contra hE
      obtain ⟨φ, hφ⟩ := exists_of_E hE
      refine h0 fun x => ⟨?_, ?_⟩
      · have := hφ.l (φ.symm x)
        rw [Equiv.apply_symm_apply] at this
        rw [this]
        change (if _ then 1 else 0) = 0 ∨ (if _ then 1 else 0) = 1
        split
        · exact .inr rfl
        · exact .inl rfl
      · have := hφ.r (φ.symm x); rw [Equiv.apply_symm_apply] at this; exact this
    simp [this]

/-- **Resumed programs.** If a combination of paused fork-join programs has no counted futures, the coefficients
of those with the same remaining order and the same active tasks add up to 0. -/
theorem saved_independence {ι : Type} [Fintype ι] (c : ι → ℤ) (P : ι → Paused Λ)
    (h : ∀ τ : Resumed Λ, ∑ i, c i * (future τ (P i) : ℤ) = 0) (Q : Paused Λ) :
    ∑ i, (if Iso (P i).rest Q.rest then c i else 0) = 0 :=
  free c (fun i => (P i).rest) (fun i _ => (P i).fine) (resumed_tests c P h) Q.rest

/-- Two paused fork-join programs have the same counted futures exactly when what remains is isomorphic, with the
same labels and the same tasks active. -/
theorem saved_states (P Q : Paused Λ) : (∀ τ : Resumed Λ, future τ P = future τ Q) ↔ Iso P.rest Q.rest := by
  constructor
  · intro h
    have := saved_independence (ι := Bool) (fun b => if b then 1 else -1) (fun b => if b then P else Q)
      (fun τ => by simp [h τ]) Q
    by_contra hn
    simp [hn, Iso.refl] at this
  · intro h τ
    rw [future_eq, future_eq, E_iso h]

end Hopfkin.Dissect.Free

#print axioms Hopfkin.Dissect.Free.saved_independence
#print axioms Hopfkin.Dissect.Free.saved_states
