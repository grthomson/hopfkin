/-
Counted start/finish observation, part 4: the theorems about programs.

* `Timetable Λ`: finitely many labelled slots, each with a start and a later finish.
  `runs τ p`: the number of ways to run `p` on `τ`: tasks fill the slots, labels agree, and a task
  finishes no later than its successors start.
* `linear_independence`: a combination of programs with no counted runs on any timetable has total
  coefficient 0 on each class of programs equal by the laws.
* `complete`: two programs have the same counted runs iff they are equal by the laws.
* `mixtures`: the same for rational weights divided by any nonzero normaliser. With the normaliser
  "number of observed runs", a random program is determined by the distribution of what is observed.
-/
import Hopfkin.Dissect.ForkJoinLaws
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Field

open Classical

namespace Hopfkin.Dissect.Free
variable {Λ : Type}

/-- labelled slots with a start and a later finish -/
structure Timetable (Λ : Type) where
  n : ℕ
  start : Fin n → ℕ
  finish : Fin n → ℕ
  pos : ∀ i, start i < finish i
  lab : Fin n → Λ

/-- the number of ways to run `p` on the timetable -/
noncomputable def runs (τ : Timetable Λ) (p : Prog Λ) : ℕ :=
  Fintype.card {φ : p.Task ≃ Fin τ.n //
    (∀ x y, p.lt x y → τ.finish (φ x) ≤ τ.start (φ y)) ∧ ∀ x, τ.lab (φ x) = p.lab x}

/-- a timetable as an interval order -/
def Timetable.mo (τ : Timetable Λ) : MO Λ :=
  ⟨Fin τ.n, inferInstance, fun x y => τ.finish x ≤ τ.start y, τ.lab, fun _ => 0, fun _ => 0⟩

theorem runs_eq (τ : Timetable Λ) (p : Prog Λ) : runs τ p = E τ.mo p.mo :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ =>
    ⟨fun h => ⟨h.1, h.2, fun _ => rfl, fun _ => rfl⟩, fun h => ⟨h.lt, h.lab⟩⟩)

theorem E_isoK {K K' P : MO Λ} (h : Iso K K') : E K P = E K' P := by
  have one : ∀ {K K' : MO Λ} (e : K.α ≃ K'.α), (∀ x y, K.lt x y ↔ K'.lt (e x) (e y)) →
      (∀ x, K'.lab (e x) = K.lab x) → (∀ x, K'.l (e x) = K.l x) → (∀ x, K'.r (e x) = K.r x) →
      ∀ φ : P.α ≃ K.α, Emb K P φ → Emb K' P (φ.trans e) := fun e h a b c φ hφ =>
    ⟨fun x y hxy => (h _ _).1 (hφ.lt x y hxy), fun x => (a _).trans (hφ.lab x),
      fun x => (b _).trans (hφ.l x), fun x => (c _).trans (hφ.r x)⟩
  obtain ⟨e, h, a, b, c⟩ := h
  refine Fintype.card_congr ⟨fun φ => ⟨φ.1.trans e, one e h a b c φ.1 φ.2⟩,
    fun φ => ⟨φ.1.trans e.symm, one e.symm (fun x y => by simpa using (h (e.symm x) (e.symm y)).symm)
      (fun x => by simpa using (a (e.symm x)).symm) (fun x => by simpa using (b (e.symm x)).symm)
      (fun x => by simpa using (c (e.symm x)).symm) φ.1 φ.2⟩, ?_, ?_⟩
  · intro φ; apply Subtype.ext; ext x; simp
  · intro φ; apply Subtype.ext; ext x; simp

/-- **Fishburn**: an interval order comes from a timetable. A task starts after as many ticks as it has
predecessors and finishes when its first successor starts. -/
theorem exists_timetable {K : MO Λ} (gK : Good K) (iK : IsInterval K.lt) (h0 : ∀ x, K.l x = 0 ∧ K.r x = 0) :
    ∃ τ : Timetable Λ, Iso K τ.mo := by
  let S : K.α → ℕ := fun x => (Finset.univ.filter fun z => K.lt z x).card
  let F : K.α → ℕ := fun x => if h : ∃ k y, K.lt x y ∧ S y = k then Nat.find h else Fintype.card K.α + 1
  have S_le : ∀ x, S x ≤ Fintype.card K.α := fun x => Finset.card_le_univ _
  have S_lt : ∀ {x y}, K.lt x y → S x < S y := fun {x y} h => by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2 ⟨x, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact gK.spo.trans _ _ _ hz h
    · simpa using h
    · simpa using gK.spo.irrefl x
  have key : ∀ x y, K.lt x y ↔ F x ≤ S y := by
    intro x y
    constructor
    · intro h
      have H : ∃ k y, K.lt x y ∧ S y = k := ⟨_, y, h, rfl⟩
      simp only [F, dif_pos H]
      exact Nat.find_min' H ⟨y, h, rfl⟩
    · intro h
      by_cases H : ∃ k y, K.lt x y ∧ S y = k
      · simp only [F, dif_pos H] at h
        obtain ⟨z, hz, hk⟩ := Nat.find_spec H
        rw [← hk] at h
        by_contra hxy
        have hlt : S y < S z := by
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun w hw => ?_).2 ⟨x, ?_, ?_⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact (iK _ _ _ _ hw hz).resolve_right hxy
          · simpa using hz
          · simpa using hxy
        omega
      · simp only [F, dif_neg H] at h
        have := S_le y
        omega
  have hpos : ∀ x, S x < F x := fun x => by
    by_contra h
    exact gK.spo.irrefl x ((key x x).2 (not_lt.1 h))
  let e := Fintype.equivFin K.α
  refine ⟨⟨Fintype.card K.α, fun i => S (e.symm i), fun i => F (e.symm i), fun i => hpos _,
    fun i => K.lab (e.symm i)⟩, e, fun x y => ?_, fun x => ?_, fun x => (h0 x).1.symm, fun x => (h0 x).2.symm⟩
  · show _ ↔ F (e.symm (e x)) ≤ S (e.symm (e y)); simp [key]
  · show K.lab (e.symm (e x)) = _; simp

theorem tests {ι : Type} [Fintype ι] (c : ι → ℤ) (p : ι → Prog Λ)
    (h : ∀ τ : Timetable Λ, ∑ i, c i * (runs τ (p i) : ℤ) = 0) (K : MO Λ) (gK : Good K)
    (iK : IsInterval K.lt) : ∑ i, c i * (E K (p i).mo : ℤ) = 0 := by
  by_cases h0 : ∀ x, K.l x = 0 ∧ K.r x = 0
  · obtain ⟨τ, hτ⟩ := exists_timetable gK iK h0
    rw [← h τ]
    exact Finset.sum_congr rfl fun i _ => by rw [runs_eq, E_isoK hτ]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have : E K (p i).mo = 0 := by
      by_contra hE
      obtain ⟨φ, hφ⟩ := exists_of_E hE
      refine h0 fun x => ⟨?_, ?_⟩
      · have := hφ.l (φ.symm x); rw [Equiv.apply_symm_apply] at this; exact this
      · have := hφ.r (φ.symm x); rw [Equiv.apply_symm_apply] at this; exact this
    simp [this]

/-- **Linear independence.** If a combination of fork-join programs has no counted runs on any
timetable, the coefficients of the programs equal to `q` by the laws sum to 0. -/
theorem linear_independence {ι : Type} [Fintype ι] (c : ι → ℤ) (p : ι → Prog Λ)
    (h : ∀ τ : Timetable Λ, ∑ i, c i * (runs τ (p i) : ℤ) = 0) (q : Prog Λ) :
    ∑ i, (if Prog.Eqv (p i) q then c i else 0) = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (free c (fun i => (p i).mo) (fun i _ => (p i).fine) (tests c p h) q.mo)
  exact if_congr ⟨fun k => k.iso, fun k => Prog.iso_eqv q _ k⟩ rfl rfl

/-- **Completeness.** Two fork-join programs have the same counted runs on every timetable iff they
are equal by associativity of ; and ∥, commutativity of ∥ and the units. -/
theorem complete (p q : Prog Λ) : (∀ τ : Timetable Λ, runs τ p = runs τ q) ↔ Prog.Eqv p q := by
  constructor
  · intro h
    have := linear_independence (ι := Bool) (fun b => if b then 1 else -1) (fun b => if b then p else q)
      (fun τ => by simp [h τ]) q
    by_contra hn
    simp [hn, Prog.Eqv.refl] at this
  · intro h τ
    rw [runs_eq, runs_eq, E_iso h.iso]

theorem clear_denominators {ι : Type} [Fintype ι] (c : ι → ℚ) :
    ∃ (D : ℚ) (m : ι → ℤ), D ≠ 0 ∧ ∀ i, (m i : ℚ) = c i * D := by
  refine ⟨((∏ i, (c i).den : ℕ) : ℚ), fun i => (c i).num * ((∏ j ∈ Finset.univ.erase i, (c j).den : ℕ) : ℤ),
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (c i).den_nz), fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (c j).den) (Finset.mem_univ i)]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

/-- **Random programs.** `a` and `b` weight finitely many programs; `Z` is a normaliser that the laws
preserve, for instance the number of runs. If the normalised observations agree on every timetable,
`a` and `b` give the same weight to every program, up to the laws. -/
theorem mixtures {ι : Type} [Fintype ι] (a b : ι → ℚ) (p : ι → Prog Λ) (Z : Prog Λ → ℚ)
    (hZ : ∀ q, Z q ≠ 0) (hZ' : ∀ q q', Prog.Eqv q q' → Z q = Z q')
    (h : ∀ τ : Timetable Λ, ∑ i, a i * (runs τ (p i) / Z (p i)) = ∑ i, b i * (runs τ (p i) / Z (p i)))
    (q : Prog Λ) :
    ∑ i, (if Prog.Eqv (p i) q then a i else 0) = ∑ i, (if Prog.Eqv (p i) q then b i else 0) := by
  obtain ⟨D, m, hD, hm⟩ := clear_denominators fun i => (a i - b i) / Z (p i)
  have h1 := linear_independence m p (fun τ => by
    have : ((∑ i, m i * (runs τ (p i) : ℤ) : ℤ) : ℚ) = 0 := by
      push_cast
      have e : ∀ i, (m i : ℚ) * (runs τ (p i) : ℚ) =
          D * (a i * (runs τ (p i) / Z (p i)) - b i * (runs τ (p i) / Z (p i))) := fun i => by
        rw [hm]; ring
      rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, Finset.sum_sub_distrib, h τ, sub_self,
        mul_zero]
    exact_mod_cast this) q
  have h2 : (∑ i, (if Prog.Eqv (p i) q then (m i : ℚ) else 0)) = 0 := by
    have := congrArg (Int.cast : ℤ → ℚ) h1
    push_cast at this
    exact this
  have e : ∀ i, (if Prog.Eqv (p i) q then (m i : ℚ) else 0) =
      (D / Z q) * ((if Prog.Eqv (p i) q then a i else 0) - if Prog.Eqv (p i) q then b i else 0) := fun i => by
    by_cases hi : Prog.Eqv (p i) q
    · simp only [if_pos hi, hm, hZ' _ _ hi]; ring
    · simp only [if_neg hi]; ring
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, Finset.sum_sub_distrib] at h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (div_ne_zero hD (hZ q)))

end Hopfkin.Dissect.Free
