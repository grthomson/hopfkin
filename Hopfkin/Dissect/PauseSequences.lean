/-
Types of sequences of pauses.

* `Hist m P`: the runs of `P` cut at `m` pauses. Each task has the gap `0, …, m` in which it starts and
  the gap in which it finishes, and a task finishes no later than its successors start.
* `Pauses m P X`: such a run with a value at each task, of a type `X` chosen by the label and the
  two gaps. For `m = 1` the gaps `(0,0)`, `(0,1)`, `(1,1)` say finished, active and pending.
* `runs_eq_hist`: the counted runs on a timetable are, up to a factor that depends on the timetable
  only, the number of summands of `Pauses` with given numbers of tasks of each kind.
* `pauses_determine`: let two finite families of fork-join programs have, for every `m` and every
  choice of finite types, equally many values in the sums of their types `Pauses m`. Then each
  program occurs equally often in both, up to the laws. No naturality is assumed.
* `pauses_complete`: the case of two programs. `pauses_square`: with the order N this fails.
-/
import Hopfkin.Dissect.ForkJoinSharp
import Mathlib.Algebra.MvPolynomial.Funext

open Classical

namespace Hopfkin.Dissect.Free
variable {Λ : Type}

/-- a label, the gap of the start and the gap of the finish -/
abbrev Slot (Λ : Type) (m : ℕ) : Type := Λ × Fin (m + 1) × Fin (m + 1)

/-- when each task starts and finishes, relative to `m` pauses -/
abbrev Hist (m : ℕ) (P : MO Λ) : Type := {h : P.α → Fin (m + 1) × Fin (m + 1) //
  (∀ x, (h x).1 ≤ (h x).2) ∧ ∀ x y, P.lt x y → (h x).2 ≤ (h y).1}

/-- the type of a run cut at `m` pauses -/
abbrev Pauses (m : ℕ) (P : MO Λ) (X : Slot Λ m → Type) : Type :=
  Σ h : Hist m P, ∀ x, X (P.lab x, h.1 x)

/-! ### The type as a polynomial -/

noncomputable def kinds {m : ℕ} (P : MO Λ) (h : Hist m P) : Slot Λ m →₀ ℕ :=
  ∑ x, Finsupp.single (P.lab x, h.1 x) 1

noncomputable def poly (m : ℕ) (P : MO Λ) : MvPolynomial (Slot Λ m) ℤ :=
  ∑ h : Hist m P, ∏ x, MvPolynomial.X (P.lab x, h.1 x)

theorem eval_poly (m : ℕ) (P : MO Λ) (v : Slot Λ m → ℕ) :
    MvPolynomial.eval (fun s => (v s : ℤ)) (poly m P) =
      (Nat.card (Pauses m P fun s => Fin (v s)) : ℤ) := by
  rw [Nat.card_sigma]
  simp [poly, Nat.card_pi]

theorem coeff_sum' {ι : Type} [Fintype ι] {m : ℕ} (d : Slot Λ m →₀ ℕ) (f : ι → MvPolynomial (Slot Λ m) ℤ) :
    MvPolynomial.coeff d (∑ i, f i) = ∑ i, MvPolynomial.coeff d (f i) :=
  map_sum (MvPolynomial.coeffAddMonoidHom d) f Finset.univ

theorem coeff_poly (m : ℕ) (P : MO Λ) (d : Slot Λ m →₀ ℕ) :
    MvPolynomial.coeff d (poly m P) = (Fintype.card {h : Hist m P // kinds P h = d} : ℤ) := by
  have : ∀ h : Hist m P, ∏ x, (MvPolynomial.X (P.lab x, h.1 x) : MvPolynomial (Slot Λ m) ℤ) =
      MvPolynomial.monomial (kinds P h) 1 := fun h => by
    rw [kinds, MvPolynomial.monomial_sum_one]; rfl
  rw [poly, coeff_sum']
  simp only [this, MvPolynomial.coeff_monomial]
  rw [Fintype.card_subtype, Finset.sum_boole]

/-! ### Counted runs as coefficients -/

section Fibre
variable {A F C : Type} [Fintype A] [Fintype F]

theorem exists_match (g : A → C) (k : F → C)
    (h : ∑ x, Finsupp.single (g x) 1 = (∑ i, Finsupp.single (k i) 1 : C →₀ ℕ)) :
    ∃ φ : A ≃ F, ∀ x, k (φ x) = g x := by
  have e : ∀ c, Fintype.card {x // g x = c} = Fintype.card {i // k i = c} := fun c => by
    have := DFunLike.congr_fun h c
    simpa [Finsupp.finset_sum_apply, Finsupp.single_apply, Fintype.card_subtype] using this
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (e c), Equiv.ofFiberEquiv_map _⟩

/-- the matchings of `g` with `k` are a torsor for the symmetries of `k` -/
def matchings {g : A → C} {k : F → C} (φ : A ≃ F) (h : ∀ x, k (φ x) = g x) :
    {ψ : A ≃ F // ∀ x, k (ψ x) = g x} ≃ {σ : F ≃ F // ∀ i, k (σ i) = k i} where
  toFun ψ := ⟨φ.symm.trans ψ.1, fun i => by
    rw [Equiv.trans_apply, ψ.2, ← h, Equiv.apply_symm_apply]⟩
  invFun σ := ⟨φ.trans σ.1, fun x => by rw [Equiv.trans_apply, σ.2, h]⟩
  left_inv ψ := Subtype.ext (Equiv.ext fun x => by simp)
  right_inv σ := Subtype.ext (Equiv.ext fun x => by simp)

end Fibre

/-- the slots of a timetable that ends by time `m` -/
def Timetable.slot (τ : Timetable Λ) {m : ℕ} (hm : ∀ i, τ.finish i ≤ m) (i : Fin τ.n) : Slot Λ m :=
  (τ.lab i, ⟨τ.start i, by have := τ.pos i; have := hm i; omega⟩,
    ⟨τ.finish i, by have := hm i; omega⟩)

/-- **Counted runs are the coefficients.** -/
theorem runs_eq_hist (τ : Timetable Λ) {m : ℕ} (hm : ∀ i, τ.finish i ≤ m) (p : Prog Λ) :
    runs τ p = Fintype.card {h : Hist m p.mo // kinds p.mo h = ∑ i, Finsupp.single (τ.slot hm i) 1} *
      Fintype.card {σ : Fin τ.n ≃ Fin τ.n // ∀ i, τ.slot hm (σ i) = τ.slot hm i} := by
  let H := {h : Hist m p.mo // kinds p.mo h = ∑ i, Finsupp.single (τ.slot hm i) 1}
  let e : {φ : p.Task ≃ Fin τ.n //
      (∀ x y, p.lt x y → τ.finish (φ x) ≤ τ.start (φ y)) ∧ ∀ x, τ.lab (φ x) = p.lab x} ≃
      Σ h : H, {φ : p.Task ≃ Fin τ.n // ∀ x, τ.slot hm (φ x) = (p.lab x, h.1.1 x)} :=
    { toFun := fun φ => ⟨⟨⟨fun x => (τ.slot hm (φ.1 x)).2, fun x => (τ.pos (φ.1 x)).le,
            fun x y h => φ.2.1 x y h⟩, by
          rw [← Equiv.sum_comp φ.1]
          exact Finset.sum_congr rfl fun x _ => congrArg (fun s => Finsupp.single s 1)
            (Prod.ext (φ.2.2 x).symm rfl)⟩,
        ⟨φ.1, fun x => Prod.ext (φ.2.2 x) rfl⟩⟩
      invFun := fun g => ⟨g.2.1, fun x y h => by
          have := g.1.1.2.2 x y h
          have hx : (τ.slot hm (g.2.1 x)).2 = g.1.1.1 x := congrArg Prod.snd (g.2.2 x)
          have hy : (τ.slot hm (g.2.1 y)).2 = g.1.1.1 y := congrArg Prod.snd (g.2.2 y)
          rw [← hx, ← hy] at this
          exact this, fun x => congrArg Prod.fst (g.2.2 x)⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨⟨h, h1⟩, h2⟩, φ, hφ⟩
        have : h = fun x => (τ.slot hm (φ x)).2 := funext fun x => (congrArg Prod.snd (hφ x)).symm
        subst this
        rfl }
  rw [runs, Fintype.card_congr e, Fintype.card_sigma, Finset.sum_congr rfl fun h _ => ?_,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  obtain ⟨φ, hφ⟩ := exists_match (fun x : p.Task => (p.lab x, h.1.1 x)) (τ.slot hm) h.2
  exact Fintype.card_congr (matchings φ hφ)

/-! ### The theorems -/

theorem poly_eq {ι κ : Type} [Fintype ι] [Fintype κ] {m : ℕ} (P : ι → MO Λ) (Q : κ → MO Λ)
    (h : ∀ v : Slot Λ m → ℕ, Nat.card (Σ i, Pauses m (P i) fun s => Fin (v s)) =
      Nat.card (Σ j, Pauses m (Q j) fun s => Fin (v s))) :
    ∑ i, poly m (P i) = ∑ j, poly m (Q j) := by
  refine MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℤ))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun x hx => ?_
  choose v hv using fun s => hx s trivial
  obtain rfl : (fun s => (v s : ℤ)) = x := funext hv
  have := h v
  rw [Nat.card_sigma, Nat.card_sigma] at this
  simp only [map_sum, eval_poly]
  exact_mod_cast this

/-- **Sequences of pauses determine a sum of fork-join programs.** -/
theorem pauses_determine {ι κ : Type} [Fintype ι] [Fintype κ] (p : ι → Prog Λ) (p' : κ → Prog Λ)
    (h : ∀ (m : ℕ) (v : Slot Λ m → ℕ), Nat.card (Σ i, Pauses m (p i).mo fun s => Fin (v s)) =
      Nat.card (Σ j, Pauses m (p' j).mo fun s => Fin (v s))) (q : Prog Λ) :
    Fintype.card {i // Prog.Eqv (p i) q} = Fintype.card {j // Prog.Eqv (p' j) q} := by
  have hr : ∀ τ : Timetable Λ, ∑ i, (runs τ (p i) : ℤ) = ∑ j, (runs τ (p' j) : ℤ) := fun τ => by
    have hm : ∀ i, τ.finish i ≤ ∑ j, τ.finish j := fun i =>
      Finset.single_le_sum (f := τ.finish) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have := congrArg (MvPolynomial.coeff (∑ i, Finsupp.single (τ.slot hm i) 1))
      (poly_eq (fun i => (p i).mo) (fun j => (p' j).mo) (h (∑ j, τ.finish j)))
    simp only [coeff_sum', coeff_poly] at this
    simp only [runs_eq_hist τ hm, Nat.cast_mul, ← Finset.sum_mul, this]
  have := linear_independence (ι := ι ⊕ κ) (Sum.elim (fun _ => 1) fun _ => -1) (Sum.elim p p')
    (fun τ => by simp [hr τ]) q
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at this
  rw [Fintype.card_subtype, Fintype.card_subtype]
  have h1 : ∀ {T : Type} [Fintype T] (r : T → Prop), (∑ t, if r t then (-1 : ℤ) else 0) =
      -((Finset.univ.filter r).card : ℤ) := fun r => by
    rw [← Finset.sum_boole, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  rw [h1, Finset.sum_boole] at this
  exact_mod_cast add_neg_eq_zero.1 this

/-- isomorphic orders have the same types of sequences of pauses -/
def pausesIso {P Q : MO Λ} (e : P.α ≃ Q.α) (h : ∀ x y, P.lt x y ↔ Q.lt (e x) (e y))
    (hl : ∀ x, Q.lab (e x) = P.lab x) (m : ℕ) (X : Slot Λ m → Type) : Pauses m P X ≃ Pauses m Q X :=
  Equiv.sigmaCongr
    { toFun := fun a => ⟨a.1 ∘ e.symm, fun x => a.2.1 _, fun x y hxy => a.2.2 _ _ (by
        rw [h]; simpa using hxy)⟩
      invFun := fun a => ⟨a.1 ∘ e, fun x => a.2.1 _, fun x y hxy => a.2.2 _ _ ((h x y).1 hxy)⟩
      left_inv := fun a => Subtype.ext (funext fun x => by simp)
      right_inv := fun a => Subtype.ext (funext fun x => by simp) }
    fun a => Equiv.piCongr e fun x => Equiv.cast (by simp [hl])

/-- **Two fork-join programs** have equally many values in all types of sequences of pauses iff they
are equal by the laws. -/
theorem pauses_complete (p q : Prog Λ) :
    (∀ (m : ℕ) (v : Slot Λ m → ℕ), Nat.card (Pauses m p.mo fun s => Fin (v s)) =
      Nat.card (Pauses m q.mo fun s => Fin (v s))) ↔ Prog.Eqv p q := by
  constructor
  · intro h
    have := pauses_determine (fun _ : Unit => p) (fun _ : Unit => q) (fun m v => by
      rw [Nat.card_sigma, Nat.card_sigma, Fintype.sum_unique, Fintype.sum_unique]
      exact h m v) q
    by_contra hn
    simp [hn, Prog.Eqv.refl] at this
  · intro h m v
    obtain ⟨e, h1, h2, -⟩ := h.iso
    exact Nat.card_congr (pausesIso e h1 h2 m _)

/-- inclusion–exclusion for sums of types -/
noncomputable def sumUnion {T : Type} (V : T → Type) {p q u v : T → Prop} (hU : ∀ t, u t ↔ p t ∨ q t)
    (hI : ∀ t, v t ↔ p t ∧ q t) :
    (Σ t : {t // u t}, V t.1) ⊕ (Σ t : {t // v t}, V t.1) ≃
      (Σ t : {t // p t}, V t.1) ⊕ (Σ t : {t // q t}, V t.1) where
  toFun
    | .inl g => if h : p g.1.1 then .inl ⟨⟨g.1.1, h⟩, g.2⟩
        else .inr ⟨⟨g.1.1, ((hU _).1 g.1.2).resolve_left h⟩, g.2⟩
    | .inr g => .inr ⟨⟨g.1.1, ((hI _).1 g.1.2).2⟩, g.2⟩
  invFun
    | .inl g => .inl ⟨⟨g.1.1, (hU _).2 (.inl g.1.2)⟩, g.2⟩
    | .inr g => if h : p g.1.1 then .inr ⟨⟨g.1.1, (hI _).2 ⟨h, g.1.2⟩⟩, g.2⟩
        else .inl ⟨⟨g.1.1, (hU _).2 (.inr g.1.2)⟩, g.2⟩
  left_inv := by
    rintro (⟨⟨t, ht⟩, x⟩ | ⟨⟨t, ht⟩, x⟩)
    · by_cases h : p t <;> simp [h]
    · simp [((hI _).1 ht).1]
  right_inv := by
    rintro (⟨⟨t, ht⟩, x⟩ | ⟨⟨t, ht⟩, x⟩)
    · simp [ht]
    · by_cases h : p t <;> simp [h]

/-- **The order N**: two chains side by side, or one pair before the other, against two copies of N.
The types agree for every number of pauses. -/
noncomputable def pauses_square (a : Λ) (m : ℕ) (X : Slot Λ m → Type) :
    Pauses m (sq a fun _ _ => False) X ⊕ Pauses m (sq a fun _ _ => True) X ≃
      Pauses m (orderN a) X ⊕ Pauses m (orderN a) X :=
  have key : ∀ (c : Bool → Bool → Prop) (h : Bool × Bool → Fin (m + 1) × Fin (m + 1)),
      ((∀ x, (h x).1 ≤ (h x).2) ∧ ∀ x y, (sq a c).lt x y → (h x).2 ≤ (h y).1) ↔
      ((∀ x, (h x).1 ≤ (h x).2) ∧ ∀ i, (h (i, false)).2 ≤ (h (i, true)).1) ∧
        ∀ i, c i (!i) → (h (i, false)).2 ≤ (h (!i, true)).1 := by
    intro c h
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun i => h2 _ _ ⟨rfl, rfl, .inl rfl⟩⟩, fun i hi => h2 _ _ ⟨rfl, rfl, .inr hi⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_⟩
      rintro ⟨i, x⟩ ⟨j, y⟩ ⟨hx, hy, hij⟩
      have hx : x = false := hx
      have hy : y = true := hy
      subst hx; subst hy
      by_cases e : i = j
      · subst e; exact h2 i
      · have hj : j = !i := by revert e; cases i <;> cases j <;> simp
        subst hj
        exact h3 i (hij.resolve_left e)
  (sumUnion (T := Bool × Bool → Fin (m + 1) × Fin (m + 1)) (fun h => ∀ x, X (a, h x))
    (p := fun h => (∀ x, (h x).1 ≤ (h x).2) ∧ ∀ x y, (orderN a).lt x y → (h x).2 ≤ (h y).1)
    (q := fun h => (∀ x, (h x).1 ≤ (h x).2) ∧
      ∀ x y, (sq a fun i _ => i = true).lt x y → (h x).2 ≤ (h y).1)
    (fun h => by
      refine (key _ h).trans (Iff.trans ?_ (or_congr (key _ h) (key _ h)).symm)
      constructor
      · rintro ⟨h1, -⟩
        by_cases k : (h (false, false)).2 ≤ (h (true, true)).1
        · exact .inl ⟨h1, fun i hi => by subst hi; exact k⟩
        · refine .inr ⟨h1, fun i hi => ?_⟩
          subst hi
          exact (h1.2 true).trans ((not_le.1 k).le.trans (h1.2 false))
      · rintro (k | k) <;> exact ⟨k.1, fun i hi => hi.elim⟩)
    (fun h => by
      refine (key _ h).trans (Iff.trans ?_ (and_congr (key _ h) (key _ h)).symm)
      constructor
      · exact fun k => ⟨⟨k.1, fun i _ => k.2 i trivial⟩, k.1, fun i _ => k.2 i trivial⟩
      · rintro ⟨⟨h1, k⟩, -, k'⟩
        exact ⟨h1, fun i _ => by cases i; exacts [k _ rfl, k' _ rfl]⟩)).trans
  (Equiv.sumCongr (Equiv.refl _)
    (pausesIso (P := sq a fun i _ => i = true) (Q := orderN a) flip2 (by
      rintro ⟨i, x⟩ ⟨j, y⟩
      show (x = false ∧ y = true ∧ (i = j ∨ i = true)) ↔
        (x = false ∧ y = true ∧ ((!i) = (!j) ∨ (!i) = false))
      cases i <;> cases j <;> simp) (fun _ => rfl) m X))

end Hopfkin.Dissect.Free
