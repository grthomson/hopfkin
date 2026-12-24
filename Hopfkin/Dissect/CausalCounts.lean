import Hopfkin.Dissect.CausalEquality
import Hopfkin.Dissect.ForkJoinComplete
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Logic.Equiv.Multiset
import Mathlib.Data.Finsupp.Multiset

/-!
# Counted starts and finishes determine causal equality

A forest of labelled events is a fork-join program, up to the laws. Different forests give different
programs, so by linear independence the counted starts and finishes of a configuration determine the
formal sum of its causal orders.
-/

namespace Hopfkin.Causal
open MvPolynomial Hopfkin.Dissect.Free

section Classes
variable {L : Type}

instance progSetoid (L : Type) : Setoid (Prog L) := ⟨Prog.Eqv, .refl, .symm, .trans⟩

/-- Programs up to the laws. -/
def Cls (L : Type) : Type := Quotient (progSetoid L)

/-- Parallel composition, with the empty program as unit. -/
instance : CommMonoid (Cls L) where
  mul := Quotient.map₂ Prog.par fun _ _ h _ _ k => Prog.Eqv.par h k
  one := Quotient.mk _ Prog.skip
  mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact Quotient.sound (Prog.Eqv.par_assoc a b c)
  mul_comm := by rintro ⟨a⟩ ⟨b⟩; exact Quotient.sound (Prog.Eqv.par_comm a b)
  one_mul := by rintro ⟨a⟩; exact Quotient.sound (Prog.Eqv.skip_par a)
  mul_one := by rintro ⟨a⟩; exact Quotient.sound (Prog.Eqv.par_skip a)

/-- Perform `a`, then the program. -/
def first (a : L) : Cls L → Cls L :=
  Quotient.map (Prog.seq (.act a)) fun _ _ h => Prog.Eqv.seq (.refl _) h

/-- The program of a tree: its root, then its subtrees in parallel. -/
def treeCls : (n : ℕ) → Tree L n → Cls L
  | 0, t => Empty.elim t
  | n + 1, t => first t.1 (t.2.prod fun s k => treeCls n s ^ k)

/-- The program of a forest. -/
def cls (n : ℕ) (f : Tree L n →₀ ℕ) : Cls L := f.prod fun s k => treeCls n s ^ k

/-- The number of events. -/
noncomputable def size : Cls L → ℕ :=
  Quotient.lift (fun p : Prog L => Fintype.card p.Task) fun _ _ h => by
    obtain ⟨e, -⟩ := Prog.Eqv.iso h
    exact Fintype.card_congr e

/-- The number of runs on a timetable. -/
noncomputable def count (τ : Timetable L) : Cls L → ℕ :=
  Quotient.lift (Hopfkin.Dissect.Free.runs τ) fun p q h => (complete p q).mpr h τ

theorem count_size (τ : Timetable L) (c : Cls L) (h : count τ c ≠ 0) : size c = τ.n := by
  classical
  induction c using Quotient.inductionOn with
  | _ p =>
    obtain ⟨φ⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h)
    exact (Fintype.card_congr φ.1).trans (Fintype.card_fin _)

/-! ### Different forests give different programs -/

section Model
open Classical
variable (enc : L × Multiset ℕ → ℕ)

abbrev Fn := Option (Multiset ℕ) → Option (Multiset ℕ)

/-- Parallel composition in the model. -/
noncomputable def mpar (P Q : Fn) : Fn :=
  if P = id then Q else if Q = id then P else fun k =>
    if k = some 0 then Option.map₂ (· + ·) (P (some 0)) (Q (some 0)) else none

/-- A program as a map on codes of forests, by what follows it. -/
noncomputable def model : Prog L → Fn
  | .skip => id
  | .act a => fun k => k.map fun m => {enc (a, m)}
  | .seq p q => model p ∘ model q
  | .par p q => mpar (model p) (model q)

theorem mpar_ne {P Q : Fn} (hP : P ≠ id) : mpar P Q ≠ id := by
  by_cases hQ : Q = id
  · simp [mpar, hQ, hP]
  · intro h
    have := congrFun h (some {0})
    simp [mpar, hP, hQ] at this

theorem mpar_zero (P Q : Fn) :
    mpar P Q (some 0) = Option.map₂ (· + ·) (P (some 0)) (Q (some 0)) := by
  by_cases hP : P = id
  · subst hP; cases h : Q (some 0) <;> simp [mpar, h]
  · by_cases hQ : Q = id
    · subst hQ; cases h : P (some 0) <;> simp [mpar, hP, h]
    · simp [mpar, hP, hQ]

theorem mpar_off {P Q : Fn} (hP : P ≠ id) (hQ : Q ≠ id) {k} (hk : k ≠ some 0) :
    mpar P Q k = none := by simp [mpar, hP, hQ, hk]

theorem mpar_comm (P Q : Fn) : mpar P Q = mpar Q P := by
  by_cases hP : P = id <;> by_cases hQ : Q = id
  · rw [hP, hQ]
  · simp [mpar, hP, hQ]
  · simp [mpar, hP, hQ]
  · funext k
    simp only [mpar, hP, hQ, if_false]
    rw [Option.map₂_comm fun a b => add_comm a b]

theorem mpar_assoc (P Q R : Fn) : mpar (mpar P Q) R = mpar P (mpar Q R) := by
  by_cases hP : P = id
  · simp [mpar, hP]
  by_cases hQ : Q = id
  · simp [mpar, hP, hQ]
  by_cases hR : R = id
  · rw [mpar_comm _ R, mpar_comm Q R, hR]; simp [mpar]
  funext k
  by_cases hk : k = some 0
  · subst hk
    rw [mpar_zero, mpar_zero, mpar_zero, mpar_zero]
    exact Option.map₂_assoc fun a b c => add_assoc a b c
  · rw [mpar_off (mpar_ne hP) hR hk, mpar_off hP (mpar_ne hQ) hk]

theorem model_eqv {p q : Prog L} (h : Prog.Eqv p q) : model enc p = model enc q := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | seq _ _ ih ih' => simp only [model, ih, ih']
  | par _ _ ih ih' => simp only [model, ih, ih']
  | seq_assoc => rfl
  | par_assoc => exact mpar_assoc _ _ _
  | par_comm => exact mpar_comm _ _
  | skip_seq => rfl
  | seq_skip => rfl
  | skip_par => simp [model, mpar]

/-- The code of the forest that a program describes, if it describes one. -/
noncomputable def value : Cls L → Option (Multiset ℕ) :=
  Quotient.lift (fun p => model enc p (some 0)) fun _ _ h => congrFun (model_eqv enc h) _

theorem value_one : value enc (1 : Cls L) = some 0 := rfl

theorem value_mul (c d : Cls L) :
    value enc (c * d) = Option.map₂ (· + ·) (value enc c) (value enc d) := by
  induction c using Quotient.inductionOn with
  | _ p => induction d using Quotient.inductionOn with
    | _ q => exact mpar_zero _ _

theorem value_first (a : L) (c : Cls L) :
    value enc (first a c) = (value enc c).map fun m => {enc (a, m)} := by
  induction c using Quotient.inductionOn with
  | _ p => rfl

/-- The code of a tree. -/
noncomputable def code : (n : ℕ) → Tree L n → ℕ
  | 0, t => Empty.elim t
  | n + 1, t => enc (t.1, (Finsupp.toMultiset t.2).map (code n))

theorem value_prod {n : ℕ} (h : ∀ t : Tree L n, value enc (treeCls n t) = some {code enc n t})
    (f : Tree L n →₀ ℕ) : value enc (cls n f) = some ((Finsupp.toMultiset f).map (code enc n)) := by
  have pw : ∀ t k, value enc (treeCls n t ^ k) = some (k • {code enc n t}) := by
    intro t k
    induction k with
    | zero => simp [value_one]
    | succ k ih => rw [pow_succ, value_mul, ih, h, succ_nsmul]; rfl
  induction f using Finsupp.induction_linear with
  | zero => simp [cls, value_one]
  | add f g hf hg =>
    have : cls n (f + g) = cls n f * cls n g :=
      Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
    rw [this, value_mul, hf, hg, map_add, Multiset.map_add]; rfl
  | single t k =>
    have : cls n (Finsupp.single t k) = treeCls n t ^ k := Finsupp.prod_single_index (pow_zero _)
    rw [this, pw, Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.map_singleton]

theorem value_tree : ∀ (n : ℕ) (t : Tree L n), value enc (treeCls n t) = some {code enc n t}
  | 0, t => Empty.elim t
  | n + 1, t => by
    have := value_prod enc (value_tree n) t.2
    change value enc (first t.1 (cls n t.2)) = _
    rw [value_first, this]; rfl

theorem code_injective (he : Function.Injective enc) : ∀ n, Function.Injective (code (L := L) enc n)
  | 0 => fun t => Empty.elim t
  | n + 1 => fun s t h => by
    obtain ⟨a, b⟩ := Prod.mk.inj (he h)
    exact Prod.ext a (Multiset.toFinsupp.symm.injective
      (Multiset.map_injective (code_injective he n) b))

end Model

theorem cls_injective [Finite L] (n : ℕ) : Function.Injective (cls (L := L) n) := by
  classical
  haveI : Encodable L := Encodable.ofCountable L
  intro f g h
  have e := congrArg (value (Encodable.encode : L × Multiset ℕ → ℕ)) h
  rw [value_prod _ (value_tree _ n), value_prod _ (value_tree _ n), Option.some_inj] at e
  exact Multiset.toFinsupp.symm.injective
    (Multiset.map_injective (code_injective _ Encodable.encode_injective n) e)

/-! ### Trees of height at most `n` among those of height at most `n + 1` -/

noncomputable def lift : (n : ℕ) → Tree L n → Tree L (n + 1)
  | 0, t => Empty.elim t
  | n + 1, t => (t.1, t.2.mapDomain (lift n))

theorem lift_injective : ∀ n, Function.Injective (lift (L := L) n)
  | 0 => fun t => Empty.elim t
  | n + 1 => fun s t h => by
    obtain ⟨a, b⟩ := Prod.mk.inj h
    exact Prod.ext a (Finsupp.mapDomain_injective (lift_injective n) b)

theorem cls_lift_of {n : ℕ} (h : ∀ t : Tree L n, treeCls (n + 1) (lift n t) = treeCls n t)
    (f : Tree L n →₀ ℕ) : cls (n + 1) (f.mapDomain (lift n)) = cls n f := by
  unfold cls
  rw [Finsupp.prod_mapDomain_index_inj (lift_injective n)]
  simp only [h]

theorem treeCls_lift : ∀ (n : ℕ) (t : Tree L n), treeCls (n + 1) (lift n t) = treeCls n t
  | 0, t => Empty.elim t
  | n + 1, t => congrArg (first t.1) (cls_lift_of (treeCls_lift n) t.2)

theorem cls_lift (n : ℕ) (f : Tree L n →₀ ℕ) : cls (n + 1) (f.mapDomain (lift n)) = cls n f :=
  cls_lift_of (treeCls_lift n) f

/-- Forget the trees of height `n + 1`. -/
noncomputable def forget (n : ℕ) : Forests L (n + 1) →ₐ[ℚ] Forests L n := killCompl (lift_injective n)

theorem forget_monomial_lift (n : ℕ) (f : Tree L n →₀ ℕ) (q : ℚ) :
    forget n (monomial (f.mapDomain (lift n)) q) = monomial f q := by
  rw [← rename_monomial]; exact killCompl_rename_app _ _

theorem forget_monomial_tall (n : ℕ) (g : Tree L (n + 1) →₀ ℕ)
    (h : g ∉ Set.range (Finsupp.mapDomain (M := ℕ) (lift (L := L) n))) (q : ℚ) :
    forget n (monomial g q) = 0 := by
  classical
  have : ∃ t ∈ g.support, t ∉ Set.range (lift n) := by
    by_contra no
    push_neg at no
    refine h ⟨g.comapDomain (lift n) (lift_injective n).injOn, ?_⟩
    exact Finsupp.mapDomain_comapDomain _ (lift_injective n) g no
  obtain ⟨t, ht, hr⟩ := this
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod, Finset.prod_eq_zero ht, mul_zero]
  rw [map_pow]
  have : forget n (X t) = 0 := by
    simp only [forget, killCompl, aeval_X]
    exact dif_neg hr
  rw [this, zero_pow (Finsupp.mem_support_iff.mp ht)]

theorem coeff_forget (n : ℕ) (G : Forests L (n + 1)) (f : Tree L n →₀ ℕ) :
    coeff f (forget n G) = coeff (f.mapDomain (lift n)) G := by
  classical
  induction G using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq]
  | monomial g q =>
    by_cases h : g ∈ Set.range (Finsupp.mapDomain (M := ℕ) (lift (L := L) n))
    · obtain ⟨g, rfl⟩ := h
      rw [forget_monomial_lift, coeff_monomial, coeff_monomial]
      exact if_congr (Finsupp.mapDomain_injective (lift_injective n)).eq_iff.symm rfl rfl
    · rw [forget_monomial_tall n g h, coeff_zero, coeff_monomial, if_neg]
      rintro rfl
      exact h ⟨f, rfl⟩

end Classes

variable {N L : Type} [Fintype L]

omit [Fintype L] in
theorem before_monomial (a : L) (n : ℕ) (f : Tree L n →₀ ℕ) (q : ℚ) :
    before a n (monomial f q) = Finsupp.single ((a, f) : L × (Tree L n →₀ ℕ)) q := by
  have : (basisMonomials (Tree L n) ℚ).repr (monomial f q) = Finsupp.single f q := rfl
  change Finsupp.mapDomain _ ((basisMonomials (Tree L n) ℚ).repr (monomial f q)) = _
  rw [this]
  exact Finsupp.mapDomain_single

omit [Fintype L] in
theorem forget_before (a : L) (n : ℕ) (G : Forests L (n + 1)) :
    forget (n + 1) (lin _ (before a (n + 1) G)) = lin _ (before a n (forget n G)) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial g q =>
    rw [before_monomial]
    refine (congrArg (forget (n + 1)) (lin_single _ q)).trans ?_
    rw [map_smul]
    by_cases h : g ∈ Set.range (Finsupp.mapDomain (M := ℕ) (lift (L := L) n))
    · obtain ⟨g, rfl⟩ := h
      rw [forget_monomial_lift, before_monomial]
      refine Eq.trans ?_ (lin_single _ q).symm
      congr 1
      have := killCompl_rename_app (R := ℚ) (lift_injective (L := L) (n + 1))
        (X ((a, g) : L × (Tree L n →₀ ℕ)))
      rw [rename_X] at this
      exact this
    · rw [forget_monomial_tall n g h, map_zero, map_zero]
      have : ((a, g) : L × (Tree L (n + 1) →₀ ℕ)) ∉ Set.range (lift (L := L) (n + 1)) := by
        rintro ⟨t, ht⟩
        exact h ⟨t.2, (Prod.mk.inj ht).2⟩
      have z : forget (n + 1) (X ((a, g) : L × (Tree L (n + 1) →₀ ℕ))) = 0 := by
        have := this
        simp only [forget, killCompl, aeval_X]
        exact dif_neg this
      rw [z, smul_zero]

variable (p : L → N → MvPolynomial N ℚ)

/-- The formal sums at different heights agree. -/
theorem forget_sem (n : ℕ) : (forget n).comp (sem p (n + 1)) = sem p n := by
  induction n with
  | zero =>
    apply MvPolynomial.algHom_ext
    intro x
    have r : sem p 0 (X x) = 0 := by simp [sem, subst, runs]
    rw [r, AlgHom.comp_apply, sem_X, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    generalize before a 0 (sem p 0 (p a x)) = v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [map_add, map_add, hv, hw, add_zero]
    | single t q =>
      rw [lin_single, map_smul]
      have : forget 0 (X t : Forests L 1) = 0 := by
        simp only [forget, killCompl, aeval_X]
        exact dif_neg fun ⟨s, _⟩ => Empty.elim s
      rw [this, smul_zero]
  | succ n ih =>
    apply MvPolynomial.algHom_ext
    intro x
    rw [AlgHom.comp_apply, sem_X, sem_X, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [forget_before]
    exact congrArg (fun z => lin _ (before a n z)) (AlgHom.congr_fun ih (p a x))

/-- The counted starts and finishes of a formal sum of forests on a timetable. -/
noncomputable def observe (n : ℕ) (τ : Timetable L) : Forests L n →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun f => (count τ (cls n f) : ℚ)) ∘ₗ
    (basisMonomials (Tree L n) ℚ).repr.toLinearMap

omit [Fintype L] in
theorem observe_eq (n : ℕ) (τ : Timetable L) (G : Forests L n) :
    observe n τ G = ∑ f ∈ G.support, coeff f G * (count τ (cls n f) : ℚ) := rfl

/-- Two configurations have the same counted starts and finishes. A run on `τ` has `τ.n` events, so its
causal order has height at most `τ.n` and is seen at every `n ≥ τ.n`. -/
def SameCounts (F G : MvPolynomial N ℚ) : Prop :=
  ∀ (τ : Timetable L) (n : ℕ), τ.n ≤ n → observe n τ (sem p n F) = observe n τ (sem p n G)

/-- Counts determine the coefficients of the forests with at most `n` events. -/
theorem coeff_of_observe (n : ℕ) (H : Forests L n)
    (h : ∀ τ : Timetable L, τ.n ≤ n → observe n τ H = 0) (f : Tree L n →₀ ℕ)
    (hf : size (cls n f) ≤ n) : coeff f H = 0 := by
  classical
  by_contra ne
  let I := H.support.filter fun g => size (cls n g) = size (cls n f)
  have hfI : f ∈ I := Finset.mem_filter.mpr ⟨mem_support_iff.mpr ne, rfl⟩
  have out : ∀ (τ : Timetable L) g, Hopfkin.Dissect.Free.runs τ (cls n g).out = count τ (cls n g) := by
    intro τ g
    conv_rhs => rw [← Quotient.out_eq (cls n g)]
    rfl
  have d : ∀ x : ℚ, x / 1 = x := fun x => div_one x
  have m := mixtures (fun i : I => coeff i.1 H) (fun _ => 0) (fun i => (cls n i.1).out)
    (fun _ => 1) (fun _ => one_ne_zero) (fun _ _ _ => rfl) (fun τ => by
      simp only [d, zero_mul, Finset.sum_const_zero, out]
      refine (Finset.sum_coe_sort I fun g => coeff g H * (count τ (cls n g) : ℚ)).trans ?_
      by_cases e : τ.n = size (cls n f)
      · rw [← h τ (e ▸ hf), observe_eq]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun g hg hn => ?_
        have : count τ (cls n g) = 0 := by
          by_contra c
          exact hn (Finset.mem_filter.mpr ⟨hg, (count_size τ _ c).trans e⟩)
        rw [this, Nat.cast_zero, mul_zero]
      · refine Finset.sum_eq_zero fun g hg => ?_
        have : count τ (cls n g) = 0 := by
          by_contra c
          exact e ((count_size τ _ c).symm.trans (Finset.mem_filter.mp hg).2)
        rw [this, Nat.cast_zero, mul_zero]) (cls n f).out
  rw [Finset.sum_eq_single (⟨f, hfI⟩ : I)] at m
  · rw [if_pos (Prog.Eqv.refl _)] at m
    simp at m
    exact ne m
  · intro g _ hg
    refine if_neg fun e => hg (Subtype.ext (cls_injective n ?_))
    rw [← Quotient.out_eq (cls n g.1), ← Quotient.out_eq (cls n f)]
    exact Quotient.sound e
  · intro no; exact absurd (Finset.mem_univ _) no

/-- Configurations have the same causal orders iff they have the same counted starts and finishes. -/
theorem same_counts (F G : MvPolynomial N ℚ) :
    SameCounts p F G ↔ ∀ n, sem p n F = sem p n G := by
  constructor
  swap
  · intro h τ n _; rw [h]
  intro h
  have key : ∀ k n (f : Tree L n →₀ ℕ), size (cls n f) ≤ n + k → coeff f (sem p n (F - G)) = 0 := by
    intro k
    induction k with
    | zero =>
      intro n f hf
      refine coeff_of_observe n _ (fun τ hτ => ?_) f hf
      rw [map_sub, map_sub, h τ n hτ, sub_self]
    | succ k ih =>
      intro n f hf
      rw [← forget_sem p n, AlgHom.comp_apply, coeff_forget]
      exact ih (n + 1) _ (by rw [cls_lift]; omega)
  intro n
  rw [← sub_eq_zero, ← map_sub]
  ext f
  rw [coeff_zero]
  exact key (size (cls n f)) n f (Nat.le_add_left _ _)

/-- Both parts together: equal counts, equal causal orders, and a test that finishes. -/
theorem deciding [Fintype N] (F G : MvPolynomial N ℚ) :
    (SameCounts p F G ↔ ∀ n, sem p n F = sem p n G) ∧
    ((∀ n, sem p n F = sem p n G) ↔ F - G ∈ ideal (rel p (Fintype.card N))) :=
  ⟨same_counts p F G, causal_equality p F G⟩

end Hopfkin.Causal

#print axioms Hopfkin.Causal.deciding
