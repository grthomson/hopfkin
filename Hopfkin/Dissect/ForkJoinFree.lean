/-
Counted start/finish observation, part 2: it is free on fork-join programs.

* `ForkJoin lt`: every set of at least two tasks splits into two nonempty parts that are either
  unrelated (∥) or fully ordered (;). `ForkJoin.noN`: such an order contains no N.
* `cs c P Q`: the total coefficient of the isomorphism class of `Q` in the combination `Σ cᵢ Pᵢ`.
* `free`: if a combination of fork-join orders (labelled, possibly marked) is invisible to every
  interval-order test, then every class has total coefficient 0.
The proof splits a program at a pause (`E_conv`). For A ∥ B, mark the last tasks of A and the first
tasks of B as active across the pause: any other order with the same two halves contains an N
(`par_step`). For F ; R use the plain cut after the first sequential factor (`ser_step`).
-/
import Hopfkin.Dissect.PauseGlue
import Mathlib.Data.Fintype.Quotient
import Mathlib.Order.WellFounded
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

open Classical

namespace Hopfkin.Dissect.Free

variable {Λ : Type}

/-! ### Fork-join orders -/

/-- every set of two or more tasks is a parallel or a sequential composite -/
def ForkJoin {α : Type} (lt : α → α → Prop) : Prop :=
  ∀ S : α → Prop, (∃ x y, S x ∧ S y ∧ x ≠ y) → ∃ A : α → Prop,
    (∃ x, S x ∧ A x) ∧ (∃ y, S y ∧ ¬ A y) ∧
    ((∀ x y, S x → S y → A x → ¬ A y → ¬ lt x y ∧ ¬ lt y x) ∨
      ∀ x y, S x → S y → A x → ¬ A y → lt x y)

theorem ForkJoin.restrict {α β : Type} {lt : α → α → Prop} (h : ForkJoin lt) (f : β → α)
    (hf : Function.Injective f) : ForkJoin fun x y => lt (f x) (f y) := by
  rintro S ⟨x, y, hx, hy, hxy⟩
  obtain ⟨A, ⟨_, ⟨a, ha, rfl⟩, ha'⟩, ⟨_, ⟨b, hb, rfl⟩, hb'⟩, hA⟩ :=
    h (fun z => ∃ w, S w ∧ f w = z) ⟨f x, f y, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, fun e => hxy (hf e)⟩
  exact ⟨fun w => A (f w), ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, hA.imp
    (fun H x y hx hy => H _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
    (fun H x y hx hy => H _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)⟩

/-- no induced N: `a < a'`, `a < b`, `b' < b` and nothing else -/
theorem ForkJoin.noN {α : Type} {lt : α → α → Prop} (h : ForkJoin lt) (hs : IsSPO lt)
    {a a' b b' : α} (h1 : lt a a') (h2 : lt a b) (h3 : lt b' b) (n1 : ¬ lt a' b) (n2 : ¬ lt b a')
    (n3 : ¬ lt a b') (n4 : ¬ lt b' a) (n5 : ¬ lt a' b') (n6 : ¬ lt b' a') : False := by
  have hne : a ≠ a' := by rintro rfl; exact hs.irrefl _ h1
  obtain ⟨A, ⟨x, hx, hxA⟩, ⟨y, hy, hyA⟩, hA⟩ :=
    h (fun z => z = a ∨ z = a' ∨ z = b ∨ z = b') ⟨a, a', by simp, by simp, hne⟩
  have mk : ∀ {u v}, (A u → ¬ A v → False) → (A v → ¬ A u → False) → (A u ↔ A v) := fun p q =>
    ⟨fun h => by_contra (p h), fun h => by_contra (q h)⟩
  have sa : a = a ∨ a = a' ∨ a = b ∨ a = b' := .inl rfl
  have sa' : a' = a ∨ a' = a' ∨ a' = b ∨ a' = b' := .inr (.inl rfl)
  have sb : b = a ∨ b = a' ∨ b = b ∨ b = b' := .inr (.inr (.inl rfl))
  have sb' : b' = a ∨ b' = a' ∨ b' = b ∨ b' = b' := .inr (.inr (.inr rfl))
  have fin : (A a' ↔ A a) → (A b ↔ A a) → (A b' ↔ A a) → False := by
    intro k1 k2 k3
    have all : ∀ z, (z = a ∨ z = a' ∨ z = b ∨ z = b') → (A z ↔ A a) := by
      rintro z (e | e | e | e) <;> rw [e] <;> assumption
    exact hyA ((all y hy).2 ((all x hx).1 hxA))
  rcases hA with H | H
  · have k1 : A a' ↔ A a := mk (fun p q => (H _ _ sa' sa p q).2 h1) fun p q => (H _ _ sa sa' p q).1 h1
    have k2 : A b ↔ A a := mk (fun p q => (H _ _ sb sa p q).2 h2) fun p q => (H _ _ sa sb p q).1 h2
    have k3 : A b' ↔ A b := mk (fun p q => (H _ _ sb' sb p q).1 h3) fun p q => (H _ _ sb sb' p q).2 h3
    exact fin k1 k2 (k3.trans k2)
  · have k1 : A b' ↔ A a := mk (fun p q => n4 (H _ _ sb' sa p q)) fun p q => n3 (H _ _ sa sb' p q)
    have k2 : A a' ↔ A b' := mk (fun p q => n5 (H _ _ sa' sb' p q)) fun p q => n6 (H _ _ sb' sa' p q)
    have k3 : A b ↔ A a' := mk (fun p q => n2 (H _ _ sb sa' p q)) fun p q => n1 (H _ _ sa' sb p q)
    exact fin (k2.trans k1) (k3.trans (k2.trans k1)) k1

/-- a marked fork-join program -/
def Fine (P : MO Λ) : Prop := Good P ∧ ForkJoin P.lt

/-! ### Invariance -/

theorem Iso.good {P Q : MO Λ} (h : Iso P Q) (hP : Good P) : Good Q := by
  obtain ⟨e, h, _, b, c⟩ := h.symm
  refine ⟨⟨fun x hx => hP.spo.irrefl _ ((h _ _).1 hx), fun x y z hx hy =>
    (h _ _).2 (hP.spo.trans _ _ _ ((h _ _).1 hx) ((h _ _).1 hy))⟩, fun x y hxy => ?_⟩
  have := hP.ends _ _ ((h _ _).1 hxy)
  exact ⟨(c x).symm.trans this.1, (b y).symm.trans this.2⟩

theorem E_iso {K P Q : MO Λ} (h : Iso P Q) : E K P = E K Q := by
  obtain ⟨e, h, a, b, c⟩ := h
  refine Fintype.card_congr ⟨fun φ => ⟨e.symm.trans φ.1, ?_⟩, fun φ => ⟨e.trans φ.1, ?_⟩, ?_, ?_⟩
  · exact ⟨fun x y hxy => φ.2.lt _ _ ((h _ _).2 (by simpa using hxy)),
      fun x => (φ.2.lab _).trans (by simpa using (a (e.symm x)).symm),
      fun x => (φ.2.l _).trans (by simpa using (b (e.symm x)).symm),
      fun x => (φ.2.r _).trans (by simpa using (c (e.symm x)).symm)⟩
  · exact ⟨fun x y hxy => φ.2.lt _ _ ((h _ _).1 hxy), fun x => (φ.2.lab _).trans (a x),
      fun x => (φ.2.l _).trans (b x), fun x => (φ.2.r _).trans (c x)⟩
  · intro φ; apply Subtype.ext; ext x; simp
  · intro φ; apply Subtype.ext; ext x; simp

theorem exists_of_E {K P : MO Λ} (h : E K P ≠ 0) : ∃ φ, Emb K P φ := by
  obtain ⟨φ⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h)
  exact ⟨φ.1, φ.2⟩

theorem good_of_E {K P : MO Λ} (hK : Good K) (hP : IsSPO P.lt) (h : E K P ≠ 0) : Good P := by
  obtain ⟨φ, hφ⟩ := exists_of_E h
  refine ⟨hP, fun x y hxy => ?_⟩
  have := hK.ends _ _ (hφ.lt _ _ hxy)
  exact ⟨(hφ.r x).symm.trans this.1, (hφ.l y).symm.trans this.2⟩

/-- transporting a split along an isomorphism -/
theorem split_iso {P Q : MO Λ} (e : P.α ≃ Q.α) (h : ∀ x y, P.lt x y ↔ Q.lt (e x) (e y))
    (a : ∀ x, Q.lab (e x) = P.lab x) (b : ∀ x, Q.l (e x) = P.l x) (c : ∀ x, Q.r (e x) = P.r x)
    (s : Split Q) (hs : Adm Q s) : Adm P (fun x => s (e x)) ∧
      Iso (left P fun x => s (e x)) (left Q s) ∧ Iso (right P fun x => s (e x)) (right Q s) := by
  refine ⟨⟨fun x y hx hy hxy => hs.down _ _ hx hy ((h _ _).1 hxy), fun x y hx hy hxy => ?_,
    fun x hx hb => (c x).symm.trans (hs.markR _ hx hb),
    fun x hx hb => (b x).symm.trans (hs.markL _ hx hb)⟩,
    ⟨e.subtypeEquiv fun _ => Iff.rfl, fun x y => h _ _, fun x => a _, fun x => b _, fun x => ?_⟩,
    ⟨e.subtypeEquiv fun _ => Iff.rfl, fun x y => h _ _, fun x => a _, fun x => ?_, fun x => c _⟩⟩
  · have := hs.cross _ _ hx hy ((h _ _).1 hxy); rwa [c, b] at this
  · show frs (Q.r (e x.1)) _ = frs (P.r x.1) _; rw [c]; rfl
  · show frs (Q.l (e x.1)) _ = frs (P.l x.1) _; rw [b]; rfl

/-- how many pauses of `P` have halves `A` and `B` -/
noncomputable def N (A B P : MO Λ) : ℤ :=
  ∑ s : Split P, if Adm P s ∧ Iso (left P s) A ∧ Iso (right P s) B then 1 else 0

theorem N_iso {A B P Q : MO Λ} (h : Iso P Q) : N A B P = N A B Q := by
  obtain ⟨e, h, a, b, c⟩ := h
  refine (Fintype.sum_equiv (e.arrowCongr (Equiv.refl (Bool × Bool))) _ _ fun s => ?_)
  have hs : s = fun x => (e.arrowCongr (Equiv.refl (Bool × Bool))) s (e x) := by
    funext x; simp [Equiv.arrowCongr]
  generalize (e.arrowCongr (Equiv.refl (Bool × Bool))) s = t at hs
  subst hs
  refine if_congr ⟨fun ⟨p, q, r⟩ => ?_, fun ⟨p, q, r⟩ => ?_⟩ rfl rfl
  · have ht : Adm Q t := by
      have := (split_iso (P := Q) (Q := P) e.symm (fun x y => by simpa using (h (e.symm x) (e.symm y)).symm)
        (fun x => by simpa using (a (e.symm x)).symm) (fun x => by simpa using (b (e.symm x)).symm)
        (fun x => by simpa using (c (e.symm x)).symm) _ p).1
      simpa using this
    have := split_iso e h a b c t ht
    exact ⟨ht, this.2.1.symm.trans q, this.2.2.symm.trans r⟩
  · have := split_iso e h a b c t p
    exact ⟨this.1, this.2.1.trans q, this.2.2.trans r⟩

theorem N_ne {A B P : MO Λ} : N A B P ≠ 0 ↔
    ∃ s, Adm P s ∧ Iso (left P s) A ∧ Iso (right P s) B := by
  unfold N
  rw [Finset.sum_boole]
  simp [Finset.filter_eq_empty_iff]

/-! ### Class sums -/

/-- total coefficient of the class of `Q` -/
noncomputable def cs {ι : Type} [Fintype ι] (c : ι → ℤ) (P : ι → MO Λ) (Q : MO Λ) : ℤ :=
  ∑ i, if Iso (P i) Q then c i else 0

theorem cs_iso {ι : Type} [Fintype ι] (c : ι → ℤ) (P : ι → MO Λ) {Q R : MO Λ} (h : Iso Q R) :
    cs c P Q = cs c P R :=
  Finset.sum_congr rfl fun _ _ => if_congr ⟨fun k => k.trans h, fun k => k.trans h.symm⟩ rfl rfl

/-- a class function that sees, among the classes not yet known to vanish, only `T` -/
theorem elim {ι : Type} [Fintype ι] (c : ι → ℤ) (P : ι → MO Λ) (g : MO Λ → ℤ)
    (hg : ∀ P Q, Iso P Q → g P = g Q) (T : MO Λ) (h0 : ∑ i, c i * g (P i) = 0) (hT : g T ≠ 0)
    (hc : ∀ i, c i ≠ 0 → g (P i) ≠ 0 → cs c P (P i) = 0 ∨ Iso (P i) T) : cs c P T = 0 := by
  by_contra hne
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hi₀ : Iso (P i₀) T := by by_contra h; simp [h] at hi₀
  let S : Setoid ι := ⟨fun i j => Iso (P i) (P j), fun _ => .refl _, .symm, .trans⟩
  have hq : ∀ q : Quotient S, (∑ i with Quotient.mk S i = q, c i * g (P i)) =
      cs c P (P q.out) * g (P q.out) := by
    intro q
    rw [cs, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Quotient.mk S i = q ↔ Iso (P i) (P q.out) := by
      conv_lhs => rw [← Quotient.out_eq q]
      exact Quotient.eq (r := S)
    by_cases h : Iso (P i) (P q.out)
    · rw [if_pos (this.2 h), if_pos h, hg _ _ h]
    · rw [if_neg fun k => h (this.1 k), if_neg h, zero_mul]
  rw [← Finset.sum_fiberwise Finset.univ (Quotient.mk S), Finset.sum_congr rfl fun q _ => hq q,
    Finset.sum_eq_single (Quotient.mk S i₀)] at h0
  · have h1 : Iso (P (Quotient.mk S i₀).out) T := (Quotient.exact (s := S) (Quotient.out_eq _)).trans hi₀
    rw [cs_iso c P h1, hg _ _ h1] at h0
    exact (mul_ne_zero hne hT) h0
  · intro q _ hqi
    by_contra hz
    have hz1 := left_ne_zero_of_mul hz
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz1
    have hiq : Iso (P i) (P q.out) := by by_contra h; simp [h] at hi
    rw [if_pos hiq] at hi
    rcases hc i hi (by rw [hg _ _ hiq]; exact right_ne_zero_of_mul hz) with h | h
    · exact hz1 ((cs_iso c P hiq).symm.trans h)
    · exact hqi ((Quotient.out_eq q).symm.trans
        (Quotient.sound (s := S) (hiq.symm.trans (h.trans hi₀.symm))))
  · simp

/-! ### The induction -/

/-- the statement for programs with at most `n` tasks -/
def FreeUpTo (Λ : Type) (n : ℕ) : Prop := ∀ (ι : Type) [Fintype ι] (c : ι → ℤ) (P : ι → MO Λ),
  (∀ i, c i ≠ 0 → Fine (P i) ∧ Fintype.card (P i).α ≤ n) →
  (∀ K, Good K → IsInterval K.lt → ∑ i, c i * (E K (P i) : ℤ) = 0) → ∀ Q, cs c P Q = 0

theorem left_spo {P : MO Λ} (h : IsSPO P.lt) (s : Split P) : IsSPO (left P s).lt :=
  ⟨fun x => h.irrefl x.1, fun x y z => h.trans x.1 y.1 z.1⟩
theorem right_spo {P : MO Λ} (h : IsSPO P.lt) (s : Split P) : IsSPO (right P s).lt :=
  ⟨fun x => h.irrefl x.1, fun x y z => h.trans x.1 y.1 z.1⟩

theorem card_split {P : MO Λ} (s : Split P) :
    Fintype.card (left P s).α + Fintype.card (right P s).α = Fintype.card P.α :=
  Fintype.card_subtype_compl (fun x => (s x).1 = true) ▸
    Nat.add_sub_cancel' (Fintype.card_subtype_le _)

theorem E_empty {K P : MO Λ} (hK : IsEmpty K.α) (hP : Nonempty P.α) : E K P = 0 := by
  by_contra h
  obtain ⟨φ, _⟩ := exists_of_E h
  exact hP.elim fun x => hK.elim (φ x)

/-- **Splitting at a pause**: an invisible combination stays invisible when split into halves -/
theorem split_zero {n : ℕ} (IH : FreeUpTo Λ n) {ι : Type} [Fintype ι] (c : ι → ℤ) (P : ι → MO Λ)
    (hP : ∀ i, c i ≠ 0 → Fine (P i) ∧ Fintype.card (P i).α ≤ n + 1)
    (hk : ∀ K, Good K → IsInterval K.lt → ∑ i, c i * (E K (P i) : ℤ) = 0)
    {A B : MO Λ} (gA : Good A) (gB : Good B) (nA : Nonempty A.α) (nB : Nonempty B.α) :
    ∑ i, c i * N A B (P i) = 0 := by
  let ok : (Σ i, Split (P i)) → Prop := fun j => Adm (P j.1) j.2 ∧ Good (left _ j.2) ∧
    Good (right _ j.2) ∧ Nonempty (left _ j.2).α ∧ Nonempty (right _ j.2).α
  let d : (Σ i, Split (P i)) → ℤ := fun j => if ok j then c j.1 else 0
  have hd : ∀ j, d j ≠ 0 → ok j ∧ c j.1 ≠ 0 := fun j h => by
    by_cases o : ok j
    · exact ⟨o, by simpa [d, o] using h⟩
    · simp [d, o] at h
  have fl : ∀ j, d j ≠ 0 → Fine (left _ j.2) ∧ Fintype.card (left _ j.2).α ≤ n := fun j h => by
    obtain ⟨o, h⟩ := hd j h
    have := hP _ h
    refine ⟨⟨o.2.1, this.1.2.restrict _ Subtype.val_injective⟩, ?_⟩
    have h1 := card_split j.2
    have h2 := Fintype.card_pos_iff.2 o.2.2.2.2
    omega
  have fr : ∀ j, d j ≠ 0 → Fine (right _ j.2) ∧ Fintype.card (right _ j.2).α ≤ n := fun j h => by
    obtain ⟨o, h⟩ := hd j h
    have := hP _ h
    refine ⟨⟨o.2.2.1, this.1.2.restrict _ Subtype.val_injective⟩, ?_⟩
    have h1 := card_split j.2
    have h2 := Fintype.card_pos_iff.2 o.2.2.2.1
    omega
  have two : ∀ K L, Good K → IsInterval K.lt → Good L → IsInterval L.lt →
      ∑ j, d j * (E K (left _ j.2) : ℤ) * (E L (right _ j.2) : ℤ) = 0 := by
    intro K L gK iK gL iL
    by_cases eK : IsEmpty K.α
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h : d j = 0
      · simp [h]
      · simp [E_empty eK (hd j h).1.2.2.2.1]
    by_cases eL : IsEmpty L.α
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h : d j = 0
      · simp [h]
      · simp [E_empty eL (hd j h).1.2.2.2.2]
    rw [← hk _ (conv_good gK gL) (conv_interval gK gL iK iL), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [E_conv, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hc : c i = 0
    · simp [d, hc]
    by_cases hs : Adm (P i) s
    · rw [if_pos hs, Nat.cast_mul]
      by_cases h1 : E K (left _ s) = 0
      · simp [h1]
      by_cases h2 : E L (right _ s) = 0
      · simp [h2]
      have spo := (hP i hc).1.1.spo
      have o : ok ⟨i, s⟩ := by
        refine ⟨hs, good_of_E gK (left_spo spo s) h1, good_of_E gL (right_spo spo s) h2, ?_, ?_⟩
        · obtain ⟨φ, _⟩ := exists_of_E h1
          exact (not_isEmpty_iff.1 eK).map φ.symm
        · obtain ⟨φ, _⟩ := exists_of_E h2
          exact (not_isEmpty_iff.1 eL).map φ.symm
      simp only [d, if_pos o]; ring
    · have : ¬ ok ⟨i, s⟩ := fun o => hs o.1
      simp [d, this, hs]
  have one : ∀ L, Good L → IsInterval L.lt →
      ∑ j, (if Iso (left _ j.2) A then d j else 0) * (E L (right _ j.2) : ℤ) = 0 := by
    intro L gL iL
    have := IH _ (fun j => d j * (E L (right _ j.2) : ℤ)) (fun j => left _ j.2)
      (fun j h => fl j (left_ne_zero_of_mul h))
      (fun K gK iK => (Finset.sum_congr rfl fun j _ => by ring).trans (two K L gK iK gL iL)) A
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
    by_cases h : Iso (left _ j.2) A <;> simp [h]
  have zero := IH _ (fun j => if Iso (left _ j.2) A then d j else 0) (fun j => right _ j.2)
    (fun j h => fr j fun h' => h (by simp [h'])) one B
  rw [← zero, cs, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [N, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : Iso (left (P i) s) A <;> by_cases h2 : Iso (right (P i) s) B <;>
    by_cases h3 : Adm (P i) s
  all_goals simp only [h1, h2, h3, d, ok, and_true, and_false, true_and, false_and, if_true, if_false, mul_one, mul_zero]
  · rw [if_pos ⟨h1.symm.good gA, h2.symm.good gB, nA.map h1.choose.symm, nB.map h2.choose.symm⟩]

/-! ### Reassembling a program from its halves -/

theorem frs_inj {a b : ℕ} {x y : Bool} (h : frs a x = frs b y) : a = b := by
  rw [← frs_pred a x, h, frs_pred]

/-- halves and cross relations determine the program -/
theorem reglue {P T : MO Λ} {s : Split P} {t : Split T} (h1 : Iso (left P s) (left T t))
    (h2 : Iso (right P s) (right T t))
    (hP : ∀ x y, (s x).1 = true → ¬ (s y).1 = true → ¬ P.lt y x)
    (hT : ∀ x y, (t x).1 = true → ¬ (t y).1 = true → ¬ T.lt y x)
    (hc : (∀ x y, (s x).1 = true → ¬ (s y).1 = true → P.lt x y) ∧
        (∀ x y, (t x).1 = true → ¬ (t y).1 = true → T.lt x y) ∨
      (∀ x y, (s x).1 = true → ¬ (s y).1 = true → ¬ P.lt x y) ∧
        (∀ x y, (t x).1 = true → ¬ (t y).1 = true → ¬ T.lt x y)) : Iso P T := by
  obtain ⟨e, he, ea, eb, ec⟩ := h1
  obtain ⟨f, hf, fa, fb, fc⟩ := h2
  let g : P.α ≃ T.α := (glue (fun x => (s x).1 = true) e f).trans (Equiv.sumCompl fun x => (t x).1 = true)
  have pos : ∀ {x} (h : (s x).1 = true), g x = (e ⟨x, h⟩).1 := fun {x} h => by
    simp only [g, Equiv.trans_apply]; rw [glue_pos _ e f h]; rfl
  have neg : ∀ {x} (h : ¬ (s x).1 = true), g x = (f ⟨x, h⟩).1 := fun {x} h => by
    simp only [g, Equiv.trans_apply]; rw [glue_neg _ e f h]; rfl
  refine ⟨g, fun x y => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · by_cases hx : (s x).1 = true <;> by_cases hy : (s y).1 = true
    · rw [pos hx, pos hy]; exact he ⟨x, hx⟩ ⟨y, hy⟩
    · rw [pos hx, neg hy]
      rcases hc with ⟨a, b⟩ | ⟨a, b⟩
      · exact iff_of_true (a x y hx hy) (b _ _ (e ⟨x, hx⟩).2 (f ⟨y, hy⟩).2)
      · exact iff_of_false (a x y hx hy) (b _ _ (e ⟨x, hx⟩).2 (f ⟨y, hy⟩).2)
    · rw [neg hx, pos hy]
      exact iff_of_false (hP y x hy hx) (hT _ _ (e ⟨y, hy⟩).2 (f ⟨x, hx⟩).2)
    · rw [neg hx, neg hy]; exact hf ⟨x, hx⟩ ⟨y, hy⟩
  · by_cases hx : (s x).1 = true
    · rw [pos hx]; exact ea ⟨x, hx⟩
    · rw [neg hx]; exact fa ⟨x, hx⟩
  · by_cases hx : (s x).1 = true
    · rw [pos hx]; exact eb ⟨x, hx⟩
    · rw [neg hx]; exact frs_inj (fb ⟨x, hx⟩)
  · by_cases hx : (s x).1 = true
    · rw [pos hx]; exact frs_inj (ec ⟨x, hx⟩)
    · rw [neg hx]; exact fc ⟨x, hx⟩

theorem exists_max {α : Type} [Finite α] {lt : α → α → Prop} (h : IsSPO lt) {x y : α} (hxy : lt x y) :
    ∃ m, lt x m ∧ ∀ z, ¬ lt m z := by
  haveI : IsTrans α (fun a b => lt b a) := ⟨fun _ _ _ p q => h.trans _ _ _ q p⟩
  haveI : Std.Irrefl (fun a b : α => lt b a) := ⟨h.irrefl⟩
  obtain ⟨m, hm, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl fun a b => lt b a).has_min
    {m | lt x m} ⟨y, hxy⟩
  exact ⟨m, hm, fun z hz => hmin z (h.trans _ _ _ hm hz) hz⟩

theorem exists_min {α : Type} [Finite α] {lt : α → α → Prop} (h : IsSPO lt) {x y : α} (hxy : lt x y) :
    ∃ m, lt m y ∧ ∀ z, ¬ lt z m :=
  exists_max (lt := fun a b => lt b a) ⟨h.irrefl, fun _ _ _ p q => h.trans _ _ _ q p⟩ hxy

/-- a parallel cut -/
def ParCut (P : MO Λ) (A : P.α → Prop) : Prop :=
  (∃ x, A x) ∧ (∃ y, ¬ A y) ∧ ∀ x y, A x → ¬ A y → ¬ P.lt x y ∧ ¬ P.lt y x
/-- a sequential cut -/
def SerCut (P : MO Λ) (A : P.α → Prop) : Prop :=
  (∃ x, A x) ∧ (∃ y, ¬ A y) ∧ ∀ x y, A x → ¬ A y → P.lt x y

theorem exists_minCut {P : MO Λ} (h : ∃ B, SerCut P B) : ∃ B, SerCut P B ∧ ∀ C, SerCut P C →
    (Finset.univ.filter B).card ≤ (Finset.univ.filter C).card := by
  have H : ∃ k, ∃ B, SerCut P B ∧ (Finset.univ.filter B).card = k := h.elim fun B hB => ⟨_, B, hB, rfl⟩
  obtain ⟨B, hB, hk⟩ := Nat.find_spec H
  exact ⟨B, hB, fun C hC => hk ▸ Nat.find_min' H ⟨C, hC, rfl⟩⟩

/-- the split used for A ∥ B: the last tasks of A and the first of B are active across the pause -/
noncomputable def parSplit (T : MO Λ) (A : T.α → Prop) : Split T := fun x =>
  (decide (A x), decide (if A x then T.r x = 0 ∧ ∀ y, ¬ T.lt x y else T.l x = 0 ∧ ∀ y, ¬ T.lt y x))

theorem frs_ne {m : ℕ} {b : Bool} (h : m = 0 → b = true) : frs m b ≠ 0 := by
  unfold frs; split
  · rename_i h0; simp [h h0]
  · omega

section Steps
variable {n : ℕ} (IH : FreeUpTo Λ n) {ι : Type} [Fintype ι] (c : ι → ℤ) (P : ι → MO Λ)
  (hP : ∀ i, c i ≠ 0 → Fine (P i) ∧ Fintype.card (P i).α ≤ n + 1)
  (hk : ∀ K, Good K → IsInterval K.lt → ∑ i, c i * (E K (P i) : ℤ) = 0)
include IH hP hk

/-- **parallel programs**: two halves whose outer tasks are active across the pause determine A ∥ B
among fork-join programs, because a further relation would create an N -/
theorem par_step {T : MO Λ} (hT : Good T) {A : T.α → Prop} (hA : ParCut T A) : cs c P T = 0 := by
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, hA⟩ := hA
  let t := parSplit T A
  have t1 : ∀ x, (t x).1 = true ↔ A x := fun x => by simp [t, parSplit]
  have tA : ∀ x, A x → (∀ y, ¬ T.lt x y) → frs (T.r x) (t x).2 ≠ 0 := fun x hx hm =>
    frs_ne fun h0 => by simp [t, parSplit, hx, h0, hm]
  have tB : ∀ x, ¬ A x → (∀ y, ¬ T.lt y x) → frs (T.l x) (t x).2 ≠ 0 := fun x hx hm =>
    frs_ne fun h0 => by simp [t, parSplit, hx, h0, hm]
  have adm : Adm T t := by
    refine ⟨fun x y hx hy => (hA x y ((t1 x).1 hx) fun h => hy ((t1 y).2 h)).2,
      fun x y hx hy h => ((hA x y ((t1 x).1 hx) fun h => hy ((t1 y).2 h)).1 h).elim, ?_, ?_⟩
    · intro x hx hb
      have hx := (t1 x).1 hx
      simp [t, parSplit, hx] at hb; exact hb.1
    · intro x hx hb
      have hx : ¬ A x := fun h => hx ((t1 x).2 h)
      simp [t, parSplit, hx] at hb; exact hb.1
  have gL : Good (left T t) := by
    refine ⟨left_spo hT.spo t, fun x y hxy => ⟨?_, (hT.ends _ _ hxy).2⟩⟩
    have hx := (t1 x.1).1 x.2
    have : (t x.1).2 = false := by
      simp only [t, parSplit, hx, if_true, decide_eq_false_iff_not]; exact fun h => h.2 _ hxy
    show frs (T.r x.1) (t x.1).2 = 0
    rw [this, (hT.ends _ _ hxy).1]; rfl
  have gR : Good (right T t) := by
    refine ⟨right_spo hT.spo t, fun x y hxy => ⟨(hT.ends _ _ hxy).1, ?_⟩⟩
    have hy : ¬ A y.1 := fun h => y.2 ((t1 _).2 h)
    have : (t y.1).2 = false := by
      simp only [t, parSplit, hy, if_false, decide_eq_false_iff_not]; exact fun h => h.2 _ hxy
    show frs (T.l y.1) (t y.1).2 = 0
    rw [this, (hT.ends _ _ hxy).2]; rfl
  refine elim c P (N (left T t) (right T t)) (fun _ _ => N_iso) T
    (split_zero IH c P hP hk gL gR ⟨⟨x₀, (t1 _).2 hx₀⟩⟩ ⟨⟨y₀, fun h => hy₀ ((t1 _).1 h)⟩⟩)
    (N_ne.2 ⟨t, adm, .refl _, .refl _⟩) fun i hi hN => .inr ?_
  obtain ⟨s, hs, i1, i2⟩ := N_ne.1 hN
  have nT : ∀ x y, (t x).1 = true → ¬ (t y).1 = true → ¬ T.lt x y := fun x y hx hy =>
    (hA x y ((t1 x).1 hx) fun h => hy ((t1 y).2 h)).1
  refine reglue i1 i2 hs.down adm.down (.inr ⟨fun a b ha hb hab => ?_, nT⟩)
  obtain ⟨⟨gP, fj⟩, -⟩ := hP i hi
  obtain ⟨e, he, -, -, ec⟩ := i1
  obtain ⟨f, hf, -, fb, -⟩ := i2
  have hz := hs.cross a b ha hb hab
  -- `a` is not a last task of its half, `b` is not a first task of its half
  have h1 : ∃ a' : (left (P i) s).α, (P i).lt a a'.1 ∧ frs ((P i).r a'.1) (s a'.1).2 ≠ 0 := by
    have hr : frs (T.r (e ⟨a, ha⟩).1) (t (e ⟨a, ha⟩).1).2 = 0 := (ec ⟨a, ha⟩).trans hz.1
    have hAa := (t1 _).1 (e ⟨a, ha⟩).2
    obtain ⟨z, hz⟩ := _root_.not_forall_not.1 fun h => tA _ hAa h hr
    obtain ⟨m, hm, hmax⟩ := exists_max hT.spo hz
    have hAm : A m := by by_contra h; exact (hA _ _ hAa h).1 hm
    refine ⟨e.symm ⟨m, (t1 m).2 hAm⟩, (he ⟨a, ha⟩ _).2 (by rw [Equiv.apply_symm_apply]; exact hm), ?_⟩
    have := ec (e.symm ⟨m, (t1 m).2 hAm⟩)
    rw [Equiv.apply_symm_apply] at this
    exact fun h => tA m hAm hmax (this.trans h)
  have h2 : ∃ b' : (right (P i) s).α, (P i).lt b'.1 b ∧ frs ((P i).l b'.1) (s b'.1).2 ≠ 0 := by
    have hl : frs (T.l (f ⟨b, hb⟩).1) (t (f ⟨b, hb⟩).1).2 = 0 := (fb ⟨b, hb⟩).trans hz.2
    have hBb : ¬ A (f ⟨b, hb⟩).1 := fun h => (f ⟨b, hb⟩).2 ((t1 _).2 h)
    obtain ⟨z, hz⟩ := _root_.not_forall_not.1 fun h => tB _ hBb h hl
    obtain ⟨m, hm, hmin⟩ := exists_min hT.spo hz
    have hBm : ¬ A m := fun h => (hA _ _ h hBb).1 hm
    have hBm' : ¬ (t m).1 = true := fun h => hBm ((t1 m).1 h)
    refine ⟨f.symm ⟨m, hBm'⟩, (hf _ ⟨b, hb⟩).2 (by rw [Equiv.apply_symm_apply]; exact hm), ?_⟩
    have := fb (f.symm ⟨m, hBm'⟩)
    rw [Equiv.apply_symm_apply] at this
    exact fun h => tB m hBm hmin (this.trans h)
  obtain ⟨a', aa', ra'⟩ := h1
  obtain ⟨b', bb', lb'⟩ := h2
  exact fj.noN gP.spo aa' hab bb' (fun h => ra' (hs.cross _ _ a'.2 hb h).1) (hs.down _ _ a'.2 hb)
    (fun h => lb' (hs.cross _ _ ha b'.2 h).2) (hs.down _ _ ha b'.2)
    (fun h => ra' (hs.cross _ _ a'.2 b'.2 h).1) (hs.down _ _ a'.2 b'.2)

/-- **sequential programs**: the plain cut after the first factor determines F ; R among sequential
programs whose first factor is no larger -/
theorem ser_step (d : ℕ) : ∀ {T : MO Λ}, Good T → Fintype.card T.α ≤ n + 1 → ∀ {A : T.α → Prop},
    SerCut T A → (∀ B, SerCut T B → (Finset.univ.filter A).card ≤ (Finset.univ.filter B).card) →
    n + 1 - (Finset.univ.filter A).card = d → cs c P T = 0 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro T hT cT A hA hmin hd
  have hA' := hA
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, hA⟩ := hA
  let t : Split T := fun x => (decide (A x), false)
  have t1 : ∀ x, (t x).1 = true ↔ A x := fun x => by simp [t]
  have asym : ∀ {Q : MO Λ}, Good Q → ∀ {x y}, Q.lt x y → ¬ Q.lt y x := fun {_} g {_ _} h h' =>
    g.spo.irrefl _ (g.spo.trans _ _ _ h h')
  have down : ∀ x y, (t x).1 = true → ¬ (t y).1 = true → ¬ T.lt y x := fun x y hx hy =>
    asym hT (hA x y ((t1 x).1 hx) fun h => hy ((t1 y).2 h))
  have adm : Adm T t := by
    refine ⟨down, fun x y _ _ h => ?_, fun x _ hb => by simp [t] at hb, fun x _ hb => by simp [t] at hb⟩
    have := hT.ends _ _ h
    simp [t, frs, this.1, this.2]
  have gL : Good (left T t) := ⟨left_spo hT.spo t, fun x y hxy => by
    have := hT.ends _ _ hxy
    exact ⟨by simp [left, t, frs, this.1], this.2⟩⟩
  have gR : Good (right T t) := ⟨right_spo hT.spo t, fun x y hxy => by
    have := hT.ends _ _ hxy
    exact ⟨this.1, by simp [right, t, frs, this.2]⟩⟩
  refine elim c P (N (left T t) (right T t)) (fun _ _ => N_iso) T
    (split_zero IH c P hP hk gL gR ⟨⟨x₀, (t1 _).2 hx₀⟩⟩ ⟨⟨y₀, fun h => hy₀ ((t1 _).1 h)⟩⟩)
    (N_ne.2 ⟨t, adm, .refl _, .refl _⟩) fun i hi hN => ?_
  obtain ⟨s, hs, i1, i2⟩ := N_ne.1 hN
  obtain ⟨⟨gP, fj⟩, cP⟩ := hP i hi
  obtain ⟨e, he, ea, eb, ec⟩ := id i1
  have x₁ := e.symm ⟨x₀, (t1 _).2 hx₀⟩
  have y₁ := i2.choose.symm ⟨y₀, fun h => hy₀ ((t1 _).1 h)⟩
  by_cases hser : ∃ B, SerCut (P i) B
  swap
  · -- not sequential, hence parallel
    left
    obtain ⟨B, ⟨u, -, hu⟩, ⟨v, -, hv⟩, h | h⟩ := fj (fun _ => True)
      ⟨x₁.1, y₁.1, trivial, trivial, fun h => y₁.2 (h ▸ x₁.2)⟩
    · exact par_step IH c P hP hk gP ⟨⟨u, hu⟩, ⟨v, hv⟩, fun x y => h x y trivial trivial⟩
    · exact (hser ⟨B, ⟨u, hu⟩, ⟨v, hv⟩, fun x y => h x y trivial trivial⟩).elim
  -- take its smallest sequential cut
  obtain ⟨B, hB, hBmin⟩ : ∃ B, SerCut (P i) B ∧ ∀ C, SerCut (P i) C →
      (Finset.univ.filter B).card ≤ (Finset.univ.filter C).card := exists_minCut hser
  have cD : (Finset.univ.filter fun x => (s x).1 = true).card = (Finset.univ.filter A).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    refine (Fintype.card_congr e).trans (Fintype.card_congr (Equiv.subtypeEquivRight t1))
  have cBn : (Finset.univ.filter B).card ≤ n + 1 := (Finset.card_le_univ _).trans cP
  by_cases hlt : (Finset.univ.filter A).card < (Finset.univ.filter B).card
  · exact .inl (ih _ (by omega) gP cP hB hBmin rfl)
  right
  -- the first half is exactly that cut
  have sB : ∀ x, (s x).1 = true ↔ B x := by
    by_cases hDB : ∀ x, (s x).1 = true → B x
    · have hsub : (Finset.univ.filter fun x => (s x).1 = true) ⊆ Finset.univ.filter B := fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hDB x hx
      have := Finset.eq_of_subset_of_card_le hsub (by omega)
      intro x
      simpa using (Finset.ext_iff.1 this x)
    · exfalso
      push_neg at hDB
      obtain ⟨w, hw, hwB⟩ := hDB
      have hBD : ∀ x, B x → (s x).1 = true := fun x hx => by
        by_contra h; exact hs.down w x hw h (hB.2.2 x w hx hwB)
      -- transport `B` to a smaller sequential cut of `T`
      let C : T.α → Prop := fun x => ∃ h : (t x).1 = true, B (e.symm ⟨x, h⟩).1
      have hCA : ∀ x, C x → A x := fun x ⟨h, _⟩ => (t1 x).1 h
      have hwC : ¬ C (e ⟨w, hw⟩).1 := by
        rintro ⟨h, hb⟩
        have : e.symm ⟨(e ⟨w, hw⟩).1, h⟩ = ⟨w, hw⟩ := e.symm_apply_apply _
        rw [this] at hb; exact hwB hb
      have hC : SerCut T C := by
        obtain ⟨u, hu⟩ := hB.1
        refine ⟨⟨(e ⟨u, hBD u hu⟩).1, (e ⟨u, hBD u hu⟩).2, ?_⟩, ⟨_, hwC⟩, fun x y hx hy => ?_⟩
        · have : e.symm ⟨(e ⟨u, hBD u hu⟩).1, (e ⟨u, hBD u hu⟩).2⟩ = ⟨u, hBD u hu⟩ :=
            e.symm_apply_apply _
          rw [this]; exact hu
        · by_cases hy' : A y
          · obtain ⟨hx1, hx2⟩ := hx
            have hy1 := (t1 y).2 hy'
            have := (he (e.symm ⟨x, hx1⟩) (e.symm ⟨y, hy1⟩)).1
              (hB.2.2 _ _ hx2 fun h => hy ⟨hy1, h⟩)
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
            exact this
          · exact hA x y (hCA x hx) hy'
      have : (Finset.univ.filter C).card < (Finset.univ.filter A).card := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2
          ⟨(e ⟨w, hw⟩).1, ?_, ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hCA x hx
        · simpa using (t1 _).1 (e ⟨w, hw⟩).2
        · simpa using hwC
      exact (not_le.2 this) (by convert hmin C hC)
  exact reglue i1 i2 hs.down down (.inl
    ⟨fun x y hx hy => hB.2.2 x y ((sB x).1 hx) fun h => hy ((sB y).2 h),
      fun x y hx hy => hA x y ((t1 x).1 hx) fun h => hy ((t1 y).2 h)⟩)

end Steps

/-- programs with at most one task are recognised by themselves -/
theorem small {ι : Type} [Fintype ι] (c : ι → ℤ) (P : ι → MO Λ)
    (hk : ∀ K, Good K → IsInterval K.lt → ∑ i, c i * (E K (P i) : ℤ) = 0) {T : MO Λ} (hT : Good T)
    (cT : Fintype.card T.α ≤ 1) : cs c P T = 0 := by
  haveI : Subsingleton T.α := Fintype.card_le_one_iff_subsingleton.1 cT
  have nT : ∀ x y, ¬ T.lt x y := fun x y h => hT.spo.irrefl x (by rwa [Subsingleton.elim y x] at h)
  refine elim c P (fun Q => (E T Q : ℤ)) (fun _ _ h => congrArg _ (E_iso h)) T
    (hk T hT fun a b _ _ h => (nT a b h).elim) ?_ fun i hi hE => .inr ?_
  · have : 0 < E T T := Fintype.card_pos_iff.2 ⟨⟨Equiv.refl _, fun _ _ h => h, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩
    exact Nat.cast_ne_zero.2 this.ne'
  · obtain ⟨φ, hφ⟩ := exists_of_E (Nat.cast_ne_zero.1 hE : E T (P i) ≠ 0)
    exact ⟨φ, fun x y => ⟨hφ.lt x y, fun h => (nT _ _ h).elim⟩, hφ.lab, hφ.l, hφ.r⟩

theorem freeUpTo (n : ℕ) : FreeUpTo Λ n := by
  induction n with
  | zero =>
    intro ι _ c P hP hk Q
    by_contra hne
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hiQ : Iso (P i) Q := by by_contra h; simp [h] at hi
    rw [if_pos hiQ] at hi
    refine hne ((cs_iso c P hiQ).symm.trans (small c P hk (hP i hi).1.1 ?_))
    exact (hP i hi).2.trans (Nat.zero_le _)
  | succ n IH =>
    intro ι _ c P hP hk Q
    by_contra hne
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hiQ : Iso (P i) Q := by by_contra h; simp [h] at hi
    rw [if_pos hiQ] at hi
    refine hne ((cs_iso c P hiQ).symm.trans ?_)
    obtain ⟨⟨gP, fj⟩, cP⟩ := hP i hi
    by_cases h1 : Fintype.card (P i).α ≤ 1
    · exact small c P hk gP h1
    obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (not_le.1 h1)
    obtain ⟨B, ⟨u, -, hu⟩, ⟨v, -, hv⟩, h | h⟩ := fj (fun _ => True) ⟨x, y, trivial, trivial, hxy⟩
    · exact par_step IH c P hP hk gP ⟨⟨u, hu⟩, ⟨v, hv⟩, fun x y => h x y trivial trivial⟩
    · obtain ⟨B, hB, hmin⟩ := exists_minCut
        ⟨B, ⟨u, hu⟩, ⟨v, hv⟩, fun x y => h x y trivial trivial⟩
      exact ser_step IH c P hP hk _ gP cP hB hmin rfl

/-- **Counted start/finish observation is free on fork-join programs**: if a finite combination of
fork-join orders vanishes on every interval-order test, each isomorphism class has coefficient 0. -/
theorem free {ι : Type} [Fintype ι] (c : ι → ℤ) (P : ι → MO Λ) (hP : ∀ i, c i ≠ 0 → Fine (P i))
    (hk : ∀ K, Good K → IsInterval K.lt → ∑ i, c i * (E K (P i) : ℤ) = 0) (Q : MO Λ) :
    cs c P Q = 0 :=
  freeUpTo (Finset.univ.sup fun i => Fintype.card (P i).α) ι c P
    (fun i h => ⟨hP i h, Finset.le_sup (f := fun i => Fintype.card (P i).α) (Finset.mem_univ i)⟩) hk Q

end Hopfkin.Dissect.Free
