/-
Δ11b 1 — II(B) in ext form, part 2: triangularity (iv) and the kernel theorem.
* `IsoO P Q`: an isomorphism (relabelling) of orders on `α`. ext is invariant under it (`extE_iso`).
* (iv) `comps_le_of_ext`: ext(P, Q) ≠ 0 ⇒ Q has at least P's comparabilities; `iso_of_ext`: with
  equally many, P ≅ Q. `extE_self`: the diagonal ext(Q, Q) is |Aut Q|, and it is positive.
* `classSum y Q`: the total coefficient of Q's isomorphism class in a combination `y`.
* `classSums_zero`: a combination of interval orders on which ext(·, K) vanishes for every interval
  order K has every class sum zero (triangularity, by induction on comparabilities).
* `kernel_iff` (II(B), ext form): if `y` straightens `x` (`Straights`), then ext(x, K) = 0 for every
  interval order K iff every class sum of `y` vanishes. Since `x − y` is a sum of 2+2 relations, on
  isomorphism classes the common kernel of ext(·, K), K interval, is spanned by the 2+2 relations.
Stage (i) (runs ↔ pointer words, coefficient ext(P, I_w)) is a paper-proved bridge, not mechanised.
-/
import Hopfkin.Dissect.Ladder

open Classical

namespace Hopfkin.Dissect

variable {α : Type} [Fintype α]

/-- an isomorphism of orders on `α` -/
def IsoO (P Q : α → α → Prop) : Prop := ∃ e : α ≃ α, ∀ x y, P x y ↔ Q (e x) (e y)

omit [Fintype α] in
theorem IsoO.refl (P : α → α → Prop) : IsoO P P := ⟨Equiv.refl α, fun _ _ => Iff.rfl⟩

omit [Fintype α] in
theorem IsoO.symm {P Q : α → α → Prop} (h : IsoO P Q) : IsoO Q P := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun x y => by simpa using (he (e.symm x) (e.symm y)).symm⟩

omit [Fintype α] in
theorem IsoO.trans {P Q R : α → α → Prop} (h : IsoO P Q) (h' : IsoO Q R) : IsoO P R := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun x y => (he x y).trans (he' _ _)⟩

/-- ext is invariant under relabelling the source -/
theorem extE_iso {P P' K : α → α → Prop} (h : IsoO P P') : extE P K = extE P' K := by
  obtain ⟨e, he⟩ := h
  unfold extE
  refine Finset.card_nbij' (fun f => e.symm.trans f) (fun g => e.trans g) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hf ⊢
    intro x y hxy
    simpa using hf _ _ ((he (e.symm x) (e.symm y)).2 (by simpa using hxy))
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hg ⊢
    intro x y hxy
    exact hg _ _ ((he x y).1 hxy)
  · intro f _; ext x; simp
  · intro g _; ext x; simp

/-! ### (iv) triangularity -/

theorem comps_le_of_pres {P Q : α → α → Prop} {f : α ≃ α} (hf : Pres P Q f) : comps P ≤ comps Q := by
  unfold comps
  refine Finset.card_le_card_of_injOn (fun p => (f p.1, f p.2)) ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp ⊢
    exact hf _ _ hp
  · intro p _ q _ hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (f.injective hpq.1) (f.injective hpq.2)

theorem comps_iso {P Q : α → α → Prop} (h : IsoO P Q) : comps P = comps Q := by
  obtain ⟨e, he⟩ := h.symm
  obtain ⟨e', he'⟩ := h
  exact le_antisymm (comps_le_of_pres (f := e') fun x y h => (he' x y).1 h)
    (comps_le_of_pres (f := e) fun x y h => (he x y).1 h)

theorem exists_of_ext {P Q : α → α → Prop} (h : extE P Q ≠ 0) : ∃ f : α ≃ α, Pres P Q f := by
  obtain ⟨f, hf⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  exact ⟨f, (Finset.mem_filter.1 hf).2⟩

/-- **(iv)**: ext(P, Q) ≠ 0 ⇒ Q has at least P's comparabilities -/
theorem comps_le_of_ext {P Q : α → α → Prop} (h : extE P Q ≠ 0) : comps P ≤ comps Q := by
  obtain ⟨f, hf⟩ := exists_of_ext h
  exact comps_le_of_pres hf

/-- a preserving bijection between orders with equally many comparabilities reflects them -/
theorem iff_of_pres {P Q : α → α → Prop} {f : α ≃ α} (hf : Pres P Q f) (hc : comps Q ≤ comps P) :
    ∀ x y, P x y ↔ Q (f x) (f y) := by
  let g : α × α → α × α := fun p => (f p.1, f p.2)
  have hg : Function.Injective g := fun p q h => by
    simp only [g, Prod.mk.injEq] at h; exact Prod.ext (f.injective h.1) (f.injective h.2)
  have hsub : (Finset.univ.filter fun p : α × α => P p.1 p.2).image g ⊆
      Finset.univ.filter fun p : α × α => Q p.1 p.2 := by
    intro q hq
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    obtain ⟨p, hp, rfl⟩ := hq
    exact hf _ _ hp
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hg]; exact hc)
  intro x y
  refine ⟨hf x y, fun h => ?_⟩
  have hm : g (x, y) ∈ (Finset.univ.filter fun p : α × α => P p.1 p.2).image g := by
    rw [heq]; simpa [g] using h
  obtain ⟨p, hp, hpq⟩ := Finset.mem_image.1 hm
  rw [hg hpq] at hp
  simpa using hp

/-- **(iv)**: equal comparabilities and ext ≠ 0 force an isomorphism -/
theorem iso_of_ext {P Q : α → α → Prop} (h : extE P Q ≠ 0) (hc : comps Q ≤ comps P) : IsoO P Q := by
  obtain ⟨f, hf⟩ := exists_of_ext h
  exact ⟨f, iff_of_pres hf hc⟩

/-- **(iv)**: the diagonal is |Aut Q| -/
theorem extE_self (Q : α → α → Prop) :
    extE Q Q = (Finset.univ.filter fun e : α ≃ α => ∀ x y, Q x y ↔ Q (e x) (e y)).card := by
  unfold extE
  congr 1
  exact Finset.filter_congr fun f _ => ⟨fun hf => iff_of_pres hf le_rfl, fun h x y hxy => (h x y).1 hxy⟩

theorem extE_self_pos (Q : α → α → Prop) : 0 < extE Q Q :=
  Finset.card_pos.2 ⟨Equiv.refl α, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ h => h⟩⟩

/-! ### Class sums and the kernel theorem -/

/-- total coefficient of the isomorphism class of `Q` in `y` -/
noncomputable def classSum (y : List (ℤ × (α → α → Prop))) (Q : α → α → Prop) : ℤ :=
  ((y.filter fun p => IsoO p.2 Q).map Prod.fst).sum

omit [Fintype α] in
theorem sum_ite {β : Type} (l : List β) (r : β → Prop) [DecidablePred r] (h : β → ℤ) :
    (l.map fun q => if r q then h q else 0).sum = ((l.filter fun q => r q).map h).sum := by
  induction l with
  | nil => simp
  | cons p l ih => by_cases hp : r p <;> simp [hp, ih]

omit [Fintype α] in
theorem sum_add {β : Type} (l : List β) (a b : β → ℤ) :
    (l.map fun q => a q + b q).sum = (l.map a).sum + (l.map b).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

omit [Fintype α] in
theorem sum_mul_const {β : Type} (l : List β) (a : β → ℤ) (k : ℤ) :
    (l.map fun q => a q * k).sum = (l.map a).sum * k := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

omit [Fintype α] in
/-- class sums inside a sublist cut out by an iso-closed condition -/
theorem classSum_filter {y : List (ℤ × (α → α → Prop))} {r : (α → α → Prop) → Prop} [DecidablePred r] {Q}
    (hr : ∀ P, IsoO P Q → r P) : classSum (y.filter fun p => r p.2) Q = classSum y Q := by
  unfold classSum
  rw [List.filter_filter]
  congr 2
  apply List.filter_congr
  intro p _
  by_cases h : IsoO p.2 Q
  · simp [h, hr _ h]
  · simp [h]

omit [Fintype α] in
/-- vanishing class sums kill every class function -/
theorem sum_zero_of_classSums (g : (α → α → Prop) → ℤ) (hg : ∀ P P', IsoO P P' → g P = g P') :
    ∀ n (y : List (ℤ × (α → α → Prop))), y.length ≤ n → (∀ p ∈ y, classSum y p.2 = 0) →
      (y.map fun p => p.1 * g p.2).sum = 0 := by
  intro n
  induction n with
  | zero => intro y hl _; simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)]
  | succ n ih =>
    intro y hl hy
    match y, hl, hy with
    | [], _, _ => simp
    | p :: t, hl, hy =>
      have hpt : ∀ q ∈ p :: t, q.1 * g q.2 =
          (if IsoO q.2 p.2 then q.1 else 0) * g p.2 + (if IsoO q.2 p.2 then 0 else q.1 * g q.2) := by
        intro q _
        by_cases h : IsoO q.2 p.2
        · simp [h, hg _ _ h]
        · simp [h]
      have hR : ((p :: t).map fun q => if IsoO q.2 p.2 then 0 else q.1 * g q.2).sum =
          (((p :: t).filter fun q => ¬ IsoO q.2 p.2).map fun q => q.1 * g q.2).sum := by
        rw [← sum_ite (p :: t) (fun q => ¬ IsoO q.2 p.2)]
        congr 1
        apply List.map_congr_left
        intro q _
        by_cases h : IsoO q.2 p.2 <;> simp [h]
      rw [List.map_congr_left hpt, sum_add, sum_mul_const, sum_ite (p :: t) (fun q => IsoO q.2 p.2), hR]
      have hC : (((p :: t).filter fun q => IsoO q.2 p.2).map Prod.fst).sum = 0 :=
        hy p (List.mem_cons_self ..)
      rw [hC, Int.zero_mul, Int.zero_add]
      apply ih
      · have : ((p :: t).filter fun q => ¬ IsoO q.2 p.2) = t.filter fun q => ¬ IsoO q.2 p.2 := by
          simp [IsoO.refl]
        rw [this]
        exact (List.length_filter_le _ _).trans (by simpa using hl)
      · intro q hq
        have hq' := List.mem_filter.1 hq
        have hn : ¬ IsoO q.2 p.2 := by simpa using hq'.2
        exact (classSum_filter (r := fun P => ¬ IsoO P p.2) fun P hP h => hn (hP.symm.trans h)).trans
          (hy q hq'.1)

/-- **independence**: a combination of interval orders killed by every ext(·, K), K interval, has
every class sum zero -/
theorem classSums_zero (y : List (ℤ × (α → α → Prop))) (hy : ∀ p ∈ y, IsSPO p.2 ∧ IsInterval p.2)
    (h : ∀ K : α → α → Prop, IsSPO K → IsInterval K →
      (y.map fun p => p.1 * (extE p.2 K : ℤ)).sum = 0) : ∀ p ∈ y, classSum y p.2 = 0 := by
  suffices H : ∀ n, ∀ p ∈ y, comps p.2 = n → classSum y p.2 = 0 from fun p hp => H _ p hp rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p₀ hp₀ hn
  have hQ := hy p₀ hp₀
  have hL : ((y.filter fun q => comps q.2 < n).map fun q => q.1 * (extE q.2 p₀.2 : ℤ)).sum = 0 := by
    refine sum_zero_of_classSums (fun P => (extE P p₀.2 : ℤ))
      (fun P P' h => by dsimp only; rw [extE_iso h]) _ _ le_rfl fun q hq => ?_
    have hq' := List.mem_filter.1 hq
    have hlt : comps q.2 < n := by simpa using hq'.2
    exact (classSum_filter (r := fun P => comps P < n) fun P hP => by
      show comps P < n; rw [comps_iso hP]; exact hlt).trans (ih _ hlt q hq'.1 rfl)
  have hpt : ∀ q ∈ y, q.1 * (extE q.2 p₀.2 : ℤ) =
      (if comps q.2 < n then q.1 * (extE q.2 p₀.2 : ℤ) else 0) +
        (if IsoO q.2 p₀.2 then q.1 else 0) * (extE p₀.2 p₀.2 : ℤ) := by
    intro q _
    by_cases hlt : comps q.2 < n
    · have : ¬ IsoO q.2 p₀.2 := fun hi => by rw [comps_iso hi] at hlt; omega
      simp [hlt, this]
    · by_cases hi : IsoO q.2 p₀.2
      · simp [hlt, hi, extE_iso hi]
      · have h0 : extE q.2 p₀.2 = 0 := by
          by_contra hne
          have hle := comps_le_of_ext hne
          exact hi (iso_of_ext hne (by omega))
        simp [hlt, hi, h0]
  have hs := h p₀.2 hQ.1 hQ.2
  rw [List.map_congr_left hpt, sum_add, sum_ite y (fun q => comps q.2 < n), hL, Int.zero_add,
    sum_mul_const, sum_ite y (fun q => IsoO q.2 p₀.2) Prod.fst] at hs
  rcases Int.mul_eq_zero.1 hs with h' | h'
  · exact h'
  · have := extE_self_pos p₀.2; omega

/-- straightening of a combination, term by term -/
inductive Straights : List (ℤ × (α → α → Prop)) → List (ℤ × (α → α → Prop)) → Prop
  | nil : Straights [] []
  | cons {c P x l y} : Straight P l → Straights x y →
      Straights ((c, P) :: x) (l.map (fun p => (c * p.1, p.2)) ++ y)

theorem straights_exists : ∀ x : List (ℤ × (α → α → Prop)), (∀ p ∈ x, IsSPO p.2) → ∃ y, Straights x y
  | [], _ => ⟨[], .nil⟩
  | (c, P) :: x, hx => by
    obtain ⟨l, hl⟩ := straight_exists P (hx _ (List.mem_cons_self ..))
    obtain ⟨y, hy⟩ := straights_exists x fun p hp => hx p (List.mem_cons_of_mem _ hp)
    exact ⟨_, .cons hl hy⟩

omit [Fintype α] in
theorem straights_mem {x y : List (ℤ × (α → α → Prop))} (h : Straights x y) :
    ∀ p ∈ y, IsSPO p.2 ∧ IsInterval p.2 := by
  induction h with
  | nil => simp
  | cons hl _ ih =>
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact straight_mem hl q hq
    · exact ih p hp

theorem straights_ext {x y : List (ℤ × (α → α → Prop))} (h : Straights x y) {K : α → α → Prop}
    (hK : IsSPO K) (hI : IsInterval K) :
    (x.map fun p => p.1 * (extE p.2 K : ℤ)).sum = (y.map fun p => p.1 * (extE p.2 K : ℤ)).sum := by
  induction h with
  | nil => rfl
  | @cons c P x l y hl _ ih =>
    have hc : ((l.map fun p => (c * p.1, p.2)).map fun p => p.1 * (extE p.2 K : ℤ)).sum =
        c * (l.map fun p => p.1 * (extE p.2 K : ℤ)).sum := by
      clear hl
      induction l with
      | nil => simp
      | cons q l ihl => simp only [List.map_cons, List.sum_cons, ihl, Int.mul_add, Int.mul_assoc]
    rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append, hc, ih,
      straight_ext hl hK.trans hI]

/-- **II(B), ext form**: a combination of strict orders is killed by every ext(·, K), K an interval
order, iff its straightening has all isomorphism-class sums zero -/
theorem kernel_iff {x y : List (ℤ × (α → α → Prop))} (h : Straights x y) :
    (∀ K : α → α → Prop, IsSPO K → IsInterval K → (x.map fun p => p.1 * (extE p.2 K : ℤ)).sum = 0) ↔
      ∀ p ∈ y, classSum y p.2 = 0 := by
  constructor
  · intro hx
    exact classSums_zero y (straights_mem h) fun K hK hI => (straights_ext h hK hI).symm.trans (hx K hK hI)
  · intro hy K hK hI
    rw [straights_ext h hK hI]
    exact sum_zero_of_classSums (fun P => (extE P K : ℤ)) (fun P P' h => by dsimp only; rw [extE_iso h])
      _ _ le_rfl hy

end Hopfkin.Dissect
