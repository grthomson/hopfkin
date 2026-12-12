/-
Δ11b 1 — II(B) in ext form, part 1: the 2+2 relations vanish on interval orders, and straightening
terminates (hunt S2S8; scratch `research/hunt/lines/S2/Straighten.lean`, moved here).

Orders are strict partial orders `R : α → α → Prop` on a finite type; ext(P, K) = `extE P K` counts
the self-bijections of `α` carrying `P` into `K`. `addLtT R a d` is `R` with `a < d` added (its
transitive closure, when `R` is transitive). For an induced 2+2 (`a < b`, `c < d`, `a ≮ d`, `c ≮ b`)
the 2+2 relation is ρ = P − P[a<d] − P[c<b] + P[a<d, c<b].
* `ext_rel22` (ii′): ext(ρ, K) = 0 for every interval order K (2+2-free: `IsInterval`).
  `ext_rel12`: the same for the 1+2 relation and weak orders (the step rung).
* `Straight R l` (iii): `R ≡ Σ c • Q` over `(c, Q) ∈ l` modulo 2+2 relations, each `Q` a strict
  interval order. `straight_exists`: every strict order straightens (the number of comparabilities
  grows at each step). `straight_ext`: ext(·, K) agrees on both sides for every interval order K.
Part 2 (`LadderBasis`) is triangularity (iv) and the kernel theorem.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

open Classical

namespace Hopfkin.Dissect

variable {α : Type}

/-- strict partial order -/
structure IsSPO (R : α → α → Prop) : Prop where
  irrefl : ∀ x, ¬ R x x
  trans : ∀ x y z, R x y → R y z → R x z

/-- the interval-order axiom (2+2-free, Fishburn) -/
def IsInterval (R : α → α → Prop) : Prop := ∀ a b c d, R a b → R c d → R a d ∨ R c b

/-- `f` carries every `R`-pair to a `K`-pair -/
def Pres (R K : α → α → Prop) (f : α → α) : Prop := ∀ x y, R x y → K (f x) (f y)

/-- `R` with `a < d` added, transitively closed when `R` is -/
def addLtT (R : α → α → Prop) (a d : α) (x y : α) : Prop :=
  R x y ∨ ((x = a ∨ R x a) ∧ (d = y ∨ R d y))

theorem pres_addLtT {R K : α → α → Prop} (hK : ∀ x y z, K x y → K y z → K x z) {f : α → α}
    {a d : α} : Pres (addLtT R a d) K f ↔ Pres R K f ∧ K (f a) (f d) := by
  constructor
  · intro h
    exact ⟨fun x y hxy => h x y (.inl hxy), h a d (.inr ⟨.inl rfl, .inl rfl⟩)⟩
  · rintro ⟨h, had⟩ x y (hxy | ⟨hx, hy⟩)
    · exact h x y hxy
    · have h1 : K (f x) (f d) := by
        rcases hx with rfl | hx
        · exact had
        · exact hK _ _ _ (h _ _ hx) had
      rcases hy with rfl | hy
      · exact h1
      · exact hK _ _ _ h1 (h _ _ hy)

/-- adding `a < d` keeps a strict order strict when `d ≮ a` and `a ≠ d` -/
theorem addLtT_spo {R : α → α → Prop} (hR : IsSPO R) {a d : α} (hda : ¬ R d a) (had : a ≠ d) :
    IsSPO (addLtT R a d) := by
  have hle : ∀ {x}, (x = a ∨ R x a) → (d = x ∨ R d x) → False := by
    intro x hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact had rfl
    · exact hda hy
    · exact hda hx
    · exact hda (hR.trans _ _ _ hy hx)
  refine ⟨fun x h => ?_, fun x y z hxy hyz => ?_⟩
  · rcases h with h | ⟨hx, hy⟩
    · exact hR.irrefl x h
    · exact hle hx hy
  · rcases hxy with hxy | ⟨hx, hy⟩ <;> rcases hyz with hyz | ⟨hy', hz⟩
    · exact .inl (hR.trans _ _ _ hxy hyz)
    · refine .inr ⟨.inr ?_, hz⟩
      rcases hy' with rfl | hy'
      · exact hxy
      · exact hR.trans _ _ _ hxy hy'
    · refine .inr ⟨hx, .inr ?_⟩
      rcases hy with rfl | hy
      · exact hyz
      · exact hR.trans _ _ _ hy hyz
    · exact (hle hy' hy).elim

/-! ### (ii′) the relations vanish -/

variable [Fintype α]

/-- ext(P, K): self-bijections carrying `P` into `K` -/
noncomputable def extE (P K : α → α → Prop) : ℕ :=
  (Finset.univ.filter fun f : α ≃ α => Pres P K f).card

/-- **(ii′)**: a 2+2 relation vanishes against every interval order -/
theorem ext_rel22 {P K : α → α → Prop} (hKt : ∀ x y z, K x y → K y z → K x z) (hK : IsInterval K)
    {a b c d : α} (hab : P a b) (hcd : P c d) :
    extE P K + extE (addLtT (addLtT P a d) c b) K = extE (addLtT P a d) K + extE (addLtT P c b) K := by
  unfold extE
  have hU : (Finset.univ.filter fun f : α ≃ α => Pres (addLtT P a d) K f) ∪
      (Finset.univ.filter fun f : α ≃ α => Pres (addLtT P c b) K f) =
      Finset.univ.filter fun f : α ≃ α => Pres P K f := by
    ext f
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, pres_addLtT hKt]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases hK _ _ _ _ (h a b hab) (h c d hcd) with h1 | h1
      · exact .inl ⟨h, h1⟩
      · exact .inr ⟨h, h1⟩
  have hI : (Finset.univ.filter fun f : α ≃ α => Pres (addLtT P a d) K f) ∩
      (Finset.univ.filter fun f : α ≃ α => Pres (addLtT P c b) K f) =
      Finset.univ.filter fun f : α ≃ α => Pres (addLtT (addLtT P a d) c b) K f := by
    ext f
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, pres_addLtT hKt]
    tauto
  rw [← hU, ← hI, Finset.card_union_add_card_inter]

/-- the 1+2 relation P − P[a<c] − P[c<b] + P[a<c, c<b] vanishes against every weak order -/
theorem ext_rel12 {P K : α → α → Prop} (hKt : ∀ x y z, K x y → K y z → K x z)
    (hK : ∀ x y z, K x y → K x z ∨ K z y) {a b c : α} (hab : P a b) :
    extE P K + extE (addLtT (addLtT P a c) c b) K = extE (addLtT P a c) K + extE (addLtT P c b) K := by
  unfold extE
  have hU : (Finset.univ.filter fun f : α ≃ α => Pres (addLtT P a c) K f) ∪
      (Finset.univ.filter fun f : α ≃ α => Pres (addLtT P c b) K f) =
      Finset.univ.filter fun f : α ≃ α => Pres P K f := by
    ext f
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, pres_addLtT hKt]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases hK _ _ (f c) (h a b hab) with h1 | h1
      · exact .inl ⟨h, h1⟩
      · exact .inr ⟨h, h1⟩
  have hI : (Finset.univ.filter fun f : α ≃ α => Pres (addLtT P a c) K f) ∩
      (Finset.univ.filter fun f : α ≃ α => Pres (addLtT P c b) K f) =
      Finset.univ.filter fun f : α ≃ α => Pres (addLtT (addLtT P a c) c b) K f := by
    ext f
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, pres_addLtT hKt]
    tauto
  rw [← hU, ← hI, Finset.card_union_add_card_inter]

/-! ### (iii) straightening terminates -/

/-- straightening data: `R ≡ Σ c • Q` over `(c, Q) ∈ l` modulo 2+2 relations -/
inductive Straight : (α → α → Prop) → List (ℤ × (α → α → Prop)) → Prop
  | base {R} : IsSPO R → IsInterval R → Straight R [(1, R)]
  | step {R a b c d l₁ l₂ l₃} : R a b → R c d → ¬ R a d → ¬ R c b →
      Straight (addLtT R a d) l₁ → Straight (addLtT R c b) l₂ →
      Straight (addLtT (addLtT R a d) c b) l₃ →
      Straight R (l₁ ++ l₂ ++ l₃.map fun p => (-p.1, p.2))

omit [Fintype α] in
/-- every term of a straightening is a strict interval order -/
theorem straight_mem {R : α → α → Prop} {l} (h : Straight R l) :
    ∀ p ∈ l, IsSPO p.2 ∧ IsInterval p.2 := by
  induction h with
  | base hR hI => intro p hp; simp at hp; subst hp; exact ⟨hR, hI⟩
  | step _ _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
    intro p hp
    simp only [List.mem_append, List.mem_map] at hp
    rcases hp with (hp | hp) | ⟨q, hq, rfl⟩
    · exact ih₁ p hp
    · exact ih₂ p hp
    · exact ih₃ q hq

/-- comparabilities -/
noncomputable def comps (R : α → α → Prop) : ℕ :=
  (Finset.univ.filter fun p : α × α => R p.1 p.2).card

theorem comps_lt {R R' : α → α → Prop} (hsub : ∀ x y, R x y → R' x y) {u v : α} (h' : R' u v)
    (h : ¬ R u v) : comps R < comps R' := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun p hp => ?_).2 ⟨(u, v), ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hsub _ _ hp
  · simpa using h'
  · simpa using h

theorem comps_le (R : α → α → Prop) : comps R ≤ Fintype.card (α × α) :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- **(iii)**: every strict order straightens into strict interval orders -/
theorem straight_exists (R : α → α → Prop) (hR : IsSPO R) : ∃ l, Straight R l := by
  induction hm : Fintype.card (α × α) - comps R using Nat.strong_induction_on generalizing R with
  | _ m ih =>
  by_cases hI : IsInterval R
  · exact ⟨_, .base hR hI⟩
  simp only [IsInterval, not_forall, not_or] at hI
  obtain ⟨a, b, c, d, hab, hcd, had, hcb⟩ := hI
  have hbc : ¬ R b c := fun h => had (hR.trans _ _ _ hab (hR.trans _ _ _ h hcd))
  have hcb' : c ≠ b := by rintro rfl; exact had (hR.trans _ _ _ hab hcd)
  have hda : ¬ R d a := fun h => hcb (hR.trans _ _ _ hcd (hR.trans _ _ _ h hab))
  have had' : a ≠ d := by rintro rfl; exact hcb (hR.trans _ _ _ hcd hab)
  have h₁ := addLtT_spo hR hda had'
  have h₂ := addLtT_spo hR hbc hcb'
  have hbc' : ¬ addLtT R a d b c := by
    rintro (h | ⟨hb, -⟩)
    · exact hbc h
    · rcases hb with rfl | hb
      · exact hR.irrefl _ hab
      · exact hR.irrefl _ (hR.trans _ _ _ hab hb)
  have h₃ := addLtT_spo h₁ hbc' hcb'
  have sub₁ : ∀ x y, R x y → addLtT R a d x y := fun x y h => .inl h
  have sub₂ : ∀ x y, R x y → addLtT R c b x y := fun x y h => .inl h
  have sub₃ : ∀ x y, R x y → addLtT (addLtT R a d) c b x y := fun x y h => .inl (.inl h)
  have m₁ := comps_lt sub₁ (.inr ⟨.inl rfl, .inl rfl⟩) had
  have m₂ := comps_lt sub₂ (.inr ⟨.inl rfl, .inl rfl⟩) hcb
  have m₃ := comps_lt sub₃ (.inl (.inr ⟨.inl rfl, .inl rfl⟩)) had
  have b₁ := comps_le (addLtT R a d)
  have b₂ := comps_le (addLtT R c b)
  have b₃ := comps_le (addLtT (addLtT R a d) c b)
  obtain ⟨l₁, s₁⟩ := ih _ (by omega) _ h₁ rfl
  obtain ⟨l₂, s₂⟩ := ih _ (by omega) _ h₂ rfl
  obtain ⟨l₃, s₃⟩ := ih _ (by omega) _ h₃ rfl
  exact ⟨_, .step hab hcd had hcb s₁ s₂ s₃⟩

omit [Fintype α] in
theorem sum_map_neg (l : List (ℤ × (α → α → Prop))) (g : (α → α → Prop) → ℤ) :
    ((l.map fun p => (-p.1, p.2)).map fun p => p.1 * g p.2).sum = -(l.map fun p => p.1 * g p.2).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, ih, Int.neg_mul, Int.neg_add]

/-- straightening preserves ext against every interval order -/
theorem straight_ext {R : α → α → Prop} {l} (h : Straight R l) {K : α → α → Prop}
    (hKt : ∀ x y z, K x y → K y z → K x z) (hK : IsInterval K) :
    (extE R K : ℤ) = (l.map fun p => p.1 * (extE p.2 K : ℤ)).sum := by
  induction h with
  | base => simp
  | step hab hcd _ _ _ _ _ ih₁ ih₂ ih₃ =>
    have e := ext_rel22 hKt hK hab hcd
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, sum_map_neg _ (fun Q => (extE Q K : ℤ)), ← ih₁, ← ih₂,
      ← ih₃]
    omega

end Hopfkin.Dissect
