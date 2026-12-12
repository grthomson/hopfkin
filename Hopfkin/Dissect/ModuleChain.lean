-- P17 §5, characterisation (D): every grouping of P has all its classes modules iff P is a
-- ∥-product of chains, i.e. iff comparability (x = y ∨ x < y ∨ y < x) is transitive, i.e. iff no
-- event has two incomparable events above it (`NoV`) or below it (`NoΛ`).
--   * `Grouping`: an equivalence with comparability-connected classes and an acyclic quotient,
--     the latter as a rank function constant on classes and increasing along relations between
--     different classes (for finite orders this is the paper's irreflexive transitive closure);
--   * `module_of_noV` (⇐) and `exists_nonModule` (⇒, via a cover x ⋖ y and z > x incomparable
--     to y: the grouping {x, y} + singletons); `allModular_iff`; `noVΛ_iff_compTrans`.
import Hopfkin.Dissect.Subst
import Mathlib.Data.Finset.Max

namespace Hopfkin.Dissect

variable {α : Type} [Fintype α] [DecidableEq α] (lt : α → α → Bool)

/-- a grouping: connected classes, acyclic quotient (as a rank function) -/
structure Grouping where
  r : α → α → Prop
  equiv : Equivalence r
  conn : ∀ x y, r x y → Relation.ReflTransGen (fun u v => r x u ∧ r x v ∧ (lt u v ∨ lt v u)) x y
  rank : α → ℕ
  rank_eq : ∀ x y, r x y → rank x = rank y
  rank_lt : ∀ x y, lt x y → ¬ r x y → rank x < rank y

/-- every event outside K is below all of K, above all of K, or incomparable to all of K -/
def IsModule (K : α → Prop) : Prop :=
  ∀ z, ¬ K z → (∀ k, K k → lt z k) ∨ (∀ k, K k → lt k z) ∨ (∀ k, K k → ¬ lt z k ∧ ¬ lt k z)

/-- no event has two incomparable events above it -/
def NoV : Prop := ∀ x y z, lt x y → lt x z → y = z ∨ lt y z ∨ lt z y

/-- no event has two incomparable events below it -/
def NoΛ : Prop := ∀ x y z, lt y x → lt z x → y = z ∨ lt y z ∨ lt z y

/-- comparability is transitive: the order is a ∥-product of chains -/
def CompTrans : Prop :=
  ∀ x y z, (x = y ∨ lt x y ∨ lt y x) → (y = z ∨ lt y z ∨ lt z y) → (x = z ∨ lt x z ∨ lt z x)

variable {lt}

omit [Fintype α] [DecidableEq α] in
theorem noVΛ_iff_compTrans (hs : IsStrict lt) : NoV lt ∧ NoΛ lt ↔ CompTrans lt := by
  constructor
  · rintro ⟨hV, hΛ⟩ x y z h1 h2
    rcases h1 with rfl | h1 | h1 <;> rcases h2 with rfl | h2 | h2
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl ‹_›) | exact Or.inr (Or.inr ‹_›)
      | exact Or.inr (Or.inl (hs.2 _ _ _ h1 h2)) | exact Or.inr (Or.inr (hs.2 _ _ _ h2 h1))
      | exact hΛ y x z h1 h2 | exact hV y x z h1 h2
  · intro h
    refine ⟨fun x y z h1 h2 => h y x z (Or.inr (Or.inr h1)) (Or.inr (Or.inl h2)),
      fun x y z h1 h2 => h y x z (Or.inr (Or.inl h1)) (Or.inr (Or.inr h2))⟩

omit [Fintype α] [DecidableEq α] in
/-- **(⇐)** in a ∥-product of chains every class of every grouping is a module -/
theorem module_of_noV (hs : IsStrict lt) (hV : NoV lt) (hΛ : NoΛ lt) (g : Grouping lt) (x : α) :
    IsModule lt (g.r x) := by
  intro z hz
  have convex : ∀ k1 k2, g.r x k1 → g.r x k2 → lt k1 z → lt z k2 → False := by
    intro k1 k2 h1 h2 a b
    have hz1 : ¬ g.r k1 z := fun h => hz (g.equiv.trans h1 h)
    have hz2 : ¬ g.r z k2 := fun h => hz (g.equiv.trans h2 (g.equiv.symm h))
    have e1 := g.rank_lt _ _ a hz1
    have e2 := g.rank_lt _ _ b hz2
    have e3 : g.rank k1 = g.rank k2 := g.rank_eq _ _ (g.equiv.trans (g.equiv.symm h1) h2)
    omega
  have step : ∀ k1 k2, g.r x k1 → g.r x k2 → lt k1 k2 →
      (lt z k1 ↔ lt z k2) ∧ (lt k1 z ↔ lt k2 z) := by
    intro k1 k2 h1 h2 h12
    refine ⟨⟨fun h => hs.2 _ _ _ h h12, fun h => ?_⟩, ⟨fun h => ?_, fun h => hs.2 _ _ _ h12 h⟩⟩
    · rcases hΛ k2 k1 z h12 h with e | e | e
      · exact absurd (e ▸ h1) hz
      · exact (convex k1 k2 h1 h2 e h).elim
      · exact e
    · rcases hV k1 k2 z h12 h with e | e | e
      · exact absurd (e ▸ h2) hz
      · exact e
      · exact (convex k1 k2 h1 h2 h e).elim
  have path : ∀ y, Relation.ReflTransGen (fun u v => g.r x u ∧ g.r x v ∧ (lt u v ∨ lt v u)) x y →
      (lt z y ↔ lt z x) ∧ (lt y z ↔ lt x z) := by
    intro y hy
    induction hy with
    | refl => exact ⟨Iff.rfl, Iff.rfl⟩
    | tail _ h ih =>
      obtain ⟨hb, hc, hbc⟩ := h
      rcases hbc with e | e
      · have s := step _ _ hb hc e; exact ⟨s.1.symm.trans ih.1, s.2.symm.trans ih.2⟩
      · have s := step _ _ hc hb e; exact ⟨s.1.trans ih.1, s.2.trans ih.2⟩
  have all : ∀ k, g.r x k → (lt z k ↔ lt z x) ∧ (lt k z ↔ lt x z) := fun k hk => path k (g.conn x k hk)
  by_cases a : lt z x
  · exact Or.inl fun k hk => (all k hk).1.2 a
  · by_cases b : lt x z
    · exact Or.inr (Or.inl fun k hk => (all k hk).2.2 b)
    · exact Or.inr (Or.inr fun k hk => ⟨fun h => a ((all k hk).1.1 h), fun h => b ((all k hk).2.1 h)⟩)

/-- below `y`, a cover of `x` -/
theorem exists_cover (hs : IsStrict lt) {x y : α} (h : lt x y) :
    ∃ y', lt x y' ∧ (y' = y ∨ lt y' y) ∧ ∀ w, lt x w → ¬ lt w y' := by
  classical
  let S := Finset.univ.filter fun w => lt x w ∧ (w = y ∨ lt w y)
  have hS : S.Nonempty := ⟨y, by simp [S, h]⟩
  obtain ⟨y', hy', hmin⟩ := S.exists_min_image (fun w => (Finset.univ.filter fun v => lt v w).card) hS
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy'
  refine ⟨y', hy'.1, hy'.2, fun w hw hwy => ?_⟩
  have hwS : w ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hw, Or.inr ?_⟩
    rcases hy'.2 with e | e
    · exact e ▸ hwy
    · exact hs.2 _ _ _ hwy e
  have := hmin w hwS
  have hsub : (Finset.univ.filter fun v => lt v w) ⊂ (Finset.univ.filter fun v => lt v y') := by
    refine Finset.ssubset_iff_of_subset (fun v hv => ?_) |>.2 ⟨w, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hs.2 _ _ _ hv hwy
    · simpa using hwy
    · simp [hs.1 w]
  exact absurd (Finset.card_lt_card hsub) (not_lt.2 this)

/-- from a V, a V whose left arm is a cover -/
theorem exists_coverV (hs : IsStrict lt) :
    ∀ n x y z, (Finset.univ.filter fun w => lt x w).card = n → lt x y → lt x z → y ≠ z →
      ¬ lt y z → ¬ lt z y →
      ∃ x' y' z', lt x' y' ∧ (∀ w, lt x' w → ¬ lt w y') ∧ lt x' z' ∧ y' ≠ z' ∧ ¬ lt y' z' ∧ ¬ lt z' y' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z hn hxy hxz hyz nyz nzy
  obtain ⟨y', hxy', hy'y, hcov⟩ := exists_cover hs hxy
  by_cases e : y' = z
  · subst e; rcases hy'y with e | e
    · exact absurd e.symm hyz
    · exact absurd e nzy
  by_cases a : lt z y'
  · exact absurd a (hcov z hxz)
  by_cases b : lt y' z
  · have hy'y' : lt y' y := by
      rcases hy'y with e | e
      · exact absurd (e ▸ b) nyz
      · exact e
    refine ih _ ?_ y' y z rfl hy'y' b hyz nyz nzy
    rw [← hn]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun v hv => ?_) |>.2 ⟨y', ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hs.2 _ _ _ hxy' hv
    · simpa using hxy'
    · simp [hs.1 y']
  · exact ⟨x, y', z, hxy', hcov, hxz, e, b, a⟩

/-- **(⇒, V case)** a V gives a grouping with a class that is not a module -/
theorem exists_nonModule (hs : IsStrict lt) (hV : ¬ NoV lt) :
    ∃ (g : Grouping lt) (x : α), ¬ IsModule lt (g.r x) := by
  classical
  simp only [NoV, not_forall, not_or] at hV
  obtain ⟨x0, y0, z0, h1, h2, h3, h4, h5⟩ := hV
  obtain ⟨x, y, z, hxy, hcov, hxz, hyz, nyz, nzy⟩ := exists_coverV hs _ x0 y0 z0 rfl h1 h2 h3 h4 h5
  let K : α → Prop := fun w => w = x ∨ w = y
  let prec : α → α → Prop := fun u v =>
    (¬ K u ∧ ¬ K v ∧ (lt u v ∨ (lt u y ∧ lt x v))) ∨ (K u ∧ ¬ K v ∧ lt x v) ∨ (¬ K u ∧ K v ∧ lt u y)
  have irr : ∀ u, ¬ prec u u := by
    rintro u (⟨-, -, e | ⟨e1, e2⟩⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩)
    · exact absurd e (by simp [hs.1 u])
    · exact hcov u e2 e1
    · exact b a
    · exact a b
  have trans : ∀ u v w, prec u v → prec v w → prec u w := by
    intro u v w huv hvw
    by_cases kv : K v
    · rcases huv with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨ku, -, uy⟩
      · exact (h kv).elim
      · exact (h kv).elim
      rcases hvw with ⟨h, -, -⟩ | ⟨-, kw, xw⟩ | ⟨h, -, -⟩
      · exact (h kv).elim
      · exact Or.inl ⟨ku, kw, Or.inr ⟨uy, xw⟩⟩
      · exact (h kv).elim
    · rcases huv with ⟨ku, -, uv⟩ | ⟨ku, -, xv⟩ | ⟨-, h, -⟩
      · rcases hvw with ⟨-, kw, vw⟩ | ⟨h, -, -⟩ | ⟨-, kw, vy⟩
        · refine Or.inl ⟨ku, kw, ?_⟩
          rcases uv with uv | ⟨uy, xv⟩ <;> rcases vw with vw | ⟨vy, xw⟩
          · exact Or.inl (hs.2 _ _ _ uv vw)
          · exact Or.inr ⟨hs.2 _ _ _ uv vy, xw⟩
          · exact Or.inr ⟨uy, hs.2 _ _ _ xv vw⟩
          · exact Or.inr ⟨uy, xw⟩
        · exact (kv h).elim
        · refine Or.inr (Or.inr ⟨ku, kw, ?_⟩)
          rcases uv with uv | ⟨uy, -⟩
          · exact hs.2 _ _ _ uv vy
          · exact uy
      · rcases hvw with ⟨-, kw, vw | ⟨-, xw⟩⟩ | ⟨h, -, -⟩ | ⟨-, -, vy⟩
        · exact Or.inr (Or.inl ⟨ku, kw, hs.2 _ _ _ xv vw⟩)
        · exact Or.inr (Or.inl ⟨ku, kw, xw⟩)
        · exact (kv h).elim
        · exact (hcov v xv vy).elim
      · exact (kv h).elim
  have hxy' : x ≠ y := fun e => by simp [e, hs.1] at hxy
  let g : Grouping lt :=
    { r := fun u v => u = v ∨ (K u ∧ K v)
      equiv := ⟨fun _ => Or.inl rfl, fun h => h.elim (fun e => Or.inl e.symm) fun h => Or.inr ⟨h.2, h.1⟩,
        fun h1 h2 => by
          rcases h1 with rfl | ⟨a, b⟩ <;> rcases h2 with rfl | ⟨c, d⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨c, d⟩
          · exact Or.inr ⟨a, b⟩
          · exact Or.inr ⟨a, d⟩⟩
      conn := fun u v h => by
        rcases h with rfl | ⟨a, b⟩
        · exact Relation.ReflTransGen.refl
        by_cases e : u = v
        · subst e; exact Relation.ReflTransGen.refl
        refine Relation.ReflTransGen.single ⟨Or.inl rfl, Or.inr ⟨a, b⟩, ?_⟩
        rcases a with rfl | rfl <;> rcases b with rfl | rfl
        · exact (e rfl).elim
        · exact Or.inl hxy
        · exact Or.inr hxy
        · exact (e rfl).elim
      rank := fun w => (Finset.univ.filter fun v => prec v w).card
      rank_eq := fun u v h => by
        rcases h with rfl | ⟨a, b⟩
        · rfl
        congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, prec]
        constructor <;> rintro (⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨p, -, q⟩)
        all_goals first | exact (h ‹_›).elim | exact Or.inr (Or.inr ⟨p, ‹_›, q⟩)
      rank_lt := fun u v huv hr => by
        have p : prec u v := by
          by_cases ku : K u <;> by_cases kv : K v
          · exact (hr (Or.inr ⟨ku, kv⟩)).elim
          · refine Or.inr (Or.inl ⟨ku, kv, ?_⟩)
            rcases ku with rfl | rfl
            · exact huv
            · exact hs.2 _ _ _ hxy huv
          · refine Or.inr (Or.inr ⟨ku, kv, ?_⟩)
            rcases kv with rfl | rfl
            · exact hs.2 _ _ _ huv hxy
            · exact huv
          · exact Or.inl ⟨ku, kv, Or.inl huv⟩
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun w hw => ?_) |>.2 ⟨u, ?_, ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact trans _ _ _ hw p
        · simpa using p
        · simpa using irr u }
  refine ⟨g, x, fun hm => ?_⟩
  have hzK : ¬ g.r x z := by
    rintro (e | ⟨-, e | e⟩)
    · subst e; simp [hs.1] at hxz
    · subst e; simp [hs.1] at hxz
    · exact hyz e.symm
  rcases hm z hzK with h | h | h
  · exact absurd (hs.2 _ _ _ hxz (h x (Or.inl rfl))) (by simp [hs.1])
  · exact nyz (h y (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))
  · exact (h x (Or.inl rfl)).2 hxz

/-! ### Duality: the Λ case is the V case of the opposite order -/

omit [Fintype α] [DecidableEq α] in
theorem isStrict_flip (hs : IsStrict lt) : IsStrict fun a b => lt b a :=
  ⟨hs.1, fun _ _ _ h1 h2 => hs.2 _ _ _ h2 h1⟩

/-- a grouping of the opposite order is a grouping of the order -/
def Grouping.unflip (g : Grouping fun a b => lt b a) : Grouping lt where
  r := g.r
  equiv := g.equiv
  conn := fun x y h => (g.conn x y h).mono fun _ _ ⟨a, b, c⟩ => ⟨a, b, c.symm⟩
  rank := fun x => (Finset.univ.sup g.rank) - g.rank x
  rank_eq := fun x y h => by simp only [g.rank_eq x y h]
  rank_lt := fun x y h hr => by
    have := g.rank_lt y x h (fun h' => hr (g.equiv.symm h'))
    have hx := Finset.le_sup (f := g.rank) (Finset.mem_univ x)
    omega

omit [Fintype α] [DecidableEq α] in
theorem isModule_flip (K : α → Prop) : IsModule (fun a b => lt b a) K → IsModule lt K := by
  intro h z hz
  rcases h z hz with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr fun k hk => ⟨(h k hk).2, (h k hk).1⟩)

/-- **(D)** every grouping has all its classes modules iff the order is a ∥-product of chains -/
theorem allModular_iff (hs : IsStrict lt) :
    (∀ g : Grouping lt, ∀ x, IsModule lt (g.r x)) ↔ CompTrans lt := by
  rw [← noVΛ_iff_compTrans hs]
  constructor
  · intro h
    by_contra hn
    rcases not_and_or.1 hn with hV | hΛ
    · obtain ⟨g, x, hx⟩ := exists_nonModule hs hV
      exact hx (h g x)
    · have hV' : ¬ NoV fun a b => lt b a := fun h' => hΛ fun x y z h1 h2 => (h' x y z h1 h2).imp id Or.symm
      obtain ⟨g, x, hx⟩ := exists_nonModule (isStrict_flip hs) hV'
      refine hx fun z hz => ?_
      rcases h g.unflip x z hz with a | a | a
      · exact Or.inr (Or.inl a)
      · exact Or.inl a
      · exact Or.inr (Or.inr fun k hk => ⟨(a k hk).2, (a k hk).1⟩)
  · rintro ⟨hV, hΛ⟩ g x
    exact module_of_noV hs hV hΛ g x

end Hopfkin.Dissect
