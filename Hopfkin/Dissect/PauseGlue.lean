/-
Counted start/finish observation, part 1: orders caught mid-run, tests, and gluing tests at a pause.

* `MO Λ`: a finite set of labelled tasks with a relation and two marks. `l x ≠ 0` says that `x` had
  already started when observation began, `r x ≠ 0` that it is still active when observation ends.
  The value of a mark is a colour; 0 is "no mark". `Good`: a strict order with left marks only on
  minimal and right marks only on maximal tasks.
* `E K P`: the number of bijections from `P` to `K` preserving order, labels and marks. For `K` an
  interval order this counts the runs of `P` observed as `K`.
* `conv K L`: observe `K`, pause, observe `L`. Tasks of `K` with right colour 1 are active across the
  pause and finish unobserved later; tasks of `L` with left colour 1 started before `K`. Other colours
  shift down by one. `conv_good`, `conv_interval`: the result is again a marked interval order.
* `E_conv`: the runs of `P` observed as `conv K L` are counted by the pauses of `P`: a split of `P`
  into two parts, with a choice of tasks active across it.
-/
import Hopfkin.Dissect.LadderBasis
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

open Classical

namespace Hopfkin.Dissect.Free

/-- labelled tasks with a relation and left and right marks -/
structure MO (Λ : Type) where
  α : Type
  fin : Fintype α
  lt : α → α → Prop
  lab : α → Λ
  l : α → ℕ
  r : α → ℕ

variable {Λ : Type}

instance (P : MO Λ) : Fintype P.α := P.fin

/-- strict order, marks only at the ends -/
structure Good (P : MO Λ) : Prop where
  spo : IsSPO P.lt
  ends : ∀ x y, P.lt x y → P.r x = 0 ∧ P.l y = 0

/-- `φ` preserves order, labels and marks -/
structure Emb (K P : MO Λ) (φ : P.α ≃ K.α) : Prop where
  lt : ∀ x y, P.lt x y → K.lt (φ x) (φ y)
  lab : ∀ x, K.lab (φ x) = P.lab x
  l : ∀ x, K.l (φ x) = P.l x
  r : ∀ x, K.r (φ x) = P.r x

/-- counted observation of `P` by `K` -/
noncomputable def E (K P : MO Λ) : ℕ := Fintype.card {φ : P.α ≃ K.α // Emb K P φ}

/-- isomorphism of marked labelled orders -/
def Iso (P Q : MO Λ) : Prop := ∃ e : P.α ≃ Q.α, (∀ x y, P.lt x y ↔ Q.lt (e x) (e y)) ∧
  (∀ x, Q.lab (e x) = P.lab x) ∧ (∀ x, Q.l (e x) = P.l x) ∧ ∀ x, Q.r (e x) = P.r x

theorem Iso.refl (P : MO Λ) : Iso P P := ⟨Equiv.refl _, by simp⟩

theorem Iso.symm {P Q : MO Λ} : Iso P Q → Iso Q P := by
  rintro ⟨e, h, a, b, c⟩
  exact ⟨e.symm, fun x y => by simpa using (h (e.symm x) (e.symm y)).symm,
    fun x => by simpa using (a (e.symm x)).symm, fun x => by simpa using (b (e.symm x)).symm,
    fun x => by simpa using (c (e.symm x)).symm⟩

theorem Iso.trans {P Q R : MO Λ} : Iso P Q → Iso Q R → Iso P R := by
  rintro ⟨e, h, a, b, c⟩ ⟨e', h', a', b', c'⟩
  exact ⟨e.trans e', fun x y => (h x y).trans (h' _ _), fun x => (a' _).trans (a x),
    fun x => (b' _).trans (b x), fun x => (c' _).trans (c x)⟩

theorem Iso.card {P Q : MO Λ} : Iso P Q → Fintype.card P.α = Fintype.card Q.α :=
  fun ⟨e, _⟩ => Fintype.card_congr e

/-! ### Splits -/

/-- the mark `m`, shifted up by one; an unmarked task gets colour 1 if `b` -/
def frs (m : ℕ) (b : Bool) : ℕ := if m = 0 then (if b then 1 else 0) else m + 1

theorem frs_pred (m : ℕ) (b : Bool) : frs m b - 1 = m := by
  unfold frs; split <;> [(split <;> omega); omega]

theorem frs_of_pred (k : ℕ) : frs (k - 1) (decide (k = 1)) = k := by
  unfold frs
  by_cases h : k = 1
  · simp [h]
  · by_cases h0 : k = 0
    · simp [h0]
    · have : k - 1 ≠ 0 := by omega
      simp only [this, if_false]; omega

/-- a split: `(s x).1` puts `x` before the pause, `(s x).2` makes it active across the pause -/
abbrev Split (P : MO Λ) := P.α → Bool × Bool

/-- the part before the pause -/
noncomputable def left (P : MO Λ) (s : Split P) : MO Λ where
  α := {x // (s x).1 = true}
  fin := inferInstance
  lt x y := P.lt x y
  lab x := P.lab x
  l x := P.l x
  r x := frs (P.r x) (s x).2

/-- the part after the pause -/
noncomputable def right (P : MO Λ) (s : Split P) : MO Λ where
  α := {x // ¬ (s x).1 = true}
  fin := inferInstance
  lt x y := P.lt x y
  lab x := P.lab x
  l x := frs (P.l x) (s x).2
  r x := P.r x

/-- admissible splits: the first part is closed downwards, active tasks are not related across the
pause, and only unmarked tasks receive the new mark -/
structure Adm (P : MO Λ) (s : Split P) : Prop where
  down : ∀ x y, (s x).1 = true → ¬ (s y).1 = true → ¬ P.lt y x
  cross : ∀ x y, (s x).1 = true → ¬ (s y).1 = true → P.lt x y →
    frs (P.r x) (s x).2 = 0 ∧ frs (P.l y) (s y).2 = 0
  markR : ∀ x, (s x).1 = true → (s x).2 = true → P.r x = 0
  markL : ∀ x, ¬ (s x).1 = true → (s x).2 = true → P.l x = 0

/-! ### Gluing tests -/

/-- the relation of `conv` -/
def convLt (K L : MO Λ) : K.α ⊕ L.α → K.α ⊕ L.α → Prop
  | .inl x, .inl y => K.lt x y
  | .inr x, .inr y => L.lt x y
  | .inl x, .inr y => K.r x = 0 ∧ L.l y = 0
  | .inr _, .inl _ => False

/-- observe `K`, pause, observe `L` -/
def conv (K L : MO Λ) : MO Λ where
  α := K.α ⊕ L.α
  fin := inferInstance
  lt := convLt K L
  lab := Sum.elim K.lab L.lab
  l := Sum.elim K.l fun y => L.l y - 1
  r := Sum.elim (fun x => K.r x - 1) L.r

theorem conv_good {K L : MO Λ} (hK : Good K) (hL : Good L) : Good (conv K L) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (x | x) h
    · exact hK.spo.irrefl _ h
    · exact hL.spo.irrefl _ h
  · rintro (x | x) (y | y) (z | z) h h'
    · exact hK.spo.trans _ _ _ h h'
    · exact ⟨(hK.ends _ _ h).1, h'.2⟩
    · exact h'.elim
    · exact ⟨h.1, (hL.ends _ _ h').2⟩
    · exact h.elim
    · exact h.elim
    · exact h'.elim
    · exact hL.spo.trans _ _ _ h h'
  · rintro (x | x) (y | y) h
    · have := hK.ends _ _ h; exact ⟨by simp [conv, this.1], by simp [conv, this.2]⟩
    · have h : K.r x = 0 ∧ L.l y = 0 := h
      exact ⟨by simp [conv, h.1], by simp [conv, h.2]⟩
    · exact h.elim
    · have := hL.ends _ _ h; exact ⟨by simp [conv, this.1], by simp [conv, this.2]⟩

theorem conv_interval {K L : MO Λ} (hK : Good K) (hL : Good L) (iK : IsInterval K.lt)
    (iL : IsInterval L.lt) : IsInterval (conv K L).lt := by
  rintro (a | a) (b | b) (c | c) (d | d) h h' <;> first | exact h.elim | exact h'.elim | skip
  · exact iK _ _ _ _ h h'
  · exact .inl ⟨(hK.ends _ _ h).1, h'.2⟩
  · exact .inl ⟨(hK.ends _ _ h).1, (hL.ends _ _ h').2⟩
  · exact .inr ⟨(hK.ends _ _ h').1, h.2⟩
  · exact .inl ⟨h.1, h'.2⟩
  · exact .inl ⟨h.1, (hL.ends _ _ h').2⟩
  · exact .inr ⟨(hK.ends _ _ h').1, (hL.ends _ _ h).2⟩
  · exact .inr ⟨h'.1, (hL.ends _ _ h).2⟩
  · exact iL _ _ _ _ h h'

/-! ### Gluing bijections -/

section Glue
variable {α κ₁ κ₂ : Type} (p : α → Prop)

/-- a bijection from bijections of the two parts -/
noncomputable def glue (f : {x // p x} ≃ κ₁) (g : {x // ¬ p x} ≃ κ₂) : α ≃ κ₁ ⊕ κ₂ :=
  (Equiv.sumCompl p).symm.trans (f.sumCongr g)

theorem glue_pos (f : {x // p x} ≃ κ₁) (g : {x // ¬ p x} ≃ κ₂) {x} (h : p x) :
    glue p f g x = .inl (f ⟨x, h⟩) := by
  simp [glue, Equiv.sumCompl_symm_apply_of_pos h]

theorem glue_neg (f : {x // p x} ≃ κ₁) (g : {x // ¬ p x} ≃ κ₂) {x} (h : ¬ p x) :
    glue p f g x = .inr (g ⟨x, h⟩) := by
  simp [glue, Equiv.sumCompl_symm_apply_of_neg h]

theorem exists_glue (φ : α ≃ κ₁ ⊕ κ₂) (hp : ∀ x, p x ↔ ∃ k, φ x = .inl k) :
    ∃ f g, glue p f g = φ := by
  have hn : ∀ x, ¬ p x → ∃ k, φ x = .inr k := fun x hx => by
    rcases h : φ x with k | k
    · exact (hx ((hp x).2 ⟨k, h⟩)).elim
    · exact ⟨k, rfl⟩
  choose f hf using fun x : {x // p x} => (hp x).1 x.2
  choose g hg using fun x : {x // ¬ p x} => hn x x.2
  have bf : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (φ.injective ?_), fun k => ?_⟩
    · rw [hf x, hf y, h]
    · have hk : p (φ.symm (.inl k)) := (hp _).2 ⟨k, by simp⟩
      exact ⟨⟨_, hk⟩, Sum.inl_injective ((hf ⟨_, hk⟩).symm.trans (by simp))⟩
  have bg : Function.Bijective g := by
    refine ⟨fun x y h => Subtype.ext (φ.injective ?_), fun k => ?_⟩
    · rw [hg x, hg y, h]
    · have hk : ¬ p (φ.symm (.inr k)) := fun h => by
        obtain ⟨j, hj⟩ := (hp _).1 h
        simp at hj
      exact ⟨⟨_, hk⟩, Sum.inr_injective ((hg ⟨_, hk⟩).symm.trans (by simp))⟩
  refine ⟨.ofBijective f bf, .ofBijective g bg, Equiv.ext fun x => ?_⟩
  by_cases h : p x
  · rw [glue_pos _ _ _ h]; exact (hf ⟨x, h⟩).symm
  · rw [glue_neg _ _ _ h]; exact (hg ⟨x, h⟩).symm

end Glue

/-! ### The counting identity -/

/-- the split read off a bijection to a glued test -/
noncomputable def splitOf {K L P : MO Λ} (φ : P.α ≃ K.α ⊕ L.α) : Split P := fun x =>
  Sum.elim (fun k => (true, decide (K.r k = 1))) (fun k => (false, decide (L.l k = 1))) (φ x)

theorem emb_glue {K L P : MO Λ} {s : Split P} (hs : Adm P s)
    {f : (left P s).α ≃ K.α} {g : (right P s).α ≃ L.α} (hf : Emb K (left P s) f)
    (hg : Emb L (right P s) g) :
    Emb (conv K L) P (glue (fun x => (s x).1 = true) f g) ∧
      splitOf (P := P) (glue (fun x => (s x).1 = true) f g) = s := by
  have pos := fun {x} (h : (s x).1 = true) => glue_pos (fun x => (s x).1 = true) f g h
  have neg := fun {x} (h : ¬ (s x).1 = true) => glue_neg (fun x => (s x).1 = true) f g h
  refine ⟨⟨fun x y hxy => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩, funext fun x => ?_⟩
  · show convLt K L (glue (fun x => (s x).1 = true) f g x) (glue (fun x => (s x).1 = true) f g y)
    by_cases hx : (s x).1 = true <;> by_cases hy : (s y).1 = true
    · rw [pos hx, pos hy]; exact hf.lt ⟨x, hx⟩ ⟨y, hy⟩ hxy
    · rw [pos hx, neg hy]
      have := hs.cross x y hx hy hxy
      exact ⟨(hf.r ⟨x, hx⟩).trans this.1, (hg.l ⟨y, hy⟩).trans this.2⟩
    · exact (hs.down y x hy hx hxy).elim
    · rw [neg hx, neg hy]; exact hg.lt ⟨x, hx⟩ ⟨y, hy⟩ hxy
  · show Sum.elim K.lab L.lab (glue (fun x => (s x).1 = true) f g x) = _
    by_cases hx : (s x).1 = true
    · rw [pos hx]; exact hf.lab ⟨x, hx⟩
    · rw [neg hx]; exact hg.lab ⟨x, hx⟩
  · show Sum.elim K.l (fun y => L.l y - 1) (glue (fun x => (s x).1 = true) f g x) = _
    by_cases hx : (s x).1 = true
    · rw [pos hx]; exact hf.l ⟨x, hx⟩
    · rw [neg hx]; exact (congrArg (· - 1) (hg.l ⟨x, hx⟩)).trans (frs_pred _ _)
  · show Sum.elim (fun x => K.r x - 1) L.r (glue (fun x => (s x).1 = true) f g x) = _
    by_cases hx : (s x).1 = true
    · rw [pos hx]; exact (congrArg (· - 1) (hf.r ⟨x, hx⟩)).trans (frs_pred _ _)
    · rw [neg hx]; exact hg.r ⟨x, hx⟩
  · by_cases hx : (s x).1 = true
    · simp only [splitOf, pos hx, Sum.elim_inl]
      refine Prod.ext hx.symm ((congrArg (fun k => decide (k = 1)) (hf.r ⟨x, hx⟩)).trans ?_)
      show decide (frs (P.r x) (s x).2 = 1) = (s x).2
      cases hb : (s x).2
      · by_cases h0 : P.r x = 0 <;> simp [frs, h0]
      · simp [frs, hs.markR x hx hb]
    · simp only [splitOf, neg hx, Sum.elim_inr]
      refine Prod.ext (by simpa using hx) ((congrArg (fun k => decide (k = 1)) (hg.l ⟨x, hx⟩)).trans ?_)
      show decide (frs (P.l x) (s x).2 = 1) = (s x).2
      cases hb : (s x).2
      · by_cases h0 : P.l x = 0 <;> simp [frs, h0]
      · simp [frs, hs.markL x hx hb]

theorem exists_emb {K L P : MO Λ} (φ : P.α ≃ K.α ⊕ L.α) (h : Emb (conv K L) P φ) :
    Adm P (splitOf φ) ∧ ∃ (f : (left P (splitOf φ)).α ≃ K.α) (g : (right P (splitOf φ)).α ≃ L.α),
      Emb K (left P (splitOf φ)) f ∧ Emb L (right P (splitOf φ)) g ∧
      glue (fun x => (splitOf φ x).1 = true) f g = φ := by
  have hlt : ∀ x y, P.lt x y → convLt K L (φ x) (φ y) := h.lt
  have hlab : ∀ x, Sum.elim K.lab L.lab (φ x) = P.lab x := h.lab
  have hL : ∀ x, Sum.elim K.l (fun y => L.l y - 1) (φ x) = P.l x := h.l
  have hR : ∀ x, Sum.elim (fun x => K.r x - 1) L.r (φ x) = P.r x := h.r
  have hp : ∀ x, (splitOf φ x).1 = true ↔ ∃ k, φ x = .inl k := fun x => by
    unfold splitOf; rcases φ x with k | k <;> simp
  have hr : ∀ x k, φ x = .inl k → frs (P.r x) (splitOf φ x).2 = K.r k := fun x k hk => by
    have : P.r x = K.r k - 1 := by rw [← hR x, hk]; rfl
    rw [this, show (splitOf φ x).2 = decide (K.r k = 1) by simp [splitOf, hk]]
    exact frs_of_pred _
  have hl : ∀ x k, φ x = .inr k → frs (P.l x) (splitOf φ x).2 = L.l k := fun x k hk => by
    have : P.l x = L.l k - 1 := by rw [← hL x, hk]; rfl
    rw [this, show (splitOf φ x).2 = decide (L.l k = 1) by simp [splitOf, hk]]
    exact frs_of_pred _
  have hn : ∀ x, ¬ (splitOf φ x).1 = true → ∃ k, φ x = .inr k := fun x hx => by
    rcases hk : φ x with k | k
    · exact (hx ((hp x).2 ⟨k, hk⟩)).elim
    · exact ⟨k, rfl⟩
  refine ⟨⟨fun x y hx hy hyx => ?_, fun x y hx hy hxy => ?_, fun x hx hb => ?_, fun x hx hb => ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := (hp x).1 hx
    obtain ⟨j, hj⟩ := hn y hy
    have := hlt _ _ hyx
    rw [hk, hj] at this; exact this
  · obtain ⟨k, hk⟩ := (hp x).1 hx
    obtain ⟨j, hj⟩ := hn y hy
    have := hlt _ _ hxy
    rw [hk, hj] at this
    exact ⟨(hr x k hk).trans this.1, (hl y j hj).trans this.2⟩
  · obtain ⟨k, hk⟩ := (hp x).1 hx
    have h1 : K.r k = 1 := by simpa [splitOf, hk] using hb
    rw [← hR x, hk]; show K.r k - 1 = 0; omega
  · obtain ⟨k, hk⟩ := hn x hx
    have h1 : L.l k = 1 := by simpa [splitOf, hk] using hb
    rw [← hL x, hk]; show L.l k - 1 = 0; omega
  · obtain ⟨f, g, hfg⟩ := exists_glue (fun x => (splitOf φ x).1 = true) φ hp
    have pos : ∀ x : {x // (splitOf φ x).1 = true}, φ x = .inl (f x) := fun x => by
      have := glue_pos _ f g x.2
      rwa [hfg] at this
    have neg : ∀ x : {x // ¬ (splitOf φ x).1 = true}, φ x = .inr (g x) := fun x => by
      have := glue_neg _ f g x.2
      rwa [hfg] at this
    refine ⟨f, g, ⟨fun x y hxy => ?_, fun x => ?_, fun x => ?_, fun x => (hr _ _ (pos x)).symm⟩,
      ⟨fun x y hxy => ?_, fun x => ?_, fun x => (hl _ _ (neg x)).symm, fun x => ?_⟩, hfg⟩
    · have := hlt _ _ hxy; rw [pos x, pos y] at this; exact this
    · have := hlab x.1; rw [pos x] at this; exact this
    · have := hL x.1; rw [pos x] at this; exact this
    · have := hlt _ _ hxy; rw [neg x, neg y] at this; exact this
    · have := hlab x.1; rw [neg x] at this; exact this
    · have := hR x.1; rw [neg x] at this; exact this

/-- **Runs observed as a glued test are counted by pauses.** -/
theorem E_conv (K L P : MO Λ) : E (conv K L) P =
    ∑ s : Split P, if Adm P s then E K (left P s) * E L (right P s) else 0 := by
  let T := Σ s : {s : Split P // Adm P s},
    {f : (left P s).α ≃ K.α // Emb K (left P s) f} × {g : (right P s).α ≃ L.α // Emb L (right P s) g}
  let F : T → {φ : P.α ≃ (conv K L).α // Emb (conv K L) P φ} := fun t =>
    ⟨glue (fun x => (t.1.1 x).1 = true) t.2.1.1 t.2.2.1, (emb_glue t.1.2 t.2.1.2 t.2.2.2).1⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨⟨s, hs⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩ ⟨⟨s', hs'⟩, ⟨f', hf'⟩, ⟨g', hg'⟩⟩ h
      have h : glue (fun x => (s x).1 = true) f g = glue (fun x => (s' x).1 = true) f' g' :=
        congrArg Subtype.val h
      have e : s = s' := by
        rw [← (emb_glue hs hf hg).2, ← (emb_glue hs' hf' hg').2]; exact congrArg splitOf h
      subst e
      have e1 : f = f' := Equiv.ext fun x => by
        have := congrArg (fun φ => φ x.1) h
        dsimp only at this
        rw [glue_pos _ f g x.2, glue_pos _ f' g' x.2] at this
        exact Sum.inl_injective this
      have e2 : g = g' := Equiv.ext fun x => by
        have := congrArg (fun φ => φ x.1) h
        dsimp only at this
        rw [glue_neg _ f g x.2, glue_neg _ f' g' x.2] at this
        exact Sum.inr_injective this
      subst e1; subst e2; rfl
    · rintro ⟨φ, h⟩
      obtain ⟨hs, f, g, hf, hg, e⟩ := exists_emb φ h
      exact ⟨⟨⟨splitOf φ, hs⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩, Subtype.ext e⟩
  rw [E, ← Fintype.card_of_bijective hF, Fintype.card_sigma, ← Finset.sum_filter,
    ← Finset.sum_subtype_eq_sum_filter]
  simp only [Fintype.card_prod]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

end Hopfkin.Dissect.Free
