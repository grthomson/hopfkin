/- Prop. `extra` and eq. `positive`. Number the positions along a linear extension, so the chain
is `<` on `Fin n`. The ST-configurations of `lt` are those of the chain together with the cells
whose first unfinished position `i` precedes their last started position `j`. Such cells come in
fours: `i` pending or active, `j` active or done. Hence
`F_P ≅ F_C ⊔ (A ⊔ Z) × (Z ⊔ B) × W`, naturally in `A, Z, B`, and the counts satisfy
`f_P = f_C + (a + z)(z + b) w`. -/
import Hopfkin.Dissect.Cell
import Hopfkin.Dissect.Functor
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum

namespace Hopfkin.Dissect.Extra

variable {n : Nat}

/-- the chain on positions numbered along the linear extension -/
def chain (n : Nat) : Fin n → Fin n → Bool := fun x y => decide (x < y)

/-- the numbering is a linear extension of `lt` -/
def LinExt (lt : Fin n → Fin n → Bool) : Prop := ∀ x y, lt x y = true → x < y

variable {lt : Fin n → Fin n → Bool}

/-- every ST-configuration of the chain is one of `lt` -/
theorem chain_cell (hl : LinExt lt) {c : Fin n → Prog} (h : IsCell (chain n) c) :
    IsCell lt c :=
  fun x y hxy hy => h x y (by simp [chain, hl x y hxy]) hy

/-- `i` is the first unfinished position -/
def First (c : Fin n → Prog) (i : Fin n) : Prop := c i ≠ .done ∧ ∀ y, y < i → c y = .done

/-- `j` is the last started position -/
def Last (c : Fin n → Prog) (j : Fin n) : Prop := c j ≠ .pending ∧ ∀ y, j < y → c y = .pending

theorem First.le {c : Fin n → Prog} {i x : Fin n} (h : First c i) (hx : c x ≠ .done) : i ≤ x :=
  not_lt.mp fun lt => hx (h.2 x lt)

theorem Last.le {c : Fin n → Prog} {j x : Fin n} (h : Last c j) (hx : c x ≠ .pending) : x ≤ j :=
  not_lt.mp fun lt => hx (h.2 x lt)

theorem First.unique {c : Fin n → Prog} {i i' : Fin n} (h : First c i) (h' : First c i') :
    i = i' :=
  le_antisymm (h.le h'.1) (h'.le h.1)

theorem Last.unique {c : Fin n → Prog} {j j' : Fin n} (h : Last c j) (h' : Last c j') :
    j = j' :=
  le_antisymm (h'.le h.1) (h.le h'.1)

theorem exists_first {c : Fin n → Prog} (h : ∃ x, c x ≠ .done) : ∃ i, First c i := by
  classical
  obtain ⟨x, hx⟩ := h
  let s := Finset.univ.filter fun y => c y ≠ .done
  have hs : x ∈ s := by simp [s, hx]
  refine ⟨s.min' ⟨x, hs⟩, (Finset.mem_filter.mp (s.min'_mem _)).2, fun y hy => ?_⟩
  by_contra ne
  exact absurd (s.min'_le y (by simp [s, ne])) (not_le.mpr hy)

theorem exists_last {c : Fin n → Prog} (h : ∃ x, c x ≠ .pending) : ∃ j, Last c j := by
  classical
  obtain ⟨x, hx⟩ := h
  let s := Finset.univ.filter fun y => c y ≠ .pending
  have hs : x ∈ s := by simp [s, hx]
  refine ⟨s.max' ⟨x, hs⟩, (Finset.mem_filter.mp (s.max'_mem _)).2, fun y hy => ?_⟩
  by_contra ne
  exact absurd (s.le_max' y (by simp [s, ne])) (not_le.mpr hy)

/-- a cell outside the chain has an unfinished position before a started one -/
theorem not_chain {c : Fin n → Prog} (h : ¬ IsCell (chain n) c) :
    ∃ x y, x < y ∧ c x ≠ .done ∧ c y ≠ .pending := by
  unfold IsCell chain at h
  push_neg at h
  obtain ⟨x, y, hxy, hy, hx⟩ := h
  exact ⟨x, y, by simpa using hxy, hx, hy⟩

theorem not_chain_of {c : Fin n → Prog} {i j : Fin n} (hi : First c i) (hj : Last c j)
    (hij : i < j) : ¬ IsCell (chain n) c :=
  fun h => hi.1 (h i j (by simp [chain, hij]) hj.1)

/-- the two distinguished positions of a cell outside the chain -/
noncomputable def ij (c : Fin n → Prog) (h : ¬ IsCell (chain n) c) : Fin n × Fin n :=
  (Classical.choose (exists_first (let ⟨x, _, _, hx, _⟩ := not_chain h; ⟨x, hx⟩)),
   Classical.choose (exists_last (let ⟨_, y, _, _, hy⟩ := not_chain h; ⟨y, hy⟩)))

theorem ij_spec {c : Fin n → Prog} (h : ¬ IsCell (chain n) c) :
    (ij c h).1 < (ij c h).2 ∧ First c (ij c h).1 ∧ Last c (ij c h).2 := by
  have hi := Classical.choose_spec (exists_first (let ⟨x, _, _, hx, _⟩ := not_chain h; ⟨x, hx⟩))
  have hj := Classical.choose_spec (exists_last (let ⟨_, y, _, _, hy⟩ := not_chain h; ⟨y, hy⟩))
  obtain ⟨x, y, hxy, hx, hy⟩ := not_chain h
  exact ⟨lt_of_le_of_lt (hi.le hx) (lt_of_lt_of_le hxy (hj.le hy)), hi, hj⟩

theorem ij_eq {c : Fin n → Prog} (h : ¬ IsCell (chain n) c) {i j : Fin n} (hi : First c i)
    (hj : Last c j) : ij c h = (i, j) :=
  Prod.ext ((ij_spec h).2.1.unique hi) ((ij_spec h).2.2.unique hj)

/-! ### Grouping into fours -/

/-- the status of the first unfinished position: pending or active -/
def sL : Bool → Prog | false => .pending | true => .active

/-- the status of the last started position: active or done -/
def tL : Bool → Prog | false => .active | true => .done

/-- set the statuses of the two distinguished positions -/
def fill (c : Fin n → Prog) (i j : Fin n) (s t : Bool) : Fin n → Prog :=
  Function.update (Function.update c i (sL s)) j (tL t)

theorem fill_i {c : Fin n → Prog} {i j : Fin n} (hij : i ≠ j) (s t : Bool) :
    fill c i j s t i = sL s := by
  simp [fill, hij]

theorem fill_j (c : Fin n → Prog) (i j : Fin n) (s t : Bool) : fill c i j s t j = tL t := by
  simp [fill]

theorem fill_ne (c : Fin n → Prog) {i j x : Fin n} (hi : x ≠ i) (hj : x ≠ j) (s t : Bool) :
    fill c i j s t x = c x := by
  simp [fill, hi, hj]

theorem sL_ne (s : Bool) : sL s ≠ .done := by cases s <;> simp [sL]
theorem tL_ne (t : Bool) : tL t ≠ .pending := by cases t <;> simp [tL]

/-- **The paper's argument.** With `i` first unfinished and `j` last started, `i` can be pending
or active and `j` active or done independently: the result is still a cell of `lt`, with the
same distinguished positions. -/
theorem fill_cell (hl : LinExt lt) {c : Fin n → Prog} (hc : IsCell lt c) {i j : Fin n}
    (hi : First c i) (hj : Last c j) (hij : i < j) (s t : Bool) :
    IsCell lt (fill c i j s t) ∧ First (fill c i j s t) i ∧ Last (fill c i j s t) j := by
  have ne : i ≠ j := ne_of_lt hij
  -- no successor of `i` has started, every predecessor of `j` has finished
  have succ_i : ∀ y, lt i y = true → c y = .pending := fun y h => by
    by_contra hy; exact hi.1 (hc i y h hy)
  have pred_j : ∀ x, lt x j = true → c x = .done := fun x h => hc x j h hj.1
  refine ⟨fun x y hxy hy => ?_, ⟨by rw [fill_i ne]; exact sL_ne s, fun y hy => ?_⟩,
    ⟨by rw [fill_j]; exact tL_ne t, fun y hy => ?_⟩⟩
  · have xy := hl x y hxy
    by_cases yj : y = j
    · subst yj
      have xi : x ≠ i := fun e => by subst e; exact hj.1 (succ_i y hxy)
      rw [fill_ne c xi (ne_of_lt xy)]
      exact pred_j x hxy
    by_cases yi : y = i
    · subst yi
      have xj : x ≠ j := ne_of_lt (lt_trans xy hij)
      rw [fill_ne c (ne_of_lt xy) xj]
      exact hi.2 x xy
    rw [fill_ne c yi yj] at hy
    have xi : x ≠ i := fun e => by subst e; exact hy (succ_i y hxy)
    have xj : x ≠ j := fun e => by subst e; exact hy (hj.2 y xy)
    rw [fill_ne c xi xj]
    exact hc x y hxy hy
  · rw [fill_ne c (ne_of_lt hy) (ne_of_lt (lt_trans hy hij))]; exact hi.2 y hy
  · rw [fill_ne c (ne_of_gt (lt_trans hij hy)) (ne_of_gt hy)]; exact hj.2 y hy

/-- the index of `W_ℓ`: a cell with `i` pending and `j` done, `i < j` -/
abbrev WIdx (lt : Fin n → Fin n → Bool) : Type :=
  {q : (Fin n × Fin n) × Cell lt // q.1.1 < q.1.2 ∧ First q.2.1 q.1.1 ∧ Last q.2.1 q.1.2 ∧
    q.2.1 q.1.1 = .pending ∧ q.2.1 q.1.2 = .done}

/-- reset a cell outside the chain to its representative in `W_ℓ` -/
noncomputable def reset (hl : LinExt lt) (c : {c : Cell lt // ¬ IsCell (chain n) c.1}) :
    WIdx lt :=
  let p := ij c.1.1 c.2
  have sp := ij_spec c.2
  have f := fill_cell hl c.1.2 sp.2.1 sp.2.2 sp.1 false true
  ⟨(p, ⟨fill c.1.1 p.1 p.2 false true, f.1⟩),
    sp.1, f.2.1, f.2.2, fill_i (ne_of_lt sp.1) _ _, fill_j _ _ _ _ _⟩

/-- the cells outside the chain, grouped in fours -/
noncomputable def quad (hl : LinExt lt) :
    {c : Cell lt // ¬ IsCell (chain n) c.1} ≃ Bool × Bool × WIdx lt where
  toFun c := (decide (c.1.1 (ij c.1.1 c.2).1 = .active),
    decide (c.1.1 (ij c.1.1 c.2).2 = .done), reset hl c)
  invFun q :=
    have f := fill_cell hl q.2.2.1.2.2 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.1 q.1 q.2.1
    ⟨⟨fill q.2.2.1.2.1 q.2.2.1.1.1 q.2.2.1.1.2 q.1 q.2.1, f.1⟩,
      not_chain_of f.2.1 f.2.2 q.2.2.2.1⟩
  left_inv c := by
    obtain ⟨hij, hi, hj⟩ := ij_spec c.2
    apply Subtype.ext; apply Subtype.ext
    funext x
    show fill (fill c.1.1 (ij c.1.1 c.2).1 (ij c.1.1 c.2).2 false true) (ij c.1.1 c.2).1
      (ij c.1.1 c.2).2 (decide (c.1.1 (ij c.1.1 c.2).1 = .active))
      (decide (c.1.1 (ij c.1.1 c.2).2 = .done)) x = c.1.1 x
    by_cases xi : x = (ij c.1.1 c.2).1
    · subst xi
      rw [fill_i (ne_of_lt hij)]
      cases h : c.1.1 (ij c.1.1 c.2).1 <;> simp_all [sL, First]
    by_cases xj : x = (ij c.1.1 c.2).2
    · subst xj
      rw [fill_j]
      cases h : c.1.1 (ij c.1.1 c.2).2 <;> simp_all [tL, Last]
    rw [fill_ne _ xi xj, fill_ne _ xi xj]
  right_inv q := by
    obtain ⟨s, t, ⟨⟨⟨i, j⟩, w⟩, hij, hi, hj, wi, wj⟩⟩ := q
    have f := fill_cell hl w.2 hi hj hij s t
    have e : ij (fill w.1 i j s t) (not_chain_of f.2.1 f.2.2 hij) = (i, j) := ij_eq _ f.2.1 f.2.2
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show decide (fill w.1 i j s t (ij _ _).1 = .active) = s
      rw [e, fill_i (ne_of_lt hij)]; cases s <;> rfl
    · show decide (fill w.1 i j s t (ij _ _).2 = .done) = t
      rw [e, fill_j]; cases t <;> rfl
    · apply Subtype.ext
      refine Prod.ext e (Subtype.ext ?_)
      show fill (fill w.1 i j s t) (ij _ _).1 (ij _ _).2 false true = w.1
      rw [e]
      funext x
      by_cases xi : x = i
      · subst xi; rw [fill_i (ne_of_lt hij), wi]; rfl
      by_cases xj : x = j
      · subst xj; rw [fill_j, wj]; rfl
      rw [fill_ne _ xi xj, fill_ne _ xi xj]

/-! ### The natural decomposition -/

/-- the concurrent dissections of an order: payload `V (c x)` at each position -/
abbrev cellsF (lt : Fin n → Fin n → Bool) : Fam Prog := ⟨Cell lt, fun _ => Fin n, fun c => c.1⟩

/-- `A ⊔ Z` at the first unfinished position -/
abbrev azF : Fam Prog := ⟨Bool, fun _ => Unit, fun s _ => sL s⟩

/-- `Z ⊔ B` at the last started position -/
abbrev zbF : Fam Prog := ⟨Bool, fun _ => Unit, fun t _ => tL t⟩

/-- `W_ℓ`: the remaining positions of a representative -/
abbrev wF (lt : Fin n → Fin n → Bool) : Fam Prog :=
  ⟨WIdx lt, fun w => {x : Fin n // x ≠ w.1.1.1 ∧ x ≠ w.1.1.2}, fun w x => w.1.2.1 x.1⟩

/-- the right-hand side of eq. `extra` -/
abbrev decomp (lt : Fin n → Fin n → Bool) : Fam Prog :=
  (cellsF (chain n)).sum (azF.prod (zbF.prod (wF lt)))

/-- the two distinguished positions and the rest -/
def place {i j : Fin n} (hij : i ≠ j) : Unit ⊕ (Unit ⊕ {x : Fin n // x ≠ i ∧ x ≠ j}) ≃ Fin n where
  toFun | .inl _ => i | .inr (.inl _) => j | .inr (.inr x) => x.1
  invFun x := if hx : x = i then .inl () else if hy : x = j then .inr (.inl ())
    else .inr (.inr ⟨x, hx, hy⟩)
  left_inv
    | .inl _ => by simp
    | .inr (.inl _) => by simp [Ne.symm hij]
    | .inr (.inr x) => by simp [x.2.1, x.2.2]
  right_inv x := by
    by_cases hx : x = i
    · subst hx; simp
    by_cases hy : x = j
    · subst hy; simp [hx]
    simp [hx, hy]

/-- the cells of `lt`: chain cells, or a representative with two independent statuses -/
noncomputable def split (hl : LinExt lt) :
    Cell (chain n) ⊕ (Bool × Bool × WIdx lt) ≃ Cell lt where
  toFun
    | .inl c => ⟨c.1, chain_cell hl c.2⟩
    | .inr q => ((quad hl).symm q).1
  invFun c := if h : IsCell (chain n) c.1 then .inl ⟨c.1, h⟩ else .inr (quad hl ⟨c, h⟩)
  left_inv
    | .inl c => by simp [c.2]
    | .inr q => by
        have h := ((quad hl).symm q).2
        simp only [h, dite_false, Subtype.coe_eta, Equiv.apply_symm_apply]
  right_inv c := by
    by_cases h : IsCell (chain n) c.1
    · simp [h]
    · simp only [h, dite_false]
      exact congrArg Subtype.val ((quad hl).symm_apply_apply ⟨c, h⟩)

/-- **Prop. `extra`** as a label-preserving isomorphism of families. -/
noncomputable def extraL (hl : LinExt lt) : LIso (decomp lt) (cellsF lt) where
  e := split hl
  π
    | .inl _ => Equiv.refl _
    | .inr (_, _, w) => place (ne_of_lt w.2.1)
  lab_eq
    | .inl _, _ => rfl
    | .inr (s, t, w), .inl _ => fill_i (ne_of_lt w.2.1) s t
    | .inr (s, t, _), .inr (.inl _) => fill_j _ _ _ s t
    | .inr (s, t, _), .inr (.inr x) => fill_ne _ x.2.1 x.2.2 s t

/-- **Prop. `extra`**: `F_P ≅ F_C ⊔ (A ⊔ Z) × (Z ⊔ B) × W_ℓ`, naturally in the payloads. -/
noncomputable def extra (hl : LinExt lt) : NatIso (cellsF lt) (decomp lt) :=
  (extraL hl).toNat.symm

def azEquiv (V : Prog → Type) : azF.Ext V ≃ V .pending ⊕ V .active where
  toFun | ⟨false, v⟩ => .inl (v ()) | ⟨true, v⟩ => .inr (v ())
  invFun | .inl a => ⟨false, fun _ => a⟩ | .inr z => ⟨true, fun _ => z⟩
  left_inv | ⟨false, _⟩ => rfl | ⟨true, _⟩ => rfl
  right_inv | .inl _ => rfl | .inr _ => rfl

def zbEquiv (V : Prog → Type) : zbF.Ext V ≃ V .active ⊕ V .done where
  toFun | ⟨false, v⟩ => .inl (v ()) | ⟨true, v⟩ => .inr (v ())
  invFun | .inl z => ⟨false, fun _ => z⟩ | .inr b => ⟨true, fun _ => b⟩
  left_inv | ⟨false, _⟩ => rfl | ⟨true, _⟩ => rfl
  right_inv | .inl _ => rfl | .inr _ => rfl

/-- eq. `extra` on payload types -/
noncomputable def extraTypes (hl : LinExt lt) (V : Prog → Type) :
    (cellsF lt).Ext V ≃ (cellsF (chain n)).Ext V ⊕
      ((V .pending ⊕ V .active) × ((V .active ⊕ V .done) × (wF lt).Ext V)) :=
  ((extra hl).iso V).trans (Fam.extSum.trans (Equiv.sumCongr (Equiv.refl _)
    (Fam.extProd.trans ((azEquiv V).prodCongr
      (Fam.extProd.trans ((zbEquiv V).prodCongr (Equiv.refl _)))))))

/-- **Eq. `positive`**: `f_P = f_C + (a + z)(z + b) w`, with `w` the count of `W_ℓ`. -/
theorem positive (hl : LinExt lt) (V : Prog → Type) [∀ l, Finite (V l)] :
    Nat.card ((cellsF lt).Ext V) = Nat.card ((cellsF (chain n)).Ext V) +
      (Nat.card (V .pending) + Nat.card (V .active)) *
        ((Nat.card (V .active) + Nat.card (V .done)) * Nat.card ((wF lt).Ext V)) := by
  rw [Nat.card_congr (extraTypes hl V), Nat.card_sum, Nat.card_prod, Nat.card_prod,
    Nat.card_sum, Nat.card_sum]

end Hopfkin.Dissect.Extra
