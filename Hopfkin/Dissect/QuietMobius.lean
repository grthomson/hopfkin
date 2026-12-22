import Hopfkin.Dissect.Mobius
import Hopfkin.Dissect.ThreePieces
import Hopfkin.Dissect.ExactRuns
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

namespace Hopfkin.Dissect
open Finset

namespace Quiet
variable {α : Type} [Fintype α] [DecidableEq α] {lt : α → α → Bool}

def gap (E I : Config lt) := univ.filter fun x => I.val x && !E.val x

omit [DecidableEq α] in
theorem gap_mem (E I : Config lt) (x) :
    x ∈ gap E I ↔ I.val x = true ∧ E.val x = false := by simp [gap]

def tops (D I : Config lt) := (gap D I).filter fun x =>
  ∀ y, lt x y = true → I.val y = false

theorem tops_nonempty (hs : IsStrict lt) (D I : Config lt)
    (di : Sub D.val I.val) (ne : D ≠ I) : (tops D I).Nonempty := by
  have ex : ∃ x, x ∈ gap D I := by
    by_contra h
    apply ne
    apply Subtype.ext
    funext x
    have g : x ∉ gap D I := fun hx => h ⟨x,hx⟩
    rw [gap_mem] at g
    have a := di x
    cases d : D.val x <;> cases i : I.val x <;> simp [d,i] at a g ⊢
  have rev : IsStrict (fun x y => lt y x) :=
    ⟨hs.1,fun x y z h g => hs.2 z y x g h⟩
  obtain ⟨x,hx,mx⟩ := OBif.exists_min_of_strict rev (fun x => x ∈ gap D I) ex
  refine ⟨x,mem_filter.mpr ⟨hx,?_⟩⟩
  intro y hy
  have dx := ((gap_mem _ _ _).mp hx).2
  cases iy : I.val y
  · rfl
  · have dy : D.val y = false := by
      cases h : D.val y
      · rfl
      · have := D.property x y hy h; simp [dx] at this
    exact (mx y hy ((gap_mem _ _ _).mpr ⟨iy,dy⟩)).elim

/-- The nonzero summands in a column of the incidence product are
in bijection with subsets of the maximal elements still available. -/
theorem column (D I : Config lt) (di : Sub D.val I.val) :
    (∑ E : Config lt with Sub D.val E.val ∧ Sub E.val I.val, mob lt E I) =
      ∏ _x ∈ tops D I, (1 + (-1 : ℤ)) := by
  refine Eq.trans ?_ (prod_one_add (f := fun _ : α => (-1 : ℤ)) (tops D I)).symm
  simp only [mob, ← sum_filter, prod_const]
  apply sum_bij (fun E _ => gap E I)
  · intro E h
    obtain ⟨g,_,hc⟩ := mem_filter.mp h
    have de := (mem_filter.mp g).2.1
    apply mem_powerset.mpr
    intro x hx
    obtain ⟨ix,ex⟩ := (gap_mem _ _ _).mp hx
    have dx : D.val x = false := by
      cases a : D.val x
      · rfl
      · have := de x a; simp [ex] at this
    refine mem_filter.mpr ⟨(gap_mem _ _ _).mpr ⟨ix,dx⟩,?_⟩
    intro y xy
    cases iy : I.val y
    · rfl
    · have hy : cellOf E.val I.val y ≠ .pending := by
        cases e : E.val y <;> simp [cellOf,e,iy]
      have := hc x y xy hy
      simp [cellOf,ex,ix] at this
  · intro E h E' h' eq
    have le := (mem_filter.mp h).2.1
    have le' := (mem_filter.mp h').2.1
    apply Subtype.ext
    funext x
    have q : x ∈ gap E I ↔ x ∈ gap E' I := by rw [eq]
    rw [gap_mem,gap_mem] at q
    have a := le x
    have b := le' x
    cases e : E.val x <;> cases f : E'.val x <;> cases i : I.val x <;>
      simp [e,f,i] at a b q ⊢
  · intro S h
    have sub := mem_powerset.mp h
    have top (x) (p : x ∈ S) := mem_filter.mp (sub p)
    let E : Config lt := ⟨fun x => I.val x && decide (x ∉ S),by
      intro x y xy hy
      have iy := (Bool.and_eq_true _ _).mp hy |>.1
      have nx : x ∉ S := fun hx => by have := (top x hx).2 y xy; simp [iy] at this
      simp [I.property x y xy iy,nx]⟩
    have ei : Sub E.val I.val := fun x hx => ((Bool.and_eq_true _ _).mp hx).1
    have de : Sub D.val E.val := by
      intro x dx
      have nx : x ∉ S := fun hx => by
        have := ((gap_mem _ _ _).mp (top x hx).1).2; simp [dx] at this
      simp [E,di x dx,nx]
    have hc : IsCell lt (cellOf E.val I.val) := by
      intro x y xy hy
      have iy : I.val y = true := by
        cases a : I.val y <;> simp [E,cellOf,a] at hy ⊢
      have nx : x ∉ S := fun hx => by have := (top x hx).2 y xy; simp [iy] at this
      simp [cellOf,E,nx,I.property x y xy iy]
    refine ⟨E,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,de,ei⟩,ei,hc⟩,?_⟩
    ext x
    rw [gap_mem]
    by_cases p : x ∈ S
    · simp [E,p,((gap_mem _ _ _).mp (top x p).1).1]
    · cases a : I.val x <;> simp [E,p,a]
  · intro E _; rfl

theorem inversion (hs : IsStrict lt) : MobiusCheck lt := by
  intro D I di
  rw [column D I di]
  by_cases e : D = I
  · subst I
    have h : tops D D = ∅ := by ext x; simp [tops,gap_mem]
    simp [h]
  · simp [e, prod_const, zero_pow (card_pos.mpr (tops_nonempty hs D I di e)).ne']

def zeta (lt : α → α → Bool) : Matrix (Config lt) (Config lt) ℤ :=
  Matrix.of fun D I => if Sub D.val I.val then 1 else 0

theorem zeta_mul (hs : IsStrict lt) : zeta lt * Matrix.of (mob lt) = 1 := by
  ext D I
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [zeta,Matrix.of_apply,ite_mul,one_mul,zero_mul,← sum_filter]
  by_cases di : Sub D.val I.val
  · rw [← inversion hs D I di]
    symm
    apply sum_subset
    · intro E h; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
    · intro E h nh
      have ne : ¬Sub E.val I.val :=
        fun ei => nh (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,ei⟩)
      simp [mob,ne]
  · have ne : D ≠ I := by rintro rfl; exact di fun _ a => a
    rw [if_neg ne]
    apply sum_eq_zero
    intro E h
    have e : ¬Sub E.val I.val := fun ei => di fun x hx => ei x ((mem_filter.mp h).2 x hx)
    simp [mob,e]

def mu (lt : α → α → Bool) : Matrix (Config lt) (Config lt) ℤ := Matrix.of (mob lt)

theorem inverse (hs : IsStrict lt) : zeta lt * mu lt = 1 ∧ mu lt * zeta lt = 1 :=
  ⟨zeta_mul hs,mul_eq_one_comm.mp (zeta_mul hs)⟩

abbrev Support (lt : α → α → Bool) :=
  {p : Config lt × Config lt // mu lt p.1 p.2 ≠ 0}

omit [DecidableEq α] in
theorem supported (D I : Config lt) :
    mu lt D I ≠ 0 ↔ Sub D.val I.val ∧ IsCell lt (pieces D.val I.val) := by
  have e : cellOf D.val I.val = pieces D.val I.val := by
    funext x
    cases a : D.val x <;> cases b : I.val x <;> simp [cellOf,pieces,a,b]
  rw [mu, Matrix.of_apply, mob]
  split
  · next h => exact iff_of_true (pow_ne_zero _ (by decide)) (e ▸ h)
  · next h => simp [← e,h]

noncomputable def supportCells (lt : α → α → Bool) : Support lt ≃ Cell lt :=
  Equiv.ofBijective (fun p => ⟨pieces p.val.1.val p.val.2.val,
    ((supported _ _).mp p.property).2⟩) (by
    constructor
    · rintro ⟨⟨D,I⟩,hp⟩ ⟨⟨E,J⟩,hq⟩ eq
      have e : pieces D.val I.val = pieces E.val J.val := congrArg Subtype.val eq
      have u := (pieces_unique (pieces E.val J.val)).unique
        (y₁ := (D.val,I.val)) (y₂ := (E.val,J.val))
        ⟨((supported D I).mp hp).1,e⟩ ⟨((supported E J).mp hq).1,rfl⟩
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst u))
        (Subtype.ext (congrArg Prod.snd u)))
    · rintro ⟨l,hl⟩
      obtain ⟨⟨D,I⟩,⟨h,e⟩,_⟩ := pieces_unique l
      change pieces D I = l at e
      subst l
      have cp := (cell_three_pieces h).mp hl
      let d : Config lt := ⟨D,cp.1⟩
      let i : Config lt := ⟨I,cp.2.1⟩
      exact ⟨⟨(d,i),(supported d i).mpr ⟨h,hl⟩⟩,rfl⟩)

end Quiet
namespace OBif
open Relation
variable {F : OBif} {A B : Type} {φ : F.Obj A B → B}

theorem quiet_pack {s : F.Sh} (e : F.El s → A) (k : F.Rec s → PS F A B) :
    (pack s e k).quiet ↔ ∀ i, (k i).quiet := by
  rw [pack]
  split
  · next h =>
      have p (x : PS F A B) (hx : x.st = .pending) : x.quiet := by
        cases x <;> trivial
      exact iff_of_true trivial fun i => p _ (h i)
  · rfl

theorem quiet_stateAt {v : F.Mu A} {l : Ev v → Prog} (hc : IsCell (dep v) l) :
    (stateAt φ v l).quiet ↔ ∀ x, l x ≠ .active := by
  induction v with
  | mk s e c ih =>
    obtain ⟨hi,_,hr⟩ := (isCell_dep_mk s e c l).mp hc
    rw [stateAt]
    cases r : l (.inr ()) with
    | active => exact iff_of_false (fun h => h) (fun h => h _ r)
    | done =>
      refine iff_of_true trivial ?_
      rintro (u|⟨⟩)
      · rw [hr (by simp [r])]; decide
      · simp [r]
    | pending =>
      change (pack s e (fun i => stateAt φ (c i) (fun u => l (.inl ⟨i,u⟩)))).quiet ↔ _
      rw [quiet_pack]
      constructor
      · rintro h (⟨i,u⟩|⟨⟩)
        · exact (ih i (hi i)).mp (h i) u
        · simp [r]
      · exact fun h i => (ih i (hi i)).mpr (fun u => h (.inl ⟨i,u⟩))

variable (φ) (v : F.Mu A)

/-- Exactly the quiet pauses, with the reachability inherited from the full machine. -/
theorem quiet_range (hs : ∀ s, IsStrict (F.lt s)) (m : PS F A B) :
    (ReflTransGen (Step φ) (.pend v) m ∧ m.quiet) ↔
      ∃ D : Config (dep v), stateAt φ v (statB D.val) = m := by
  constructor
  · rintro ⟨hr,hq⟩
    obtain ⟨⟨l,hl⟩,he⟩ := (cellsToStates φ v hs).surjective ⟨m,hr⟩
    have eq : stateAt φ v l = m := congrArg Subtype.val he
    subst m
    have h := (quiet_stateAt hl).mp hq
    let d := fun x => decide (l x = .done)
    have e : statB d = l := by
      funext x
      have a := h x
      cases f : l x <;> simp [statB,d,f] at a ⊢
    exact ⟨⟨d,isCell_statB_iff.mp (by rw [e]; exact hl)⟩,congrArg (stateAt φ v) e⟩
  · rintro ⟨D,rfl⟩
    have h := isCell_statB_iff.mpr D.property
    refine ⟨stateAt_reachable (φ := φ) (hF := hs) v ⟨_,h⟩,(quiet_stateAt h).mpr ?_⟩
    intro x; cases e : D.val x <;> simp [statB,e]

theorem quiet_order (hs : ∀ s, IsStrict (F.lt s)) (D I : Config (dep v)) :
    ReflTransGen (Step φ) (stateAt φ v (statB D.val)) (stateAt φ v (statB I.val)) ↔
    Sub D.val I.val := by
  rw [run_iff_inclusion hs (isCell_statB_iff.mpr D.property) (isCell_statB_iff.mpr I.property),
      ← rankLe_iff]
  constructor
  · intro h x dx
    have hx := h x
    cases i : I.val x <;> simp [statB,Prog.rank,dx,i] at hx ⊢
  · intro h x
    have a := h x
    cases d : D.val x <;> cases i : I.val x <;> simp [statB,Prog.rank,d,i] at a ⊢

noncomputable def reconstructStates (hs : ∀ s, IsStrict (F.lt s)) :
    Quiet.Support (dep v) ≃ {x // ReflTransGen (Step φ) (.pend v) x} :=
  (Quiet.supportCells (dep v)).trans (cellsToStates φ v hs)

end OBif
end Hopfkin.Dissect
