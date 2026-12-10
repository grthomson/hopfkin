-- P17, Δ8 item 3 (A6d), parts (b) and (e). A growth term with `n` elements adds element `k`
-- above the down-closure of `S k` (a set of earlier elements). `gOrd n S` is its order on
-- `Fin n`, built by `n` growth steps.
--   * (b) `growth_complete`: a naturally labelled strict order on `Fin n` is the growth term whose
--     `S k` is the set of predecessors of `k`. `growth_term`: every finite strict order is
--     isomorphic to one, along a linear extension (`exists_log`, Szpilrajn; ranks in the log).
--   * (e) `n_growth`: the N order of A6c (`nPos`, from `pair (pair a b) (pair c d)` with conflicts
--     a–c, b–c, b–d) is a growth term, and its 8 configurations split 5 + 3 by (a).
import Hopfkin.Dissect.Growth
import Hopfkin.Dissect.KeyedLogs
import Hopfkin.Dissect.Constructs
import Mathlib.Logic.Equiv.Fin.Basic

namespace Hopfkin.Dissect

/-- the order of a growth term: element `k` is added above `D(S k)` -/
def gOrd : (n : Nat) → (Fin n → Fin n → Bool) → Fin n → Fin n → Bool
  | 0, _ => fun _ _ => false
  | n + 1, S => fun i j =>
      growR (gOrd n fun k x => S k.castSucc x.castSucc) (fun x => S (Fin.last n) x.castSucc)
        (finSuccEquivLast i) (finSuccEquivLast j)

/-- **(b)**: a naturally labelled strict order is the growth term of its predecessor sets -/
theorem growth_complete : ∀ (n : Nat) (lt : Fin n → Fin n → Bool), IsStrict lt →
    (∀ i j, lt i j = true → i < j) → gOrd n (fun k x => lt x k) = lt
  | 0, _, _, _ => funext fun i => i.elim0
  | n + 1, lt, hs, hn => by
    have ih := growth_complete n (fun x y => lt x.castSucc y.castSucc)
      ⟨fun x => hs.1 _, fun x y z h₁ h₂ => hs.2 _ _ _ h₁ h₂⟩
      fun x y h => Fin.castSucc_lt_castSucc_iff.1 (hn _ _ h)
    funext i j
    show growR (gOrd n fun k x => lt x.castSucc k.castSucc) _ _ _ = _
    rw [ih]
    induction i using Fin.lastCases with
    | last =>
      rw [finSuccEquivLast_last]
      exact (Bool.eq_false_iff.2 fun h => absurd (hn _ _ h) (not_lt.2 (Fin.le_last j))).symm
    | cast x =>
      induction j using Fin.lastCases with
      | last =>
        rw [finSuccEquivLast_castSucc, finSuccEquivLast_last]
        simp only [growR, downC]
        apply Bool.eq_iff_iff.2
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨fun h => h.elim id fun ⟨y, hy, hxy⟩ => hs.2 _ _ _ hxy hy, fun h => .inl h⟩
      | cast y => rw [finSuccEquivLast_castSucc, finSuccEquivLast_castSucc]; rfl

/-- **(b)**: every finite strict order is a growth term, up to relabelling along a linear
extension -/
theorem growth_term {α : Type} [Fintype α] (lt : α → α → Bool) (hs : IsStrict lt) :
    ∃ (n : Nat) (S : Fin n → Fin n → Bool) (e : α ≃ Fin n), ∀ x y, gOrd n S (e x) (e y) = lt x y := by
  classical
  obtain ⟨o, ho⟩ := exists_log hs
  let rank : α → Nat := fun x => (Finset.univ.filter fun y => o y x).card
  have hlt : ∀ x y, o x y → rank x < rank y := fun x y hxy => Finset.card_lt_card
    ⟨fun z hz => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact ho.trans _ _ _ rfl rfl rfl hz hxy,
      fun h => ho.irrefl x rfl (by simpa using h (by simpa using hxy))⟩
  have hinj : Function.Injective rank := fun x y h => by
    by_contra hne
    rcases ho.total x y rfl rfl hne with h' | h'
    · exact absurd h (hlt _ _ h').ne
    · exact absurd h (hlt _ _ h').ne'
  have hbd : ∀ x, rank x < Fintype.card α := fun x =>
    Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ho.irrefl x rfl (by simpa using h (Finset.mem_univ x))⟩
  let e : α ≃ Fin (Fintype.card α) := Equiv.ofBijective (fun x => ⟨rank x, hbd x⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y h => hinj (congrArg Fin.val h), by simp⟩)
  let lt' : Fin (Fintype.card α) → Fin (Fintype.card α) → Bool := fun i j => lt (e.symm i) (e.symm j)
  have h' := growth_complete _ lt' ⟨fun _ => hs.1 _, fun _ _ _ h₁ h₂ => hs.2 _ _ _ h₁ h₂⟩
    fun i j h => by
      have := hlt _ _ (ho.ext _ _ rfl rfl h)
      have hi : (e (e.symm i)).1 = rank (e.symm i) := rfl
      have hj : (e (e.symm j)).1 = rank (e.symm j) := rfl
      rw [e.apply_symm_apply] at hi hj
      exact Fin.lt_def.2 (by omega)
  exact ⟨_, _, e, fun x y => by rw [h']; simp [lt']⟩

/-! ### (e) The N order -/

section N
open Constructs

/-- the first three elements of N -/
def n3 : Fin 3 → Fin 3 → Bool := fun x y => nPos x.castSucc y.castSucc
/-- the fourth element's predecessors -/
def s3 : Fin 3 → Bool := fun x => nPos x.castSucc 3

/-- **(e)**: N is a growth term (`∅, ∅, {a, b}, {b}`), and Config N = 8 = 5 + 3 as in (a) -/
theorem n_growth :
    (∀ i j, gOrd 4 (fun k x => nPos x k) i j = nPos i j) ∧
    (∀ i j, growR n3 s3 i j = nPos (finSuccEquivLast.symm i) (finSuccEquivLast.symm j)) ∧
    Fintype.card (Config nPos) = 8 ∧ Fintype.card (Config (growR n3 s3)) = 8 ∧
    Fintype.card (Config n3) = 5 ∧
    Fintype.card {D : Config n3 // ∀ x, downC n3 s3 x = true → D.1 x = true} = 3 := by
  decide

end N

end Hopfkin.Dissect
