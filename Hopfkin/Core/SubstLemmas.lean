-- Substitution of closed code: occurrence counts, copy chains and static sets.
import Hopfkin.Core.InstancesLemmas

namespace Hopfkin

theorem chains_tagC (c : List Site) (s : Tm) (y : Nat) (st : Nat → List Site) :
    ∀ k, chains y st k (tagC c s) = chains y st k s := by
  induction c generalizing s with
  | nil => intro k; rfl
  | cons p c ih => intro k; simp only [tagC, List.foldl_cons] at *; rw [ih, chains_tag]

theorem chains_of_occ {y : Nat} {st : Nat → List Site} :
    ∀ {s : Tm} (k : Nat), occ y s = 0 → chains y st k s = [] := by
  intro s
  induction s with
  | letbox d z t u iht ihu =>
    intro k h; simp only [occ, Nat.add_eq_zero_iff] at h
    by_cases hyz : y = z <;> simp_all [chains, join_nil_left]
  | beta z s a ihs iha =>
    intro k h; simp only [occ, Nat.add_eq_zero_iff] at h
    by_cases hyz : y = z <;> simp_all [chains, join_nil_left]
  | rep d n z t ih => intro k h; by_cases hyz : y = z <;> simp_all [chains, occ, join_nil_left]
  | lam z t ih => intro k h; by_cases hyz : y = z <;> simp_all [chains, occ]
  | _ => simp_all [chains, occ]

section Closed
variable {x : Nat} {st : Nat → List Site} {w : Tm} (hw : Closed w)
include hw

theorem occ_subst : ∀ (s : Tm) (y : Nat), x ≠ y → ∀ k, occ y (substG x st w k s) = occ y s := by
  intro s
  induction s with
  | var z =>
    intro y hxy k
    by_cases hxz : x = z
    · subst hxz; simp [substG, occ, occ_tagC, hw y, Ne.symm hxy]
    · simp [substG, hxz]
  | letbox c z t s iht ihs =>
    intro y hxy k
    by_cases hxz : x = z
    · subst hxz; simp [substG, occ, iht y hxy]
    · simp [substG, occ, hxz, iht y hxy, ihs y hxy]
  | beta z s a ihs iha =>
    intro y hxy k
    by_cases hxz : x = z
    · subst hxz; simp [substG, occ, iha y hxy]
    · simp [substG, occ, hxz, ihs y hxy, iha y hxy]
  | rep c n z t ih => intro y hxy k; by_cases hxz : x = z <;> simp [substG, occ, hxz, ih y hxy]
  | lam z t ih => intro y hxy k; by_cases hxz : x = z <;> simp [substG, occ, hxz, ih y hxy]
  | _ => simp_all [substG, occ]

theorem occ_subst_self : ∀ (s : Tm) (k : Nat), occ x (substG x st w k s) = 0 := by
  intro s
  induction s with
  | var z =>
    intro k
    by_cases hxz : x = z
    · subst hxz; simp [substG, occ_tagC, hw x]
    · simp [substG, occ, hxz]
  | letbox c z t s iht ihs =>
    intro k
    by_cases hxz : x = z
    · subst hxz; simp [substG, occ, iht]
    · simp [substG, occ, hxz, iht, ihs]
  | beta z s a ihs iha =>
    intro k
    by_cases hxz : x = z
    · subst hxz; simp [substG, occ, iha]
    · simp [substG, occ, hxz, ihs, iha]
  | rep c n z t ih => intro k; by_cases hxz : x = z <;> simp [substG, occ, hxz, ih]
  | lam z t ih => intro k; by_cases hxz : x = z <;> simp [substG, occ, hxz, ih]
  | _ => simp_all [substG, occ]

theorem chains_subst : ∀ (s : Tm) (y : Nat), x ≠ y → ∀ st' j k,
    chains y st' j (substG x st w k s) = chains y st' j s := by
  intro s
  induction s with
  | var z =>
    intro y hxy st' j k
    by_cases hxz : x = z
    · subst hxz; simp [substG, chains, chains_tagC, chains_of_occ _ (hw y), Ne.symm hxy]
    · simp [substG, hxz]
  | letbox c z t s iht ihs =>
    intro y hxy st' j k
    by_cases hxz : x = z
    · subst hxz; simp [substG, chains, iht y hxy, occ_subst hw t y hxy]
    · simp [substG, chains, hxz, iht y hxy, ihs z hxz, ihs y hxy, occ_subst hw t y hxy]
  | beta z s a ihs iha =>
    intro y hxy st' j k
    by_cases hxz : x = z
    · subst hxz; simp [substG, chains, iha y hxy]
    · simp [substG, chains, hxz, ihs z hxz, ihs y hxy, iha y hxy, occ_subst hw s y hxy]
  | pair a d iha ihd =>
    intro y hxy st' j k; simp [substG, chains, iha y hxy, ihd y hxy, occ_subst hw a y hxy]
  | ite e a d iha ihd =>
    intro y hxy st' j k; simp [substG, chains, iha y hxy, ihd y hxy, occ_subst hw a y hxy]
  | app f a ihf iha =>
    intro y hxy st' j k; simp [substG, chains, ihf y hxy, iha y hxy, occ_subst hw f y hxy]
  | rep c' n z t ih =>
    intro y hxy st' j k; by_cases hxz : x = z <;> simp [substG, chains, hxz, ih y hxy]
  | lam z t ih =>
    intro y hxy st' j k; by_cases hxz : x = z <;> simp [substG, chains, hxz, ih y hxy]
  | _ => simp_all [substG, chains]

/-- Static instances after substituting closed code `w` for `x`: the body's own instances
plus `w`'s instances along every copy chain of `x`. -/
theorem staticInst_subst (u : Nat) : ∀ (s : Tm) (k : Nat),
    List.Perm (staticInst u (substG x st w k s))
      (staticInst u s ++ cross (staticInst u w) (chains x st k s)) := by
  intro s
  induction s with
  | var z =>
    intro k
    by_cases hxz : x = z
    · subst hxz; simp [substG, chains, staticInst, staticInst_tagC, cross]
    · simp [substG, hxz, chains, staticInst, cross]
  | pair a d iha ihd =>
    intro k
    simp only [substG, staticInst, chains, cross_append_right]
    exact ((iha k).append (ihd _)).trans (perm_swap4 _ _ _ _)
  | ite e a d iha ihd =>
    intro k
    simp only [substG, staticInst, chains, cross_append_right]
    exact ((iha k).append (ihd _)).trans (perm_swap4 _ _ _ _)
  | app f a ihf iha =>
    intro k
    simp only [substG, staticInst, chains, cross_append_right]
    exact ((ihf k).append (iha _)).trans (perm_swap4 _ _ _ _)
  | box t ih => intro k; simp only [substG, staticInst, chains]; exact ih k
  | eff e t ih => intro k; simp only [substG, staticInst, chains]; exact ih k
  | opn t ih => intro k; simp only [substG, staticInst, chains]; exact ih k
  | lam z t ih =>
    intro k
    by_cases hxz : x = z
    · simp [substG, staticInst, chains, hxz, cross]
    · simp only [substG, staticInst, chains, hxz, if_false]; exact ih k
  | rep c n z t ih =>
    intro k
    by_cases hxz : x = z
    · simp [substG, staticInst, chains, hxz, cross]
    · simp only [substG, staticInst, chains, hxz, if_false]
      rw [← cross_cross]
      exact (cross_perm_left (ih k) _).trans (cross_append_left _ _ _)
  | letbox c y t s iht ihs =>
    intro k
    have ht : ∀ C, List.Perm (cross (staticInst u (substG x st w k t)) C)
        (cross (staticInst u t) C ++ cross (staticInst u w) (join (chains x st k t) C)) := by
      intro C
      rw [← cross_cross]
      exact (cross_perm_left (iht k) C).trans (cross_append_left _ _ C)
    by_cases hxy : x = y
    · subst hxy
      simp only [substG, staticInst, chains, ↓reduceIte, List.append_nil]
      exact ((ht _).append (List.Perm.refl _)).trans (perm_swap3 _ _ _)
    · simp only [substG, staticInst, chains, if_neg hxy, chains_subst hw s y hxy,
        cross_append_right]
      exact ((ht _).append (ihs _)).trans (perm_swap4 _ _ _ _)
  | beta y s a ihs iha =>
    intro k
    have ha : ∀ k' C, List.Perm (cross (staticInst u (substG x st w k' a)) C)
        (cross (staticInst u a) C ++ cross (staticInst u w) (join (chains x st k' a) C)) := by
      intro k' C
      rw [← cross_cross]
      exact (cross_perm_left (iha k') C).trans (cross_append_left _ _ C)
    by_cases hxy : x = y
    · subst hxy
      simp only [substG, staticInst, chains, ↓reduceIte, List.append_nil, Nat.add_zero]
      exact ((ha _ _).append (List.Perm.refl _)).trans (perm_swap3 _ _ _)
    · simp only [substG, staticInst, chains, if_neg hxy, chains_subst hw s y hxy,
        cross_append_right]
      exact ((ha _ _).append (ihs _)).trans (perm_swap4 _ _ _ _)
  | _ => intro k; simp [substG, staticInst, chains, cross]

end Closed

theorem noIte_tagC (c : List Site) : ∀ {w}, NoIte w → NoIte (tagC c w) := by
  induction c with
  | nil => intro w h; exact h
  | cons p c ih =>
    intro w h; apply ih
    clear ih; induction w <;> simp_all [NoIte, tag]

theorem noIte_subst {x : Nat} {st : Nat → List Site} {w : Tm} (hn : NoIte w) :
    ∀ {s : Tm} (k : Nat), NoIte s → NoIte (substG x st w k s) := by
  intro s
  induction s with
  | var y => intro k _; simp only [substG]; split
             · exact noIte_tagC _ hn
             · trivial
  | _ => simp_all [substG, NoIte] <;> (intros; split <;> simp_all)

theorem known_subst {x : Nat} {st : Nat → List Site} {w : Tm} (hn : Known w) :
    ∀ {s : Tm} (k : Nat), Known s → Known (substG x st w k s) := by
  intro s
  induction s with
  | var y => intro k _; simp only [substG]; split
             · exact known_tagC _ hn
             · trivial
  | _ => simp_all [substG, Known] <;> (intros; split <;> simp_all)

end Hopfkin
