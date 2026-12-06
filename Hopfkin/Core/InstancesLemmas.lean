-- Structural lemmas for Theorem 1: the split/nest algebra on instance lists, tagging,
-- and substitution of closed code.
import Hopfkin.Core.Instances

namespace Hopfkin

/-! ### Instance names are sets: adding sites commutes (algebra doing work: `insert_comm`) -/

theorem union_add_comm (p : Site) (c : Chain) :
    ∀ i : Inst, (i.add p).union c = (i.union c).add p := by
  induction c with
  | nil => intro i; rfl
  | cons q c ih =>
    intro i
    have h : Inst.add q (Inst.add p i) = Inst.add p (Inst.add q i) := Finset.insert_comm q p i
    show Inst.union (Inst.add q (Inst.add p i)) c = Inst.add p (Inst.union (Inst.add q i) c)
    rw [h, ih]

theorem union_append (i : Inst) (a b : Chain) : i.union (a ++ b) = (i.union a).union b := by
  simp [Inst.union, List.foldl_append]

/-! ### cross and join -/

theorem cross_cons (I : List Inst) (c : Chain) (C : List Chain) :
    cross I (c :: C) = I.map (·.union c) ++ cross I C := by simp [cross]

theorem cross_nil_left (C : List Chain) : cross [] C = [] := by simp [cross]

theorem cross_append_right (I : List Inst) (A B : List Chain) :
    cross I (A ++ B) = cross I A ++ cross I B := by simp [cross, List.flatMap_append]

theorem cross_single (I : List Inst) (p : Site) : cross I [[p]] = I.map (·.add p) := by
  simp [cross, Inst.union]

theorem cross_map_add (I : List Inst) (p : Site) (C : List Chain) :
    cross (I.map (·.add p)) C = (cross I C).map (·.add p) := by
  induction C with
  | nil => simp [cross]
  | cons c C ih => simp [cross_cons, ih, union_add_comm, Function.comp_def]

theorem join_cons (A : List Chain) (b : Chain) (B : List Chain) :
    join A (b :: B) = A.map (· ++ b) ++ join A B := by simp [join]

theorem join_nil_left (B : List Chain) : join [] B = [] := by simp [join]

theorem join_length (A B : List Chain) : (join A B).length = A.length * B.length := by
  induction B with
  | nil => simp [join]
  | cons b B ih => simp [join_cons, ih, Nat.mul_succ, Nat.add_comm]

theorem cross_map_union (I : List Inst) (A : List Chain) (b : Chain) :
    (cross I A).map (·.union b) = cross I (A.map (· ++ b)) := by
  induction A with
  | nil => simp [cross]
  | cons a A ih => simp [cross_cons, ih, union_append]

/-- nesting is associative (δ coassociativity): inner then outer = along joined chains -/
theorem cross_cross (I : List Inst) (A B : List Chain) :
    cross (cross I A) B = cross I (join A B) := by
  induction B with
  | nil => simp [cross, join]
  | cons b B ih => rw [cross_cons, join_cons, cross_append_right, cross_map_union, ih]

theorem cross_iters (I : List Inst) (b k : Nat) :
    cross I (iters b k) = (List.range k).flatMap fun i => I.map (·.add (b, i)) := by
  simp [cross, iters, List.flatMap_map, Inst.union]

theorem perm_swap4 {α} (A B C D : List α) :
    List.Perm ((A ++ C) ++ (B ++ D)) ((A ++ B) ++ (C ++ D)) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left A ?_
  simp only [← List.append_assoc]
  exact List.Perm.append_right D List.perm_append_comm

theorem perm_swap3 {α} (A B C : List α) : List.Perm ((A ++ C) ++ B) ((A ++ B) ++ C) := by
  simp only [List.append_assoc]
  exact List.Perm.append_left A List.perm_append_comm

theorem cross_perm_left {I J : List Inst} (h : List.Perm I J) (C : List Chain) :
    List.Perm (cross I C) (cross J C) := by
  induction C with
  | nil => simp [cross]
  | cons c C ih => rw [cross_cons, cross_cons]; exact (h.map _).append ih

theorem cross_append_left (A B : List Inst) (C : List Chain) :
    List.Perm (cross (A ++ B) C) (cross A C ++ cross B C) := by
  induction C with
  | nil => simp [cross]
  | cons c C ih =>
    rw [cross_cons, cross_cons, cross_cons, List.map_append]
    exact ((List.Perm.refl _).append ih).trans (perm_swap4 _ _ _ _)

theorem cross_subset {I J : List Inst} (h : ∀ p ∈ I, p ∈ J) (C : List Chain) :
    ∀ q ∈ cross I C, q ∈ cross J C := by
  intro q hq
  simp only [cross, List.mem_flatMap, List.mem_map] at hq ⊢
  obtain ⟨c, hc, i, hi, rfl⟩ := hq
  exact ⟨c, hc, i, h i hi, rfl⟩

theorem flatMap_perm {α β} {f g : α → List β} :
    ∀ l : List α, (∀ a ∈ l, List.Perm (f a) (g a)) → List.Perm (l.flatMap f) (l.flatMap g)
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.flatMap_cons]
    exact (h a (by simp)).append (flatMap_perm l fun x hx => h x (by simp [hx]))

/-! ### Tagging -/

theorem occ_tag (y : Nat) (p : Site) (w : Tm) : occ y (tag p w) = occ y w := by
  induction w <;> simp_all [occ, tag]

theorem chains_tag (p : Site) (s : Tm) :
    ∀ y c k, chains y c k (tag p s) = chains y c k s := by
  induction s <;> simp_all [chains, tag, occ_tag]

theorem staticInst_tag (u : Nat) (p : Site) (w : Tm) :
    staticInst u (tag p w) = (staticInst u w).map (·.add p) := by
  induction w with
  | hole w i => by_cases h : w = u <;> simp [staticInst, tag, h]
  | _ => simp_all [staticInst, tag, chains_tag, cross_map_add]

theorem staticInst_tuple (u : Nat) : ∀ ts : List Tm,
    staticInst u (tuple ts) = ts.flatMap (staticInst u)
  | [] => rfl
  | t :: ts => by simp [tuple, staticInst, staticInst_tuple u ts]

/-! ### Substitution of closed code -/

theorem chains_of_occ {y c : Nat} : ∀ {s : Tm} (k : Nat), occ y s = 0 → chains y c k s = [] := by
  intro s
  induction s with
  | letbox d z t u iht ihu =>
    intro k h; simp only [occ, Nat.add_eq_zero_iff] at h
    by_cases hyz : y = z <;> simp_all [chains, join_nil_left]
  | rep d n z t ih => intro k h; by_cases hyz : y = z <;> simp_all [chains, occ, join_nil_left]
  | _ => simp_all [chains, occ]

section Closed
variable {x b : Nat} {w : Tm} (hw : Closed w)
include hw

theorem occ_subst : ∀ (s : Tm) (y : Nat), x ≠ y → ∀ k, occ y (subst x b w k s) = occ y s := by
  intro s
  induction s with
  | var z =>
    intro y hxy k
    by_cases hxz : x = z
    · subst hxz; simp [subst, occ, occ_tag, hw y, Ne.symm hxy]
    · simp [subst, hxz]
  | letbox c z t s iht ihs =>
    intro y hxy k
    by_cases hxz : x = z
    · subst hxz; simp [subst, occ, iht y hxy]
    · simp [subst, occ, hxz, iht y hxy, ihs y hxy]
  | rep c n z t ih =>
    intro y hxy k; by_cases hxz : x = z <;> simp [subst, occ, hxz, ih y hxy]
  | _ => simp_all [subst, occ]

theorem occ_subst_self : ∀ (s : Tm) (k : Nat), occ x (subst x b w k s) = 0 := by
  intro s
  induction s with
  | var z =>
    intro k
    by_cases hxz : x = z
    · subst hxz; simp [subst, occ, occ_tag, hw x]
    · simp [subst, occ, hxz]
  | letbox c z t s iht ihs =>
    intro k
    by_cases hxz : x = z
    · subst hxz; simp [subst, occ, iht]
    · simp [subst, occ, hxz, iht, ihs]
  | rep c n z t ih => intro k; by_cases hxz : x = z <;> simp [subst, occ, hxz, ih]
  | _ => simp_all [subst, occ]

theorem chains_subst : ∀ (s : Tm) (y : Nat), x ≠ y → ∀ c j k,
    chains y c j (subst x b w k s) = chains y c j s := by
  intro s
  induction s with
  | var z =>
    intro y hxy c j k
    by_cases hxz : x = z
    · subst hxz; simp [subst, chains, chains_tag, chains_of_occ _ (hw y), Ne.symm hxy]
    · simp [subst, hxz]
  | letbox c' z t s iht ihs =>
    intro y hxy c j k
    by_cases hxz : x = z
    · subst hxz; simp [subst, chains, iht y hxy, occ_subst hw t y hxy]
    · simp [subst, chains, hxz, iht y hxy, ihs z hxz, ihs y hxy, occ_subst hw t y hxy]
  | pair a d iha ihd =>
    intro y hxy c j k; simp [subst, chains, iha y hxy, ihd y hxy, occ_subst hw a y hxy]
  | ite e a d iha ihd =>
    intro y hxy c j k; simp [subst, chains, iha y hxy, ihd y hxy, occ_subst hw a y hxy]
  | rep c' n z t ih =>
    intro y hxy c j k; by_cases hxz : x = z <;> simp [subst, chains, hxz, ih y hxy]
  | _ => simp_all [subst, chains]

/-- Static instances after substituting closed code `w` for `x` (bound at node `b`): the
body's own instances plus `w`'s instances along every copy chain of `x`. -/
theorem staticInst_subst (u : Nat) : ∀ (s : Tm) (k : Nat),
    List.Perm (staticInst u (subst x b w k s))
      (staticInst u s ++ cross (staticInst u w) (chains x b k s)) := by
  intro s
  induction s with
  | var z =>
    intro k
    by_cases hxz : x = z
    · subst hxz; simp [subst, chains, staticInst, staticInst_tag, cross_single]
    · simp [subst, hxz, chains, staticInst, cross]
  | pair a d iha ihd =>
    intro k
    simp only [subst, staticInst, chains, cross_append_right]
    exact ((iha k).append (ihd _)).trans (perm_swap4 _ _ _ _)
  | ite e a d iha ihd =>
    intro k
    simp only [subst, staticInst, chains, cross_append_right]
    exact ((iha k).append (ihd _)).trans (perm_swap4 _ _ _ _)
  | box t ih => intro k; simp only [subst, staticInst, chains]; exact ih k
  | eff e t ih => intro k; simp only [subst, staticInst, chains]; exact ih k
  | rep c n z t ih =>
    intro k
    by_cases hxz : x = z
    · simp [subst, staticInst, chains, hxz, cross]
    · simp only [subst, staticInst, chains, hxz, if_false]
      rw [← cross_cross]
      exact (cross_perm_left (ih k) _).trans (cross_append_left _ _ _)
  | letbox c y t s iht ihs =>
    intro k
    have ht : ∀ C, List.Perm (cross (staticInst u (subst x b w k t)) C)
        (cross (staticInst u t) C ++ cross (staticInst u w) (join (chains x b k t) C)) := by
      intro C
      rw [← cross_cross]
      exact (cross_perm_left (iht k) C).trans (cross_append_left _ _ C)
    by_cases hxy : x = y
    · subst hxy
      simp only [subst, staticInst, chains, ↓reduceIte, List.append_nil]
      exact ((ht _).append (List.Perm.refl _)).trans (perm_swap3 _ _ _)
    · simp only [subst, staticInst, chains, if_neg hxy, chains_subst hw s y hxy,
        cross_append_right]
      exact ((ht _).append (ihs _)).trans (perm_swap4 _ _ _ _)
  | _ => intro k; simp [subst, staticInst, chains, cross]

omit hw in
theorem noIte_subst (hn : NoIte w) : ∀ {s : Tm} (k : Nat), NoIte s → NoIte (subst x b w k s) := by
  have hnt : ∀ p, NoIte (tag p w) := by
    intro p; induction w <;> simp_all [NoIte, tag]
  intro s
  induction s with
  | var y => intro k _; simp only [subst]; split
             · exact hnt _
             · trivial
  | letbox c y t s iht ihs =>
    intro k h
    simp only [subst, NoIte]
    refine ⟨iht k h.1, ?_⟩
    split
    · exact h.2
    · exact ihs _ h.2
  | rep c n y t ih =>
    intro k h; simp only [subst, NoIte]; split
    · exact h
    · exact ih k h
  | _ => simp_all [subst, NoIte]

end Closed

end Hopfkin
