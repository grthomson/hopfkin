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

/-- **Cointeraction of the instance double bialgebra: nest distributes over split.** Nesting
(`cross`, multiplicative, promotion) a split instance set (additive, contraction) along split
copy chains gives the four nested parts. Packages `cross_append_left` and `cross_append_right`;
with `cross_cross` (nest associative) it is what Thm 1 and transport use. -/
theorem cross_join (I₁ I₂ : List Inst) (C₁ C₂ : List Chain) :
    List.Perm (cross (I₁ ++ I₂) (C₁ ++ C₂))
      (cross I₁ C₁ ++ cross I₁ C₂ ++ (cross I₂ C₁ ++ cross I₂ C₂)) := by
  rw [← cross_append_right, ← cross_append_right]
  exact cross_append_left I₁ I₂ (C₁ ++ C₂)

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

theorem occ_tagC (y : Nat) (c : List Site) : ∀ w, occ y (tagC c w) = occ y w := by
  induction c with
  | nil => intro w; rfl
  | cons p c ih => intro w; simp only [tagC, List.foldl_cons] at *; rw [ih, occ_tag]

theorem chains_tag (p : Site) (s : Tm) :
    ∀ y st k, chains y st k (tag p s) = chains y st k s := by
  induction s with
  | _ => simp_all [chains, tag, occ_tag]

theorem known_tag {p : Site} {w : Tm} (h : Known w) : Known (tag p w) := by
  induction w <;> simp_all [Known, tag]

theorem known_tagC (c : List Site) : ∀ {w}, Known w → Known (tagC c w) := by
  induction c with
  | nil => intro w h; exact h
  | cons p c ih => intro w h; exact ih (known_tag h)

theorem staticInst_tag (u : Nat) (p : Site) (w : Tm) :
    staticInst u (tag p w) = (staticInst u w).map (·.add p) := by
  induction w with
  | hole w i => by_cases h : w = u <;> simp [staticInst, tag, h]
  | _ => simp_all [staticInst, tag, chains_tag, cross_map_add]

theorem staticInst_tagC (u : Nat) (c : List Site) :
    ∀ w, staticInst u (tagC c w) = (staticInst u w).map (·.union c) := by
  induction c with
  | nil => intro w; simp [tagC, Inst.union]
  | cons p c ih =>
    intro w
    simp only [tagC, List.foldl_cons] at *
    rw [ih, staticInst_tag, List.map_map]
    rfl

theorem staticInst_tuple (u : Nat) : ∀ ts : List Tm,
    staticInst u (tuple ts) = ts.flatMap (staticInst u)
  | [] => rfl
  | t :: ts => by simp [tuple, staticInst, staticInst_tuple u ts]

end Hopfkin
