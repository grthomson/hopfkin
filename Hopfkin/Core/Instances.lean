-- Static instance sets I(u) and Theorem 1 (instance soundness)
import Hopfkin.Core.Eval

namespace Hopfkin

/-- a copy chain: the duplication sites one runtime copy passes through, innermost first -/
abbrev Chain := List Site

/-- instances of hole `u` occurring in a term (syntactic) -/
def instances (u : Nat) : Tm → List Inst
  | .pair a b     => instances u a ++ instances u b
  | .box t        => instances u t
  | .letbox _ t s => instances u t ++ instances u s
  | .ite _ t s    => instances u t ++ instances u s
  | .hole w i     => if w = u then [i] else []
  | .eff _ t      => instances u t
  | _             => []

/-- nesting δ on chains: a copy at an inner site, then a copy at the enclosing site -/
def join (A B : List Chain) : List Chain := B.flatMap fun b => A.map (· ++ b)

/-- `I × C`: every instance extended by every copy chain -/
def cross (I : List Inst) (C : List Chain) : List Inst := C.flatMap fun c => I.map (·.union c)

/-- Copy chains of a value bound to `x` in a term: one per runtime copy (so the count is
`grade x`, see `chains_length`). An occurrence inside the bound term of `letbox y = t in u`
is copied again at each site of `y` (promotion). -/
def chains (x : Nat) : Nat → Tm → List Chain
  | k, .var y        => if x = y then [[(x, k)]] else []
  | k, .pair a b     => chains x k a ++ chains x (k + occ x a) b
  | k, .box t        => chains x k t
  | k, .letbox y t u =>
      join (chains x k t) (chains y 0 u) ++ (if x = y then [] else chains x (k + occ x t) u)
  | k, .ite _ t u    => chains x k t ++ chains x (k + occ x t) u
  | k, .eff _ t      => chains x k t
  | _, _             => []

/-- static instance set, following the rules table (direction.md §3.1) -/
def staticInst (u : Nat) : Tm → List Inst
  | .pair a b     => staticInst u a ++ staticInst u b                  -- contraction: I_r ⊔ I_s
  | .box t        => staticInst u t
  | .letbox y t s => cross (staticInst u t) (chains y 0 s) ++ staticInst u s  -- I × [n]
  | .ite _ t s    => staticInst u t ++ staticInst u s                  -- conditional
  | .hole w i     => if w = u then [i] else []                         -- source hole
  | .eff _ t      => staticInst u t
  | _             => []

/-! ### Executable checks -/

private def ex1 : Tm := .letbox 0 (.box (.hole 0 [])) (.pair (.var 0) (.var 0))
#guard (eval 10 ex1).map (instances 0 ·.1) == some [[(0, 0)], [(0, 1)]]
#guard staticInst 0 ex1 == [[(0, 0)], [(0, 1)]]

-- conditional: occurrences in the two branches get disjoint indices (branch-tagged)
private def ex3 : Tm :=
  .letbox 0 (.box (.hole 0 [])) (.ite false (.pair (.var 0) (.var 0)) (.var 0))
#guard (eval 10 ex3).map (instances 0 ·.1) == some [[(0, 2)]]
#guard staticInst 0 ex3 == [[(0, 0)], [(0, 1)], [(0, 2)]]

-- weakening: the hole disappears
#guard (eval 10 (.letbox 0 (.box (.hole 0 [])) (.const 7))).map (instances 0 ·.1) == some []

-- site-keyed names do not depend on the order sites are added
#guard Inst.add (0, 0) (Inst.add (1, 0) []) == Inst.add (1, 0) (Inst.add (0, 0) [])

/-- Counterexample to the naive syntactic count:
`letbox x = box(?u) in letbox y = box(x) in (y, y)`. `x` occurs once, but the box around it
is used twice, so `?u` gets two instances. The graded grade is 1 × 2 = 2. -/
def cexBody : Tm := .letbox 1 (.box (.var 0)) (.pair (.var 1) (.var 1))
def cex : Tm := .letbox 0 (.box (.hole 0 [])) cexBody
#guard occ 0 cexBody == 1                                       -- naive count: one instance
#guard grade 0 cexBody == 2                                     -- graded: two
#guard (eval 10 cex).map (instances 0 ·.1 |>.length) == some 2  -- runtime: two
#guard (eval 10 cex).map (instances 0 ·.1) == some [[(0, 0), (1, 0)], [(0, 0), (1, 1)]]
#guard staticInst 0 cex == [[(0, 0), (1, 0)], [(0, 0), (1, 1)]]

/-! ### Lemmas on values, tagging and substitution -/

theorem occ_tag (y : Nat) (p : Site) (w : Tm) : occ y (tag p w) = occ y w := by
  induction w <;> simp_all [occ, tag]

theorem occ_of_val {w : Tm} (h : IsVal w) (y : Nat) : occ y w = 0 := by
  induction w <;> simp_all [IsVal, occ]

theorem chains_of_val {w : Tm} (h : IsVal w) (y k : Nat) : chains y k w = [] := by
  induction w generalizing k <;> simp_all [IsVal, chains]

theorem isVal_tag {w : Tm} (h : IsVal w) (p : Site) : IsVal (tag p w) := by
  induction w <;> simp_all [IsVal, tag]

theorem noIte_of_val {w : Tm} (h : IsVal w) : NoIte w := by
  induction w <;> simp_all [IsVal, NoIte]

theorem instances_tag (u : Nat) (p : Site) (w : Tm) :
    instances u (tag p w) = (instances u w).map (·.add p) := by
  induction w <;> simp_all [instances, tag] <;> split <;> simp

theorem staticInst_of_val {w : Tm} (h : IsVal w) (u : Nat) : staticInst u w = instances u w := by
  induction w <;> simp_all [IsVal, staticInst, instances]

theorem occ_subst {x : Nat} {w : Tm} (hw : IsVal w) :
    ∀ (s : Tm) (y : Nat), x ≠ y → ∀ k, occ y (subst x w k s) = occ y s := by
  intro s
  induction s with
  | var z =>
    intro y hxy k
    by_cases hxz : x = z
    · subst hxz; simp [subst, occ, occ_tag, occ_of_val hw, Ne.symm hxy]
    · simp [subst, hxz]
  | letbox z t s iht ihs =>
    intro y hxy k
    by_cases hxz : x = z
    · subst hxz; simp [subst, occ, iht y hxy]
    · simp [subst, occ, hxz, iht y hxy, ihs y hxy]
  | pair a b iha ihb => intro y hxy k; simp [subst, occ, iha y hxy, ihb y hxy]
  | ite c a b iha ihb => intro y hxy k; simp [subst, occ, iha y hxy, ihb y hxy]
  | box t ih => intro y hxy k; simp [subst, occ, ih y hxy]
  | eff e t ih => intro y hxy k; simp [subst, occ, ih y hxy]
  | _ => intro y _ k; rfl

theorem chains_subst {x : Nat} {w : Tm} (hw : IsVal w) :
    ∀ (s : Tm) (y : Nat), x ≠ y → ∀ j k, chains y j (subst x w k s) = chains y j s := by
  intro s
  induction s with
  | var z =>
    intro y hxy j k
    by_cases hxz : x = z
    · subst hxz; simp [subst, chains, chains_of_val (isVal_tag hw _), Ne.symm hxy]
    · simp [subst, hxz]
  | letbox z t s iht ihs =>
    intro y hxy j k
    by_cases hxz : x = z
    · subst hxz; simp [subst, chains, iht y hxy, occ_subst hw t y hxy]
    · simp [subst, chains, hxz, iht y hxy, ihs z hxz, ihs y hxy, occ_subst hw t y hxy]
  | pair a b iha ihb =>
    intro y hxy j k; simp [subst, chains, iha y hxy, ihb y hxy, occ_subst hw a y hxy]
  | ite c a b iha ihb =>
    intro y hxy j k; simp [subst, chains, iha y hxy, ihb y hxy, occ_subst hw a y hxy]
  | box t ih => intro y hxy j k; simp [subst, chains, ih y hxy]
  | eff e t ih => intro y hxy j k; simp [subst, chains, ih y hxy]
  | _ => intro y _ j k; rfl

theorem noIte_subst {x : Nat} {w : Tm} (hw : IsVal w) :
    ∀ {s : Tm} (k : Nat), NoIte s → NoIte (subst x w k s) := by
  intro s
  induction s with
  | var y =>
    intro k _
    simp only [subst]
    split
    · exact noIte_of_val (isVal_tag hw _)
    · trivial
  | letbox y t s iht ihs =>
    intro k h
    simp only [subst, NoIte]
    refine ⟨iht k h.1, ?_⟩
    split
    · exact h.2
    · exact ihs _ h.2
  | _ => simp_all [subst, NoIte]

/-! ### The split/nest structure on instance lists -/

theorem join_cons (A : List Chain) (b : Chain) (B : List Chain) :
    join A (b :: B) = A.map (· ++ b) ++ join A B := by simp [join]

theorem join_length (A B : List Chain) : (join A B).length = A.length * B.length := by
  induction B with
  | nil => simp [join]
  | cons b B ih => simp [join_cons, ih, Nat.mul_succ, Nat.add_comm]

/-- the number of copy chains is the graded-typing grade -/
theorem chains_length (s : Tm) : ∀ (x k : Nat), (chains x k s).length = grade x s := by
  induction s with
  | letbox y t u iht ihu =>
    intro x k
    by_cases hxy : x = y <;> simp [chains, grade, join_length, iht, ihu, hxy]
  | _ => simp_all [chains, grade] <;> intros <;> split <;> simp_all

theorem cross_cons (I : List Inst) (c : Chain) (C : List Chain) :
    cross I (c :: C) = I.map (·.union c) ++ cross I C := by simp [cross]

theorem cross_nil (I : List Inst) : cross I [] = [] := by simp [cross]

theorem cross_append_right (I : List Inst) (A B : List Chain) :
    cross I (A ++ B) = cross I A ++ cross I B := by simp [cross, List.flatMap_append]

theorem cross_single (I : List Inst) (p : Site) : cross I [[p]] = I.map (·.add p) := by
  simp [cross, Inst.union]

theorem union_append (i : Inst) (a b : Chain) : i.union (a ++ b) = (i.union a).union b := by
  simp [Inst.union, List.foldl_append]

theorem cross_map_union (I : List Inst) (A : List Chain) (b : Chain) :
    (cross I A).map (·.union b) = cross I (A.map (· ++ b)) := by
  induction A with
  | nil => simp [cross]
  | cons a A ih => simp [cross_cons, ih, union_append]

/-- nesting is associative: copying at inner then outer sites = copying along joined chains -/
theorem cross_cross (I : List Inst) (A B : List Chain) :
    cross (cross I A) B = cross I (join A B) := by
  induction B with
  | nil => simp [cross, join]
  | cons b B ih => rw [cross_cons, join_cons, cross_append_right, cross_map_union, ih]

private theorem perm_swap4 {α} (A B C D : List α) :
    List.Perm ((A ++ C) ++ (B ++ D)) ((A ++ B) ++ (C ++ D)) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left A ?_
  simp only [← List.append_assoc]
  exact List.Perm.append_right D List.perm_append_comm

private theorem perm_swap3 {α} (A B C : List α) :
    List.Perm ((A ++ C) ++ B) ((A ++ B) ++ C) := by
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

/-- Static instances after substituting a value `w` for `x`: the body's own instances plus
`w`'s instances along every copy chain of `x`. -/
theorem staticInst_subst {x : Nat} {w : Tm} (hw : IsVal w) (u : Nat) :
    ∀ (s : Tm) (k : Nat),
      List.Perm (staticInst u (subst x w k s))
        (staticInst u s ++ cross (instances u w) (chains x k s)) := by
  intro s
  induction s with
  | var z =>
    intro k
    by_cases hxz : x = z
    · subst hxz
      simp [subst, chains, staticInst, staticInst_of_val (isVal_tag hw _), instances_tag,
        cross_single]
    · simp [subst, hxz, chains, staticInst, cross]
  | pair a b iha ihb =>
    intro k
    simp only [subst, staticInst, chains, cross_append_right]
    exact ((iha k).append (ihb _)).trans (perm_swap4 _ _ _ _)
  | ite c a b iha ihb =>
    intro k
    simp only [subst, staticInst, chains, cross_append_right]
    exact ((iha k).append (ihb _)).trans (perm_swap4 _ _ _ _)
  | box t ih => intro k; simp only [subst, staticInst, chains]; exact ih k
  | eff e t ih => intro k; simp only [subst, staticInst, chains]; exact ih k
  | letbox y t s iht ihs =>
    intro k
    have ht : ∀ C, List.Perm (cross (staticInst u (subst x w k t)) C)
        (cross (staticInst u t) C ++ cross (instances u w) (join (chains x k t) C)) := by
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

/-! ### Theorem 1 -/

theorem eval_isVal : ∀ (n : Nat) {t v : Tm} {l : List Nat}, eval n t = some (v, l) → IsVal v
  | 0, _, _, _, h => by simp [eval] at h
  | n + 1, t, v, l, h => by
    cases t with
    | const k => simp [eval] at h; rw [← h.1]; trivial
    | var _ => simp [eval] at h
    | pair a b =>
      simp only [eval] at h; split at h
      · next va la vb lb ha hb =>
        cases h; exact ⟨eval_isVal n ha, eval_isVal n hb⟩
      · cases h
    | box t =>
      simp only [eval] at h; split at h
      · next v' l' ht => cases h; simpa [IsVal] using eval_isVal n ht
      · cases h
    | letbox x t s =>
      simp only [eval] at h; split at h
      · split at h
        · next r l₂ hs => cases h; exact eval_isVal n hs
        · cases h
      · cases h
    | ite b t s => exact eval_isVal n h
    | hole _ _ => simp [eval] at h; rw [← h.1]; trivial
    | fam _ _ => simp [eval] at h; rw [← h.1]; trivial
    | eff e t =>
      simp only [eval] at h; split at h
      · next v' l' ht => cases h; exact eval_isVal n ht
      · cases h

/-- **Theorem 1 (instance soundness).** Every instance of hole `u` in the result of
evaluation lies in the static instance set. -/
theorem instance_sound (u : Nat) :
    ∀ (n : Nat) {t v : Tm} {log : List Nat}, eval n t = some (v, log) →
      ∀ i ∈ instances u v, i ∈ staticInst u t
  | 0, _, _, _, h => by simp [eval] at h
  | n + 1, t, v, log, h => by
    cases t with
    | pair a b =>
      simp only [eval] at h; split at h
      · next va la vb lb ha hb =>
        cases h; intro i hi
        simp only [instances, staticInst, List.mem_append] at hi ⊢
        exact hi.imp (instance_sound u n ha i) (instance_sound u n hb i)
      · cases h
    | box t =>
      simp only [eval] at h; split at h
      · next v' l' ht =>
        cases h; simpa [instances, staticInst] using instance_sound u n (t := t) ht
      · cases h
    | letbox x t s =>
      simp only [eval] at h; split at h
      · next w l₁ ht =>
        split at h
        · next r l₂ hs =>
          cases h; intro i hi
          have hw : IsVal w := by simpa [IsVal] using eval_isVal n ht
          have hr := instance_sound u n hs i hi
          have hm := (staticInst_subst hw u s 0).mem_iff.mp hr
          simp only [staticInst, List.mem_append] at hm ⊢
          rcases hm with hm | hm
          · exact Or.inr hm
          · exact Or.inl (cross_subset (by simpa [instances] using instance_sound u n ht) _ i hm)
        · cases h
      · cases h
    | ite b t s =>
      intro i hi
      simp only [staticInst, List.mem_append]
      cases b
      · exact Or.inr (instance_sound u n h i hi)
      · exact Or.inl (instance_sound u n h i hi)
    | eff e t =>
      simp only [eval] at h; split at h
      · next v' l' ht =>
        cases h; simpa [staticInst] using instance_sound u n (t := t) ht
      · cases h
    | _ => simp [eval] at h <;> (try rw [← h.1]) <;> simp [instances, staticInst]

/-- **Theorem 1 (exactness).** Without conditionals, the result's instances are exactly the
static set, as a multiset (permutation). -/
theorem instance_exact (u : Nat) :
    ∀ (n : Nat) {t v : Tm} {log : List Nat}, NoIte t →
      eval n t = some (v, log) → List.Perm (instances u v) (staticInst u t)
  | 0, _, _, _, _, h => by simp [eval] at h
  | n + 1, t, v, log, hn, h => by
    cases t with
    | pair a b =>
      simp only [eval] at h; split at h
      · next va la vb lb ha hb =>
        cases h
        exact (instance_exact u n hn.1 ha).append (instance_exact u n hn.2 hb)
      · cases h
    | box t =>
      simp only [eval] at h; split at h
      · next v' l' ht =>
        cases h; simpa [instances, staticInst] using instance_exact u n (t := t) hn ht
      · cases h
    | letbox x t s =>
      simp only [eval] at h; split at h
      · next w l₁ ht =>
        split at h
        · next r l₂ hs =>
          cases h
          have hw : IsVal w := by simpa [IsVal] using eval_isVal n ht
          have hwt : List.Perm (instances u w) (staticInst u t) := by
            simpa [instances] using instance_exact u n hn.1 ht
          have hns : NoIte (subst x w 0 s) := noIte_subst hw 0 hn.2
          refine (instance_exact u n hns hs).trans ((staticInst_subst hw u s 0).trans ?_)
          simp only [staticInst]
          exact ((List.Perm.refl _).append (cross_perm_left hwt _)).trans List.perm_append_comm
        · cases h
      · cases h
    | ite b t s => exact absurd hn id
    | eff e t =>
      simp only [eval] at h; split at h
      · next v' l' ht =>
        cases h; simpa [staticInst] using instance_exact u n (t := t) hn ht
      · cases h
    | _ => simp [eval] at h <;> (try rw [← h.1]) <;> simp [instances, staticInst]

end Hopfkin
