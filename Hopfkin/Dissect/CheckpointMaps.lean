/-
P17. A row of the reachability matrix lists each destination once.
List.Perm is equality of formal sums of basis elements, including multiplicities.
Using the finite upper sets directly allows infinitely many possible payloads.
-/
import Init.Data.List.Perm

namespace Hopfkin.Dissect.CheckpointMaps

structure System (X : Type) where
  future : X → List X
  refl : ∀ x, x ∈ future x
  trans : ∀ {x y z}, y ∈ future x → z ∈ future y → z ∈ future x
  antisymm : ∀ {x y}, y ∈ future x → x ∈ future y → x = y
  once : ∀ x, (future x).Nodup

variable {X Y W : Type} {M : System X} {N : System Y}

/-- Monotonicity and existence and uniqueness of future lifts. -/
structure Lifts (M : System X) (N : System Y) (f : X → Y) : Prop where
  mono : ∀ {x z}, z ∈ M.future x → f z ∈ N.future (f x)
  onto : ∀ {x y}, y ∈ N.future (f x) → ∃ z ∈ M.future x, f z = y
  inj : ∀ {x a b}, a ∈ M.future x → b ∈ M.future x → f a = f b → a = b

def Reach (M : System X) (N : System Y) (f : X → Y) : Prop :=
  ∀ x, ((M.future x).map f).Perm (N.future (f x))

private theorem nodup_map_iff (l : List X) (f : X → Y) (hl : l.Nodup) :
    (l.map f).Nodup ↔ ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.nodup_cons, ih hd]
    constructor
    · intro ⟨hn, hi⟩ a ha b hb e
      rcases List.mem_cons.mp ha with ax | hla
      · rcases List.mem_cons.mp hb with bx | hlb
        · exact ax.trans bx.symm
        · exact False.elim (hn (List.mem_map.mpr ⟨b, hlb, e.symm.trans (congrArg f ax)⟩))
      · rcases List.mem_cons.mp hb with bx | hlb
        · exact False.elim (hn (List.mem_map.mpr ⟨a, hla, e.trans (congrArg f bx)⟩))
        · exact hi a hla b hlb e
    · intro h
      constructor
      · intro hm
        obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
        have he := h b (List.mem_cons_of_mem _ hb) x (by simp) e
        exact hx (he ▸ hb)
      · exact fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

private theorem same_terms {l r : List Y} (hl : l.Nodup) (hr : r.Nodup)
    (h : ∀ y, y ∈ l ↔ y ∈ r) : l.Perm r := by
  letI := Classical.typeDecidableEq Y
  apply List.perm_iff_count.mpr
  intro y
  by_cases hy : y ∈ l
  · have h1 := List.nodup_iff_count.mp hl y
    have h2 := List.nodup_iff_count.mp hr y
    exact Nat.le_antisymm
      (Nat.le_trans h1 (List.count_pos_iff.mpr ((h y).mp hy)))
      (Nat.le_trans h2 (List.count_pos_iff.mpr hy))
  · have hn : y ∉ r := fun hr' => hy ((h y).mpr hr')
    rw [List.count_eq_zero_of_not_mem hy, List.count_eq_zero_of_not_mem hn]

theorem reach_iff (M : System X) (N : System Y) (f : X → Y) :
    Reach M N f ↔ Lifts M N f := by
  constructor
  · intro h
    exact ⟨fun {x z} hz => (h x).mem_iff.mp (List.mem_map.mpr ⟨z, hz, rfl⟩),
      fun {x _} hy => List.mem_map.mp ((h x).mem_iff.mpr hy),
      fun {x a b} ha hb =>
        (nodup_map_iff _ f (M.once x)).mp ((h x).symm.nodup (N.once _)) a ha b hb⟩
  · intro h x
    refine same_terms ((nodup_map_iff _ f (M.once x)).mpr
      (fun _ ha _ hb => h.inj ha hb)) (N.once _) ?_
    intro y
    rw [List.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact h.mono hz
    · exact h.onto

theorem Lifts.reflect {f : X → Y} (h : Lifts M N f) {x a b : X}
    (ha : a ∈ M.future x) (hb : b ∈ M.future x)
    (e : f b ∈ N.future (f a)) : b ∈ M.future a := by
  obtain ⟨z, hz, he⟩ := h.onto e
  exact (h.inj (M.trans ha hz) hb he) ▸ hz

/-- The restriction of f is an order isomorphism on [a,b]. -/
structure SegmentIso (M : System X) (N : System Y) (f : X → Y) (a b : X) : Prop where
  maps : ∀ z ∈ M.future a, b ∈ M.future z →
    f z ∈ N.future (f a) ∧ f b ∈ N.future (f z)
  onto : ∀ y ∈ N.future (f a), f b ∈ N.future y →
    ∃ z ∈ M.future a, b ∈ M.future z ∧ f z = y
  order : ∀ u ∈ M.future a, ∀ v ∈ M.future a, v ∈ M.future u ↔ f v ∈ N.future (f u)

theorem Lifts.segmentIso {f : X → Y} (h : Lifts M N f) {a b : X}
    (hab : b ∈ M.future a) : SegmentIso M N f a b := by
  refine ⟨fun _ ha hb => ⟨h.mono ha, h.mono hb⟩, ?_,
    fun _ hu _ hv => ⟨fun e => h.mono e, h.reflect hu hv⟩⟩
  intro y hy hby
  obtain ⟨z, hz, rfl⟩ := h.onto hy
  exact ⟨z, hz, h.reflect hz hab hby, rfl⟩

def Preserves (M : System X) (N : System Y) (f : X → Y)
    (P : X → X → W) (Q : Y → Y → W) : Prop :=
  ∀ x, ((M.future x).map (fun z => (P x z, f z))).Perm
    ((N.future (f x)).map (fun y => (Q (f x) y, y)))

theorem preserves_iff (f : X → Y) (P : X → X → W) (Q : Y → Y → W)
    (work : ∀ a b, b ∈ M.future a → SegmentIso M N f a b → P a b = Q (f a) (f b)) :
    Preserves M N f P Q ↔ Lifts M N f := by
  constructor
  · intro h
    apply (reach_iff M N f).mp
    intro x
    simpa [List.map_map, Function.comp_def] using (h x).map Prod.snd
  · intro h x
    have e := (((reach_iff M N f).mpr h) x).map (fun y => (Q (f x) y, y))
    rw [List.map_map] at e
    have hmap : (M.future x).map (fun z => (P x z, f z)) =
        (M.future x).map ((fun y => (Q (f x) y, y)) ∘ f) := by
      apply List.map_congr_left
      intro z hz
      simp [work x z hz (h.segmentIso hz)]
    rw [hmap]
    exact e

/-- On functions on states, the transpose of the linear extension is precomposition. -/
def Intertwines (f : X → Y) (A : (X → W) → X → W) (B : (Y → W) → Y → W) : Prop :=
  ∀ k, A (k ∘ f) = B k ∘ f

theorem inverse_iff (f : X → Y) (A Z : (X → W) → X → W) (B U : (Y → W) → Y → W)
    (ha : ∀ k, A (Z k) = k) (hz : ∀ k, Z (A k) = k)
    (hb : ∀ k, B (U k) = k) (hu : ∀ k, U (B k) = k) :
    Intertwines f A B ↔ Intertwines f Z U := by
  constructor
  · intro h k
    have e := h (U k)
    rw [hb] at e
    rw [← e, hz]
  · intro h k
    have e := h (B k)
    rw [hu] at e
    rw [← e, ha]

end Hopfkin.Dissect.CheckpointMaps
