-- P17, Δ9 C1: cells as a precubical set. A precubical set (an HDA without labels) is given here
-- with *named* coordinates: each cell has a set of active coordinates, and each active coordinate
-- has a lower face (unstart) and an upper face (terminate); faces at different coordinates commute
-- (`PreCub`). Ordering each cell's coordinates by a fixed linear order on the positions gives the
-- usual indexed precubical identities.
--   * `cellCub`: Cell P with unstart / terminate is a precubical set (a sub-precubical set of the
--     cube on the positions of P, cut out by the homomorphism condition of item 4(a)).
--   * Universal property (the C1 question): an execution of P is a track, a run of the machine,
--     and a run moves every coordinate up (pending → active → done) (`step_mono`), so the cells
--     of one run are pointwise comparable (`run_chain`). For the 2+2 order (a < b, c < d) the two
--     maximal cells (c done, a d active) and (a done, b c active) are incomparable (`two_two`), so
--     no execution passes through both: Cell(2+2) is not the track object of one execution.
-- Finding (see `specs/P17-exploration.md`, C1): Cell P is the track object of one execution iff P
-- is an interval order (maximal cells form a chain: Helly property of intervals), and in general it
-- is the union of the cells of P's interval extensions, one track object per ST-trace class.
-- Smallest counterexample: 2+2.
import Hopfkin.Dissect.Machine

namespace Hopfkin.Dissect

/-- a precubical set with named coordinates -/
structure PreCub (ι : Type) [DecidableEq ι] where
  X : Type
  act : X → ι → Bool
  face : X → ι → Bool → X
  act_face : ∀ x i ε j, act x i = true → act (face x i ε) j = (act x j && decide (j ≠ i))
  face_comm : ∀ x i j ε η, i ≠ j → act x i = true → act x j = true →
    face (face x i ε) j η = face (face x j η) i ε

variable {α : Type} [DecidableEq α] {lt : α → α → Bool}

/-- the face of a cell at a coordinate: terminate (`true`) or unstart (`false`) if active -/
def cellFace (c : Cell lt) (i : α) (ε : Bool) : Cell lt :=
  if h : c.1 i = .active then (if ε then c.terminate i h else c.unstart i h) else c

theorem cellFace_val (c : Cell lt) (i : α) (ε : Bool) (h : c.1 i = .active) :
    (cellFace c i ε).1 = Function.update c.1 i (if ε then .done else .pending) := by
  unfold cellFace; rw [dif_pos h]; cases ε <;> rfl

/-- **Cell P is a precubical set** -/
def cellCub (lt : α → α → Bool) : PreCub α where
  X := Cell lt
  act c i := c.1 i == .active
  face := cellFace
  act_face c i ε j h := by
    have h' : c.1 i = .active := by simpa using h
    rw [cellFace_val c i ε h']
    by_cases hj : j = i
    · subst hj; cases ε <;> simp
    · simp [hj]
  face_comm c i j ε η hij hi hj := by
    have hi' : c.1 i = .active := by simpa using hi
    have hj' : c.1 j = .active := by simpa using hj
    apply Subtype.ext
    have a1 : (cellFace c i ε).1 j = .active := by
      rw [cellFace_val c i ε hi', Function.update_of_ne (Ne.symm hij)]; exact hj'
    have a2 : (cellFace c j η).1 i = .active := by
      rw [cellFace_val c j η hj', Function.update_of_ne hij]; exact hi'
    rw [cellFace_val _ j η a1, cellFace_val _ i ε a2, cellFace_val c i ε hi', cellFace_val c j η hj']
    exact Function.update_comm hij _ _ _

/-- pointwise progress order on states -/
def Ahead' (c c' : α → Prog) : Prop := ∀ i, (c i).rank ≤ (c' i).rank

/-- every machine move moves one coordinate up -/
theorem step_mono {H : α → Bool} {c c' : α → Prog} (h : MStep lt H c c') : Ahead' c c' := by
  intro i
  cases h with
  | start x hx _ _ =>
    by_cases e : i = x
    · subst e; simp [hx, Prog.rank]
    · simp [Function.update_of_ne e]
  | finish x hx =>
    by_cases e : i = x
    · subst e; simp [hx, Prog.rank]
    · simp [Function.update_of_ne e]

instance : Trans (@Ahead' α) (@Ahead' α) (@Ahead' α) := ⟨fun h₁ h₂ i => (h₁ i).trans (h₂ i)⟩

/-- **the states of one run are pointwise comparable** -/
theorem run_chain {H : α → Bool} {l : List (α → Prog)} (h : l.IsChain (MStep lt H)) :
    l.Pairwise Ahead' :=
  List.isChain_iff_pairwise.1 (List.IsChain.imp (fun _ _ => step_mono) h)

theorem pairwise_mem_or {β : Type} {R : β → β → Prop} (hr : ∀ a, R a a) :
    ∀ {l : List β}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → R a b ∨ R b a
  | [], _, _, _, ha, _ => absurd ha List.not_mem_nil
  | _ :: _, h, _, _, ha, hb => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha2 <;> rcases List.mem_cons.1 hb with rfl | hb2
    · exact .inl (hr _)
    · exact .inl (h.1 _ hb2)
    · exact .inr (h.1 _ ha2)
    · exact pairwise_mem_or hr h.2 ha2 hb2

/-- 2+2 on `Fin 4`: `a = 0 < b = 1`, `c = 2 < d = 3` -/
def twoTwoC : Fin 4 → Fin 4 → Bool := fun i j => (i == 0 && j == 1) || (i == 2 && j == 3)

/-- its two crossing maximal cells: (c done, a d active) and (a done, b c active) -/
def m₁ : Fin 4 → Prog := fun i => [Prog.active, .pending, .done, .active].getD i.1 .pending
def m₂ : Fin 4 → Prog := fun i => [Prog.done, .active, .active, .pending].getD i.1 .pending

/-- the two are cells and are incomparable -/
theorem two_two : IsCell twoTwoC m₁ ∧ IsCell twoTwoC m₂ ∧ ¬ Ahead' m₁ m₂ ∧ ¬ Ahead' m₂ m₁ := by
  unfold IsCell Ahead'; decide

/-- **no execution of 2+2 passes through both** -/
theorem two_two_runs {H : Fin 4 → Bool} {l : List (Fin 4 → Prog)} (h : l.IsChain (MStep twoTwoC H)) :
    ¬ (m₁ ∈ l ∧ m₂ ∈ l) := by
  rintro ⟨h₁, h₂⟩
  rcases pairwise_mem_or (fun _ _ => le_refl _) (run_chain h) h₁ h₂ with h | h
  · exact two_two.2.2.1 h
  · exact two_two.2.2.2 h

end Hopfkin.Dissect
