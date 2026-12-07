-- Prunings by address (occurrences, not predicates): completeness/duality of Δ and Assemble.
import Hopfkin.Hyper.Prune

namespace Hopfkin

/-- an address: the path of child indices from the root -/
abbrev Addr := List Nat

/-- the addresses below child `i`, with the leading `i` removed -/
def subA (i : Nat) (c : List Addr) : List Addr :=
  c.filterMap fun a => match a with
    | j :: rest => if j = i then some rest else none
    | [] => none

/-- **Prune by address.** Cut the subterms at the addresses `c` (an antichain), numbering the
punctures from `n` left to right; return the trunk and the pieces in puncture order. -/
def pruneA (c : List Addr) (n : Nat) (t : Tm) : Tm × List Tm :=
  if ([] : Addr) ∈ c then (.hole n ∅, [t]) else
  match t with
  | .pair a b =>
      let r := pruneA (subA 0 c) n a; let s := pruneA (subA 1 c) (n + r.2.length) b
      (.pair r.1 s.1, r.2 ++ s.2)
  | .letbox k x a b =>
      let r := pruneA (subA 0 c) n a; let s := pruneA (subA 1 c) (n + r.2.length) b
      (.letbox k x r.1 s.1, r.2 ++ s.2)
  | .ite q a b =>
      let r := pruneA (subA 0 c) n a; let s := pruneA (subA 1 c) (n + r.2.length) b
      (.ite q r.1 s.1, r.2 ++ s.2)
  | .app a b =>
      let r := pruneA (subA 0 c) n a; let s := pruneA (subA 1 c) (n + r.2.length) b
      (.app r.1 s.1, r.2 ++ s.2)
  | .beta x a b =>
      let r := pruneA (subA 0 c) n a; let s := pruneA (subA 1 c) (n + r.2.length) b
      (.beta x r.1 s.1, r.2 ++ s.2)
  | .box a => let r := pruneA (subA 0 c) n a; (.box r.1, r.2)
  | .eff k a => let r := pruneA (subA 0 c) n a; (.eff k r.1, r.2)
  | .rep b k x a => let r := pruneA (subA 0 c) n a; (.rep b k x r.1, r.2)
  | .lam x a => let r := pruneA (subA 0 c) n a; (.lam x r.1, r.2)
  | .opn a => let r := pruneA (subA 0 c) n a; (.opn r.1, r.2)
  | t => (t, [])

/-- the addresses of the punctures (holes named `≥ base`) of a trunk -/
def punctAddrs (base : Nat) : Tm → List Addr
  | .hole w _ => if base ≤ w then [[]] else []
  | .pair a b => (punctAddrs base a).map (0 :: ·) ++ (punctAddrs base b).map (1 :: ·)
  | .letbox _ _ a b => (punctAddrs base a).map (0 :: ·) ++ (punctAddrs base b).map (1 :: ·)
  | .ite _ a b => (punctAddrs base a).map (0 :: ·) ++ (punctAddrs base b).map (1 :: ·)
  | .app a b => (punctAddrs base a).map (0 :: ·) ++ (punctAddrs base b).map (1 :: ·)
  | .beta _ a b => (punctAddrs base a).map (0 :: ·) ++ (punctAddrs base b).map (1 :: ·)
  | .box a => (punctAddrs base a).map (0 :: ·)
  | .eff _ a => (punctAddrs base a).map (0 :: ·)
  | .rep _ _ _ a => (punctAddrs base a).map (0 :: ·)
  | .lam _ a => (punctAddrs base a).map (0 :: ·)
  | .opn a => (punctAddrs base a).map (0 :: ·)
  | _ => []

/-- A *canonical* trunk: its punctures (holes `≥ base`) are named `n, n+1, …` left to right,
each once, with the empty instance (canonical puncture naming). -/
def Canon (base : Nat) : Nat → Tm → Prop
  | n, .hole w i => base ≤ w → w = n ∧ i = ∅
  | n, .pair a b => Canon base n a ∧ Canon base (n + (punctAddrs base a).length) b
  | n, .letbox _ _ a b => Canon base n a ∧ Canon base (n + (punctAddrs base a).length) b
  | n, .ite _ a b => Canon base n a ∧ Canon base (n + (punctAddrs base a).length) b
  | n, .app a b => Canon base n a ∧ Canon base (n + (punctAddrs base a).length) b
  | n, .beta _ a b => Canon base n a ∧ Canon base (n + (punctAddrs base a).length) b
  | n, .box a => Canon base n a
  | n, .eff _ a => Canon base n a
  | n, .rep _ _ _ a => Canon base n a
  | n, .lam _ a => Canon base n a
  | n, .opn a => Canon base n a
  | _, _ => True

theorem subA_map (i j : Nat) (A : List Addr) :
    subA i (A.map (j :: ·)) = if j = i then A else [] := by
  induction A with
  | nil => simp [subA]
  | cons a A ih => by_cases h : j = i <;> simp_all [subA]

theorem subA_append (i : Nat) (A B : List Addr) : subA i (A ++ B) = subA i A ++ subA i B := by
  simp [subA, List.filterMap_append]

theorem nil_not_mem_map (j : Nat) (A : List Addr) : ([] : Addr) ∉ A.map (j :: ·) := by simp

private theorem split_hyps {F : Nat → Option Tm} {n : Nat} {Ps : List Tm} {ka : Nat}
    (hF : ∀ j, j < Ps.length → F (n + j) = Ps[j]?) :
    (∀ j, j < (Ps.take ka).length → F (n + j) = (Ps.take ka)[j]?) ∧
    (∀ j, j < (Ps.drop ka).length → F (n + ka + j) = (Ps.drop ka)[j]?) := by
  constructor
  · intro j hj
    simp only [List.length_take] at hj
    rw [hF j (by omega), List.getElem?_take_of_lt (by omega)]
  · intro j hj
    simp only [List.length_drop] at hj
    rw [Nat.add_assoc, hF (ka + j) (by omega), List.getElem?_drop]

/-- **Completeness (duality of Δ and Assemble).** Every canonical factorisation arises from a
pruning: if `π = Assemble(R, Ps)`, i.e. `π` is the trunk `R` with its punctures filled by the
pieces `Ps` (and its other holes untouched), then pruning `π` at `R`'s puncture addresses gives
back exactly `(R, Ps)`. With `assemble_distribute` (Assemble ∘ Distribute = id) this makes
Distribute and Assemble mutually inverse between canonical factorisations and prunings. -/
theorem prune_complete (base : Nat) : ∀ (R : Tm) (n : Nat) (F : Nat → Option Tm) (Ps : List Tm),
    Canon base n R → (∀ w ∈ holeNames R, w < base → F w = none) →
    Ps.length = (punctAddrs base R).length → (∀ j, j < Ps.length → F (n + j) = Ps[j]?) →
    pruneA (punctAddrs base R) n (plug F R) = (R, Ps) := by
  intro R
  induction R with
  | hole w i =>
    intro n F Ps hc hH hl hF
    by_cases hw : base ≤ w
    · obtain ⟨rfl, rfl⟩ := hc hw
      simp only [punctAddrs, hw, ↓reduceIte, List.length_singleton] at hl
      obtain ⟨P, rfl⟩ : ∃ P, Ps = [P] := by
        match Ps, hl with
        | [P], _ => exact ⟨P, rfl⟩
      have hP := hF 0 (by simp)
      simp only [Nat.add_zero, List.getElem?_cons_zero] at hP
      simp only [punctAddrs, hw, ↓reduceIte, plug, hP, transport_empty]
      rw [pruneA.eq_def]; simp
    · have hn : F w = none := hH w (by simp [holeNames]) (by omega)
      simp only [punctAddrs, hw, ↓reduceIte, List.length_nil, List.length_eq_zero_iff] at hl
      subst hl
      rw [pruneA.eq_def]
      simp [punctAddrs, hw, plug, hn]
  | pair a b iha ihb =>
    intro n F Ps hc hH hl hF
    simp only [punctAddrs, List.length_append, List.length_map] at hl
    obtain ⟨h1, h2⟩ := split_hyps (ka := (punctAddrs base a).length) hF
    have ea := iha n F (Ps.take _) hc.1 (fun w hw => hH w (by simp [holeNames, hw]))
      (by simp; omega) h1
    have eb := ihb _ F (Ps.drop _) hc.2 (fun w hw => hH w (by simp [holeNames, hw]))
      (by simp; omega) h2
    rw [pruneA.eq_def]
    simp only [punctAddrs, List.mem_append, nil_not_mem_map, or_self, ↓reduceIte, plug,
      subA_append, subA_map, show (1 : Nat) ≠ 0 from by decide,
      show (0 : Nat) ≠ 1 from by decide, List.append_nil, List.nil_append, ea]
    have hlen : (Ps.take (punctAddrs base a).length).length = (punctAddrs base a).length := by
      simp; omega
    simp only [hlen, eb, List.take_append_drop]
  | letbox k x a b iha ihb =>
    intro n F Ps hc hH hl hF
    simp only [punctAddrs, List.length_append, List.length_map] at hl
    obtain ⟨h1, h2⟩ := split_hyps (ka := (punctAddrs base a).length) hF
    have ea := iha n F (Ps.take _) hc.1 (fun w hw => hH w (by simp [holeNames, hw]))
      (by simp; omega) h1
    have eb := ihb _ F (Ps.drop _) hc.2 (fun w hw => hH w (by simp [holeNames, hw]))
      (by simp; omega) h2
    rw [pruneA.eq_def]
    simp only [punctAddrs, List.mem_append, nil_not_mem_map, or_self, ↓reduceIte, plug,
      subA_append, subA_map, show (1 : Nat) ≠ 0 from by decide,
      show (0 : Nat) ≠ 1 from by decide, List.append_nil, List.nil_append, ea]
    have hlen : (Ps.take (punctAddrs base a).length).length = (punctAddrs base a).length := by
      simp; omega
    simp only [hlen, eb, List.take_append_drop]
  | ite q a b iha ihb =>
    intro n F Ps hc hH hl hF
    simp only [punctAddrs, List.length_append, List.length_map] at hl
    obtain ⟨h1, h2⟩ := split_hyps (ka := (punctAddrs base a).length) hF
    have ea := iha n F (Ps.take _) hc.1 (fun w hw => hH w (by simp [holeNames, hw]))
      (by simp; omega) h1
    have eb := ihb _ F (Ps.drop _) hc.2 (fun w hw => hH w (by simp [holeNames, hw]))
      (by simp; omega) h2
    rw [pruneA.eq_def]
    simp only [punctAddrs, List.mem_append, nil_not_mem_map, or_self, ↓reduceIte, plug,
      subA_append, subA_map, show (1 : Nat) ≠ 0 from by decide,
      show (0 : Nat) ≠ 1 from by decide, List.append_nil, List.nil_append, ea]
    have hlen : (Ps.take (punctAddrs base a).length).length = (punctAddrs base a).length := by
      simp; omega
    simp only [hlen, eb, List.take_append_drop]
  | app a b iha ihb =>
    intro n F Ps hc hH hl hF
    simp only [punctAddrs, List.length_append, List.length_map] at hl
    obtain ⟨h1, h2⟩ := split_hyps (ka := (punctAddrs base a).length) hF
    have ea := iha n F (Ps.take _) hc.1 (fun w hw => hH w (by simp [holeNames, hw]))
      (by simp; omega) h1
    have eb := ihb _ F (Ps.drop _) hc.2 (fun w hw => hH w (by simp [holeNames, hw]))
      (by simp; omega) h2
    rw [pruneA.eq_def]
    simp only [punctAddrs, List.mem_append, nil_not_mem_map, or_self, ↓reduceIte, plug,
      subA_append, subA_map, show (1 : Nat) ≠ 0 from by decide,
      show (0 : Nat) ≠ 1 from by decide, List.append_nil, List.nil_append, ea]
    have hlen : (Ps.take (punctAddrs base a).length).length = (punctAddrs base a).length := by
      simp; omega
    simp only [hlen, eb, List.take_append_drop]
  | beta x a b iha ihb =>
    intro n F Ps hc hH hl hF
    simp only [punctAddrs, List.length_append, List.length_map] at hl
    obtain ⟨h1, h2⟩ := split_hyps (ka := (punctAddrs base a).length) hF
    have ea := iha n F (Ps.take _) hc.1 (fun w hw => hH w (by simp [holeNames, hw]))
      (by simp; omega) h1
    have eb := ihb _ F (Ps.drop _) hc.2 (fun w hw => hH w (by simp [holeNames, hw]))
      (by simp; omega) h2
    rw [pruneA.eq_def]
    simp only [punctAddrs, List.mem_append, nil_not_mem_map, or_self, ↓reduceIte, plug,
      subA_append, subA_map, show (1 : Nat) ≠ 0 from by decide,
      show (0 : Nat) ≠ 1 from by decide, List.append_nil, List.nil_append, ea]
    have hlen : (Ps.take (punctAddrs base a).length).length = (punctAddrs base a).length := by
      simp; omega
    simp only [hlen, eb, List.take_append_drop]
  | box a ih =>
    intro n F Ps hc hH hl hF
    simp only [punctAddrs, List.length_map] at hl
    have ea := ih n F Ps hc (fun w hw => hH w (by simpa [holeNames] using hw)) hl hF
    rw [pruneA.eq_def]
    simp only [punctAddrs, nil_not_mem_map, ↓reduceIte, plug, subA_map, ea]
  | eff k a ih =>
    intro n F Ps hc hH hl hF
    simp only [punctAddrs, List.length_map] at hl
    have ea := ih n F Ps hc (fun w hw => hH w (by simpa [holeNames] using hw)) hl hF
    rw [pruneA.eq_def]
    simp only [punctAddrs, nil_not_mem_map, ↓reduceIte, plug, subA_map, ea]
  | rep b k x a ih =>
    intro n F Ps hc hH hl hF
    simp only [punctAddrs, List.length_map] at hl
    have ea := ih n F Ps hc (fun w hw => hH w (by simpa [holeNames] using hw)) hl hF
    rw [pruneA.eq_def]
    simp only [punctAddrs, nil_not_mem_map, ↓reduceIte, plug, subA_map, ea]
  | lam x a ih =>
    intro n F Ps hc hH hl hF
    simp only [punctAddrs, List.length_map] at hl
    have ea := ih n F Ps hc (fun w hw => hH w (by simpa [holeNames] using hw)) hl hF
    rw [pruneA.eq_def]
    simp only [punctAddrs, nil_not_mem_map, ↓reduceIte, plug, subA_map, ea]
  | opn a ih =>
    intro n F Ps hc hH hl hF
    simp only [punctAddrs, List.length_map] at hl
    have ea := ih n F Ps hc (fun w hw => hH w (by simpa [holeNames] using hw)) hl hF
    rw [pruneA.eq_def]
    simp only [punctAddrs, nil_not_mem_map, ↓reduceIte, plug, subA_map, ea]
  | const k =>
    intro n F Ps _ _ hl _
    simp only [punctAddrs, List.length_nil, List.length_eq_zero_iff] at hl; subst hl
    rw [pruneA.eq_def]; simp [punctAddrs, plug]
  | var x =>
    intro n F Ps _ _ hl _
    simp only [punctAddrs, List.length_nil, List.length_eq_zero_iff] at hl; subst hl
    rw [pruneA.eq_def]; simp [punctAddrs, plug]
  | fam w i =>
    intro n F Ps _ _ hl _
    simp only [punctAddrs, List.length_nil, List.length_eq_zero_iff] at hl; subst hl
    rw [pruneA.eq_def]; simp [punctAddrs, plug]

/-! ## The bialgebra law: Distribute is compatible with Mix -/

/-- the addresses of trees after the first, re-indexed -/
def shiftDown (c : List Addr) : List Addr :=
  c.filterMap fun a => match a with
    | (j + 1) :: rest => some (j :: rest)
    | _ => none

/-- **Distribute on a forest** (a hypersequent of components): addresses begin with the tree
index; punctures are numbered left to right across the forest. -/
def pruneF (c : List Addr) (n : Nat) : List Tm → List Tm × List Tm
  | [] => ([], [])
  | t :: ts =>
      let r := pruneA (subA 0 c) n t
      let s := pruneF (shiftDown c) (n + r.2.length) ts
      (r.1 :: s.1, r.2 ++ s.2)

/-- Mix of two distributed states: juxtapose the trunks, concatenate the pieces -/
def mixS (a b : List Tm × List Tm) : List Tm × List Tm := (a.1 ++ b.1, a.2 ++ b.2)

/-- the addresses into the first `k` trees -/
def leftA (k : Nat) (c : List Addr) : List Addr :=
  c.filter fun a => match a with
    | j :: _ => decide (j < k)
    | [] => false

/-- the addresses into the trees from the `k`-th on, re-indexed -/
def rightA (k : Nat) (c : List Addr) : List Addr :=
  c.filterMap fun a => match a with
    | j :: rest => if k ≤ j then some ((j - k) :: rest) else none
    | [] => none

theorem rightA_zero_cons_nil (c : List Addr) : rightA 0 ([] :: c) = rightA 0 c := by
  simp [rightA]

theorem rightA_zero_cons (j : Nat) (r : Addr) (c : List Addr) :
    rightA 0 ((j :: r) :: c) = (j :: r) :: rightA 0 c := by
  simp [rightA]

theorem subA_rightA_zero (c : List Addr) : subA 0 (rightA 0 c) = subA 0 c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rcases a with _ | ⟨j, r⟩
    · rw [rightA_zero_cons_nil, ih]; simp [subA]
    · rw [rightA_zero_cons]; simp only [subA] at ih ⊢; simp only [List.filterMap_cons, ih]

theorem shiftDown_rightA_zero (c : List Addr) : shiftDown (rightA 0 c) = shiftDown c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rcases a with _ | ⟨j, r⟩
    · rw [rightA_zero_cons_nil, ih]; simp [shiftDown]
    · rw [rightA_zero_cons]; simp only [shiftDown] at ih ⊢; simp only [List.filterMap_cons, ih]

theorem subA_leftA (k : Nat) (c : List Addr) : subA 0 (leftA (k + 1) c) = subA 0 c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rcases a with _ | ⟨j, r⟩
    · simp_all [subA, leftA]
    · by_cases hj : j = 0
      · subst hj; simp_all [subA, leftA]
      · by_cases hk : j < k + 1 <;> simp_all [subA, leftA]

theorem shiftDown_leftA (k : Nat) (c : List Addr) :
    shiftDown (leftA (k + 1) c) = leftA k (shiftDown c) := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rcases a with _ | ⟨_ | j, r⟩
    · simp_all [shiftDown, leftA]
    · simp_all [shiftDown, leftA]
    · by_cases hk : j < k <;> simp_all [shiftDown, leftA]

theorem rightA_succ (k : Nat) (c : List Addr) : rightA (k + 1) c = rightA k (shiftDown c) := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rcases a with _ | ⟨_ | j, r⟩
    · simp_all [shiftDown, rightA]
    · simp_all [shiftDown, rightA]
    · by_cases hk : k ≤ j
      · simp_all [shiftDown, rightA, show k + 1 ≤ j + 1 from by omega]
      · simp_all [shiftDown, rightA, show ¬ (k + 1 ≤ j + 1) from by omega]

theorem pruneF_rightA_zero (c : List Addr) (n : Nat) (Gs : List Tm) :
    pruneF (rightA 0 c) n Gs = pruneF c n Gs := by
  cases Gs with
  | nil => rfl
  | cons t ts => simp only [pruneF, subA_rightA_zero, shiftDown_rightA_zero]

/-- **The bialgebra law (Δ(F·G) = Δ(F)·Δ(G)).** Distributing a Mix of two forests is the Mix of
their distributions: the pruning splits into a pruning of each forest, and the second forest's
punctures are numbered after the first's. -/
theorem pruneF_mix : ∀ (Fs : List Tm) (c : List Addr) (n : Nat) (Gs : List Tm),
    pruneF c n (Fs ++ Gs) =
      mixS (pruneF (leftA Fs.length c) n Fs)
        (pruneF (rightA Fs.length c) (n + (pruneF (leftA Fs.length c) n Fs).2.length) Gs)
  | [], c, n, Gs => by simp [mixS, pruneF, pruneF_rightA_zero]
  | t :: Fs, c, n, Gs => by
    have ih := pruneF_mix Fs (shiftDown c) (n + (pruneA (subA 0 c) n t).2.length) Gs
    simp only [List.cons_append, pruneF, ih, mixS, List.length_cons, subA_leftA,
      shiftDown_leftA, rightA_succ, List.length_append, List.cons_append, List.append_assoc,
      Nat.add_assoc]

/-- re-index addresses into the second forest -/
def upA (k : Nat) (c : List Addr) : List Addr :=
  c.map fun a => match a with
    | j :: rest => (j + k) :: rest
    | [] => []

/-- **Prunings of a Mix are pairs of prunings.** Splitting and re-joining are inverse: a pruning
of the first forest (addresses into its `k` trees) together with a pruning of the second (no
root addresses: a forest has no root) gives a pruning of the juxtaposition that splits back. -/
theorem leftA_join (k : Nat) (c₁ c₂ : List Addr)
    (h₁ : ∀ a ∈ c₁, ∃ j r, a = j :: r ∧ j < k) (h₂ : ∀ a ∈ c₂, a ≠ []) :
    leftA k (c₁ ++ upA k c₂) = c₁ ∧ rightA k (c₁ ++ upA k c₂) = c₂ := by
  constructor
  · rw [leftA, List.filter_append]
    have e1 : c₁.filter (fun a => match a with | j :: _ => decide (j < k) | [] => false) = c₁ := by
      apply List.filter_eq_self.mpr
      intro a ha; obtain ⟨j, r, rfl, hj⟩ := h₁ a ha; simp [hj]
    have e2 : (upA k c₂).filter (fun a => match a with | j :: _ => decide (j < k) | [] => false)
        = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      simp only [upA, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      rcases b with _ | ⟨j, r⟩
      · exact absurd rfl (h₂ _ hb)
      · simp
    rw [e1, e2, List.append_nil]
  · rw [rightA, List.filterMap_append]
    have e1 : c₁.filterMap (fun a => match a with
        | j :: rest => if k ≤ j then some ((j - k) :: rest) else none | [] => none) = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro a ha; obtain ⟨j, r, rfl, hj⟩ := h₁ a ha; simp [show ¬ k ≤ j from by omega]
    have e2 : (upA k c₂).filterMap (fun a => match a with
        | j :: rest => if k ≤ j then some ((j - k) :: rest) else none | [] => none) = c₂ := by
      clear e1 h₁
      induction c₂ with
      | nil => rfl
      | cons b c₂ ih =>
        rcases b with _ | ⟨j, r⟩
        · exact absurd rfl (h₂ [] (by simp))
        · simp only [upA, List.map_cons] at ih ⊢
          simp [ih (fun a ha => h₂ a (by simp [ha]))]
    rw [e1, e2, List.nil_append]

end Hopfkin
