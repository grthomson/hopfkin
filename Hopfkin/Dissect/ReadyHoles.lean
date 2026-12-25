-- P17: holes at ready events. In a cell where every event that can run is running, the active
-- events are the minimal events of the unfinished part. Such a cell is determined by them, and
-- any antichain occurs (`readyEquiv`). Hence
--   * `readyGroup`:  F_P(A,Z,B) ≃ G_P(A, A ⊕ Z, B), where G_P(A,W,B) sums over these cells and
--                    has a `W` at each ready event (`eq:group`);
--   * `readyHoles`:  with finished and pending payloads of one type, the part of G_P with `k`
--                    ready events is the sum over antichains of size `k` of `k`-hole contexts;
--   * `readyDeriv`:  for `k = 1` this is the derivative, for every finite order;
--   * `readySubst`:  G of a composite puts an unfinished ready state of the block at each ready
--                    event of the outer order (blocks nonempty).
import Hopfkin.Dissect.Division

namespace Hopfkin.Dissect

variable {α : Type} {lt : α → α → Bool}

/-- a cell in which a pending event has an unfinished predecessor -/
def IsReady (lt : α → α → Bool) (c : α → Prog) : Prop :=
  IsCell lt c ∧ ∀ y, c y = .pending → ∃ x, lt x y = true ∧ c x ≠ .done

def IsAnti (lt : α → α → Bool) (R : Finset α) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, lt x y = false

/-! ### Ready events and antichains -/

section Anti
variable [Fintype α] [DecidableEq α]

/-- the ready events -/
def act (c : α → Prog) : Finset α := Finset.univ.filter fun x => c x = .active

/-- events in `R` are ready, those after `R` are pending, and all others are finished -/
def holes (lt : α → α → Bool) (R : Finset α) (x : α) : Prog :=
  if x ∈ R then .active else if ∃ r ∈ R, lt r x = true then .pending else .done

omit [Fintype α] in
theorem holes_active {R : Finset α} {x : α} : holes lt R x = .active ↔ x ∈ R := by
  unfold holes; split_ifs <;> simp_all

omit [Fintype α] in
theorem holes_done {R : Finset α} {x : α} :
    holes lt R x = .done ↔ x ∉ R ∧ ∀ r ∈ R, lt r x = false := by
  unfold holes; split_ifs <;> simp_all

theorem act_holes (R : Finset α) : act (holes lt R) = R := by
  ext x; simp [act, holes_active]

omit [DecidableEq α] in
theorem act_anti {c : α → Prog} (hc : IsCell lt c) : IsAnti lt (act c) := by
  intro x hx y hy
  simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  exact Cell.antichain ⟨c, hc⟩ hx hy

omit [Fintype α] in
theorem holes_ready (hs : IsStrict lt) {R : Finset α} (hR : IsAnti lt R) :
    IsReady lt (holes lt R) := by
  refine ⟨fun x y hxy hy => ?_, fun y hy => ?_⟩
  · have hn : ∀ r ∈ R, lt r y = false := by
      by_cases h : y ∈ R
      · exact fun r hr => hR r hr y h
      · intro r hr
        by_contra hc
        exact hy (by unfold holes; rw [if_neg h, if_pos ⟨r, hr, by simpa using hc⟩])
    refine holes_done.2 ⟨fun hx => by simp [hn x hx] at hxy, fun r hr => ?_⟩
    by_contra hc
    have := hs.2 r x y (by simpa using hc) hxy
    simp [hn r hr] at this
  · unfold holes at hy
    split_ifs at hy with h1 h2
    obtain ⟨r, hr, h⟩ := h2
    exact ⟨r, h, by rw [holes_active.2 hr]; simp⟩

omit [DecidableEq α] in
/-- below a pending event there is a ready one -/
theorem exists_active (hs : IsStrict lt) {c : α → Prog} (hc : IsReady lt c) {x : α}
    (hx : c x = .pending) : ∃ r, c r = .active ∧ lt r x = true := by
  classical
  obtain ⟨i, ⟨hi, hix⟩, hmin⟩ := OBif.exists_min_of_strict hs
    (fun r => c r ≠ .done ∧ lt r x = true) (by
      obtain ⟨r, h1, h2⟩ := hc.2 x hx; exact ⟨r, h2, h1⟩)
  refine ⟨i, ?_, hix⟩
  cases h : c i with
  | done => exact absurd h hi
  | active => rfl
  | pending =>
    obtain ⟨j, hj, hjd⟩ := hc.2 i h
    exact absurd ⟨hjd, hs.2 j i x hj hix⟩ (hmin j hj)

theorem holes_act (hs : IsStrict lt) {c : α → Prog} (hc : IsReady lt c) :
    holes lt (act c) = c := by
  funext x
  have hm : ∀ y, y ∈ act c ↔ c y = .active := fun y => by simp [act]
  cases h : c x with
  | active => exact holes_active.2 ((hm x).2 h)
  | pending =>
    obtain ⟨r, hr, hrx⟩ := exists_active hs hc h
    unfold holes
    rw [if_neg (by rw [hm, h]; simp), if_pos ⟨r, (hm r).2 hr, hrx⟩]
  | done =>
    refine holes_done.2 ⟨by rw [hm, h]; simp, fun r hr => ?_⟩
    by_contra hrx
    have := hc.1 r x (by simpa using hrx) (by rw [h]; simp)
    rw [(hm r).1 hr] at this; cases this

/-- **Ready states are antichains**: every antichain is the set of ready events of one state. -/
def readyEquiv (hs : IsStrict lt) : {c : α → Prog // IsReady lt c} ≃ {R : Finset α // IsAnti lt R} where
  toFun c := ⟨act c.1, act_anti c.2.1⟩
  invFun R := ⟨holes lt R.1, holes_ready hs R.2⟩
  left_inv c := Subtype.ext (holes_act hs c.2)
  right_inv R := Subtype.ext (act_holes R.1)

end Anti

/-! ### Payloads -/

/-- G_P(A,W,B): a ready state with a `B` at finished, a `W` at ready and an `A` at pending events -/
abbrev Ready (lt : α → α → Bool) (B W A : Type) : Type :=
  {f : α → Sig B W A // IsReady lt fun x => (f x).1}

/-- the states F_P(A,Z,B) as labelled functions; `G lt B Z A` in curried form (`payFun`) -/
abbrev States (lt : α → α → Bool) (B Z A : Type) : Type :=
  {f : α → Sig B Z A // IsCell lt fun x => (f x).1}

def payFun (lt : α → α → Bool) (B Z A : Type) : G lt B Z A ≃ States lt B Z A where
  toFun g := ⟨fun x => ⟨g.1.1 x, g.2 x⟩, g.1.2⟩
  invFun f := ⟨⟨fun x => (f.1 x).1, f.2⟩, fun x => (f.1 x).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Group
variable {A Z B : Type}

def unmark : Sig B (A ⊕ Z) A → Sig B Z A
  | ⟨.done, b⟩ => ⟨.done, b⟩
  | ⟨.active, .inl a⟩ => ⟨.pending, a⟩
  | ⟨.active, .inr z⟩ => ⟨.active, z⟩
  | ⟨.pending, a⟩ => ⟨.pending, a⟩

open Classical in
noncomputable def mark (e : Prop) : Sig B Z A → Sig B (A ⊕ Z) A
  | ⟨.done, b⟩ => ⟨.done, b⟩
  | ⟨.active, z⟩ => ⟨.active, .inr z⟩
  | ⟨.pending, a⟩ => if e then ⟨.active, .inl a⟩ else ⟨.pending, a⟩

theorem unmark_done (u : Sig B (A ⊕ Z) A) : (unmark u).1 = .done ↔ u.1 = .done := by
  obtain ⟨_ | _ | _, p⟩ := u
  · simp [unmark]
  · rcases p with _ | _ <;> simp [unmark]
  · simp [unmark]

theorem unmark_pending (u : Sig B (A ⊕ Z) A) (h : u.1 = .pending) : (unmark u).1 = .pending := by
  obtain ⟨_ | _ | _, p⟩ := u
  · cases h
  · cases h
  · rfl

theorem mark_pending {e : Prop} (he : ¬ e) (u : Sig B Z A) (h : u.1 = .pending) :
    (mark e u).1 = .pending := by
  obtain ⟨_ | _ | _, p⟩ := u
  · cases h
  · cases h
  · simp [mark, he]

theorem mark_ne_pending {e : Prop} (he : e) (u : Sig B Z A) : (mark e u).1 ≠ .pending := by
  obtain ⟨_ | _ | _, p⟩ := u <;> simp [mark, he]

theorem mark_done (e : Prop) (u : Sig B Z A) : (mark e u).1 = .done ↔ u.1 = .done := by
  rcases u with ⟨_ | _ | _, _⟩ <;> simp only [mark] <;> try split_ifs
  all_goals simp

theorem unmark_mark (e : Prop) (u : Sig B Z A) : unmark (mark e u) = u := by
  rcases u with ⟨_ | _ | _, _⟩ <;> simp only [mark] <;> try split_ifs
  all_goals rfl

/-- the predecessors of `x` have finished -/
def Before (lt : α → α → Bool) (c : α → Prog) (x : α) : Prop := ∀ y, lt y x = true → c y = .done

theorem mark_unmark {e : Prop} (u : Sig B (A ⊕ Z) A) (h1 : u.1 = .active → e)
    (h2 : u.1 = .pending → ¬ e) : mark e (unmark u) = u := by
  obtain ⟨_ | _ | _, p⟩ := u
  · rfl
  · have he := h1 rfl
    rcases p with _ | _ <;> simp [unmark, mark, he]
  · simp [unmark, mark, h2 rfl]

/-- **Grouping by the finished set** (`eq:group`): `F_P(A,Z,B) ≃ G_P(A, A ⊕ Z, B)`. -/
noncomputable def readyGroup (lt : α → α → Bool) (A Z B : Type) :
    G lt B Z A ≃ Ready lt B (A ⊕ Z) A :=
  (payFun lt B Z A).trans
  { toFun := fun f => ⟨fun x => mark (Before lt (fun x => (f.1 x).1) x) (f.1 x), by
      refine ⟨fun x y hxy hy => (mark_done _ _).2 ?_, fun y hy => ?_⟩
      · by_cases h : (f.1 y).1 = .pending
        · by_cases e : Before lt (fun x => (f.1 x).1) y
          · exact e x hxy
          · exact absurd (mark_pending e _ h) hy
        · exact f.2 x y hxy h
      · by_contra hn
        push_neg at hn
        have e : Before lt (fun x => (f.1 x).1) y := fun x hx => (mark_done _ _).1 (hn x hx)
        exact mark_ne_pending e _ hy⟩
    invFun := fun f => ⟨fun x => unmark (f.1 x), by
      intro x y hxy hy
      refine (unmark_done _).2 (f.2.1 x y hxy fun h => hy (unmark_pending _ h))⟩
    left_inv := fun f => Subtype.ext (funext fun x => unmark_mark _ _)
    right_inv := fun f => Subtype.ext (funext fun x => by
      refine mark_unmark _ (fun h y hy => (unmark_done _).2 (f.2.1 y x hy ?_)) fun h e => ?_
      · simp [h]
      · obtain ⟨y, hy, hd⟩ := f.2.2 x h
        exact hd ((unmark_done _).1 (e y hy))) }

end Group

/-! ### Holes -/

section Holes
variable [Fintype α] [DecidableEq α] {W X : Type}

omit [Fintype α] [DecidableEq α] in
theorem dite_heq {p : Prop} [Decidable p] {T : Type} (h : p) (a : p → T) (b : ¬ p → T) :
    HEq (dite p a b) (a h) := by rw [dif_pos h]

/-- a payload at each event, with ready set `R`: a `W` at each event of `R`, an `X` elsewhere -/
def fillHoles (R : Finset α) :
    {f : α → Sig X W X // (fun x => (f x).1) = holes lt R} ≃ (R → W) × ({x // x ∉ R} → X) where
  toFun f := ⟨fun x => cast (by rw [congrFun f.2 x.1, holes_active.2 x.2]; rfl) (f.1 x.1).2,
    fun x => cast (by
      rw [congrFun f.2 x.1]; unfold holes; rw [if_neg x.2]; split_ifs <;> rfl) (f.1 x.1).2⟩
  invFun g := ⟨fun x => ⟨holes lt R x, if h : x ∈ R
      then cast (by rw [holes_active.2 h]; rfl) (g.1 ⟨x, h⟩)
      else cast (by unfold holes; rw [if_neg h]; split_ifs <;> rfl) (g.2 ⟨x, h⟩)⟩, rfl⟩
  left_inv f := by
    refine Subtype.ext (funext fun x => Sigma.ext (congrFun f.2 x).symm ?_)
    by_cases h : x ∈ R <;> simp [h]
  right_inv g := by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · obtain ⟨x, hx⟩ := x
      have hx' : x ∈ R := hx
      exact eq_of_heq ((cast_heq _ _).trans ((dite_heq hx' _ _).trans (cast_heq _ _)))
    · simp only [dif_neg x.2, cast_cast, cast_eq]

/-- **Ready events as holes**: with finished and pending payloads of one type, the states with `k`
ready events are the `k`-hole contexts whose holes are pairwise incomparable. -/
def readyHoles (hs : IsStrict lt) (k : ℕ) :
    {f : Ready lt X W X // (act fun x => (f.1 x).1).card = k} ≃
      Σ R : {R : Finset α // IsAnti lt R ∧ R.card = k}, (R.1 → W) × ({x // x ∉ R.1} → X) :=
  Equiv.trans
    { toFun := fun f => ⟨⟨act fun x => (f.1.1 x).1, act_anti f.1.2.1, f.2⟩,
        ⟨f.1.1, (holes_act hs f.1.2).symm⟩⟩
      invFun := fun g => ⟨⟨g.2.1, by rw [g.2.2]; exact holes_ready hs g.1.2.1⟩, by
        rw [g.2.2, act_holes]; exact g.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨R, hR⟩, f, hf⟩
        have : (act fun x => (f x).1) = R := by rw [hf, act_holes]
        subst this
        rfl }
    (Equiv.sigmaCongrRight fun R :
      {R : Finset α // IsAnti lt R ∧ R.card = k} => fillHoles (lt := lt) (W := W) (X := X) R.1)

/-- singletons are the antichains of size one -/
noncomputable def singletons (hs : IsStrict lt) : α ≃ {R : Finset α // IsAnti lt R ∧ R.card = 1} :=
  Equiv.ofBijective (fun z => ⟨{z}, by
      intro x hx y hy
      rw [Finset.mem_singleton] at hx hy
      subst hx; subst hy; simpa using hs.1 _, Finset.card_singleton z⟩)
    ⟨fun a b h => Finset.singleton_injective (congrArg Subtype.val h), fun R => by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 R.2.2
      exact ⟨z, Subtype.ext hz.symm⟩⟩

/-- **The derivative, for every finite order**: with finished and pending payloads of one type, the
states with one ready event are the one-hole contexts, each with a `W` for its hole. -/
noncomputable def readyDeriv (hs : IsStrict lt) :
    {f : Ready lt X W X // (act fun x => (f.1 x).1).card = 1} ≃ Σ z : α, W × ({x // x ≠ z} → X) :=
  (readyHoles hs 1).trans <| ((Equiv.sigmaCongrLeft (singletons hs)).symm.trans
    (Equiv.sigmaCongrRight fun z => Equiv.prodCongr
      (Equiv.funUnique (({z} : Finset α)) W)
      (Equiv.arrowCongr (Equiv.subtypeEquivRight fun x => by simp [singletons]) (Equiv.refl X))))

end Holes

/-! ### Substitution -/

section Subst
variable {β : α → Type} [DecidableEq α] [Fintype α] [∀ i, Fintype (β i)]
  {lp : α → α → Bool} {lq : ∀ i, β i → β i → Bool} {A W B : Type}

omit [DecidableEq α] [Fintype α] in
theorem not_all_pending {γ : Type} [Fintype γ] [Nonempty γ] {l : γ → γ → Bool} (hs : IsStrict l)
    {c : γ → Prog} (hc : IsReady l c) : ¬ ∀ x, c x = .pending := by
  intro h
  obtain ⟨i, -, hi⟩ := OBif.exists_min_of_strict hs (fun _ => True) ⟨Classical.arbitrary γ, trivial⟩
  obtain ⟨j, hj, -⟩ := hc.2 i (h i)
  exact hi j hj trivial

omit [Fintype α] in
/-- a composite labelling is ready iff the classes of its blocks are, and each block is ready or
wholly pending -/
theorem ready_lex_iff (hne : ∀ i, Nonempty (β i)) (hp : IsStrict lp) (hq : ∀ i, IsStrict (lq i))
    (c : (Σ i, β i) → Prog) :
    IsReady (lexR lp lq) c ↔ IsReady lp (fun i => cls (blk c i)) ∧
      ∀ i, cls (blk c i) = .pending ∨ IsReady (lq i) (blk c i) := by
  have irr : ∀ i, lp i i = false := hp.1
  constructor
  · intro h
    obtain ⟨hb, ho⟩ := (isCell_lex_iff hne c).1 h.1
    refine ⟨⟨ho, fun j hj => ?_⟩, fun j => ?_⟩
    · haveI := hne j
      obtain ⟨y, -, hy⟩ := OBif.exists_min_of_strict (hq j) (fun _ => True)
        ⟨Classical.arbitrary _, trivial⟩
      obtain ⟨⟨i, x⟩, hx, hd⟩ := h.2 ⟨j, y⟩ ((cls_pending_iff _).1 hj y)
      by_cases e : i = j
      · subst e
        rw [lexR_same, irr, Bool.false_or] at hx
        exact absurd trivial (hy x hx)
      · rw [lexR_diff e] at hx
        exact ⟨i, hx, fun hc => hd ((cls_eq_done _).1 hc x)⟩
    · by_cases hj : cls (blk c j) = .pending
      · exact .inl hj
      · refine .inr ⟨hb j, fun y hy => ?_⟩
        obtain ⟨⟨i, x⟩, hx, hd⟩ := h.2 ⟨j, y⟩ hy
        by_cases e : i = j
        · subst e
          rw [lexR_same, irr, Bool.false_or] at hx
          exact ⟨x, hx, hd⟩
        · rw [lexR_diff e] at hx
          exact absurd ((cls_eq_done _).1 (ho i j hx hj) x) hd
  · rintro ⟨ho, hb⟩
    refine ⟨(isCell_lex_iff hne c).2 ⟨fun i => ?_, ho.1⟩, ?_⟩
    · rcases hb i with h | h
      · haveI := hne i
        exact fun x y _ hy => absurd ((cls_pending_iff _).1 h y) hy
      · exact h.1
    · rintro ⟨j, y⟩ hy
      by_cases hj : cls (blk c j) = .pending
      · obtain ⟨i, hi, hd⟩ := ho.2 j hj
        obtain ⟨x, hx⟩ := not_forall.1 fun h => hd ((cls_eq_done _).2 h)
        exact ⟨⟨i, x⟩, by simp [lexR, hi], hx⟩
      · obtain ⟨x, hx, hd⟩ := ((hb j).resolve_left hj).2 y hy
        exact ⟨⟨j, x⟩, by simp [lexR_same, hx], hd⟩

/-- the ready states of an order that are not finished: `G_Q(A,W,B)` without its summand `B^Q` -/
abbrev Unfinished {γ : Type} (l : γ → γ → Bool) (B W A : Type) : Type :=
  {f : Ready l B W A // ¬ ∀ x, (f.1 x).1 = .done}

/-- all events have one status -/
def constPay {γ : Type} (s : Prog) :
    {f : γ → Sig B W A // ∀ x, (f x).1 = s} ≃ (γ → Pay B W A s) where
  toFun f x := cast (by rw [f.2 x]) (f.1 x).2
  invFun g := ⟨fun x => ⟨s, g x⟩, fun _ => rfl⟩
  left_inv f := Subtype.ext (funext fun x => Sigma.ext (f.2 x).symm (by simp))
  right_inv _ := by simp

/-- what is stored in a block of each class -/
def blockPay {γ : Type} [Fintype γ] [Nonempty γ] {l : γ → γ → Bool} (hs : IsStrict l) :
    ∀ s, {f : γ → Sig B W A // cls (fun x => (f x).1) = s ∧
        (cls (fun x => (f x).1) = .pending ∨ IsReady l fun x => (f x).1)} ≃
      Pay (γ → B) (Unfinished l B W A) (γ → A) s
  | .done => (Equiv.subtypeEquivRight fun f => by
      rw [cls_eq_done]
      refine ⟨And.left, fun h => ⟨h, .inr ⟨fun x _ _ _ => h x, fun y hy => ?_⟩⟩⟩
      exact absurd ((h y).symm.trans hy) (by simp)).trans (constPay .done)
  | .pending => (Equiv.subtypeEquivRight fun f => by
      rw [cls_pending_iff]
      exact ⟨And.left, fun h => ⟨h, .inl h⟩⟩).trans (constPay .pending)
  | .active =>
    { toFun := fun f => ⟨⟨f.1, f.2.2.resolve_left (by rw [f.2.1]; simp)⟩, fun h => by
        have := (cls_eq_done _).2 h
        rw [f.2.1] at this; cases this⟩
      invFun := fun f => ⟨f.1.1, by
        have h1 := not_all_pending hs f.1.2
        have h2 := f.2
        exact ⟨by unfold cls; rw [if_neg h2, if_neg h1], .inr f.1.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Substitution**: a ready state of the composite is a ready state of the outer order with all
results of the block at each finished event, an unfinished ready state of the block at each
ready event, and all inputs of the block at each pending event. -/
def readySubst (hne : ∀ i, Nonempty (β i)) (hp : IsStrict lp) (hq : ∀ i, IsStrict (lq i)) :
    Ready (lexR lp lq) B W A ≃ Σ c : {c : α → Prog // IsReady lp c},
      ∀ i, Pay (β i → B) (Unfinished (lq i) B W A) (β i → A) (c.1 i) :=
  Equiv.trans
    { toFun := fun f => ⟨⟨fun i => cls (blk (fun u => (f.1 u).1) i),
          ((ready_lex_iff hne hp hq _).1 f.2).1⟩,
        fun i => ⟨fun x => f.1 ⟨i, x⟩, rfl, ((ready_lex_iff hne hp hq _).1 f.2).2 i⟩⟩
      invFun := fun g => ⟨fun u => (g.2 u.1).1 u.2, (ready_lex_iff hne hp hq _).2 ⟨by
          have : (fun i => cls (blk (fun u : Σ i, β i => ((g.2 u.1).1 u.2).1) i)) = g.1.1 :=
            funext fun i => (g.2 i).2.1
          rw [this]; exact g.1.2, fun i => (g.2 i).2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨c, hc⟩, g⟩
        have : (fun i => cls (fun x => ((g i).1 x).1)) = c := funext fun i => (g i).2.1
        refine Sigma.ext (Subtype.ext this) (Function.hfunext rfl fun i j hij => ?_)
        cases hij
        exact (Subtype.heq_iff_coe_eq fun f : β i → Sig B W A => iff_of_eq (congrArg
          (fun s => cls (fun x => (f x).1) = s ∧
            (cls (fun x => (f x).1) = .pending ∨ IsReady (lq i) fun x => (f x).1))
          (congrFun this i))).2 rfl }
    (Equiv.sigmaCongrRight fun c : {c : α → Prog // IsReady lp c} =>
      Equiv.piCongrRight fun i => haveI := hne i; blockPay (hq i) (c.1 i))

end Subst

end Hopfkin.Dissect
