-- P17 machine: the frame machine of the draft `paper/P17-machine-20261223`. A machine slot (`MS`)
-- is the tree of frames seen from a slot: a fresh subtree, a pending frame with one slot per
-- child, a started frame holding its arguments, or a result. A step (`FStep`) expands a fresh
-- subtree into a frame with fresh slots, starts a frame whose slots all hold results, finishes a
-- started frame, or acts inside an enabled slot (one whose predecessors in the shape order hold
-- results, if it is fresh). `MS.read` gives the state of the parallel catamorphism
-- (`RecursiveRun.PS`); a pending frame whose slots all read as fresh reads as a fresh subtree.
-- Results, for frames reached from a fresh tree (`MS.Ok`):
-- * every step keeps the reading or is one step of `Step` (`fstep_read`); expansions keep it;
-- * every step of `Step` from a reading is a run of reading-preserving steps followed by one
--   step (`fstep_complete`), so the readings of machine runs are exactly the runs of `Step`
--   (`mreach_sound`, `mreach_complete`);
-- * rebuilding (`PS.toMS`) is inverted by reading on reachable states (`restore_reach`);
-- * every step lowers `MS.size` by one, and `MS.size` of a rebuilt state is `size`, three per
--   fresh node (`fstep_size`, `toMS_size`); so with strict shape orders a run that cannot
--   continue has taken exactly `size x` steps and holds `cata φ v` (`complete_mrun`,
--   `complete_fresh`).
-- Not shown here: the description of the configurations by cuts of the task order (paper).
import Hopfkin.Dissect.RecursiveRun
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Hopfkin.Dissect
namespace OBif

open Function

variable {F : OBif} {A B : Type}

variable (F A B) in
/-- machine slots: a fresh subtree, a pending frame, a started frame, or a result -/
inductive MS
  | fresh (v : F.Mu A)
  | frame (s : F.Sh) (e : F.El s → A) (k : F.Rec s → MS)
  | started (x : F.Obj A B)
  | res (b : B)

/-- the status of a slot -/
def MS.st : MS F A B → Prog
  | .fresh _ => .pending
  | .res _ => .done
  | _ => .active

theorem MS.st_done_iff {m : MS F A B} : m.st = .done ↔ ∃ b, m = .res b := by
  cases m <;> simp [MS.st]

/-- the subtree of a fresh state -/
def PS.pendOf : PS F A B → Option (F.Mu A)
  | .pend v => some v
  | .run _ => none
  | .wait _ _ _ => none
  | .done _ => none

theorem PS.eq_pend_get {x : PS F A B} (h : x.pendOf.isSome) : x = .pend (x.pendOf.get h) := by
  cases x with
  | pend v => rfl
  | run _ => exact absurd h (by simp [PS.pendOf])
  | wait _ _ _ => exact absurd h (by simp [PS.pendOf])
  | done _ => exact absurd h (by simp [PS.pendOf])

theorem PS.pendOf_of_st {x : PS F A B} (h : x.st ≠ .pending) : x.pendOf = none := by
  cases x <;> simp_all [PS.st, PS.pendOf]

/-- a pending node with the given children: fresh if no child has started -/
def mkWait (s : F.Sh) (e : F.El s → A) (k : F.Rec s → PS F A B) : PS F A B :=
  if h : ∀ i, (k i).pendOf.isSome then .pend (.mk s e fun i => (k i).pendOf.get (h i))
  else .wait s e k

theorem mkWait_pend (s : F.Sh) (e : F.El s → A) (c : F.Rec s → F.Mu A) :
    mkWait s e (fun i => (.pend (c i) : PS F A B)) = .pend (.mk s e c) := by
  unfold mkWait
  exact dif_pos fun i => rfl

theorem mkWait_of_not {s : F.Sh} {e : F.El s → A} {k : F.Rec s → PS F A B}
    (h : ¬ ∀ i, (k i).pendOf.isSome) : mkWait s e k = .wait s e k := dif_neg h

theorem mkWait_of_step {s : F.Sh} {e : F.El s → A} {k : F.Rec s → PS F A B} (i : F.Rec s)
    (hi : (k i).pendOf = none) : mkWait s e k = .wait s e k :=
  mkWait_of_not fun h => by simpa [hi] using h i

theorem mkWait_empty {s : F.Sh} (hE : IsEmpty (F.Rec s)) (e : F.El s → A)
    (k : F.Rec s → PS F A B) : mkWait s e k = .pend (.mk s e fun i => (hE.false i).elim) := by
  unfold mkWait
  rw [dif_pos fun i => (hE.false i).elim]
  exact congrArg PS.pend (congrArg (Mu.mk s e) (funext fun i => (hE.false i).elim))

/-- the state of the parallel catamorphism that a slot represents -/
def MS.read : MS F A B → PS F A B
  | .fresh v => .pend v
  | .frame s e k => mkWait s e fun i => (k i).read
  | .started x => .run x
  | .res b => .done b

theorem read_eq_pend {m : MS F A B} {s : F.Sh} {e : F.El s → A} {c : F.Rec s → F.Mu A}
    (h : m.read = .pend (.mk s e c)) :
    m = .fresh (.mk s e c) ∨
      ∃ k : F.Rec s → MS F A B, m = .frame s e k ∧ ∀ j, (k j).read = .pend (c j) := by
  rcases m with v | ⟨s', e', k⟩ | x | b
  · left
    simp only [MS.read] at h
    injection h with h
    rw [h]
  · right
    simp only [MS.read] at h
    unfold mkWait at h
    split at h
    · next hP =>
      injection h with h
      cases h
      exact ⟨k, rfl, fun j => PS.eq_pend_get (hP j)⟩
    · cases h
  · simp [MS.read] at h
  · simp [MS.read] at h

theorem read_eq_wait {m : MS F A B} {s : F.Sh} {e : F.El s → A} {k' : F.Rec s → PS F A B}
    (h : m.read = .wait s e k') :
    ∃ k : F.Rec s → MS F A B, m = .frame s e k ∧ k' = fun j => (k j).read := by
  rcases m with v | ⟨s', e', k⟩ | x | b
  · simp [MS.read] at h
  · simp only [MS.read] at h
    unfold mkWait at h
    split at h
    · cases h
    · cases h
      exact ⟨k, rfl, rfl⟩
  · simp [MS.read] at h
  · simp [MS.read] at h

theorem read_eq_run {m : MS F A B} {x : F.Obj A B} (h : m.read = .run x) : m = .started x := by
  rcases m with v | ⟨s, e, k⟩ | y | b
  · simp [MS.read] at h
  · simp only [MS.read] at h
    unfold mkWait at h
    split at h <;> cases h
  · simp only [MS.read] at h
    injection h with h
    rw [h]
  · simp [MS.read] at h

theorem read_eq_done {m : MS F A B} {b : B} (h : m.read = .done b) : m = .res b := by
  rcases m with v | ⟨s, e, k⟩ | x | b'
  · simp [MS.read] at h
  · simp only [MS.read] at h
    unfold mkWait at h
    split at h <;> cases h
  · simp [MS.read] at h
  · simp only [MS.read] at h
    injection h with h
    rw [h]

theorem read_st_done {m : MS F A B} (h : m.read.st = .done) : m.st = .done := by
  rcases m with v | ⟨s, e, k⟩ | x | b
  · simp [MS.read, PS.st] at h
  · simp only [MS.read] at h
    unfold mkWait at h
    split at h <;> simp [PS.st] at h
  · simp [MS.read, PS.st] at h
  · rfl

theorem read_of_st_done {m : MS F A B} (h : m.st = .done) : m.read.st = .done := by
  cases m <;> simp_all [MS.st, MS.read, PS.st]

theorem read_st_pending {m : MS F A B} (h : m.st = .pending) : m.read.st = .pending := by
  cases m <;> simp_all [MS.st, MS.read, PS.st]

/-- frames reached from a fresh tree: a slot that is not fresh has its predecessors finished -/
def MS.Ok : MS F A B → Prop
  | .frame s _ k =>
      (∀ i, (k i).st ≠ .pending → ∀ j, F.lt s j i = true → (k j).st = .done) ∧ ∀ i, (k i).Ok
  | _ => True

variable (φ : F.Obj A B → B)

/-- one step of the frame machine for `φ` -/
inductive FStep : MS F A B → MS F A B → Prop
  | expand (s : F.Sh) (e : F.El s → A) (c : F.Rec s → F.Mu A) :
      FStep (.fresh (.mk s e c)) (.frame s e fun i => .fresh (c i))
  | start (s : F.Sh) (e : F.El s → A) (b : F.Rec s → B) :
      FStep (.frame s e fun i => .res (b i)) (.started ⟨s, e, b⟩)
  | finish (x : F.Obj A B) : FStep (.started x) (.res (φ x))
  | inner (s : F.Sh) (e : F.El s → A) (k : F.Rec s → MS F A B) (i : F.Rec s) (x : MS F A B)
      (hen : (k i).st = .pending → ∀ j, F.lt s j i = true → (k j).st = .done)
      (hx : FStep (k i) x) : FStep (.frame s e k) (.frame s e (update k i x))

theorem fstep_st {m m' : MS F A B} (h : FStep φ m m') : m'.st ≠ .pending := by
  cases h <;> simp [MS.st]

theorem not_fstep_res {b : B} {x : MS F A B} : ¬ FStep φ (.res b) x := fun h => by cases h

theorem step_st {x y : PS F A B} (h : Step φ x y) : y.st ≠ .pending := by
  cases h <;> simp [PS.st]

theorem step_pendOf {x y : PS F A B} (h : Step φ x y) : y.pendOf = none := by
  cases h <;> rfl

/-- the steps that keep the reading -/
def Silent (m m' : MS F A B) : Prop := FStep φ m m' ∧ m'.read = m.read

theorem rtg_pending {R : MS F A B → MS F A B → Prop} (hR : ∀ {a b}, R a b → FStep φ a b)
    {a b : MS F A B} (h : Relation.ReflTransGen R a b) (hb : b.st = .pending) : a = b := by
  rcases h.cases_tail with rfl | ⟨c, -, hc⟩
  · rfl
  · exact absurd hb (fstep_st φ (hR hc))

/-- a step after silent steps inside one slot is a step of the frame -/
theorem lift_step {s : F.Sh} {e : F.El s → A} {k : F.Rec s → MS F A B} {i : F.Rec s}
    {a b c : MS F A B} (hab : Relation.ReflTransGen (Silent φ) a b) (hbc : FStep φ b c)
    (hen : a.st = .pending → ∀ j, F.lt s j i = true → (update k i a j).st = .done) :
    FStep φ (.frame s e (update k i b)) (.frame s e (update k i c)) := by
  have hen' : (update k i b i).st = .pending → ∀ j, F.lt s j i = true →
      (update k i b j).st = .done := by
    intro hp j hj
    rw [update_self] at hp
    obtain rfl := rtg_pending φ (fun h => h.1) hab hp
    exact hen hp j hj
  have hst := FStep.inner (φ := φ) s e (update k i b) i c hen' (by rw [update_self]; exact hbc)
  rwa [update_idem] at hst

theorem lift_silent {s : F.Sh} {e : F.El s → A} {k : F.Rec s → MS F A B} {i : F.Rec s}
    {a b : MS F A B} (h : Relation.ReflTransGen (Silent φ) a b)
    (hen : a.st = .pending → ∀ j, F.lt s j i = true → (update k i a j).st = .done) :
    Relation.ReflTransGen (Silent φ) (.frame s e (update k i a)) (.frame s e (update k i b)) := by
  induction h with
  | refl => exact .refl
  | @tail b c hab hbc ih =>
    refine ih.tail ⟨lift_step φ hab hbc.1 hen, ?_⟩
    show mkWait s e (fun j => (update k i c j).read) = mkWait s e (fun j => (update k i b j).read)
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji
      rw [update_self, update_self]
      exact hbc.2
    · rw [update_of_ne hji, update_of_ne hji]

/-- **Soundness of a step.** A step keeps `Ok`, and keeps the reading or makes one step of
`Step`. -/
theorem fstep_read {m m' : MS F A B} (h : FStep φ m m') (hm : m.Ok) :
    m'.Ok ∧ (m'.read = m.read ∨ Step φ m.read m'.read) := by
  induction h with
  | expand s e c =>
    refine ⟨⟨fun i hi => (hi rfl).elim, fun i => trivial⟩, Or.inl ?_⟩
    exact mkWait_pend s e c
  | start s e b =>
    refine ⟨trivial, Or.inr ?_⟩
    show Step φ (mkWait s e fun i => PS.done (b i)) (PS.run ⟨s, e, b⟩)
    by_cases hE : IsEmpty (F.Rec s)
    · rw [mkWait_empty hE]
      have hb : b = fun i => (hE.false i).elim := funext fun i => (hE.false i).elim
      subst hb
      exact Step.leaf s e _ hE
    · obtain ⟨i0⟩ := not_isEmpty_iff.1 hE
      rw [mkWait_of_step (k := fun i => PS.done (b i)) i0 rfl]
      exact Step.apply s e b
  | finish x => exact ⟨trivial, Or.inr (Step.finish x)⟩
  | inner s e k i x hen hx ih =>
    obtain ⟨hok, hall⟩ := hm
    obtain ⟨hxok, hcase⟩ := ih (hall i)
    have hnd : (k i).st ≠ .done := fun hd => by
      obtain ⟨b, hb⟩ := MS.st_done_iff.1 hd
      rw [hb] at hx
      exact not_fstep_res φ hx
    have hpre : ∀ j, F.lt s j i = true → (k j).st = .done := by
      by_cases hp : (k i).st = .pending
      · exact hen hp
      · exact hok i hp
    have hOk : (MS.frame s e (update k i x)).Ok := by
      refine ⟨fun i' hi' j hj => ?_, fun i' => ?_⟩
      · have hkj : (k j).st = .done := by
          by_cases hii : i' = i
          · subst hii
            exact hpre j hj
          · rw [update_of_ne hii] at hi'
            exact hok i' hi' j hj
        by_cases hji : j = i
        · subst hji
          exact absurd hkj hnd
        · rw [update_of_ne hji]
          exact hkj
      · by_cases hii : i' = i
        · subst hii
          rw [update_self]
          exact hxok
        · rw [update_of_ne hii]
          exact hall i'
    refine ⟨hOk, ?_⟩
    have hread : (fun j => (update k i x j).read) = update (fun j => (k j).read) i x.read := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp
      · simp [update_of_ne hji]
    rcases hcase with hsame | hs
    · left
      show mkWait s e (fun j => (update k i x j).read) = mkWait s e (fun j => (k j).read)
      rw [hread, hsame, update_eq_self]
    · right
      show Step φ (mkWait s e fun j => (k j).read) (mkWait s e fun j => (update k i x j).read)
      rw [hread, mkWait_of_step (k := update (fun j => (k j).read) i x.read) i
        (by rw [update_self]; exact step_pendOf φ hs)]
      by_cases hP : ∀ j, ((k j).read).pendOf.isSome
      · rw [mkWait, dif_pos hP]
        have hk : (fun j => (k j).read) = fun j => PS.pend (((k j).read).pendOf.get (hP j)) :=
          funext fun j => PS.eq_pend_get (hP j)
        rw [hk]
        refine Step.enter s e _ i x.read (fun j => ?_) ?_
        · by_contra hlt
          have hd := hpre j (by simpa using hlt)
          obtain ⟨b, hb⟩ := MS.st_done_iff.1 hd
          have := hP j
          rw [hb] at this
          simp [MS.read, PS.pendOf] at this
        · have he := PS.eq_pend_get (hP i)
          rw [he] at hs
          exact hs
      · rw [mkWait_of_not hP]
        exact Step.inner s e _ i x.read (fun _ j hj => read_of_st_done (hpre j hj)) hs

/-- **Completeness of a step.** A step of `Step` from a reading is made by silent steps followed
by one step. -/
theorem fstep_complete {y : PS F A B} : ∀ {m : MS F A B}, m.Ok → Step φ m.read y →
    ∃ m₁ m₂, Relation.ReflTransGen (Silent φ) m m₁ ∧ FStep φ m₁ m₂ ∧ m₂.read = y := by
  intro m hm h
  generalize hx : m.read = x at h
  induction h generalizing m with
  | leaf s e c hE =>
    rcases read_eq_pend hx with rfl | ⟨k, rfl, -⟩
    · have h0 : (fun i => (MS.fresh (c i) : MS F A B)) = fun i => .res ((hE.false i).elim) :=
        funext fun i => (hE.false i).elim
      refine ⟨.frame s e fun i => .fresh (c i), .started ⟨s, e, fun i => (hE.false i).elim⟩,
        .single ⟨.expand s e c, mkWait_pend s e c⟩, ?_, rfl⟩
      rw [h0]
      exact .start s e _
    · have h0 : k = fun i => .res ((hE.false i).elim) := funext fun i => (hE.false i).elim
      subst h0
      exact ⟨_, _, .refl, .start s e _, rfl⟩
  | enter s e c i z hmin hz ih =>
    have key : ∀ k : F.Rec s → MS F A B, (MS.frame s e k).Ok → (∀ j, (k j).read = .pend (c j)) →
        ∃ m₁ m₂, Relation.ReflTransGen (Silent φ) (.frame s e k) m₁ ∧ FStep φ m₁ m₂ ∧
          m₂.read = .wait s e (update (fun j => .pend (c j)) i z) := by
      intro k hk hkr
      obtain ⟨n₁, n₂, hs₁, hs₂, hr⟩ := ih (hk.2 i) (hkr i)
      have hen : (k i).st = .pending → ∀ j, F.lt s j i = true → (update k i (k i) j).st = .done :=
        fun _ j hj => by rw [hmin j] at hj; cases hj
      refine ⟨.frame s e (update k i n₁), .frame s e (update k i n₂), ?_,
        lift_step φ hs₁ hs₂ hen, ?_⟩
      · have := lift_silent φ (e := e) hs₁ hen
        rwa [update_eq_self] at this
      · have hfun : (fun j => (update k i n₂ j).read) =
            update (fun j => (PS.pend (c j) : PS F A B)) i z := by
          funext j
          by_cases hji : j = i
          · subst hji
            simp [hr]
          · simp [update_of_ne hji, hkr j]
        show mkWait s e (fun j => (update k i n₂ j).read) = _
        rw [hfun]
        exact mkWait_of_step i (by rw [update_self]; exact step_pendOf φ hz)
    rcases read_eq_pend hx with rfl | ⟨k, rfl, hkr⟩
    · obtain ⟨m₁, m₂, hs, hst, hr⟩ := key (fun j => .fresh (c j))
        ⟨fun j hj => (hj rfl).elim, fun j => trivial⟩ fun j => rfl
      exact ⟨m₁, m₂, .head ⟨.expand s e c, mkWait_pend s e c⟩ hs, hst, hr⟩
    · exact key k hm hkr
  | inner s e k' i z hen hz ih =>
    obtain ⟨k, rfl, rfl⟩ := read_eq_wait hx
    obtain ⟨n₁, n₂, hs₁, hs₂, hr⟩ := ih (hm.2 i) rfl
    have hen0 : (k i).st = .pending → ∀ j, F.lt s j i = true → (update k i (k i) j).st = .done :=
      fun hp j hj => by
        rw [update_eq_self]
        exact read_st_done (hen (read_st_pending hp) j hj)
    refine ⟨.frame s e (update k i n₁), .frame s e (update k i n₂), ?_,
      lift_step φ hs₁ hs₂ hen0, ?_⟩
    · have := lift_silent φ (e := e) hs₁ hen0
      rwa [update_eq_self] at this
    · have hfun : (fun j => (update k i n₂ j).read) = update (fun j => (k j).read) i z := by
        funext j
        by_cases hji : j = i
        · subst hji
          simp [hr]
        · simp [update_of_ne hji]
      show mkWait s e (fun j => (update k i n₂ j).read) = _
      rw [hfun]
      exact mkWait_of_step i (by rw [update_self]; exact step_pendOf φ hz)
  | apply s e b =>
    obtain ⟨k, rfl, hk⟩ := read_eq_wait hx
    have : k = fun j => .res (b j) := funext fun j => read_eq_done (congrFun hk j).symm
    subst this
    exact ⟨_, _, .refl, .start s e b, rfl⟩
  | finish x =>
    obtain rfl := read_eq_run hx
    exact ⟨_, _, .refl, .finish x, rfl⟩

/-- **Soundness.** The readings of a machine run form a run of `Step`. -/
theorem mreach_sound {m m' : MS F A B} (h : Relation.ReflTransGen (FStep φ) m m') (hm : m.Ok) :
    m'.Ok ∧ Relation.ReflTransGen (Step φ) m.read m'.read := by
  induction h with
  | refl => exact ⟨hm, .refl⟩
  | tail _ hs ih =>
    obtain ⟨hok, hr⟩ := ih
    obtain ⟨hok', hc⟩ := fstep_read φ hs hok
    refine ⟨hok', ?_⟩
    rcases hc with heq | hstep
    · rw [heq]
      exact hr
    · exact hr.tail hstep

/-- **Completeness.** Every run of `Step` from a reading is the reading of a machine run. -/
theorem mreach_complete {m : MS F A B} {y : PS F A B} (hm : m.Ok)
    (h : Relation.ReflTransGen (Step φ) m.read y) :
    ∃ m', Relation.ReflTransGen (FStep φ) m m' ∧ m'.read = y := by
  induction h with
  | refl => exact ⟨m, .refl, rfl⟩
  | tail _ hs ih =>
    obtain ⟨m₀, hr, rfl⟩ := ih
    obtain ⟨m₁, m₂, hsil, hst, hy⟩ := fstep_complete φ (mreach_sound φ hr hm).1 hs
    exact ⟨m₂, (hr.trans (hsil.mono fun _ _ h => h.1)).tail hst, hy⟩

/-! ### Rebuilding -/

/-- rebuilding the machine from a state -/
def PS.toMS : PS F A B → MS F A B
  | .pend v => .fresh v
  | .run x => .started x
  | .wait s e k => .frame s e fun i => (k i).toMS
  | .done b => .res b

/-- the states reached from a fresh tree: some child of each pending node has started, and a
started child's predecessors are finished -/
def PS.Good : PS F A B → Prop
  | .wait s _ k => (∃ i, (k i).st ≠ .pending) ∧
      (∀ i, (k i).st ≠ .pending → ∀ j, F.lt s j i = true → (k j).st = .done) ∧ ∀ i, (k i).Good
  | _ => True

theorem toMS_st (x : PS F A B) : x.toMS.st = x.st := by
  cases x <;> rfl

theorem read_toMS : ∀ x : PS F A B, x.Good → x.toMS.read = x
  | .pend _, _ => rfl
  | .run _, _ => rfl
  | .done _, _ => rfl
  | .wait s e k, h => by
    obtain ⟨⟨i, hi⟩, -, hg⟩ := h
    have ih : (fun j => (k j).toMS.read) = k := funext fun j => read_toMS (k j) (hg j)
    show mkWait s e (fun j => (k j).toMS.read) = .wait s e k
    rw [ih]
    exact mkWait_of_step i (PS.pendOf_of_st hi)

theorem ok_toMS : ∀ x : PS F A B, x.Good → x.toMS.Ok
  | .pend _, _ => trivial
  | .run _, _ => trivial
  | .done _, _ => trivial
  | .wait s e k, h => by
    obtain ⟨-, hpre, hg⟩ := h
    refine ⟨fun i hi j hj => ?_, fun i => ok_toMS (k i) (hg i)⟩
    rw [toMS_st] at hi ⊢
    exact hpre i hi j hj

theorem good_step {x y : PS F A B} (h : Step φ x y) (hx : x.Good) : y.Good := by
  induction h with
  | leaf => trivial
  | enter s e c i z hmin hz ih =>
    refine ⟨⟨i, by rw [update_self]; exact step_st φ hz⟩, fun i' hi' j hj => ?_, fun i' => ?_⟩
    · by_cases hii : i' = i
      · subst hii
        rw [hmin j] at hj
        cases hj
      · rw [update_of_ne hii] at hi'
        exact (hi' rfl).elim
    · by_cases hii : i' = i
      · subst hii
        rw [update_self]
        exact ih trivial
      · rw [update_of_ne hii]
        trivial
  | inner s e k i z hen hz ih =>
    obtain ⟨-, hpre, hg⟩ := hx
    have hnd : (k i).st ≠ .done := fun hd => by
      obtain ⟨b, hb⟩ := PS.st_done.1 hd
      rw [hb] at hz
      cases hz
    have hpi : ∀ j, F.lt s j i = true → (k j).st = .done := by
      by_cases hp : (k i).st = .pending
      · exact hen hp
      · exact hpre i hp
    refine ⟨⟨i, by rw [update_self]; exact step_st φ hz⟩, fun i' hi' j hj => ?_, fun i' => ?_⟩
    · have hkj : (k j).st = .done := by
        by_cases hii : i' = i
        · subst hii
          exact hpi j hj
        · rw [update_of_ne hii] at hi'
          exact hpre i' hi' j hj
      by_cases hji : j = i
      · subst hji
        exact absurd hkj hnd
      · rw [update_of_ne hji]
        exact hkj
    · by_cases hii : i' = i
      · subst hii
        rw [update_self]
        exact ih (hg i')
      · rw [update_of_ne hii]
        exact hg i'
  | apply => trivial
  | finish => trivial

theorem good_reach {v : F.Mu A} {y : PS F A B} (h : Relation.ReflTransGen (Step φ) (.pend v) y) :
    y.Good := by
  induction h with
  | refl => trivial
  | tail _ hs ih => exact good_step φ hs ih

/-- **Rebuilding.** On a state reached from a fresh tree, reading the rebuilt machine gives the
state back. -/
theorem restore_reach {v : F.Mu A} {x : PS F A B} (hx : Relation.ReflTransGen (Step φ) (.pend v) x) :
    x.toMS.read = x ∧ x.toMS.Ok :=
  ⟨read_toMS x (good_reach φ hx), ok_toMS x (good_reach φ hx)⟩

/-! ### Counting the steps -/

/-- the steps a slot has left: three per node of a fresh subtree, two for a pending frame, one
for a started frame -/
def MS.size : MS F A B → ℕ
  | .fresh v => psize v
  | .frame _ _ k => 2 + ∑ i, (k i).size
  | .started _ => 1
  | .res _ => 0

theorem fstep_size {m m' : MS F A B} (h : FStep φ m m') : m.size = m'.size + 1 := by
  induction h with
  | expand s e c =>
    simp only [MS.size, psize]
    omega
  | start s e b => simp [MS.size]
  | finish x => rfl
  | inner s e k i x hen hx ih =>
    have hfun : (fun j => (update k i x j).size) = update (fun j => (k j).size) i x.size := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp
      · simp [update_of_ne hji]
    have h1 : Finset.univ.sum (update (fun j => (k j).size) i x.size) =
        x.size + ∑ j ∈ Finset.univ \ {i}, (k j).size :=
      Finset.sum_update_of_mem (Finset.mem_univ i) _ _
    have h2 : ∑ j, (k j).size = (k i).size + ∑ j ∈ Finset.univ \ {i}, (k j).size :=
      Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ i) _
    simp only [MS.size]
    rw [hfun]
    omega

theorem toMS_size : ∀ x : PS F A B, x.toMS.size = size x
  | .pend _ => rfl
  | .run _ => rfl
  | .done _ => rfl
  | .wait s e k => by
    simp only [PS.toMS, MS.size, size]
    exact congrArg (2 + ·) (Finset.sum_congr rfl fun i _ => toMS_size (k i))

/-- machine runs with their number of steps -/
inductive MRun : ℕ → MS F A B → MS F A B → Prop
  | refl (m : MS F A B) : MRun 0 m m
  | tail {n : ℕ} {a b c : MS F A B} : MRun n a b → FStep φ b c → MRun (n + 1) a c

theorem mrun_rtg {n : ℕ} {m m' : MS F A B} (h : MRun φ n m m') :
    Relation.ReflTransGen (FStep φ) m m' := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail hs

theorem mrun_size {n : ℕ} {m m' : MS F A B} (h : MRun φ n m m') : m.size = m'.size + n := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    have := fstep_size φ hs
    omega

/-- **Complete runs.** With strict shape orders, a run of the machine rebuilt from a state
reached from `pend v` that cannot continue has taken exactly `size x` steps and holds
`cata φ v`. -/
theorem complete_mrun (hF : ∀ s, IsStrict (F.lt s)) {v : F.Mu A} {x : PS F A B} {n : ℕ}
    {m : MS F A B} (hx : Relation.ReflTransGen (Step φ) (.pend v) x) (h : MRun φ n x.toMS m)
    (hstuck : ∀ m', ¬ FStep φ m m') : n = size x ∧ m = .res (cata φ v) := by
  obtain ⟨hread, hok⟩ := restore_reach φ hx
  obtain ⟨hmok, hr⟩ := mreach_sound φ (mrun_rtg φ h) hok
  rw [hread] at hr
  rcases progress φ hF m.read with ⟨b, hb⟩ | ⟨y, hy⟩
  · obtain rfl := read_eq_done hb
    have hsz := mrun_size φ h
    rw [toMS_size] at hsz
    refine ⟨by simp only [MS.size] at hsz; omega, ?_⟩
    exact congrArg MS.res (run_cata φ (hx.trans hr))
  · obtain ⟨m₁, m₂, hsil, hst, -⟩ := fstep_complete φ hmok hy
    rcases hsil.cases_head with rfl | ⟨c, hc, -⟩
    · exact absurd hst (hstuck _)
    · exact absurd hc.1 (hstuck _)

/-- From a fresh tree a complete run takes `psize v` steps, three per node. -/
theorem complete_fresh (hF : ∀ s, IsStrict (F.lt s)) {v : F.Mu A} {n : ℕ} {m : MS F A B}
    (h : MRun φ n (.fresh v) m) (hstuck : ∀ m', ¬ FStep φ m m') :
    n = psize v ∧ m = .res (cata φ v) :=
  complete_mrun φ hF (x := .pend v) .refl h hstuck

end OBif
end Hopfkin.Dissect
