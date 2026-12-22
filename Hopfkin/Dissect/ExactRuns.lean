import Hopfkin.Dissect.FreeSuspension
import Hopfkin.Dissect.Birkhoff
import Hopfkin.Dissect.ChainRule

namespace Hopfkin.Dissect.OBif
open Function Relation
variable {F : OBif} {A B : Type} {φ : F.Obj A B → B}

theorem dep_strict (hF : ∀ s, IsStrict (F.lt s)) (v : F.Mu A) : IsStrict (dep v) := by
  induction v with
  | mk s e c ih =>
    have hs := hF s
    have hl : IsStrict (lexR (F.lt s) (fun i => dep (c i))) := by
      constructor
      · rintro ⟨i,x⟩; simp [lexR_same, hs.1, (ih i).1]
      · rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩
        by_cases a : i = j
        · subst j
          by_cases b : i = k
          · subst k; simp only [lexR_same, hs.1, Bool.false_or]; exact (ih i).2 x y z
          · rw [lexR_diff b, lexR_diff b]; exact fun _ h => h
        · by_cases b : j = k
          · subst k; rw [lexR_diff a, lexR_diff a]; exact fun h _ => h
          · rw [lexR_diff a, lexR_diff b]
            intro h g
            simp [lexR, hs.2 i j k h g]
    rw [dep]
    constructor
    · rintro (x|x)
      · exact hl.1 x
      · rfl
    · rintro (x|x) (y|y) (z|z) <;> simp only [seqR] <;> first | exact hl.2 x y z | simp

/-- Canonical representative of a cut. -/
def stateAt (φ : F.Obj A B → B) : (v : F.Mu A) → (Ev v → Prog) → PS F A B
  | .mk s e c, l =>
    match l (.inr ()) with
    | .pending => pack s e fun i => stateAt φ (c i) fun x => l (.inl ⟨i,x⟩)
    | .active => .run ⟨s,e,fun i => cata φ (c i)⟩
    | .done => .done (cata φ (.mk s e c))

theorem stateAt_fresh (v : F.Mu A) : stateAt φ v allPending = .pend v := by
  induction v with
  | mk s e c ih =>
    change pack s e (fun i => stateAt φ (c i) allPending) = _
    rw [funext ih, pack_pend]

theorem stateAt_done (v : F.Mu A) : stateAt φ v allDone = .done (cata φ v) := by
  cases v; rfl

theorem pack_inj {s : F.Sh} {e : F.El s → A} {k k' : F.Rec s → PS F A B}
    (h : pack s e k = pack s e k') : k = k' := by
  unfold pack at h
  split at h <;> split at h
  · next a b =>
      have eq := (Mu.mk.inj (PS.pend.inj h)).2.2
      have eq' : (fun i => (k i).tree (a i)) = fun i => (k' i).tree (b i) := eq_of_heq eq
      have p (x : PS F A B) (hx : x.st = .pending) : PS.pend (x.tree hx) = x := by
        cases x <;> first | rfl | cases hx
      funext i
      exact (p _ (a i)).symm.trans ((congrArg PS.pend (congrFun eq' i)).trans (p _ (b i)))
  · cases h
  · cases h
  · exact eq_of_heq (PS.wait.inj h).2.2

theorem stateAt_st {v : F.Mu A} {l : Ev v → Prog} (hc : IsCell (dep v) l) :
    (stateAt φ v l).st = cls l := by
  induction v with
  | mk s e c ih =>
    obtain ⟨hi,_,hr⟩ := (isCell_dep_mk s e c l).mp hc
    rw [stateAt]
    cases r : l (.inr ()) with
    | done =>
      symm; apply (cls_eq_done _).mpr
      rintro (x|⟨⟩)
      · exact hr (by simp [r]) x
      · exact r
    | active =>
      exact ((cls_active _).mpr ⟨⟨.inr (), by simp [r]⟩, ⟨.inr (), by simp [r]⟩⟩).symm
    | pending =>
      simp only [pack]
      split
      · next hp =>
          symm; apply (cls_pending_iff _).mpr
          rintro (⟨i,x⟩|⟨⟩)
          · exact cls_pending ((ih i (hi i)).symm.trans (hp i)) x
          · exact r
      · next hp =>
          obtain ⟨i,h⟩ := not_forall.mp hp
          rw [ih i (hi i)] at h
          obtain ⟨x,hx⟩ := (cls_ne_pending _).mp h
          exact ((cls_active _).mpr ⟨⟨.inr (),by simp [r]⟩,⟨.inl ⟨i,x⟩,hx⟩⟩).symm

def rootStatus : PS F A B → Prog
  | .run _ => .active
  | .done _ => .done
  | _ => .pending

theorem root_state (v : F.Mu A) (l : Ev v → Prog) :
    rootStatus (stateAt φ v l) = l (Ev.root v) := by
  cases v with
  | mk s e c =>
    rw [stateAt, Ev.root]
    have aux (k : F.Rec s → PS F A B) : rootStatus (pack s e k) = .pending := by
      unfold pack; split <;> rfl
    cases l (.inr ()) <;> first | rfl | exact aux _

theorem stateAt_inj {v : F.Mu A} {l l' : Ev v → Prog}
    (hc : IsCell (dep v) l) (hc' : IsCell (dep v) l')
    (he : stateAt φ v l = stateAt φ v l') : l = l' := by
  induction v with
  | mk s e c ih =>
    have r := congrArg rootStatus he
    rw [root_state, root_state, Ev.root] at r
    obtain ⟨hi,_,hr⟩ := (isCell_dep_mk s e c l).mp hc
    obtain ⟨hi',_,hr'⟩ := (isCell_dep_mk s e c l').mp hc'
    funext u
    rcases u with ⟨i,x⟩|⟨⟩
    · by_cases hp : l (.inr ()) = .pending
      · rw [stateAt, stateAt, ← r, hp] at he
        exact congrFun (ih i (hi i) (hi' i) (congrFun (pack_inj he) i)) x
      · exact (hr hp _).trans (hr' (r ▸ hp) _).symm
    · exact r

/-- At a pending root one can either start the root, or move in a child. -/
theorem step_pack {s : F.Sh} {e : F.El s → A} {k : F.Rec s → PS F A B} {y : PS F A B}
    (hc : IsCell (F.lt s) (fun i => (k i).st)) :
    Step φ (pack s e k) y ↔
    (∃ b, k = (fun i => .done (b i)) ∧ y = .run ⟨s,e,b⟩) ∨
    (∃ i x, Step φ (k i) x ∧ (∀ j, F.lt s j i = true → (k j).st = .done) ∧
      y = .wait s e (update k i x)) := by
  by_cases h : ∀ i, (k i).st = .pending
  · let c := fun i => (k i).tree (h i)
    have eq : k = fun i => PS.pend (c i) := by
      funext i
      have aux (x : PS F A B) (p : x.st = .pending) : x = PS.pend (x.tree p) := by
        cases x <;> first | rfl | cases p
      exact aux _ (h i)
    rw [eq, pack_pend]
    constructor
    · intro st
      cases st with
      | leaf _ _ _ empty =>
        exact .inl ⟨_,funext fun i => (empty.false i).elim,rfl⟩
      | enter _ _ _ i x hm hx =>
        exact .inr ⟨i,x,hx,fun j hj => by simp [hm] at hj,rfl⟩
    · rintro (⟨b,he,rfl⟩|⟨i,x,hx,hm,rfl⟩)
      · have em : IsEmpty (F.Rec s) := ⟨fun i => by cases congrFun he i⟩
        have eb : b = fun i => (em.false i).elim := funext fun i => (em.false i).elim
        rw [eb]; exact .leaf _ _ _ em
      · apply Step.enter _ _ _ _ _ _ hx
        intro j
        cases a : F.lt s j i
        · rfl
        · cases hm j a
  · rw [pack_wait (not_forall.mp h)]
    constructor
    · intro st
      cases st with
      | apply => exact .inl ⟨_,rfl,rfl⟩
      | inner _ _ _ i x en hx =>
        refine .inr ⟨i,x,hx,?_,rfl⟩
        by_cases p : (k i).st = .pending
        · exact en p
        · exact fun j hj => hc j i hj p
    · rintro (⟨b,rfl,rfl⟩|⟨i,x,hx,hm,rfl⟩)
      · exact .apply _ _ _
      · exact .inner _ _ _ _ _ (fun _ => hm) hx

section
variable {α : Type} [DecidableEq α] {lt : α → α → Bool}

def tick : Prog → Prog
  | .pending => .active
  | _ => .done

def readyAt (lt : α → α → Bool) (l : α → Prog) (x : α) : Prop :=
  l x ≠ .done ∧ ∀ y, lt y x = true → l y = .done

def advance (l : α → Prog) (x : α) := update l x (tick (l x))

theorem mstep_ready {l l' : α → Prog} (h : IsCell lt l) :
    MStep lt (fun _ => false) l l' ↔ ∃ x, readyAt lt l x ∧ l' = advance l x := by
  constructor
  · intro m
    cases m with
    | start x p _ en => exact ⟨x,⟨by simp [p],en⟩,by simp [advance,p,tick]⟩
    | finish x a => exact ⟨x,⟨by simp [a],fun y hy => h y x hy (by simp [a])⟩,
        by simp [advance,a,tick]⟩
  · rintro ⟨x,⟨hx,en⟩,rfl⟩
    unfold advance
    cases p : l x with
    | pending => exact .start l x p rfl en
    | active => exact .finish l x p
    | done => exact (hx p).elim

end

section
variable {s : F.Sh} {e : F.El s → A} {c : F.Rec s → F.Mu A}
local notation "V" => Mu.mk s e c

theorem ready_child (hs : IsStrict (F.lt s)) (l : Ev V → Prog) (i : F.Rec s) (x : Ev (c i)) :
    readyAt (dep V) l (.inl ⟨i,x⟩) ↔
    readyAt (dep (c i)) (fun u => l (.inl ⟨i,u⟩)) x ∧
      ∀ j, F.lt s j i = true → cls (fun u => l (.inl ⟨j,u⟩)) = .done := by
  constructor
  · rintro ⟨hx,hy⟩
    refine ⟨⟨hx,fun y h => hy (.inl ⟨i,y⟩) ?_⟩,?_⟩
    · simp [dep,seqR,lexR_same,hs.1,h]
    · intro j hj
      exact (cls_eq_done _).mpr fun y => hy (.inl ⟨j,y⟩) (by simp [dep,seqR,lexR,hj])
  · rintro ⟨⟨hx,hy⟩,hh⟩
    refine ⟨hx,?_⟩
    rintro (⟨j,y⟩|u) h
    · by_cases a : j = i
      · subst j; exact hy y (by simpa [dep,seqR,lexR_same,hs.1] using h)
      · exact cls_done (hh j (by simpa [dep,seqR,lexR_diff a] using h)) y
    · cases h

theorem advance_child (l : Ev V → Prog) (i : F.Rec s) (x : Ev (c i))
    (hr : l (.inr ()) = .pending) :
    stateAt φ V (advance l (.inl ⟨i,x⟩)) =
      pack s e (update (fun j => stateAt φ (c j) (fun u => l (.inl ⟨j,u⟩))) i
        (stateAt φ (c i) (advance (fun u => l (.inl ⟨i,u⟩)) x))) := by
  have r : advance l (.inl ⟨i,x⟩) (.inr ()) = .pending :=
    (update_of_ne (by intro h; cases h) _ _).trans hr
  rw [stateAt, r]
  apply congrArg (pack s e)
  funext j
  by_cases a : j = i
  · subst j; rw [update_self]
    apply congrArg (stateAt φ (c i))
    funext y
    by_cases b : y = x
    · subst y; simp [advance]
    · unfold advance
      rw [update_of_ne b]
      apply update_of_ne
      intro h
      cases h
      exact b rfl
  · rw [update_of_ne a]
    apply congrArg (stateAt φ (c j))
    funext y
    exact update_of_ne (by intro h; cases h; exact a rfl) _ _

end

theorem step_stateAt (hF : ∀ s, IsStrict (F.lt s)) {v : F.Mu A} {l : Ev v → Prog}
    (hc : IsCell (dep v) l) (y : PS F A B) :
    Step φ (stateAt φ v l) y ↔
    ∃ x, readyAt (dep v) l x ∧ y = stateAt φ v (advance l x) := by
  induction v generalizing y with
  | mk s e c ih =>
    obtain ⟨hi,hs,hr⟩ := (isCell_dep_mk s e c l).mp hc
    let v := Mu.mk s e c
    let o : Ev v := .inr ()
    let L := fun (i : F.Rec s) (u : Ev (c i)) => l (.inl ⟨i,u⟩)
    let k := fun i => stateAt φ (c i) (L i)
    have sk (i) : (k i).st = cls (L i) := stateAt_st (hi i)
    have root : readyAt (dep v) l o ↔ l o ≠ .done ∧ ∀ i u, L i u = .done := by
      constructor
      · exact fun h => ⟨h.1,fun i u => h.2 (.inl ⟨i,u⟩) rfl⟩
      · rintro ⟨h,g⟩
        refine ⟨h,?_⟩
        rintro (⟨i,u⟩|z) a
        · exact g i u
        · cases a
    have rootNext : advance l o o = tick (l o) := update_self _ _ _
    have noChild (p : l o ≠ .pending) (u) : ¬ readyAt (dep v) l (.inl u) :=
      fun h => h.1 (hr p u)
    cases r : l (.inr ()) with
    | done =>
      rw [stateAt, r]
      constructor
      · intro h; cases h
      · rintro ⟨(u|⟨⟩),h,_⟩
        · exact (noChild (by rw [show l o = .done from r]; decide) u h).elim
        · exact (h.1 r).elim
    | active =>
      have p : l o ≠ .pending := by rw [show l o = .active from r]; decide
      have eq : stateAt φ v (advance l o) = .done (cata φ v) := by
        unfold v
        rw [stateAt, show advance l o (.inr ()) = .done from
          rootNext.trans (by rw [show l o = .active from r]; rfl)]
      rw [stateAt, r]
      constructor
      · intro h
        cases h
        exact ⟨o,root.mpr ⟨by rw [show l o = .active from r]; decide,
          fun i u => hr p ⟨i,u⟩⟩,eq.symm⟩
      · rintro ⟨(u|⟨⟩),h,rfl⟩
        · exact (noChild p u h).elim
        · rw [eq]; exact .finish _
    | pending =>
      have eq : stateAt φ v (advance l o) = .run ⟨s,e,fun i => cata φ (c i)⟩ := by
        unfold v
        rw [stateAt, show advance l o (.inr ()) = .active from
          rootNext.trans (by rw [show l o = .pending from r]; rfl)]
      have ck : IsCell (F.lt s) (fun i => (k i).st) := by simp_rw [sk]; exact hs
      have changeChild (i) (x : Ev (c i)) (st : Step φ (k i) (stateAt φ (c i) (advance (L i) x))) :
          stateAt φ v (advance l (.inl ⟨i,x⟩)) =
            .wait s e (update k i (stateAt φ (c i) (advance (L i) x))) := by
        rw [advance_child l i x r]
        apply pack_wait
        exact ⟨i,by rw [update_self]; exact st.started⟩
      rw [stateAt, r]
      change Step φ (pack s e k) y ↔ _
      rw [step_pack ck]
      constructor
      · rintro (⟨b,eb,rfl⟩|⟨i,x,hx,hm,rfl⟩)
        · have hd (i) : ∀ u, L i u = .done := by
            apply (cls_eq_done _).mp
            rw [← sk, eb]; rfl
          have eqb : b = fun i => cata φ (c i) := by
            funext i
            have h : stateAt φ (c i) (L i) = .done (b i) := congrFun eb i
            rw [show L i = allDone from funext (hd i), stateAt_done] at h
            exact (PS.done.inj h).symm
          exact ⟨o,root.mpr ⟨by rw [show l o = .pending from r]; decide,hd⟩,by rw [eqb, eq]⟩
        · obtain ⟨u,hu,rfl⟩ := (ih i (hi i) x).mp hx
          refine ⟨.inl ⟨i,u⟩,(ready_child (hF s) l i u).mpr ⟨hu,?_⟩,(changeChild i u hx).symm⟩
          exact fun j hj => (sk j).symm.trans (hm j hj)
      · rintro ⟨(⟨i,u⟩|⟨⟩),h,rfl⟩
        · obtain ⟨hu,hm⟩ := (ready_child (hF s) l i u).mp h
          have st := (ih i (hi i) _).mpr ⟨u,hu,rfl⟩
          exact .inr ⟨i,_,st,fun j hj => (sk j).trans (hm j hj),changeChild i u st⟩
        · have hd := (root.mp h).2
          refine .inl ⟨fun i => cata φ (c i),?_,eq⟩
          funext i
          change stateAt φ (c i) (L i) = _
          rw [show L i = allDone from funext (hd i), stateAt_done]

section
variable (hF : ∀ s, IsStrict (F.lt s))
include hF

theorem step_cut {v : F.Mu A} {l : Ev v → Prog} (hc : IsCell (dep v) l) (y : PS F A B) :
    Step φ (stateAt φ v l) y ↔
      ∃ d, MStep (dep v) (fun _ => false) l d ∧ y = stateAt φ v d := by
  rw [step_stateAt hF hc]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,(mstep_ready hc).mpr ⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (mstep_ready hc).mp hd
    exact ⟨x,hx,rfl⟩

theorem run_cut {v : F.Mu A} {l : Ev v → Prog} (hc : IsCell (dep v) l) (y : PS F A B) :
    ReflTransGen (Step φ) (stateAt φ v l) y ↔
      ∃ d, Reach (dep v) (fun _ => false) l d ∧ y = stateAt φ v d := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨l,.refl,rfl⟩
    | tail _ st ih =>
      obtain ⟨d,hd,rfl⟩ := ih
      obtain ⟨d',m,eq⟩ := (step_cut hF (reach_sound hd hc).1 _).mp st
      exact ⟨d',hd.tail m,eq⟩
  · rintro ⟨d,hd,rfl⟩
    induction hd with
    | refl => exact .refl
    | tail h m ih =>
      exact ih.tail ((step_cut hF (reach_sound h hc).1 _).mpr ⟨_,m,rfl⟩)

theorem run_iff_inclusion {v : F.Mu A} {l d : Ev v → Prog}
    (hc : IsCell (dep v) l) (hd : IsCell (dep v) d) :
    ReflTransGen (Step φ) (stateAt φ v l) (stateAt φ v d) ↔
      ∀ u, toSplit l u = true → toSplit d u = true := by
  rw [run_cut hF hc, ← rankLe_iff]
  constructor
  · rintro ⟨d',hr,he⟩
    obtain ⟨hd',ha⟩ := reach_sound hr hc
    have := stateAt_inj hd hd' he
    subst d'
    exact fun x => (ha x).1
  · exact fun le => ⟨_,reach_complete (dep_strict hF v) hc hd
      (fun x => ⟨le x,fun _ _ => rfl⟩),rfl⟩

theorem move_iff_cover {v : F.Mu A} {l d : Ev v → Prog}
    (hc : IsCell (dep v) l) (hd : IsCell (dep v) d) :
    Step φ (stateAt φ v l) (stateAt φ v d) ↔ CellCover (dep v) l d := by
  rw [step_cut hF hc, cover_iff_step (dep_strict hF v) hc]
  constructor
  · rintro ⟨d',hm,he⟩
    rw [stateAt_inj hd (step_sound hm hc).1 he]; exact hm
  · exact fun m => ⟨d,m,rfl⟩

variable (φ) (v : F.Mu A)

theorem stateAt_reachable (l : Cell (dep v)) :
    ReflTransGen (Step φ) (.pend v) (stateAt φ v l.val) := by
  rw [← stateAt_fresh (φ := φ) v, run_cut hF isCell_allPending]
  exact ⟨_,(reach_iff_cell (dep_strict hF v)).mpr l.property,rfl⟩

/-- The actual machine states of one input, with their computed payloads. -/
noncomputable def cellsToStates (h : ∀ s, IsStrict (F.lt s)) :
    Cell (dep v) ≃ {x // ReflTransGen (Step φ) (.pend v) x} :=
  Equiv.ofBijective (fun l => ⟨stateAt φ v l.val,stateAt_reachable (φ := φ) (hF := h) v l⟩)
    ⟨fun l d he => Subtype.ext (stateAt_inj l.property d.property (congrArg Subtype.val he)), by
      rintro ⟨y,hy⟩
      rw [← stateAt_fresh (φ := φ) v, run_cut h isCell_allPending] at hy
      obtain ⟨l,hr,rfl⟩ := hy
      exact ⟨⟨l,(reach_iff_cell (dep_strict h v)).mp hr⟩,rfl⟩⟩

noncomputable def cutStates (h : ∀ s, IsStrict (F.lt s)) :
    Config (splitR (dep v)) ≃ {x // ReflTransGen (Step φ) (.pend v) x} :=
  (cellBirkhoff (dep v)).symm.trans (cellsToStates φ v h)

/-- Exact runs, including the order, at any pair of pauses. -/
theorem exact_runs (D I : Config (splitR (dep v))) :
    ReflTransGen (Step φ) (cutStates φ v hF D).val (cutStates φ v hF I).val ↔
      ∀ u, D.val u = true → I.val u = true := by
  let E := cellBirkhoff (dep v)
  have aux (a b : Cell (dep v)) :
      ReflTransGen (Step φ) (cutStates φ v hF (E a)).val (cutStates φ v hF (E b)).val ↔
        ∀ u, (E a).val u = true → (E b).val u = true := by
    simp only [cutStates,Equiv.trans_apply,show cellBirkhoff (dep v) = E from rfl,
      Equiv.symm_apply_apply]
    exact run_iff_inclusion hF a.property b.property
  simpa only [Equiv.apply_symm_apply] using aux (E.symm D) (E.symm I)

end

section
variable {α : Type} [DecidableEq α] {lt : α → α → Bool} {l : α → Prog}

def nextEnd (l : α → Prog) (x : α) := (x, decide (l x = .active))

theorem enabled_split (hs : IsStrict lt) (u : α × Bool) :
    Enabled (splitR lt) (toSplit l) u ↔ readyAt lt l u.1 ∧ u = nextEnd l u.1 := by
  rcases u with ⟨x,b⟩
  constructor
  · rintro ⟨h,g⟩
    have pre (y) (a : lt y x = true) : l y = .done := by
      simpa [toSplit] using g (y,true) (by simp [splitR,a])
    have p := g (x,false)
    have ne : l x ≠ .done := by intro e; cases b <;> simp [toSplit,e] at h
    refine ⟨⟨ne,pre⟩,?_⟩
    cases b <;> cases e : l x <;> simp [nextEnd,toSplit,splitR,e,hs.1] at h p ⊢
  · rintro ⟨⟨ne,pre⟩,e⟩
    change (x,b) = nextEnd l x at e
    have eb : b = decide (l x = .active) := congrArg Prod.snd e
    subst b
    constructor
    · cases a : l x <;> simp [toSplit,a] at ne ⊢
    · rintro ⟨y,d⟩ h
      by_cases a : y = x
      · subst y
        cases f : l x <;> cases d <;> simp [splitR,hs.1,f,toSplit] at h ⊢
      · have p : lt y x = true := by simpa [splitR,a] using h
        cases d <;> simp [toSplit,pre y p]

theorem endpoint_unique {D : α → Bool} {u w : α} (hu : Enabled lt D u)
    (eq : update D u true = update D w true) : u = w := by
  by_contra h
  have he := congrFun eq u
  rw [update_self, update_of_ne h, hu.1] at he
  cases he

theorem advance_split {x : α} (h : readyAt lt l x) :
    toSplit (advance l x) = update (toSplit l) (nextEnd l x) true := by
  funext ⟨y,b⟩
  by_cases a : y = x
  · subst y
    have p := h.1
    cases b <;> cases f : l x <;> simp [advance,nextEnd,tick,toSplit,f,update] at p ⊢
  · rw [update_of_ne (by intro he; exact a (congrArg Prod.fst he))]
    simp [toSplit,advance,update_of_ne a]

end

/-- At any cut, successors correspond exactly to minimal endpoints of the complement. -/
theorem endpoint_moves (hF : ∀ s, IsStrict (F.lt s)) {v : F.Mu A} {l d : Ev v → Prog}
    (hc : IsCell (dep v) l) (hd : IsCell (dep v) d) :
    Step φ (stateAt φ v l) (stateAt φ v d) ↔
    ∃ u, Enabled (splitR (dep v)) (toSplit l) u ∧
      toSplit d = update (toSplit l) u true := by
  rw [move_iff_cover hF hc hd, cover_iff_step (dep_strict hF v) hc, mstep_ready hc]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨nextEnd l x,(enabled_split (dep_strict hF v) _).mpr ⟨hx,rfl⟩,advance_split hx⟩
  · rintro ⟨u,hu,eq⟩
    obtain ⟨hx,he⟩ := (enabled_split (dep_strict hF v) _).mp hu
    refine ⟨u.1,hx,?_⟩
    have ha := (step_sound ((mstep_ready hc).mpr ⟨_,hx,rfl⟩) hc).1
    suffices hh : (⟨d,hd⟩ : Cell (dep v)) = ⟨advance l u.1,ha⟩ from congrArg Subtype.val hh
    apply (cellBirkhoff (dep v)).injective
    apply Subtype.ext
    change toSplit d = toSplit (advance l u.1)
    rw [advance_split hx,eq,← he]

end Hopfkin.Dissect.OBif
