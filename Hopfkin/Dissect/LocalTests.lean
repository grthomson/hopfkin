/- Local tests on finite upper sets. No finiteness assumption on the payload types. -/
import Hopfkin.Dissect.CheckpointMaps

namespace Hopfkin.Dissect.CheckpointMaps
variable {X Y : Type} {M : System X} {N : System Y} {f : X → Y}

def Edge (M : System X) (s a : X) : Prop :=
  a ∈ M.future s ∧ s ≠ a ∧ ∀ w ∈ M.future s, a ∈ M.future w → w = s ∨ w = a

/-- A diamond, with the *destination* retained. Below we exclude extra middle
points using distributivity, even when the pair has several minimal bounds. -/
def Top (M : System X) (s t : X) : Prop :=
  ∃ a b, Edge M s a ∧ Edge M s b ∧ a ≠ b ∧ Edge M a t ∧ Edge M b t

def JoinIn (M : System X) (t a b j : X) : Prop :=
  j ∈ M.future a ∧ j ∈ M.future b ∧ t ∈ M.future j ∧
  ∀ z ∈ M.future a, z ∈ M.future b → t ∈ M.future z → z ∈ M.future j

/-- Interval distributivity in decomposition form: w ≤ a ∨ b implies
w = u ∨ v with u ≤ a and v ≤ b (take u = w ∧ a and v = w ∧ b). -/
def Distributed (M : System X) : Prop :=
  ∀ {s a b t}, a ∈ M.future s → b ∈ M.future s → t ∈ M.future a → t ∈ M.future b →
    ∃ j, JoinIn M t a b j ∧ ∀ w ∈ M.future s, j ∈ M.future w →
      ∃ u v, u ∈ M.future s ∧ a ∈ M.future u ∧ v ∈ M.future s ∧ b ∈ M.future v ∧
        JoinIn M t u v w

def Directed (M : System X) : Prop :=
  ∀ {s a b}, a ∈ M.future s → b ∈ M.future s → ∃ t, t ∈ M.future a ∧ t ∈ M.future b

variable {s a b t : X}

theorem Edge.separate (ha : Edge M s a) (hb : Edge M s b) (ne : a ≠ b) :
    b ∉ M.future a := fun h => (hb.2.2 a ha.1 h).elim (Ne.symm ha.2.1) ne

theorem Distributed.exchange (d : Distributed M) (ha : Edge M s a) (hb : Edge M s b)
    (ne : a ≠ b) (at' : t ∈ M.future a) (bt : t ∈ M.future b) :
    ∃ j, Edge M a j ∧ Edge M b j ∧ t ∈ M.future j ∧
      ∀ w ∈ M.future s, j ∈ M.future w → w = s ∨ w = a ∨ w = b ∨ w = j := by
  obtain ⟨j, ⟨aj,bj,jt,least⟩, decomp⟩ := d ha.1 hb.1 at' bt
  have four : ∀ w ∈ M.future s, j ∈ M.future w → w = s ∨ w = a ∨ w = b ∨ w = j := by
    intro w sw wj
    obtain ⟨u,v,su,ua,sv,vb,uw,vw,_,low⟩ := decomp w sw wj
    rcases ha.2.2 u su ua with rfl | rfl <;> rcases hb.2.2 v sv vb with e | e <;> subst v
    · exact .inl (M.antisymm (low _ (M.refl _) (M.refl _) (M.trans ha.1 at')) sw)
    · exact .inr (.inr (.inl (M.antisymm (low _ hb.1 (M.refl _) bt) vw)))
    · exact .inr (.inl (M.antisymm (low _ (M.refl _) ha.1 at') uw))
    · exact .inr (.inr (.inr (M.antisymm wj (least w uw vw (M.trans wj jt)))))
  refine ⟨j, ⟨aj, fun e => hb.separate ha ne.symm (e.symm ▸ bj), ?_⟩,
    ⟨bj, fun e => ha.separate hb ne (e.symm ▸ aj), ?_⟩, jt, four⟩
  · intro w aw wj
    rcases four w (M.trans ha.1 aw) wj with rfl | rfl | rfl | e
    · exact False.elim (ha.2.1 (M.antisymm ha.1 aw))
    · exact .inl rfl
    · exact False.elim (ha.separate hb ne aw)
    · exact .inr e
  · intro w bw wj
    rcases four w (M.trans hb.1 bw) wj with rfl | rfl | rfl | e
    · exact False.elim (hb.2.1 (M.antisymm hb.1 bw))
    · exact False.elim (hb.separate ha ne.symm bw)
    · exact .inl rfl
    · exact .inr e

theorem Distributed.four (d : Distributed M) (ha : Edge M s a) (hb : Edge M s b)
    (ne : a ≠ b) (at' : Edge M a t) (bt : Edge M b t) :
    ∀ w ∈ M.future s, t ∈ M.future w → w = s ∨ w = a ∨ w = b ∨ w = t := by
  obtain ⟨j,aj,_,jt,h⟩ := d.exchange ha hb ne at'.1 bt.1
  have e := (at'.2.2 j aj.1 jt).resolve_left (Ne.symm aj.2.1)
  exact e ▸ h

structure Bij (R : X → X → Prop) (S : Y → Y → Prop) (f : X → Y) : Prop where
  maps : ∀ {x z}, R x z → S (f x) (f z)
  onto : ∀ {x y}, S (f x) y → ∃ z, R x z ∧ f z = y
  inj : ∀ {x a b}, R x a → R x b → f a = f b → a = b

theorem Lifts.edge (h : Lifts M N f) (sa : a ∈ M.future s) :
    Edge M s a ↔ Edge N (f s) (f a) := by
  constructor
  · intro ha
    refine ⟨h.mono sa, fun e => ha.2.1 (h.inj (M.refl s) sa e), ?_⟩
    intro w sw wa
    obtain ⟨u,su,rfl⟩ := h.onto sw
    exact (ha.2.2 u su (h.reflect su sa wa)).imp (congrArg f) (congrArg f)
  · intro ha
    refine ⟨sa, fun e => ha.2.1 (congrArg f e), ?_⟩
    intro w sw wa
    exact (ha.2.2 _ (h.mono sw) (h.mono wa)).imp (h.inj sw (M.refl _)) (h.inj sw sa)

theorem Lifts.localTests (h : Lifts M N f) :
    Bij (Edge M) (Edge N) f ∧ Bij (Top M) (Top N) f := by
  have e : Bij (Edge M) (Edge N) f := by
    refine ⟨fun ha => (h.edge ha.1).mp ha, ?_, fun ha hb => h.inj ha.1 hb.1⟩
    intro x y hy
    obtain ⟨a,sa,rfl⟩ := h.onto hy.1
    exact ⟨a,(h.edge sa).mpr hy,rfl⟩
  have up : ∀ {x z}, Top M x z → z ∈ M.future x := by
    rintro x z ⟨_,_,ha,_,_,az,_⟩
    exact M.trans ha.1 az.1
  refine ⟨e, ⟨?_, ?_, fun ha hb => h.inj (up ha) (up hb)⟩⟩
  · rintro x z ⟨a,b,ha,hb,ne,az,bz⟩
    exact ⟨_,_,e.maps ha,e.maps hb,fun eq => ne (e.inj ha hb eq),e.maps az,e.maps bz⟩
  · rintro x y ⟨a,b,ha,hb,ne,ay,by'⟩
    obtain ⟨u,hu,rfl⟩ := e.onto ha
    obtain ⟨v,hv,rfl⟩ := e.onto hb
    obtain ⟨z,hz,rfl⟩ := h.onto (N.trans ha.1 ay.1)
    exact ⟨z,⟨u,v,hu,hv,fun eq => ne (congrArg f eq),
      (h.edge (h.reflect hu.1 hz ay.1)).mpr ay,
      (h.edge (h.reflect hv.1 hz by'.1)).mpr by'⟩,rfl⟩

theorem shorter (h : a ∈ M.future s) (ne : s ≠ a) :
    (M.future a).length < (M.future s).length := by
  classical
  let l := s :: M.future a
  have nd : l.Nodup := List.nodup_cons.mpr ⟨fun e => ne (M.antisymm h e), M.once _⟩
  have p : l.Perm ((M.future s).filter fun x => decide (x ∈ l)) := by
    apply same_terms nd ((M.once s).filter _)
    intro y
    simp only [List.mem_filter, decide_eq_true_eq, iff_and_self]
    intro hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact M.refl _
    · exact M.trans h hy
  exact Nat.le_trans (Nat.le_of_eq p.length_eq) (List.length_filter_le _ _)

private theorem firstEdge {s t : X} (h : t ∈ M.future s) (ne : s ≠ t) :
    ∃ a, Edge M s a ∧ t ∈ M.future a := by
  classical
  by_cases e : Edge M s t
  · exact ⟨_,e,M.refl _⟩
  simp only [Edge,h,ne,ne_eq,not_false_eq_true,true_and] at e
  obtain ⟨w,hw⟩ := Classical.not_forall.mp e
  obtain ⟨sw,hw⟩ := Classical.not_imp.mp hw
  obtain ⟨wt,hw⟩ := Classical.not_imp.mp hw
  have ns : s ≠ w := fun q => hw (.inl q.symm)
  have nt : w ≠ t := fun q => hw (.inr q)
  obtain ⟨a,ha,aw⟩ := firstEdge sw ns
  exact ⟨a,ha,M.trans aw wt⟩
termination_by (M.future s).length - (M.future t).length
decreasing_by
  have := shorter sw ns
  have := shorter wt nt
  omega

theorem Bij.monotone {s t : X} (e : Bij (Edge M) (Edge N) f) (h : t ∈ M.future s) :
    f t ∈ N.future (f s) := by
  by_cases eq : s = t
  · subst t; exact N.refl _
  obtain ⟨a,ha,at'⟩ := firstEdge h eq
  exact N.trans (e.maps ha).1 (e.monotone at')
termination_by (M.future s).length
decreasing_by exact shorter ha.1 ha.2.1

theorem Bij.lift {s : X} (e : Bij (Edge M) (Edge N) f) {y : Y} (h : y ∈ N.future (f s)) :
    ∃ z ∈ M.future s, f z = y := by
  by_cases eq : f s = y
  · exact ⟨_,M.refl _,eq⟩
  obtain ⟨u,hu,uy⟩ := firstEdge h eq
  obtain ⟨a,ha,rfl⟩ := e.onto hu
  obtain ⟨z,az,eq⟩ := e.lift uy
  exact ⟨z,M.trans ha.1 az,eq⟩
termination_by (M.future s).length
decreasing_by exact shorter ha.1 ha.2.1

/-- Exactly the exchange needed for two lifts of a common destination. -/
def Merge (M : System X) (N : System Y) (f : X → Y) : Prop :=
  ∀ {s a b y}, Edge M s a → Edge M s b → a ≠ b →
    y ∈ N.future (f a) → y ∈ N.future (f b) →
      ∃ j, j ∈ M.future a ∧ j ∈ M.future b ∧ y ∈ N.future (f j)

private theorem uniqueDest {s a b : X} (e : Bij (Edge M) (Edge N) f) (m : Merge M N f)
    (ha : a ∈ M.future s) (hb : b ∈ M.future s) (eq : f a = f b) : a = b := by
  by_cases sa : s = a
  · subst a
    by_cases sb : s = b
    · exact sb
    obtain ⟨u,hu,ub⟩ := firstEdge hb sb
    exact False.elim ((e.maps hu).2.1 (N.antisymm (e.maps hu).1 (eq.symm ▸ e.monotone ub)))
  obtain ⟨u,hu,ua⟩ := firstEdge ha sa
  have sb : s ≠ b := by
    rintro rfl
    exact (e.maps hu).2.1 (N.antisymm (e.maps hu).1 (eq ▸ e.monotone ua))
  obtain ⟨v,hv,vb⟩ := firstEdge hb sb
  by_cases uv : u = v
  · subst v; exact uniqueDest e m ua vb eq
  obtain ⟨j,uj,vj,jy⟩ := m hu hv uv (e.monotone ua) (eq.symm ▸ e.monotone vb)
  obtain ⟨z,jz,ez⟩ := e.lift jy
  exact (uniqueDest e m ua (M.trans uj jz) ez.symm).trans
    (uniqueDest e m (M.trans vj jz) vb (ez.trans eq))
termination_by (M.future s).length
decreasing_by all_goals first | exact shorter hu.1 hu.2.1 | exact shorter hv.1 hv.2.1

theorem Bij.toLifts (e : Bij (Edge M) (Edge N) f) (m : Merge M N f) :
    Lifts M N f := ⟨e.monotone, e.lift, uniqueDest e m⟩

theorem local_iff (d : Distributed N) :
    Lifts M N f ↔ Bij (Edge M) (Edge N) f ∧ Bij (Top M) (Top N) f := by
  refine ⟨Lifts.localTests, ?_⟩
  rintro ⟨e,sq⟩
  apply e.toLifts
  intro s a b y ha hb ne ay by'
  have neq : f a ≠ f b := fun h => ne (e.inj ha hb h)
  obtain ⟨j,aj,bj,jy,four⟩ := d.exchange (e.maps ha) (e.maps hb) neq ay by'
  obtain ⟨t,⟨u,v,hu,hv,uv,ut,vt⟩,rfl⟩ :=
    sq.onto (x := s) (y := j) ⟨_,_,e.maps ha,e.maps hb,neq,aj,bj⟩
  have mid : ∀ {w}, Edge M s w → Edge M w t → w = a ∨ w = b := by
    intro w hw wt
    rcases four _ (e.maps hw).1 (e.maps wt).1 with h | h | h | h
    · exact False.elim ((e.maps hw).2.1 h.symm)
    · exact .inl (e.inj hw ha h)
    · exact .inr (e.inj hw hb h)
    · exact False.elim ((e.maps wt).2.1 h)
  refine ⟨t,?_,?_,jy⟩ <;> rcases mid hu ut with rfl | rfl <;>
    rcases mid hv vt with h | h <;> subst_vars <;> first | exact ut.1 | exact vt.1 | exact False.elim (uv rfl)

theorem directed_iff (dm : Distributed M) (dn : Distributed N)
    (cm : Directed M) (cn : Directed N) :
    Lifts M N f ↔ Bij (Edge M) (Edge N) f := by
  refine ⟨fun h => h.localTests.1, fun e => e.toLifts ?_⟩
  intro s a b y ha hb ne ay by'
  obtain ⟨t,at',bt⟩ := cm ha.1 hb.1
  obtain ⟨j,aj,bj,_⟩ := dm.exchange ha hb ne at' bt
  refine ⟨j,aj.1,bj.1,?_⟩
  obtain ⟨z,yz,jz⟩ := cn ay (e.maps aj).1
  obtain ⟨k,⟨ak,bk,_,least⟩,_⟩ := dn (e.maps ha).1 (e.maps hb).1
    (N.trans ay yz) (N.trans by' yz)
  have eq := ((e.maps aj).2.2 k ak (least _ (e.maps aj).1 (e.maps bj).1 jz)).resolve_left
    (fun h => (e.maps hb).separate (e.maps ha) (fun he => ne (e.inj ha hb he.symm)) (h ▸ bk))
  exact eq ▸ least y ay by' yz

noncomputable def row (M : System X) (R : X → X → Prop) (s : X) : List X := by
  classical
  exact (M.future s).filter fun t => decide (R s t)

theorem row_iff {R : X → X → Prop} {S : Y → Y → Prop}
    (r : ∀ {s t}, R s t → t ∈ M.future s) (q : ∀ {s t}, S s t → t ∈ N.future s) :
    (∀ s, ((row M R s).map f).Perm (row N S (f s))) ↔ Bij R S f := by
  have mr : ∀ {x t}, t ∈ row M R x ↔ R x t := by
    intro x t
    simp only [row,List.mem_filter,decide_eq_true_eq,and_iff_right_of_imp r]
  have ms : ∀ {x t}, t ∈ row N S x ↔ S x t := by
    intro x t
    simp only [row,List.mem_filter,decide_eq_true_eq,and_iff_right_of_imp q]
  have nr (s) : (row M R s).Nodup := (M.once _).filter _
  have ns (s) : (row N S s).Nodup := (N.once _).filter _
  constructor
  · intro h
    exact ⟨fun {s t} ht => ms.mp ((h s).mem_iff.mp (List.mem_map.mpr ⟨_,mr.mpr ht,rfl⟩)),
      fun {s y} hy => by
        obtain ⟨t,ht,eq⟩ := List.mem_map.mp ((h s).mem_iff.mpr (ms.mpr hy))
        exact ⟨t,mr.mp ht,eq⟩,
      fun {s a b} ha hb => (nodup_map_iff _ f (nr s)).mp ((h s).symm.nodup (ns _))
        a (mr.mpr ha) b (mr.mpr hb)⟩
  · intro h s
    apply same_terms ((nodup_map_iff _ f (nr s)).mpr
      (fun _ ha _ hb => h.inj (mr.mp ha) (mr.mp hb))) (ns _)
    intro y
    simp only [List.mem_map,mr,ms]
    constructor
    · rintro ⟨z,hz,rfl⟩; exact h.maps hz
    · exact h.onto

end Hopfkin.Dissect.CheckpointMaps
