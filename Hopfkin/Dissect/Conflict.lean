/- What the two-hole test adds (paper: `prop:conflict-test`).

Under the single-move bijection, a map fails to lift futures only by sending
one-step continuations of two conflicting moves to the same state, provided
squares of the target are determined by their bottom and middle points (as
for configurations of an event structure). Such a merge always fails the
two-hole test. With a conflict-free source the condition is vacuous, which
extends `directed_iff` to targets with conflict. -/
import Hopfkin.Dissect.LocalTests

namespace Hopfkin.Dissect.CheckpointMaps
variable {X Y : Type} {M : System X} {N : System Y} {f : X → Y}

/-- Two states with no common future state. -/
def Conflict (M : System X) (a b : X) : Prop :=
  ¬ ∃ u, u ∈ M.future a ∧ u ∈ M.future b

/-- Squares with a common bottom and the same two middle points coincide. -/
def UniqueTops (N : System Y) : Prop :=
  ∀ {s a b t t'}, Edge N s a → Edge N s b → a ≠ b →
    Edge N a t → Edge N b t → Edge N a t' → Edge N b t' → t = t'

/-- One step past each of two conflicting moves, sent to the same state. -/
def CrossMerge (M : System X) (f : X → Y) : Prop :=
  ∃ s a b ta tb, Edge M s a ∧ Edge M s b ∧ Conflict M a b ∧
    Edge M a ta ∧ Edge M b tb ∧ f ta = f tb

theorem Conflict.ne {a b : X} (c : Conflict M a b) : a ≠ b := by
  rintro rfl
  exact c ⟨a, M.refl a, M.refl a⟩

/-- A cross merge, under the single-move bijection, fails the two-hole test. -/
theorem crossMerge_top (dn : Distributed N) (e : Bij (Edge M) (Edge N) f)
    (c : CrossMerge M f) : ¬ Bij (Top M) (Top N) f := by
  intro sq
  obtain ⟨s,a,b,ta,tb,ha,hb,cab,hta,htb,eq⟩ := c
  have neq : f a ≠ f b := fun h => cab.ne (e.inj ha hb h)
  have btop : Edge N (f b) (f ta) := by rw [eq]; exact e.maps htb
  obtain ⟨z,⟨u,v,hu,hv,uv,uz,vz⟩,hz⟩ :=
    sq.onto (x := s) (y := f ta) ⟨_,_,e.maps ha,e.maps hb,neq,e.maps hta,btop⟩
  have four := dn.four (e.maps ha) (e.maps hb) neq (e.maps hta) btop
  have mid : ∀ {w}, Edge M s w → Edge M w z → w = a ∨ w = b := by
    intro w hw wz
    have wt : f ta ∈ N.future (f w) := by rw [← hz]; exact (e.maps wz).1
    rcases four _ (e.maps hw).1 wt with h | h | h | h
    · exact False.elim ((e.maps hw).2.1 h.symm)
    · exact .inl (e.inj hw ha h)
    · exact .inr (e.inj hw hb h)
    · exact False.elim ((e.maps wz).2.1 (h.trans hz.symm))
  apply cab
  rcases mid hu uz with h1 | h1 <;> rcases mid hv vz with h2 | h2 <;> subst h1 h2
  · exact False.elim (uv rfl)
  · exact ⟨z, uz.1, vz.1⟩
  · exact ⟨z, vz.1, uz.1⟩
  · exact False.elim (uv rfl)

/-- **Conflict is what the two-hole test sees.** -/
theorem conflict_iff (dm : Distributed M) (dn : Distributed N) (un : UniqueTops N)
    (e : Bij (Edge M) (Edge N) f) : Lifts M N f ↔ ¬ CrossMerge M f := by
  refine ⟨fun h c => crossMerge_top dn e c h.localTests.2, fun nc => e.toLifts ?_⟩
  intro s a b y ha hb ne ay by'
  have neq : f a ≠ f b := fun h => ne (e.inj ha hb h)
  obtain ⟨j',aj',bj',jy,_⟩ := dn.exchange (e.maps ha) (e.maps hb) neq ay by'
  obtain ⟨ta,hta,ea⟩ := e.onto aj'
  obtain ⟨tb,htb,eb⟩ := e.onto bj'
  have compat : ∃ u, u ∈ M.future a ∧ u ∈ M.future b :=
    Classical.byContradiction fun cab =>
      nc ⟨s,a,b,ta,tb,ha,hb,cab,hta,htb,ea.trans eb.symm⟩
  obtain ⟨u,au,bu⟩ := compat
  obtain ⟨j,aj,bj,_⟩ := dm.exchange ha hb ne au bu
  refine ⟨j,aj.1,bj.1,?_⟩
  rw [un (e.maps ha) (e.maps hb) neq (e.maps aj) (e.maps bj) aj' bj']
  exact jy

/-- Under the single-move bijection, the image future of a directed source is directed. -/
theorem Bij.directed (cm : Directed M) (e : Bij (Edge M) (Edge N) f) {a : X} {y y' : Y}
    (hy : y ∈ N.future (f a)) (hy' : y' ∈ N.future (f a)) :
    ∃ t, t ∈ N.future y ∧ t ∈ N.future y' := by
  obtain ⟨z,az,rfl⟩ := e.lift hy
  obtain ⟨z',az',rfl⟩ := e.lift hy'
  obtain ⟨u,zu,z'u⟩ := cm az az'
  exact ⟨f u, e.monotone zu, e.monotone z'u⟩

/-- A conflict-free source needs only the single-move test, whatever the target's conflict.
No hypothesis on squares of the target. -/
theorem directed_source_iff (dm : Distributed M) (dn : Distributed N) (cm : Directed M) :
    Lifts M N f ↔ Bij (Edge M) (Edge N) f := by
  refine ⟨fun h => h.localTests.1, fun e => e.toLifts ?_⟩
  intro s a b y ha hb ne ay by'
  obtain ⟨t,at',bt⟩ := cm ha.1 hb.1
  obtain ⟨j,aj,bj,_⟩ := dm.exchange ha hb ne at' bt
  refine ⟨j,aj.1,bj.1,?_⟩
  obtain ⟨z,yz,jz⟩ := e.directed cm ay (e.maps aj).1
  obtain ⟨k,⟨ak,bk,_,least⟩,_⟩ := dn (e.maps ha).1 (e.maps hb).1
    (N.trans ay yz) (N.trans by' yz)
  have eq := ((e.maps aj).2.2 k ak (least _ (e.maps aj).1 (e.maps bj).1 jz)).resolve_left
    (fun h => (e.maps hb).separate (e.maps ha) (fun he => ne (e.inj ha hb he.symm)) (h ▸ bk))
  exact eq ▸ least y ay by' yz

end Hopfkin.Dissect.CheckpointMaps
