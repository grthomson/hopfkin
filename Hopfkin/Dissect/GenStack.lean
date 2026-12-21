-- P17, generalised stack. For ANY shape orders, a frame with exactly one running event is a stack
-- of generalised layers above the running application:
--   `genOneEquiv : {f // f.running = 1} ≃ GPath ≃ List GDis × F(A, B) × R`.
-- A layer `GDis` is the derivative, in the in-progress argument, of the cell functor at the
-- waiting node: one marked in-progress child (the one leading to the running application), and
-- every other child pending (`μF`), done (`B`) or itself in progress with nothing running (a
-- frame with `running = 0`). The cell condition on the statuses is the shape order's.
-- * Chains (`IsChain`): no second in-progress child exists, so `GDis ≃ Dis` (`gdisEquivDis`) and
--   this is McBride's stack (`RecursiveStack.oneEquiv`).
-- * Antichains: every sibling is an arbitrary zero-running state; on paper these form the free
--   monad `μY. B + F(A, Y)`, so a layer is the ordinary one-hole context of `F` at that type
--   (the zipper of the free monad). That identification is not mechanised here.
import Hopfkin.Dissect.RecursiveStack

namespace Hopfkin.Dissect
namespace OBif

open Classical

variable {F : OBif} {A B R : Type}

/-- the frame in an in-progress slot -/
def FSlot.getAct : {u : Prog} → FSlot F A B R u → u = .active → Fr F A B R
  | _, .active f, _ => f
  | _, .pending _, h => nomatch h
  | _, .done _, h => nomatch h

theorem FSlot.getAct_running {u : Prog} (k : FSlot F A B R u) (h : u = .active) :
    (k.getAct h).running = k.running := by
  cases k with
  | active f => rfl
  | pending => cases h
  | done => cases h

theorem FSlot.getAct_eq {u : Prog} (k : FSlot F A B R u) (h : u = .active) (g : Fr F A B R)
    (hg : k = h ▸ FSlot.active g) : k.getAct h = g := by
  subst h; subst hg; rfl

variable (F A B R) in
/-- a generalised layer: a cell of the shape order with a marked in-progress child `i`; other
in-progress children are frames running nothing -/
structure GDis where
  s : F.Sh
  e : F.El s → A
  t : F.Rec s → Prog
  ht : IsCell (F.lt s) t
  i : F.Rec s
  hi : t i = .active
  done : ∀ j, t j = .done → B
  pend : ∀ j, t j = .pending → F.Mu A
  act : ∀ j, t j = .active → j ≠ i → Fr F A B R
  hact : ∀ j h hj, (act j h hj).running = 0

variable (F A B R) in
/-- `μY. F(A, B) × R ⊔ GDis × Y` -/
inductive GPath
  | base (x : F.Obj A B) (r : R)
  | up (d : GDis F A B R) (p : GPath)

def GPath.stack : GPath F A B R → List (GDis F A B R) × F.Obj A B × R
  | .base x r => ([], x, r)
  | .up d p => (d :: p.stack.1, p.stack.2)

/-- a generalised path is a list of layers above a running application -/
def gpathEquiv : GPath F A B R ≃ List (GDis F A B R) × F.Obj A B × R where
  toFun := GPath.stack
  invFun x := x.1.foldr .up (.base x.2.1 x.2.2)
  left_inv p := by
    induction p with
    | base => rfl
    | up d p ih => exact congrArg (GPath.up d) ih
  right_inv x := by
    obtain ⟨l, x, r⟩ := x
    induction l with
    | nil => rfl
    | cons d l ih =>
      show (d :: (List.foldr GPath.up (GPath.base x r) l).stack.1,
        (List.foldr GPath.up (GPath.base x r) l).stack.2) = _
      rw [show (List.foldr GPath.up (GPath.base x r) l).stack = (l, x, r) from ih]

/-- a generalised path as a frame -/
noncomputable def GPath.toFr : GPath F A B R → Fr F A B R
  | .base ⟨s, e, b⟩ r => .run s e b r
  | .up d p => .wait d.s d.e d.t d.ht ⟨d.i, by rw [d.hi]; decide⟩
      fun j => FSlot.build (d.t j) (d.done j) (d.pend j)
        fun h => if hj : j = d.i then p.toFr else d.act j h hj

theorem running_gtoFr : ∀ p : GPath F A B R, p.toFr.running = 1
  | .base ⟨_, _, _⟩ _ => rfl
  | .up d p => by
    show ∑ j, (FSlot.build (d.t j) (d.done j) (d.pend j)
      fun h => if hj : j = d.i then p.toFr else d.act j h hj).running = 1
    rw [Finset.sum_eq_single d.i (fun j _ hj => ?_) (by simp)]
    · rw [FSlot.build_running_active d.hi]; simpa using running_gtoFr p
    · by_cases ha : d.t j = .active
      · rw [FSlot.build_running_active ha]; simpa [hj] using d.hact j ha hj
      · exact FSlot.build_running_ne ha _ _ _

theorem gtoFr_injective : ∀ p p' : GPath F A B R, p.toFr = p'.toFr → p = p'
  | .base ⟨_, _, _⟩ _, .base ⟨_, _, _⟩ _, h => by
    simp only [GPath.toFr, Fr.run.injEq] at h
    obtain ⟨rfl, h₁, h₂, rfl⟩ := h
    cases h₁; cases h₂; rfl
  | .base ⟨_, _, _⟩ _, .up _ _, h => by simp [GPath.toFr] at h
  | .up _ _, .base ⟨_, _, _⟩ _, h => by simp [GPath.toFr] at h
  | .up d p, .up d' p', h => by
    obtain ⟨s, e, t, ht, i, hi, dn, pn, ac, hac⟩ := d
    obtain ⟨s', e', t', ht', i', hi', dn', pn', ac', hac'⟩ := d'
    simp only [GPath.toFr, Fr.wait.injEq] at h
    obtain ⟨rfl, h₁, h₂, h₃⟩ := h
    cases h₁; cases h₂
    have hk := fun j => FSlot.build_inj (congrFun (eq_of_heq h₃) j)
    have hii : i' = i := by
      by_contra hne
      have hx := (hk i).2.2 hi
      have hne' : i ≠ i' := fun h => hne h.symm
      simp only [hne', dite_false, dite_true] at hx
      have h1 := running_gtoFr p
      rw [hx, hac'] at h1
      exact Nat.zero_ne_one h1
    subst hii
    have hp : p = p' := gtoFr_injective p p' (by simpa using (hk i').2.2 hi)
    subst hp
    have hd : dn = dn' := funext fun j => funext fun h => (hk j).1 h
    have hq : pn = pn' := funext fun j => funext fun h => (hk j).2.1 h
    have ha : ac = ac' := funext fun j => funext fun h => funext fun hj => by
      simpa [hj] using (hk j).2.2 h
    subst hd hq ha
    rfl

mutual
/-- **For any shape orders, a frame with one running event is a generalised path.** -/
theorem gtoFr_surj : ∀ f : Fr F A B R, f.running = 1 → ∃ p : GPath F A B R, p.toFr = f
  | .run s e b r, _ => ⟨.base ⟨s, e, b⟩ r, rfl⟩
  | .wait s e t ht hne k, h => by
    change ∑ j, (k j).running = 1 at h
    obtain ⟨i, -, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h ▸ one_ne_zero)
    have hi := (k i).running_ne_zero hi0
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (k j).running) (Finset.mem_univ i)
    rw [h] at hsplit
    simp only at hsplit
    have h1 : (k i).running = 1 := by omega
    have h0 : ∀ j, j ≠ i → (k j).running = 0 := by
      intro j hj
      have hr : ∑ x ∈ Finset.univ.erase i, (k x).running = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hr) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    obtain ⟨f, p, hkf, hp⟩ := gslot_surj (k i) hi h1
    refine ⟨.up ⟨s, e, t, ht, i, hi, fun j => (k j).getDone, fun j => (k j).getPend,
      fun j h _ => (k j).getAct h,
      fun j h hj => (FSlot.getAct_running (k j) h).trans (h0 j hj)⟩ p, ?_⟩
    show Fr.wait s e t ht _ _ = _
    congr 1
    funext j
    refine FSlot.build_get (k j) _ fun hj g hg => ?_
    by_cases hji : j = i
    · subst j
      dsimp only
      rw [dif_pos rfl, hp]
      rw [hkf] at hg
      exact FSlot.cast_active_inj hi f g hg
    · dsimp only
      rw [dif_neg hji]
      exact FSlot.getAct_eq (k j) hj g hg
theorem gslot_surj : ∀ {u : Prog} (k : FSlot F A B R u) (hu : u = .active),
    k.running = 1 → ∃ (f : Fr F A B R) (p : GPath F A B R),
      k = (hu ▸ FSlot.active f : FSlot F A B R u) ∧ p.toFr = f
  | _, .active f, rfl, h => by
    obtain ⟨p, hp⟩ := gtoFr_surj f h
    exact ⟨f, p, rfl, hp⟩
  | _, .pending _, h, _ => nomatch h
  | _, .done _, h, _ => nomatch h
end

/-- **Generalised stack.** For any shape orders, the frames with exactly one running event are
the generalised paths, i.e. `List GDis × F(A, B) × R` (by `gpathEquiv`). -/
noncomputable def genOneEquiv : {f : Fr F A B R // f.running = 1} ≃ GPath F A B R :=
  (Equiv.ofBijective (fun p : GPath F A B R => (⟨p.toFr, running_gtoFr p⟩ : {f // f.running = 1}))
    ⟨fun p p' h => gtoFr_injective p p' (congrArg Subtype.val h),
     fun f => (gtoFr_surj f.1 f.2).imp fun _ hp => Subtype.ext hp⟩).symm

/-- **Chains recover McBride.** On chain shapes a layer has no second in-progress child, so it is
McBride's dissection `∂F(B, μF)`. -/
def gdisEquivDis (hF : IsChain F) : GDis F A B R ≃ Dis F A B (F.Mu A) where
  toFun d := ⟨d.s, d.e, d.t, d.ht, d.i, d.hi, fun _ hj => active_unique hF d.ht d.hi hj,
    d.done, d.pend⟩
  invFun d := ⟨d.s, d.e, d.t, d.ht, d.i, d.hi, d.done, d.pend,
    fun j h hj => absurd (d.uniq j h) hj, fun j h hj => absurd (d.uniq j h) hj⟩
  left_inv d := by
    obtain ⟨s, e, t, ht, i, hi, dn, pn, ac, hac⟩ := d
    have : (fun j h hj => absurd (active_unique hF ht hi h) hj : ∀ j, t j = .active → j ≠ i →
        Fr F A B R) = ac := funext fun j => funext fun h => funext fun hj =>
      absurd (active_unique hF ht hi h) hj
    subst this
    rfl
  right_inv _ := rfl

end OBif
end Hopfkin.Dissect
