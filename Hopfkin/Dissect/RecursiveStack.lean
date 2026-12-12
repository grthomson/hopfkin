-- P17, Δ15 item 4: the one-hole case is McBride's stack.
-- * `Dis F A B X` is the generalised dissection ∂F(B, X) in the recursive argument: a shape, its
--   elements, a cell of the shape order with exactly one active position `i`, done positions
--   carrying `B` and pending positions carrying `X`. On chain shapes it is McBride's dissection,
--   with his clowns `B` and jokers `μF` (McBride's construction, restated in our setting).
-- * `Path` is `μY. F(A, B) × R ⊔ ∂F(B, μF) × Y`, and `pathEquiv : Path ≃ List ∂F(B, μF) × F(A, B) × R`:
--   a stack of dissections above the application that is running.
-- * `toFr` embeds paths into frames injectively, as frames with one running event
--   (`running_toFr`). When every shape order is total (`IsChain`, e.g. lists, or trees traversed
--   left to right), every frame with one running event is a path (`toFr_surj`), so
--   `oneEquiv : {f // f.running = 1} ≃ Path`. Under `∥` a frame with one running event can also
--   hold siblings that have started but run nothing, so the frames form a tree, not a stack.
-- The base is `F(A, B) × R`, the application in progress; McBride's tcata applies the algebra in
-- one step and never shows that state.
import Hopfkin.Dissect.RecursivePrune
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Hopfkin.Dissect
namespace OBif

variable {F : OBif} {A B R : Type}

mutual
/-- the number of running events of a frame -/
def Fr.running : Fr F A B R → ℕ
  | .run .. => 1
  | .wait _ _ _ _ _ k => ∑ i, (k i).running
def FSlot.running : {u : Prog} → FSlot F A B R u → ℕ
  | _, .pending _ => 0
  | _, .active f => f.running
  | _, .done _ => 0
end

/-- a slot from its status and the matching content -/
def FSlot.build : (u : Prog) → (u = .done → B) → (u = .pending → F.Mu A) →
    (u = .active → Fr F A B R) → FSlot F A B R u
  | .done, d, _, _ => .done (d rfl)
  | .pending, _, p, _ => .pending (p rfl)
  | .active, _, _, a => .active (a rfl)

def FSlot.getDone : {u : Prog} → FSlot F A B R u → u = .done → B
  | _, .done b, _ => b
  | _, .pending _, h => nomatch h
  | _, .active _, h => nomatch h

def FSlot.getPend : {u : Prog} → FSlot F A B R u → u = .pending → F.Mu A
  | _, .pending v, _ => v
  | _, .done _, h => nomatch h
  | _, .active _, h => nomatch h

theorem FSlot.build_running_ne {u : Prog} (hu : u ≠ .active) d p a :
    (FSlot.build (F := F) (A := A) (B := B) (R := R) u d p a).running = 0 := by
  cases u <;> simp_all [FSlot.build, FSlot.running]

theorem FSlot.build_running_active {u : Prog} (hu : u = .active) d p a :
    (FSlot.build (F := F) (A := A) (B := B) (R := R) u d p a).running = (a hu).running := by
  subst hu; rfl

theorem FSlot.build_inj {u : Prog} {d d' p p' a a'}
    (h : FSlot.build (F := F) (A := A) (B := B) (R := R) u d p a = FSlot.build u d' p' a') :
    (∀ h, d h = d' h) ∧ (∀ h, p h = p' h) ∧ ∀ h, a h = a' h := by
  cases u <;> simp_all [FSlot.build]

theorem FSlot.running_ne_zero {u : Prog} (k : FSlot F A B R u) (h : k.running ≠ 0) :
    u = .active := by
  cases k <;> simp_all [FSlot.running]

variable (F A) in
/-- the generalised dissection `∂F(B, X)` in the recursive argument -/
structure Dis (B X : Type) where
  s : F.Sh
  e : F.El s → A
  t : F.Rec s → Prog
  ht : IsCell (F.lt s) t
  i : F.Rec s
  hi : t i = .active
  uniq : ∀ j, t j = .active → j = i
  done : ∀ j, t j = .done → B
  pend : ∀ j, t j = .pending → X

variable (F A B R) in
/-- `μY. F(A, B) × R ⊔ ∂F(B, μF) × Y` -/
inductive Path
  | base (x : F.Obj A B) (r : R)
  | up (d : Dis F A B (F.Mu A)) (p : Path)

/-- the stack of dissections of a path, and its base -/
def Path.stack : Path F A B R → List (Dis F A B (F.Mu A)) × F.Obj A B × R
  | .base x r => ([], x, r)
  | .up d p => (d :: p.stack.1, p.stack.2)

/-- **McBride's stack**: a path is a list of dissections above a running application -/
def pathEquiv : Path F A B R ≃ List (Dis F A B (F.Mu A)) × F.Obj A B × R where
  toFun := Path.stack
  invFun x := x.1.foldr .up (.base x.2.1 x.2.2)
  left_inv p := by
    induction p with
    | base => rfl
    | up d p ih => exact congrArg (Path.up d) ih
  right_inv x := by
    obtain ⟨l, x, r⟩ := x
    induction l with
    | nil => rfl
    | cons d l ih =>
      show (d :: (List.foldr Path.up (Path.base x r) l).stack.1,
        (List.foldr Path.up (Path.base x r) l).stack.2) = _
      rw [show (List.foldr Path.up (Path.base x r) l).stack = (l, x, r) from ih]

/-- a path as a frame -/
def Path.toFr : Path F A B R → Fr F A B R
  | .base ⟨s, e, b⟩ r => .run s e b r
  | .up d p => .wait d.s d.e d.t d.ht ⟨d.i, by rw [d.hi]; decide⟩
      fun j => FSlot.build (d.t j) (d.done j) (d.pend j) fun _ => p.toFr

theorem running_toFr : ∀ p : Path F A B R, p.toFr.running = 1
  | .base ⟨_, _, _⟩ _ => rfl
  | .up d p => by
    show ∑ j, (FSlot.build (d.t j) (d.done j) (d.pend j) fun _ => p.toFr).running = 1
    rw [Finset.sum_eq_single d.i (fun j _ hj => FSlot.build_running_ne
      (fun h => hj (d.uniq j h)) _ _ _) (by simp), FSlot.build_running_active d.hi]
    exact running_toFr p

theorem toFr_injective : ∀ p p' : Path F A B R, p.toFr = p'.toFr → p = p'
  | .base ⟨_, _, _⟩ _, .base ⟨_, _, _⟩ _, h => by
    simp only [Path.toFr, Fr.run.injEq] at h
    obtain ⟨rfl, h₁, h₂, rfl⟩ := h
    cases h₁; cases h₂; rfl
  | .base ⟨_, _, _⟩ _, .up _ _, h => by simp [Path.toFr] at h
  | .up _ _, .base ⟨_, _, _⟩ _, h => by simp [Path.toFr] at h
  | .up d p, .up d' p', h => by
    obtain ⟨s, e, t, ht, i, hi, uniq, dn, pn⟩ := d
    obtain ⟨s', e', t', ht', i', hi', uniq', dn', pn'⟩ := d'
    simp only [Path.toFr, Fr.wait.injEq] at h
    obtain ⟨rfl, h₁, h₂, h₃⟩ := h
    cases h₁; cases h₂
    have hk := fun j => FSlot.build_inj (congrFun (eq_of_heq h₃) j)
    have hii : i' = i := uniq i' hi'
    subst hii
    have hp := toFr_injective p p' ((hk i').2.2 hi)
    subst hp
    have hd : dn = dn' := funext fun j => funext fun h => (hk j).1 h
    have hq : pn = pn' := funext fun j => funext fun h => (hk j).2.1 h
    subst hd hq
    rfl

/-- every shape order is total: lists, or trees traversed left to right -/
def IsChain (F : OBif) : Prop := ∀ s (i j : F.Rec s), i ≠ j → F.lt s i j = true ∨ F.lt s j i = true

theorem active_unique (hF : IsChain F) {s : F.Sh} {t : F.Rec s → Prog} (ht : IsCell (F.lt s) t)
    {i j : F.Rec s} (hi : t i = .active) (hj : t j = .active) : j = i := by
  by_contra h
  rcases hF s j i h with h' | h'
  · rw [Cell.antichain (lt := F.lt s) ⟨t, ht⟩ hj hi] at h'; cases h'
  · rw [Cell.antichain (lt := F.lt s) ⟨t, ht⟩ hi hj] at h'; cases h'

theorem FSlot.build_get {u : Prog} (k : FSlot F A B R u) (a : u = .active → Fr F A B R)
    (ha : ∀ (h : u = .active) f, k = h ▸ .active f → a h = f) :
    FSlot.build u k.getDone k.getPend a = k := by
  cases k with
  | pending => rfl
  | done => rfl
  | active f => exact congrArg FSlot.active (ha rfl f rfl)

theorem FSlot.cast_active_inj {u : Prog} (h : u = .active) (f g : Fr F A B R)
    (hfg : (h ▸ FSlot.active f : FSlot F A B R u) = h ▸ FSlot.active g) : f = g := by
  subst h; exact FSlot.active.inj hfg

mutual
/-- **On chain shapes, a frame with one running event is a path.** -/
theorem toFr_surj (hF : IsChain F) : ∀ f : Fr F A B R, f.running = 1 → ∃ p : Path F A B R, p.toFr = f
  | .run s e b r, _ => ⟨.base ⟨s, e, b⟩ r, rfl⟩
  | .wait s e t ht hne k, h => by
    change ∑ j, (k j).running = 1 at h
    obtain ⟨i, -, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h ▸ one_ne_zero)
    have hi := (k i).running_ne_zero hi0
    have huniq : ∀ j, t j = .active → j = i := fun j hj => active_unique hF ht hi hj
    have h1 : (k i).running = 1 := by
      rw [← h, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
      by_contra hj0; exact hj (huniq j ((k j).running_ne_zero hj0))
    obtain ⟨f, p, hkf, hp⟩ := slot_surj hF (k i) hi h1
    refine ⟨.up ⟨s, e, t, ht, i, hi, huniq, fun j => (k j).getDone, fun j => (k j).getPend⟩ p, ?_⟩
    show Fr.wait s e t ht _ _ = _
    congr 1
    funext j
    refine FSlot.build_get (k j) _ fun hj g hg => ?_
    have := huniq j hj; subst j
    rw [hkf] at hg
    rw [hp, FSlot.cast_active_inj hi f g hg]
theorem slot_surj (hF : IsChain F) : ∀ {u : Prog} (k : FSlot F A B R u) (hu : u = .active),
    k.running = 1 → ∃ (f : Fr F A B R) (p : Path F A B R),
      k = (hu ▸ FSlot.active f : FSlot F A B R u) ∧ p.toFr = f
  | _, .active f, rfl, h => by
    obtain ⟨p, hp⟩ := toFr_surj hF f h
    exact ⟨f, p, rfl, hp⟩
  | _, .pending _, h, _ => nomatch h
  | _, .done _, h, _ => nomatch h
end

/-- **Item 4.** On chain shapes, the frames with one running event are McBride's stacks:
`{f // f.running = 1} ≃ Path ≃ List ∂F(B, μF) × F(A, B) × R`. -/
noncomputable def oneEquiv (hF : IsChain F) : {f : Fr F A B R // f.running = 1} ≃ Path F A B R :=
  (Equiv.ofBijective (fun p : Path F A B R => (⟨p.toFr, running_toFr p⟩ : {f // f.running = 1}))
    ⟨fun p p' h => toFr_injective p p' (congrArg Subtype.val h),
     fun f => (toFr_surj hF f.1 f.2).imp fun _ hp => Subtype.ext hp⟩).symm

end OBif
end Hopfkin.Dissect
