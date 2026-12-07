-- Per-instance fill: in-place families keyed by site (definitions and structural lemmas).
import Hopfkin.Core.EvalGFacts

namespace Hopfkin

/-- the in-place family for hole `u`: the copy with key `i` runs `F i` when it is reached -/
def famOf (u : Nat) (F : Inst → Tm) : Nat → Inst → Option Tm :=
  fun w i => if w = u then some (F i) else none

/-- no holes; the only placeholders are those of hole `u` -/
def FamOnly (u : Nat) : Tm → Prop
  | .hole _ _       => False
  | .fam w _        => w = u
  | .pair a b       => FamOnly u a ∧ FamOnly u b
  | .box t          => FamOnly u t
  | .letbox _ _ t s => FamOnly u t ∧ FamOnly u s
  | .ite _ t s      => FamOnly u t ∧ FamOnly u s
  | .eff _ t        => FamOnly u t
  | .rep _ _ _ t    => FamOnly u t
  | .lam _ t        => FamOnly u t
  | .app f a        => FamOnly u f ∧ FamOnly u a
  | .beta _ s a     => FamOnly u s ∧ FamOnly u a
  | .opn t          => FamOnly u t
  | _               => True

theorem famOnly_defer {u : Nat} {t : Tm} (h : OnlyHole u t) : FamOnly u (defer u t) := by
  induction t with
  | hole w i => simp only [OnlyHole] at h; subst h; simp [defer, FamOnly]
  | _ => simp_all [OnlyHole, FamOnly, defer]

theorem famOnly_of_complete {u : Nat} {d : Tm} (h : Complete d) : FamOnly u d := by
  induction d <;> simp_all [Complete, FamOnly]

theorem famOnly_tag {u : Nat} {w : Tm} (h : FamOnly u w) (p : Site) : FamOnly u (tag p w) := by
  induction w <;> simp_all [FamOnly, tag]

theorem famOnly_tagC {u : Nat} (c : List Site) : ∀ {w}, FamOnly u w → FamOnly u (tagC c w) := by
  induction c with
  | nil => intro w h; exact h
  | cons p c ih => intro w h; exact ih (famOnly_tag h p)

theorem famOnly_subst {u x : Nat} {st : Nat → List Site} {w : Tm} (hw : FamOnly u w) :
    ∀ {s : Tm} (k : Nat), FamOnly u s → FamOnly u (substG x st w k s) := by
  intro s
  induction s with
  | var y => intro k _; simp only [substG]; split
             · exact famOnly_tagC _ hw
             · trivial
  | _ => simp_all [substG, FamOnly] <;> (intros; split <;> simp_all)

theorem famOnly_tuple {u : Nat} : ∀ {ts : List Tm}, (∀ t ∈ ts, FamOnly u t) → FamOnly u (tuple ts)
  | [], _ => trivial
  | t :: ts, h => ⟨h t (by simp), famOnly_tuple fun s hs => h s (by simp [hs])⟩

theorem famOnly_copies {u b k x : Nat} {t : Tm} (h : FamOnly u t) :
    FamOnly u (tuple (repCopies b k x t)) := by
  apply famOnly_tuple
  intro c hc
  simp only [repCopies, List.mem_map] at hc
  obtain ⟨i, _, rfl⟩ := hc
  exact famOnly_tag (famOnly_subst (w := .const i) trivial 0 h) _

theorem defer_tag (u : Nat) (p : Site) (w : Tm) : defer u (tag p w) = tag p (defer u w) := by
  induction w with
  | hole w i => by_cases h : w = u <;> simp [defer, tag, h]
  | _ => simp_all [defer, tag]

theorem defer_tagC (u : Nat) (c : List Site) : ∀ w, defer u (tagC c w) = tagC c (defer u w) := by
  induction c with
  | nil => intro w; rfl
  | cons p c ih => intro w; simp only [tagC, List.foldl_cons] at *; rw [ih, defer_tag]

theorem occ_defer (u x : Nat) (s : Tm) : occ x (defer u s) = occ x s := by
  induction s with
  | hole w i => by_cases h : w = u <;> simp [defer, occ, h]
  | _ => simp_all [defer, occ]

theorem defer_substG {u x : Nat} {st : Nat → List Site} {w : Tm} : ∀ (s : Tm) (k : Nat),
    defer u (substG x st w k s) = substG x st (defer u w) k (defer u s) := by
  intro s
  induction s with
  | var y => intro k; by_cases h : x = y <;> simp [substG, defer, h, defer_tagC]
  | hole w' i => intro k; by_cases h : w' = u <;> simp [substG, defer, h]
  | letbox c y t s iht ihs =>
    intro k; by_cases h : x = y
    · subst h; simp [substG, defer, iht]
    · simp [substG, defer, h, iht, ihs, occ_defer]
  | beta y s a ihs iha =>
    intro k; by_cases h : x = y
    · subst h; simp [substG, defer, iha]
    · simp [substG, defer, h, ihs, iha, occ_defer]
  | rep c n y t ih => intro k; by_cases h : x = y <;> simp [substG, defer, h, ih]
  | lam y t ih => intro k; by_cases h : x = y <;> simp [substG, defer, h, ih]
  | _ => simp_all [substG, defer, occ_defer]

theorem defer_tuple (u : Nat) (ts : List Tm) : defer u (tuple ts) = tuple (ts.map (defer u)) := by
  induction ts <;> simp_all [tuple, defer]

theorem defer_copies {u : Nat} (b k x : Nat) (t : Tm) :
    defer u (tuple (repCopies b k x t)) = tuple (repCopies b k x (defer u t)) := by
  rw [defer_tuple]
  simp [repCopies, Function.comp_def, defer_tag, defer_substG, defer]

theorem done_defer {u : Nat} {v : Tm} (h : Done v) : Done (defer u v) := by
  induction v <;> simp_all [Done, defer]

theorem footAll_defer (E : EffCtx) (u : Nat) (t : Tm) : footAll E (defer u t) = footAll E t := by
  induction t with
  | hole w i => by_cases h : w = u <;> simp [defer, footAll, h]
  | _ => simp_all [defer, footAll]

theorem pend_defer (E : EffCtx) (u : Nat) (t : Tm) : pend E (defer u t) = pend E t := by
  induction t with
  | hole w i => by_cases h : w = u <;> simp [defer, pend, footAll, h]
  | pair a b iha ihb => simp [defer, pend, iha, ihb]
  | box _ _ => simp [defer, pend]
  | lam _ _ _ => simp [defer, pend]
  | const _ => simp [defer, pend]
  | var _ => simp [defer, pend]
  | fam _ _ => simp [defer, pend]
  | _ => simp [defer, pend, footAll, footAll_defer]

theorem pend_defer_le {E : EffCtx} {u : Nat} (t : Tm) : ∀ e ∈ pend E (defer u t), e ∈ pend E t := by
  rw [pend_defer]; exact fun _ h => h

end Hopfkin
