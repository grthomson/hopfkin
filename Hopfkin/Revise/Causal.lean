-- P16, R1–R2: revising a fill. The events a fill caused are its filler's events plus every later
-- event that depends (does not commute) on them; rolling those back leaves a checkpoint of the
-- history, and refilling then resuming is trace-equivalent to a rerun with the new filler.
import Hopfkin.Core.Trace

namespace Hopfkin

/-- **Dependence closure.** Walk a log left to right; an event is *caused* if it depends on a
label in `acc` (the seed) or on an earlier caused event. Returns (kept, caused), each in order. -/
def causal (I : Nat → Nat → Bool) (acc : List Nat) : List Nat → List Nat × List Nat
  | [] => ([], [])
  | e :: l =>
    if acc.any (fun m => !I m e) then
      ((causal I (e :: acc) l).1, e :: (causal I (e :: acc) l).2)
    else (e :: (causal I acc l).1, (causal I acc l).2)

/-- kept events commute with the seed and with every caused event -/
theorem causal_kept_indep (I : Nat → Nat → Bool) :
    ∀ (l acc : List Nat), ∀ x ∈ (causal I acc l).1, ∀ m ∈ acc, I m x = true
  | [], _ => by simp [causal]
  | e :: l, acc => by
    intro x hx m hm
    unfold causal at hx
    split at hx
    · exact causal_kept_indep I l (e :: acc) x hx m (by simp [hm])
    · next h =>
      simp only [List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_exists, not_and,
        Bool.not_eq_false] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h m hm
      · exact causal_kept_indep I l acc x hx m hm

/-- kept events first, then caused events: the same trace as the log -/
theorem causal_traceEq {I : Nat → Nat → Bool} (hI : ∀ a b, I a b = I b a) :
    ∀ (l acc : List Nat), TraceEq I ((causal I acc l).1 ++ (causal I acc l).2) l
  | [], _ => TraceEq.refl' I []
  | e :: l, acc => by
    unfold causal
    split
    · have ih := causal_traceEq hI l (e :: acc)
      set k := (causal I (e :: acc) l).1
      set c := (causal I (e :: acc) l).2
      have hk : ∀ b ∈ k, I e b = true := fun b hb =>
        causal_kept_indep I l (e :: acc) b hb e (by simp)
      have h1 : TraceEq I (k ++ [e]) (e :: k) := TraceEq.symm' hI (TraceEq.move_past hk)
      have h2 : TraceEq I (k ++ e :: c) (e :: (k ++ c)) := by
        simpa using TraceEq.append h1 (TraceEq.refl' I c)
      exact h2.trans (by simpa using TraceEq.append (TraceEq.refl' I [e]) ih)
    · simpa using TraceEq.append (TraceEq.refl' I [e]) (causal_traceEq hI l acc)

/-! ### A revision: history `A ++ f ++ B`, fill `F` fired `f`, the refill `F'` fires `f'` -/

/-- the events caused by the fill (its filler's events, then their dependents in `B`), taken
against both the old and the new filler -/
def upF (I : Nat → Nat → Bool) (f f' B : List Nat) : List Nat := f ++ (causal I (f ++ f') B).2

/-- the rollback point: everything else -/
def keepF (I : Nat → Nat → Bool) (A f f' B : List Nat) : List Nat := A ++ (causal I (f ++ f') B).1

/-- rolling back: reversible events are undone; irreversible events stay in the history -/
def rollback (irr : Nat → Bool) (keep up : List Nat) : List Nat := keep ++ up.filter irr

/-- **revise_point.** The rollback point is a checkpoint of the history (a down-set of its
trace), and every other checkpoint avoiding the caused events lies inside it. -/
theorem revise_point {I : Nat → Nat → Bool} (hI : ∀ a b, I a b = I b a) (A f f' B : List Nat) :
    TraceEq I (keepF I A f f' B ++ upF I f f' B) (A ++ f ++ B) ∧
    IsDownset I (keepF I A f f' B) (A ++ f ++ B) ∧
    ∀ p, (A ++ f ++ B).Nodup → IsDownset I p (A ++ f ++ B) → (∀ x ∈ p, x ∉ upF I f f' B) →
      p.Subperm (keepF I A f f' B) := by
  set k := (causal I (f ++ f') B).1
  set c := (causal I (f ++ f') B).2
  have hkf : ∀ x ∈ k, ∀ m ∈ f, I x m = true := fun x hx m hm => by
    rw [hI]; exact causal_kept_indep I B _ x hx m (by simp [hm])
  have h : TraceEq I (keepF I A f f' B ++ upF I f f' B) (A ++ f ++ B) := by
    simp only [keepF, upF, List.append_assoc]
    refine TraceEq.append (TraceEq.refl' I A) ?_
    have h1 : TraceEq I (k ++ f ++ c) (f ++ k ++ c) :=
      TraceEq.append (TraceEq.comm_blocks hkf) (TraceEq.refl' I c)
    simpa [List.append_assoc] using
      h1.trans (by simpa [List.append_assoc] using
        TraceEq.append (TraceEq.refl' I f) (causal_traceEq hI B (f ++ f')))
  refine ⟨h, ⟨_, h⟩, fun p hnd ⟨s, hs⟩ hav => ?_⟩
  have hperm := hs.perm
  have hpn : p.Nodup := (hperm.nodup_iff.2 hnd).sublist (List.sublist_append_left p s)
  refine List.subperm_of_subset hpn fun x hx => ?_
  have hx' : x ∈ keepF I A f f' B ++ upF I f f' B :=
    (h.perm.mem_iff).2 ((hperm.mem_iff).1 (List.mem_append_left s hx))
  rcases List.mem_append.1 hx' with hx' | hx'
  · exact hx'
  · exact absurd hx' (hav x hx)

/-- **revise_sound.** If nothing the fill caused is irreversible, rolling back to the checkpoint,
refilling (firing `f'`) and re-running the rolled-back dependents gives the trace of a rerun with
the new filler, `A ++ f' ++ B`. -/
theorem revise_sound {I : Nat → Nat → Bool} (hI : ∀ a b, I a b = I b a) (irr : Nat → Bool)
    {A f f' B : List Nat} (hrev : ∀ e ∈ upF I f f' B, irr e = false) :
    TraceEq I (rollback irr (keepF I A f f' B) (upF I f f' B) ++ f' ++ (causal I (f ++ f') B).2)
      (A ++ f' ++ B) := by
  have hnil : (upF I f f' B).filter irr = [] := List.filter_eq_nil_iff.2 fun e he => by
    simp [hrev e he]
  set k := (causal I (f ++ f') B).1
  set c := (causal I (f ++ f') B).2
  have hkf : ∀ x ∈ k, ∀ m ∈ f', I x m = true := fun x hx m hm => by
    rw [hI]; exact causal_kept_indep I B _ x hx m (by simp [hm])
  simp only [rollback, hnil, List.append_nil, keepF, List.append_assoc]
  refine TraceEq.append (TraceEq.refl' I A) ?_
  have h1 : TraceEq I (k ++ f' ++ c) (f' ++ k ++ c) :=
    TraceEq.append (TraceEq.comm_blocks hkf) (TraceEq.refl' I c)
  simpa [List.append_assoc] using
    h1.trans (by simpa [List.append_assoc] using
      TraceEq.append (TraceEq.refl' I f') (causal_traceEq hI B (f ++ f')))

/-- with no dependence on the fill, nothing else is rolled back -/
theorem causal_indep (I : Nat → Nat → Bool) :
    ∀ (l acc : List Nat), (∀ m ∈ acc, ∀ x ∈ l, I m x = true) → causal I acc l = (l, [])
  | [], _, _ => rfl
  | e :: l, acc, h => by
    have he : acc.any (fun m => !I m e) = false := by
      simp only [List.any_eq_false, Bool.not_eq_true']
      exact fun m hm => by simp [h m hm e (by simp)]
    simp only [causal, he, Bool.false_eq_true, if_false,
      causal_indep I l acc fun m hm x hx => h m hm x (by simp [hx])]

end Hopfkin
