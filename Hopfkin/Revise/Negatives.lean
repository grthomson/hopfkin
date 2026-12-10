-- P16, R4: the converses of revise_sound fail on concrete witnesses (kernel `decide`).
-- Numbered N19a–c: N13 (eager per-copy fill) and N14–N16 (zones) are already taken.
import Hopfkin.Revise.Causal
import Hopfkin.Core.DepthCorollaries

namespace Hopfkin

namespace ReviseNeg

/-- labels `1` and `3` conflict; everything else commutes -/
def I13 (a b : Nat) : Bool := !((a == 1 && b == 3) || (a == 3 && b == 1))

/-- **N19a. Rolling back past an irreversible event.** The fill fired `1`, which is irreversible,
and is revised to fire `2`. Rollback cannot undo `1`, so the history is `[1, 2]`; the rerun with
the new filler is `[2]`. No reordering relates them (they are not even permutations). -/
theorem N19a_irreversible (I : Nat → Nat → Bool) :
    rollback (· == 1) (keepF I [] [1] [2] []) (upF I [1] [2] []) ++ [2] = [1, 2] ∧
      ¬ TraceEq I [1, 2] ([] ++ [2] ++ []) := by
  refine ⟨by simp [rollback, keepF, upF, causal], fun h => ?_⟩
  exact absurd h.perm.length_eq (by simp)

/-- **N19b. Keeping an event that depended on the old filler.** The fill fired `1`; a later event
`3` conflicts with it. Revising the fill (it fires `1` again, with a new value) but keeping `3`
gives `[3, 1]`; the rerun is `[1, 3]`, and conflicting events cannot be reordered. The dependence
closure does roll `3` back. -/
theorem N19b_kept_dependent :
    ¬ TraceEq I13 ([3] ++ [1]) ([] ++ [1] ++ [3]) ∧ upF I13 [1] [1] [3] = [1, 3] ∧
      keepF I13 [] [1] [1] [3] = [] := by
  refine ⟨fun h => ?_, by decide, by decide⟩
  have := TraceEq.proj (a := 1) (b := 3) (by decide) (by decide) h
  exact absurd this (by decide)

/-- the old numbering's filler result: its own copies are named `{(0,0)}`, `{(0,1)}` -/
def dvOld : Tm := .pair (.hole 1 {(0, 0)}) (.hole 1 {(0, 1)})

theorem dvOld_run : eval E₀ 80 (number (DepthTests.dupS 1)) = some (dvOld, []) := by
  decide +kernel

/-- the `?v` names that copy `i` of the trunk contributes -/
def copyNames (dv : Tm) (i : Inst) : List Inst := (instances 1 dv).map (· ∪ i)

/-- **N19c. Per-copy revision without depth ids touches the wrong copy.** Old numbering: copy
`{(0,0)}` and copy `{(0,1)}` both contribute the name `{(0,0),(0,1)}`, so no name-based
selection can pick out exactly copy `{(0,0)}`'s events. With depth ids (`DepthTests.dv1`), the
split by depth selects exactly that copy. -/
theorem N19c_no_depth_ids :
    (¬ ∃ sel : Inst → Bool, (∀ n ∈ copyNames dvOld {(0, 0)}, sel n = true) ∧
        ∀ n ∈ copyNames dvOld {(0, 1)}, sel n = false) ∧
      ((copyNames DepthTests.dv1 {(0, 0)}).all fun n => (splitAt 0 n).1 == {(0, 0)}) ∧
      ((copyNames DepthTests.dv1 {(0, 1)}).all fun n => (splitAt 0 n).1 != {(0, 0)}) := by
  refine ⟨fun ⟨sel, h₁, h₂⟩ => ?_, by decide +kernel, by decide +kernel⟩
  have a := h₁ {(0, 0), (0, 1)} (by decide)
  have b := h₂ {(0, 0), (0, 1)} (by decide)
  simp_all

end ReviseNeg

end Hopfkin
