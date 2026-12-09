-- P15 tests T1–T7: depth-encoded fills give distinct, order-independent names.
import Hopfkin.Core.Depth
import Hopfkin.Core.PerInstanceDefs

namespace Hopfkin

namespace DepthTests

/-- `letbox x = box ?h in (x, x)`: duplicates hole `h` -/
def dupS (h : Nat) : Tm := .letbox 0 0 (.box (.hole h ∅)) (.pair (.var 0) (.var 0))

def tD : Tm := atDepth0 (dupS 0)   -- trunk, hole ?u = 0
def f1 : Tm := atDepth0 (dupS 1)   -- filler with ?v = 1
def f2 : Tm := atDepth0 (dupS 2)   -- filler with ?w = 2

/-- the names of hole `v` in the result of a run -/
def names (v : Nat) (o : Option (Tm × List Nat)) : Option (List Inst) := o.map (instances v ·.1)

/-- run then fill (resume) -/
def resume (t : Tm) (g : Tm → Tm) : Option (Tm × List Nat) :=
  (eval E₀ 80 t).bind fun p => eval E₀ 80 (g p.1)

-- ids: the trunk's let-box is `Nat.pair 0 0 = 0`; the filler's, one level down, `Nat.pair 1 0 = 2`
#guard tD == .letbox 0 0 (.box (.hole 0 ∅)) (.pair (.var 0) (.var 0))
#guard shiftBy 1 f1 == .letbox 2 0 (.box (.hole 1 ∅)) (.pair (.var 0) (.var 0))

/-! T1 (regression). Old numbering: the filler reuses id 0 and the four copies of `?v` have three
names. Depth-encoded ids: four distinct names `{(0,a), (2,b)}`. -/
#guard names 1 (eval E₀ 80 (fillUniform 0 (number (dupS 1)) (number (dupS 0)))) ==
  some [{(0, 0)}, {(0, 0), (0, 1)}, {(0, 0), (0, 1)}, {(0, 1)}]
#guard names 1 (eval E₀ 80 (fillAt 0 0 f1 tD)) ==
  some [{(0, 0), (2, 0)}, {(0, 0), (2, 1)}, {(0, 1), (2, 0)}, {(0, 1), (2, 1)}]
#guard (names 1 (eval E₀ 80 (fillAt 0 0 f1 tD))).map (fun n => decide n.Nodup) == some true

/-! T2. Resume (run, then fill) and rerun (fill, then run) give the same names. -/
#guard names 1 (resume tD (fillAt 0 0 f1)) == names 1 (eval E₀ 80 (fillAt 0 0 f1 tD))

/-! T3. Chain rule, uniform: `2 × 2` names, exactly `{j ∪ i}` over the trunk's and filler's
copies. -/
#guard (do
    let r ← eval E₀ 80 tD
    let dv ← eval E₀ 80 (shiftBy 1 f1)
    let n ← names 1 (eval E₀ 80 (fillAt 0 0 f1 tD))
    pure ((instances 0 r.1).length, (instances 1 dv.1).length, n.length,
      n == (instances 0 r.1).flatMap fun i => (instances 1 dv.1).map (· ∪ i))) ==
  some (2, 2, 4, true)

/-! T4. Chain rule, per instance: copy `{(0,0)}` gets a duplicating filler, copy `{(0,1)}` a
filler with one `?v`: 3 distinct names, the same by resume and by rerun (lazy family). -/
def single1 : Tm := atDepth0 (.pair (.hole 1 ∅) (.const 0))
def Φ (i : Inst) : Tm := if i = {(0, 0)} then shiftBy 1 f1 else shiftBy 1 single1

#guard names 1 (resume tD (fillFamily 0 fun i => transport i (Φ i))) ==
  some [{(0, 0), (2, 0)}, {(0, 0), (2, 1)}, {(0, 1)}]
#guard names 1 (evalG E₀ (famOf 0 Φ) 80 (defer 0 tD)) ==
  names 1 (resume tD (fillFamily 0 fun i => transport i (Φ i)))

/-! T5. Three levels: 8 distinct names of 3 levels each; outer-first, inner-first and resume
interleaved with both fills agree. (`fillAt_assoc` proves the two rerun terms equal.) -/
def outerFirst : Tm := fillAt 1 1 f2 (fillAt 0 0 f1 tD)
def innerFirst : Tm := fillAt 0 0 (fillAt 1 0 f2 f1) tD

#guard outerFirst == innerFirst
#guard (names 2 (eval E₀ 80 outerFirst)).map (fun n => (n.length, decide n.Nodup,
  n.all fun i => (levels i).length == 3)) == some (8, true, true)
#guard names 2 (eval E₀ 80 innerFirst) == names 2 (eval E₀ 80 outerFirst)
#guard names 2 ((eval E₀ 80 tD).bind fun p => (eval E₀ 80 (fillAt 0 0 f1 p.1)).bind fun q =>
  eval E₀ 80 (fillAt 1 1 f2 q.1)) == names 2 (eval E₀ 80 outerFirst)
#guard names 2 (resume tD (fillAt 0 0 (fillAt 1 0 f2 f1))) == names 2 (eval E₀ 80 outerFirst)

/-! T6. N2 (order-independence of independent duplications) is untouched: names are still flat
sets; its theorem in `NegativeThm.lean` is rebuilt unchanged. -/

/-! T7 (W1 negative). Two fillers with the same hole name `?v`: their copies collide, and the
well-formedness check rejects the fill. With distinct names it passes. -/
def two : Tm := atDepth0 (.pair (.hole 0 ∅) (.hole 3 ∅))
def g1 : Tm := atDepth0 (.pair (.hole 1 ∅) (.const 0))
def g2 : Tm := atDepth0 (.pair (.hole 2 ∅) (.const 0))

#guard names 1 (eval E₀ 80 (fillAt 3 0 g1 (fillAt 0 0 g1 two))) == some [∅, ∅]
#guard decide (W1 [two, g1, g1]) == false
#guard decide (W1 [two, g1, g2]) == true

end DepthTests

end Hopfkin
