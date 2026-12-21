/- Endpoint ideal recurrence. An order is given in topological order by
the bit masks of strict predecessors. Bit i is occurrence i. -/
import Init

namespace Hopfkin.Dissect.Refinement

abbrev Order := List Nat

/-- Rows in the input give immediate predecessors. Each new row unions
their previously computed down-sets. -/
def close (rows : List (List Nat)) : Order :=
  rows.foldl (fun acc ps => acc ++ [ps.foldl
    (fun m i => m ||| (1 <<< i) ||| acc[i]?.getD 0) 0]) []

def P := close [[],[],[0],[0],[1],[2,3,1],[0,4]]
def Q := close [[],[],[0],[0],[1],[3,1],[2,4]]

theorem masks : P = [0,0,1,1,2,15,19] ∧ Q = [0,0,1,1,2,11,23] := by decide +kernel

/-- The lower n bits are starts, the upper n bits finishes.
A start needs all predecessor finishes. A finish needs its own start. -/
def split (p : Order) : Order :=
  (p.map fun m => (m <<< p.length) ||| m) ++
  (p.zipIdx.map fun (m,i) => (m <<< p.length) ||| m ||| (1 <<< i))

def full (p : Order) : Nat := (1 <<< p.length) - 1

def ready (p : Order) (remaining : Nat) : List Nat :=
  p.zipIdx.filterMap fun (m,i) =>
    if remaining &&& m = 0 ∧ remaining &&& (1 <<< i) ≠ 0 then some i else none

def runs (p : Order) : Nat → Nat → List (List Nat)
  | 0, r => if r = 0 then [[]] else []
  | n+1, r => (ready p r).flatMap fun i =>
      (runs p n (r ^^^ (1 <<< i))).map (i :: ·)

def paths (p : Order) : Nat → Nat → Nat
  | 0, r => if r = 0 then 1 else 0
  | n+1, r => ((ready p r).map fun i => paths p n (r ^^^ (1 <<< i))).sum

theorem paths_eq (p : Order) (n r : Nat) : paths p n r = (runs p n r).length := by
  induction n generalizing r with
  | zero => simp only [paths,runs]; split <;> rfl
  | succ n ih => simp only [paths,runs,List.length_flatMap,List.length_map,ih]

def extensions (p : Order) := paths p p.length (full p)

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

abbrev Layer := List (Nat × Nat)

def lookup (r : Nat) : Layer → Option Nat
  | [] => none
  | (s,k)::xs => if r = s then some k else lookup r xs

theorem present {r k : Nat} {l : Layer} (h : lookup r l = some k) : (r,k) ∈ l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨s,v⟩ := a
    simp only [lookup] at h
    split at h
    · simp_all
    · exact List.mem_cons_of_mem _ (ih h)

def check (p : Order) : Nat → List Layer → Bool
  | 0, ls => (ls.headD []).all fun z => z.2 == (if z.1 = 0 then 1 else 0)
  | n+1, ls =>
    check p n ls.tail && (ls.headD []).all fun z =>
      let child := fun i => lookup (z.1 ^^^ (1 <<< i)) (ls.tail.headD [])
      (ready p z.1).all (fun i => (child i).isSome) &&
      ((ready p z.1).map fun i => (child i).getD 0).sum == z.2

theorem sound (p : Order) (n : Nat) (ls : List Layer) (r k : Nat)
    (h : check p n ls = true) (mem : (r,k) ∈ ls.headD []) : paths p n r = k := by
  induction n generalizing ls r k with
  | zero =>
    exact (beq_iff_eq.mp (List.all_eq_true.mp h _ mem)).symm
  | succ n ih =>
    obtain ⟨ht,hh⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨all,tot⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh _ mem)
    rw [paths]
    refine Eq.trans ?_ (beq_iff_eq.mp tot)
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have e : (lookup (r ^^^ (1 <<< i)) (ls.tail.headD [])).isSome = true :=
      List.all_eq_true.mp all i hi
    cases hv : lookup (r ^^^ (1 <<< i)) (ls.tail.headD []) with
    | none => rw [hv] at e; contradiction
    | some a =>
      change _ = (lookup (r ^^^ (1 <<< i)) (ls.tail.headD [])).getD 0
      rw [hv]
      exact ih _ _ a ht (present hv)

-- Each layer consists of (remaining mask, number of completions).
def smallP : List Layer := [
  [(255,70)],
  [(254,35),(251,35)],
  [(238,15),(250,20),(187,15)],
  [(236,5),(234,10),(186,10),(179,5)],
  [(204,1),(232,4),(170,6),(178,4),(51,1)],
  [(200,1),(168,3),(162,3),(50,1)],
  [(136,1),(160,2),(34,1)],
  [(128,1),(32,1)],
  [(0,1)]]

def smallQ : List Layer := [
  [(255,90)],
  [(254,30),(253,30),(251,30)],
  [(238,6),(252,12),(250,12),(221,6),(249,12),(187,6)],
  [(236,3),(234,3),(220,3),(248,6),(186,3),(217,3),(185,3)],
  [(204,1),(232,2),(170,1),(216,2),(184,2),(153,1)],
  [(200,1),(168,1),(152,1)],
  [(136,1)],
  [(128,1)],
  [(0,1)]]

def largeP : List Layer := [
  [(16383,17430)],
  [(16382,9990),(16381,7440)],
  [(16254,5322),(16380,4668),(16125,2772)],
  [(16252,2736),(16250,1293),(16246,1293),(16124,1932),(16109,840)],
  [(15996,1260),(16248,738),(16244,738),(15738,185),(16242,370),(15222,185),(16108,672),(14061,168)],
  [(15992,378),(15988,378),(15980,504),(15736,120),(16240,240),(15220,120),(15730,65),(15218,65),(14060,168)],
  [(15480,70),(15984,140),(15976,168),(14964,70),(15972,168),(13932,168),(15728,50),(15216,50),(14706,15)],
  [(15472,35),(15464,35),(14960,35),(15968,70),(13928,63),(14948,35),(13924,63),(13868,42),(14704,15)],
  [(14448,15),(15456,20),(13416,15),(14944,20),(13920,30),(13864,18),(12900,15),(13860,18),(5676,6)],
  [(14432,10),(14416,5),(13408,10),(13352,5),(12896,10),(13856,10),(5672,3),(12836,5),(5668,3)],
  [(12384,6),(14400,4),(10320,1),(13344,4),(5160,1),(12832,4),(5664,2),(4644,1)],
  [(12352,3),(12320,3),(10304,1),(5152,1),(4640,1)],
  [(8256,1),(12288,2),(4128,1)],
  [(8192,1),(4096,1)],
  [(0,1)]]

def largeQ : List Layer := [
  [(16383,18214)],
  [(16382,11180),(16381,7034)],
  [(16254,6372),(16380,4808),(16125,2226)],
  [(16252,3100),(16250,1433),(16246,1839),(16124,1708),(16109,518)],
  [(15996,1260),(16248,794),(16244,1046),(15738,185),(16242,454),(15222,339),(16108,448),(14061,70)],
  [(15992,378),(15988,504),(15980,378),(15736,120),(16240,296),(15220,246),(15730,65),(15218,93),(14060,70)],
  [(15480,70),(15984,168),(15976,140),(14964,168),(15972,168),(13932,70),(15728,50),(15216,78),(14706,15)],
  [(15472,35),(15464,35),(14960,63),(15968,70),(13928,35),(14948,63),(14932,42),(13924,35),(14704,15)],
  [(14448,15),(15456,20),(13416,15),(14944,30),(14928,18),(13920,20),(12900,15),(14916,18),(10836,6)],
  [(14432,10),(14416,5),(13408,10),(13352,5),(12896,10),(14912,10),(10832,3),(12868,5),(10820,3)],
  [(12384,6),(14400,4),(10320,1),(13344,4),(5160,1),(12864,4),(10816,2),(8772,1)],
  [(12352,3),(12320,3),(10304,1),(5152,1),(8768,1)],
  [(8256,1),(12288,2),(4128,1)],
  [(8192,1),(4096,1)],
  [(0,1)]]

theorem certified (p : Order) (ls : List Layer) (k : Nat)
    (h : check p p.length ls = true) (m : (full p,k) ∈ ls.headD []) :
    extensions p = k := sound p _ _ _ _ h m

theorem small : extensions [0,1,0,4] = 6 ∧ extensions [0,0,0,7] = 6 ∧
    extensions (split [0,1,0,4]) = 70 ∧ extensions (split [0,0,0,7]) = 90 :=
  ⟨by decide +kernel, by decide +kernel,
    certified _ smallP _ (by decide +kernel) (by decide +kernel),
    certified _ smallQ _ (by decide +kernel) (by decide +kernel)⟩

theorem ordinary : extensions P = 66 ∧ extensions Q = 66 := by decide +kernel

theorem separated : extensions (split P) = 17430 ∧ extensions (split Q) = 18214 :=
  ⟨certified _ largeP _ (by decide +kernel) (by decide +kernel),
   certified _ largeQ _ (by decide +kernel) (by decide +kernel)⟩

end Hopfkin.Dissect.Refinement
