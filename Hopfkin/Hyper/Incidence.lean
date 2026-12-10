-- The instance operad: per-copy fill with transport, and its laws (see paper/hopf_feasibility.md).
import Hopfkin.Core.Plug

namespace Hopfkin

/-- **Per-copy fill.** Copy `(w, i)` of a hole receives `Φ w i`, written with names relative to
its placement and transported to `i`. (`fillFamily` places `F i` without transport; the in-place
`evalG` transports.) -/
def plugI (Φ : Nat → Inst → Option Tm) : Tm → Tm
  | .hole w i       => match Φ w i with
                       | some d => transport i d
                       | none => .hole w i
  | .pair a b       => .pair (plugI Φ a) (plugI Φ b)
  | .box t          => .box (plugI Φ t)
  | .letbox b x t u => .letbox b x (plugI Φ t) (plugI Φ u)
  | .ite c t u      => .ite c (plugI Φ t) (plugI Φ u)
  | .eff k t        => .eff k (plugI Φ t)
  | .rep b k x t    => .rep b k x (plugI Φ t)
  | .lam x t        => .lam x (plugI Φ t)
  | .app f a        => .app (plugI Φ f) (plugI Φ a)
  | .beta x s a     => .beta x (plugI Φ s) (plugI Φ a)
  | .opn t          => .opn (plugI Φ t)
  | t               => t

/-- shift a family's keys by `i`: the family as seen from inside a filler placed at `i` -/
def shiftI (Φ : Nat → Inst → Option Tm) (i : Inst) : Nat → Inst → Option Tm :=
  fun w j => Φ w (j ∪ i)

/-- two-stage per-copy fill as one -/
def afterI (Φ Ψ : Nat → Inst → Option Tm) : Nat → Inst → Option Tm :=
  fun w i => match Ψ w i with
    | some d => some (plugI (shiftI Φ i) d)
    | none => Φ w i

/-- the hole copies of a term, as (hole name, instance name), in occurrence order -/
def inputs : Tm → List (Nat × Inst)
  | .hole w i       => [(w, i)]
  | .pair a b       => inputs a ++ inputs b
  | .box t          => inputs t
  | .letbox _ _ t u => inputs t ++ inputs u
  | .ite _ t u      => inputs t ++ inputs u
  | .eff _ t        => inputs t
  | .rep _ _ _ t    => inputs t
  | .lam _ t        => inputs t
  | .app f a        => inputs f ++ inputs a
  | .beta _ s a     => inputs s ++ inputs a
  | .opn t          => inputs t
  | _               => []

/-- **Uniform fill is the constant family.** -/
theorem plugI_const (F : Nat → Option Tm) : plugI (fun w _ => F w) = plug F := by
  funext t
  induction t with
  | hole w i => simp only [plugI, plug]; cases F w <;> rfl
  | _ => simp_all [plugI, plug]

/-- **Key shift.** Filling after transporting to `i` = transporting to `i` after filling with
the family shifted by `i`. -/
theorem plugI_transport (Φ : Nat → Inst → Option Tm) (i : Inst) (d : Tm) :
    plugI Φ (transport i d) = transport i (plugI (shiftI Φ i) d) := by
  induction d with
  | hole w j =>
    show plugI Φ (.hole w (j ∪ i)) = transport i (plugI (shiftI Φ i) (.hole w j))
    rcases h : Φ w (j ∪ i) with _ | e
    · simp [plugI, shiftI, h, transport, mapNames]
    · simp only [plugI, shiftI, h]; exact (transport_transport i j e).symm
  | _ => simp_all [transport, mapNames, plugI]

/-- **Associativity of the instance operad.** -/
theorem plugI_plugI (Φ Ψ : Nat → Inst → Option Tm) (t : Tm) :
    plugI Φ (plugI Ψ t) = plugI (afterI Φ Ψ) t := by
  induction t with
  | hole w i =>
    rcases h : Ψ w i with _ | d
    · simp [plugI, h, afterI]
    · simp [plugI, h, afterI, plugI_transport]
  | _ => simp_all [plugI]

/-- **Left unit**: a bare copy at the relative name `∅` receives its filler unchanged. -/
theorem plugI_unit_left {Φ : Nat → Inst → Option Tm} {w : Nat} {d : Tm} (h : Φ w ∅ = some d) :
    plugI Φ (.hole w ∅) = d := by
  simp [plugI, h, transport_empty]

/-- **Right unit**: filling every copy with the bare hole at `∅` is the identity. -/
theorem plugI_unit_right (t : Tm) : plugI (fun w _ => some (.hole w ∅)) t = t := by
  induction t <;> simp_all [plugI, transport, mapNames]

/-- **M1** (right unit for `plug`). -/
theorem plug_unit_right (t : Tm) : plug (fun w => some (.hole w ∅)) t = t := by
  rw [← plugI_const]; exact plugI_unit_right t

/-! ### Copying and per-copy fill (5c) -/

/-- copying (tagging with a site) is transport by that one site -/
theorem tag_eq_transport (p : Site) (d : Tm) : tag p d = transport {p} d := by
  have h : ∀ i : Inst, Inst.add p i = i ∪ {p} := fun i => by ext; simp [Inst.add, or_comm]
  induction d <;> simp_all [tag, transport, mapNames]

/-- **Copying commutes with per-copy fill only up to a key shift.** Filling and then copying with
site `p` uses the family at the old keys; copying and then filling uses it at keys `∪ {p}`. So an
eager per-copy fill agrees with the in-place reference (keys fixed when a copy is made) only
for copies that are not copied again, or for shift-invariant (e.g. uniform) families. -/
theorem plugI_tag (Φ : Nat → Inst → Option Tm) (p : Site) (d : Tm) :
    plugI Φ (tag p d) = tag p (plugI (shiftI Φ {p}) d) := by
  rw [tag_eq_transport, tag_eq_transport]; exact plugI_transport Φ {p} d

-- ?u (= 0) sits in a let-box that has not run yet: it is blocked behind ?v (= 1), which may fire.
private def E₁ : EffCtx := ⟨fun w => if w = 1 then [3] else [], fun _ _ => true⟩
private def tB : Tm :=
  .beta 5 (.letbox 1 2 (.box (.hole 0 ∅)) (.pair (.var 2) (.var 2))) (.hole 1 ∅)
private def key (i : Inst) : Tm :=
  .const (if (1, 0) ∈ i then 10 else if (1, 1) ∈ i then 11 else 99)
private def famU : Nat → Inst → Option Tm := fun w i => if w = 0 then some (key i) else none
private def fillV : Nat → Option Tm := fun w => if w = 1 then some (.const 0) else none
private def bothI : Nat → Inst → Option Tm :=
  fun w i => if w = 0 then some (key i) else fillV w
-- eager: fill the partial result per copy, then resume. The one copy of ?u is keyed ∅ (99).
#guard ((eval E₁ 40 tB).bind fun p => eval E₁ 40 (plugI bothI p.1)).map (·.1) ==
  some (.pair (.const 99) (.const 99))
-- in-place reference (rerun) and lazy resume: copies keyed when the let-box makes them
#guard (evalG E₁ famU 40 (defer 0 (plug fillV tB))).map (·.1) ==
  some (.pair (.const 10) (.const 11))
#guard ((eval E₁ 40 tB).bind fun p => evalG E₁ famU 40 (defer 0 (plug fillV p.1))).map (·.1) ==
  some (.pair (.const 10) (.const 11))

/-- **N13. Eager per-copy fill misroutes fillers; per-instance fills must be lazy.** When the
partial run stops before a let-box has copied `?u`, the copies (and their names) do not exist
yet. An eager per-copy fill sees one occurrence, keyed `∅`, and the later copying duplicates that
filler (`plugI_tag`). The rerun, and the lazy resume, key each copy when it is made. -/
theorem N13_eager_per_copy_fill :
    ((eval E₁ 40 tB).bind fun p => eval E₁ 40 (plugI bothI p.1)).map (·.1) ≠
      (evalG E₁ famU 40 (defer 0 (plug fillV tB))).map (·.1) ∧
    ((eval E₁ 40 tB).bind fun p => evalG E₁ famU 40 (defer 0 (plug fillV p.1))).map (·.1) =
      (evalG E₁ famU 40 (defer 0 (plug fillV tB))).map (·.1) := by
  decide

/-! ### Q5 checks: shared hole names collide; copies of one hole do not -/

-- two different holes whose fillers share the hole name 20: the composite has a repeated copy
private def shared : Nat → Inst → Option Tm :=
  fun w _ => if w = 10 ∨ w = 11 then some (.hole 20 ∅) else none
#guard inputs (plugI shared (.pair (.hole 10 ∅) (.hole 11 ∅))) == [(20, ∅), (20, ∅)]

-- two copies of one hole (sites from a let-box), uniform filler ?1: transport separates them
private def unif : Nat → Inst → Option Tm := fun w _ => if w = 0 then some (.hole 1 ∅) else none
#guard inputs (plugI unif (.pair (.hole 0 {(0, 0)}) (.hole 0 {(0, 1)}))) ==
  [(1, {(0, 0)}), (1, {(0, 1)})]

end Hopfkin
