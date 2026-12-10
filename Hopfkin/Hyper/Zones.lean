-- Zones of a cut: which properties of a term its pieces inherit (completeness, footprint, purity)
-- and which they do not (closedness, N14); pooled components need Mix (N15); key order alone
-- does not make component–component independence unnecessary (N16).
import Hopfkin.Hyper.Distribute
import Hopfkin.Hyper.DistributeSound
import Hopfkin.Core.Trace

namespace Hopfkin

/-- the immediate subterms that `pruneAt` descends into -/
def children : Tm → List Tm
  | .pair a b       => [a, b]
  | .box t          => [t]
  | .letbox _ _ t u => [t, u]
  | .ite _ t u      => [t, u]
  | .eff _ t        => [t]
  | .rep _ _ _ t    => [t]
  | .lam _ t        => [t]
  | .app f a        => [f, a]
  | .beta _ s a     => [s, a]
  | .opn t          => [t]
  | _               => []

/-- **Pieces inherit hereditary properties.** A property that passes from a term to its immediate
subterms passes to every piece of every pruning (each piece is a subterm). -/
theorem pieces_hered (Q : Tm → Prop) (hQ : ∀ t, Q t → ∀ s ∈ children t, Q s) (P : Tm → Bool) :
    ∀ (t : Tm) (n : Nat), Q t → ∀ c ∈ (pruneAt P n t).2, Q c := by
  intro t
  induction t with
  | pair a b iha ihb | letbox _ _ a b iha ihb | ite _ a b iha ihb | app a b iha ihb
  | beta _ a b iha ihb =>
    intro n hq c hc
    rw [pruneAt.eq_def] at hc
    split at hc
    · simp at hc; subst hc; exact hq
    · simp only [List.mem_append] at hc
      rcases hc with hc | hc
      · exact iha _ (hQ _ hq a (by simp [children])) c hc
      · exact ihb _ (hQ _ hq b (by simp [children])) c hc
  | box a ih | eff _ a ih | rep _ _ _ a ih | lam _ a ih | opn a ih =>
    intro n hq c hc
    rw [pruneAt.eq_def] at hc
    split at hc
    · simp at hc; subst hc; exact hq
    · exact ih _ (hQ _ hq a (by simp [children])) c hc
  | _ =>
    intro n hq c hc
    rw [pruneAt.eq_def] at hc
    split at hc
    · simp at hc; subst hc; exact hq
    · simp at hc

/-! ### G1. Completeness is inherited -/

theorem complete_children : ∀ t, Complete t → ∀ s ∈ children t, Complete s := by
  intro t ht s hs
  cases t <;> simp_all [children, Complete] <;> rcases hs with rfl | rfl <;> simp_all

/-- **G1.** Every piece of a complete term is complete. -/
theorem comps_complete {P : Tm → Bool} {base : Nat} {t : Tm} (ht : Complete t) :
    ∀ c ∈ (distribute P base t).comps, Complete c :=
  pieces_hered Complete complete_children P t base ht

/-- **G1, nested.** Re-cutting a piece keeps completeness. -/
theorem comps_complete_nested {P P' : Tm → Bool} {base base' : Nat} {t : Tm} (ht : Complete t) :
    ∀ c ∈ (distribute P base t).comps, ∀ c' ∈ (distribute P' base' c).comps, Complete c' :=
  fun c hc => comps_complete (comps_complete ht c hc)

/-! ### G2. Footprints shrink, so purity is inherited -/

theorem foot_children (E : EffCtx) (L : List Nat) :
    ∀ t, (∀ e ∈ footAll E t, e ∈ L) → ∀ s ∈ children t, ∀ e ∈ footAll E s, e ∈ L := by
  intro t ht s hs e he
  cases t <;> simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hs <;>
    (try rcases hs with rfl | rfl) <;> exact ht e (by simp [footAll, he])

/-- **G2.** A piece fires nothing the term could not fire. No completeness is needed: a hole in a
piece contributes the same bound as in the term. -/
theorem comps_foot_sub (E : EffCtx) {P : Tm → Bool} {base : Nat} {t : Tm} :
    ∀ c ∈ (distribute P base t).comps, ∀ e ∈ footAll E c, e ∈ footAll E t :=
  pieces_hered (fun c => ∀ e ∈ footAll E c, e ∈ footAll E t) (foot_children E _) P t base
    (fun _ he => he)

/-- **G2, purity.** Pieces of a pure term (empty footprint) are pure. -/
theorem comps_pure (E : EffCtx) {P : Tm → Bool} {base : Nat} {t : Tm}
    (hp : footAll E t = []) : ∀ c ∈ (distribute P base t).comps, footAll E c = [] := by
  intro c hc
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  have := comps_foot_sub E c hc e he
  simp [hp] at this

/-- **G2, nested.** -/
theorem comps_pure_nested (E : EffCtx) {P P' : Tm → Bool} {base base' : Nat} {t : Tm}
    (hp : footAll E t = []) :
    ∀ c ∈ (distribute P base t).comps, ∀ c' ∈ (distribute P' base' c).comps, footAll E c' = [] :=
  fun c hc => comps_pure E (comps_pure E hp c hc)

/-! ### N14. Closedness is not inherited -/

/-- `λx. (x, x)` -/
def n14 : Tm := .lam 0 (.pair (.var 0) (.var 0))
/-- cut at the body -/
def n14sel : Tm → Bool := fun s => s == .pair (.var 0) (.var 0)

/-- **N14. A reuse zone cannot be defined by closedness.** A closed term cut at a λ-body yields an
open piece, so closedness is not stable under re-cutting (contrast G1, G2). `pruneAt` cuts under
binders. -/
theorem N14_closed_not_inherited :
    Closed n14 ∧ ∃ c ∈ (distribute n14sel 0 n14).comps, ¬ Closed c := by
  refine ⟨fun y => by by_cases hy : 0 = y <;> simp [n14, occ, hy], .pair (.var 0) (.var 0),
    by decide, fun h => ?_⟩
  have := h 0
  simp [occ] at this

/-! ### N15. Pooled components need Mix; key order is sound -/

/-- labels 2 and 3 are dependent -/
def E15 : EffCtx := ⟨fun _ => [], fun a c => !(a = 2 && c = 3 || a = 3 && c = 2)⟩
def n15 : Tm := .pair (.eff 2 (.const 0)) (.eff 3 (.const 0))
def isEff15 : Tm → Bool | .eff _ _ => true | _ => false
/-- a component's log, run alone -/
def logOf (E : EffCtx) (c : Tm) : List Nat := ((eval E 40 c).map (·.2)).getD []

/-- **N15. Unordered pooling of components is unsound for dependent components; key order is
sound.** Distributing `(eff 2 0, eff 3 0)` at its effects gives two components. Sequential log
[2, 3]; component logs in key order [2] ++ [3] ≡ [2, 3]; the other schedule of the pool, [3] ++ [2],
is not trace-equivalent. -/
theorem N15_pool_needs_mix :
    (distribute isEff15 0 n15).comps = [.eff 2 (.const 0), .eff 3 (.const 0)] ∧
    (distribute isEff15 0 n15).trunk = .pair (.hole 0 ∅) (.hole 1 ∅) ∧
    (eval E15 40 n15).map (·.2) = some [2, 3] ∧
    (distribute isEff15 0 n15).comps.flatMap (logOf E15) = [2, 3] ∧
    ¬ TraceEq E15.indep ((distribute isEff15 0 n15).comps.reverse.flatMap (logOf E15)) [2, 3] := by
  refine ⟨by decide, by decide, by decide, by decide, fun h => ?_⟩
  have h' : TraceEq E15.indep [3, 2] [2, 3] := by
    have : (distribute isEff15 0 n15).comps.reverse.flatMap (logOf E15) = [3, 2] := by decide
    rwa [this] at h
  have := TraceEq.proj (a := 2) (b := 3) (by decide) (by decide) h'
  simp at this

/-! ### N16. Key order does not replace component–component independence -/

/-- `(open (box (eff 2 0)), eff 3 0)`: the first component's value carries its effect into the
trunk -/
def n16 : Tm := .pair (.opn (.box (.eff 2 (.const 0)))) (.eff 3 (.const 0))
def sel16 : Tm → Bool := fun s => s == .box (.eff 2 (.const 0)) || s == .eff 3 (.const 0)

/-- **N16. `distribute_ordered` (component–trunk independence only, component logs in puncture
order) is false.** The components `box (eff 2 0)` and `eff 3 0` run in key order with logs [] and
[3]; the trunk `(open ?0, ?1)` fires nothing itself (its no-bounds footprint is empty, so
component–trunk independence holds vacuously), but resumed on the values it opens the box and
fires 2. Key order then gives [3] ++ [2], while the sequential run gives [2, 3], and 2, 3 are
dependent. The use of `comp x` on the left of `swap_blocks` (via the values' footprints) is
essential. -/
theorem N16_key_order_not_enough :
    (distribute sel16 0 n16).comps = [.box (.eff 2 (.const 0)), .eff 3 (.const 0)] ∧
    (distribute sel16 0 n16).trunk = .pair (.opn (.hole 0 ∅)) (.hole 1 ∅) ∧
    footAll E15.noBounds (distribute sel16 0 n16).trunk = [] ∧
    (eval E15 40 n16).map (·.2) = some [2, 3] ∧
    (distribute sel16 0 n16).comps.map (logOf E15) = [[], [3]] ∧
    (eval E15 40 (assemble ⟨(distribute sel16 0 n16).trunk,
      [.box (.eff 2 (.const 0)), .const 0], 0⟩)).map (·.2) = some [2] ∧
    ¬ TraceEq E15.indep ([3] ++ [2]) [2, 3] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => ?_⟩
  have := TraceEq.proj (a := 2) (b := 3) (by decide) (by decide) h
  simp at this

end Hopfkin
