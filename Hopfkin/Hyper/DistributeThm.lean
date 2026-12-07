-- Parallel evaluation by distribution: copies, open pieces, nested distribution; N10, N11.
import Hopfkin.Hyper.Distribute
import Hopfkin.Core.ResumeThm
import Hopfkin.Core.ObsEq

namespace Hopfkin

/-! ## (1) Pieces under copy sites: one component per copy, named by keys -/

/-- **Distribution under copy sites (pruning cointeracts with nesting).** Prune a piece `d` out
of a program, leaving a puncture `p` in the trunk `T`. The trunk runs ahead of its piece: copy
sites it passes copy the puncture, and each copy is named by its keys. Then one component runs
per copy — each is the piece (renamed to its copy's key; a complete piece is unchanged by the
renaming) — and the trunk resumes on the components' results. The outcome is the sequential
run's value, and its log is trace-equivalent to the sequential log: trunk events, then one run
of the piece per copy, then the resumed trunk. Distribute-then-copy equals copy-then-distribute.
Hypotheses: the piece's events commute with the trunk's and with each other (Mix); the copies
the trunk created sit in active positions (the trunk has run past the copy sites). -/
theorem distribute_copies (E : EffCtx) (hI : SymmIndep E) (comp trunk : Nat → Prop)
    (hind : ∀ x y, comp y → (comp x ∨ trunk x) → E.indep x y = true)
    {p : Nat} {d T : Tm} (hd : Complete d) (hdc : Closed d)
    (hb : ∀ e ∈ footAll E d, e ∈ E.bound p) (hne : E.bound p ≠ []) (hdcomp : ∀ e ∈ footAll E d, comp e)
    (ho : OnlyHole p T) {n : Nat} {rT : Tm} {lT : List Nat} (hT : eval E n T = some (rT, lT))
    (hact : Active (fun w => if w = p then some d else none) rT)
    (htr : ∀ e ∈ footAll E.noBounds rT, trunk e)
    {nd : Nat} {v : Tm} {l : List Nat} (hdv : eval E nd d = some (v, l))
    {m : Nat} {vs : Tm} {Ls : List Nat} (hseq : eval E m (fillUniform p d T) = some (vs, Ls)) :
    ∃ m' L', eval E m' (fillUniform p v rT) = some (vs, L') ∧
      TraceEq E.indep (lT ++ ((holeNames rT).flatMap (fun _ => l) ++ L')) Ls := by
  obtain ⟨m₁, lr, h₁, t₁⟩ := resume_effectful E p d hd hdc hb hne n ho hT m hseq
  rw [fill_eq_plug] at h₁
  obtain ⟨m', L', h₂, t₂⟩ := eval_replace E comp trunk hind
    (F := fun w => if w = p then some d else none) (V := fun w => if w = p then some v else none)
    (logs := fun _ => l)
    (fun w c hc => by
      by_cases hw : w = p
      · simp only [hw, ↓reduceIte, Option.some.injEq] at hc; subst hc
        exact ⟨hd, hdcomp, v, nd, by simp [hw], hdv⟩
      · simp [hw] at hc)
    hact htr h₁
  refine ⟨m', L', by rw [fill_eq_plug]; exact h₂, ?_⟩
  exact ((TraceEq.refl' E.indep lT).append (TraceEq.symm' hI t₂)).trans' t₁

/-! ## (2) Open pieces: free variables become holes bounded by what the trunk may still fire -/

theorem onlyHole_of_complete {u : Nat} {t : Tm} (h : Complete t) : OnlyHole u t := by
  induction t <;> simp_all [Complete, OnlyHole]

theorem fill_of_complete {u : Nat} {d t : Tm} (h : Complete t) : fillUniform u d t = t := by
  induction t <;> simp_all [Complete, fillUniform]

/-- **Distribution of open pieces.** A piece `P` with a free variable `x` (bound by the trunk at
node `b`) is distributed by turning each occurrence of `x` into a copy of a hole `hx`, named by
its occurrence: `P[?hx/x]`. The component runs ahead with the hole, firing only events
independent of the hole's bound — what the trunk's value for `x` may still fire. When the trunk
supplies the value `w`, filling the hole (with transport) and resuming gives exactly the
sequential result `P[w/x]`, with a trace-equivalent log: hole filling with transport *is* the
trunk's substitution. -/
theorem distribute_open (E : EffCtx) {x b hx : Nat} {P w : Tm} (hP : Complete P)
    (hw : Complete w) (hwc : Closed w) (hb : ∀ e ∈ footAll E w, e ∈ E.bound hx)
    (hne : E.bound hx ≠ [])
    {n : Nat} {rP : Tm} {lP : List Nat}
    (hrun : eval E n (substG x (bsite b) (.hole hx ∅) 0 P) = some (rP, lP))
    {m : Nat} {v : Tm} {lf : List Nat} (hseq : eval E m (substG x (bsite b) w 0 P) = some (v, lf)) :
    ∃ m' lr, eval E m' (fillUniform hx w rP) = some (v, lr) ∧ TraceEq E.indep (lP ++ lr) lf := by
  have ho : OnlyHole hx (substG x (bsite b) (.hole hx ∅) 0 P) :=
    onlyHole_subst (u := hx) (w := .hole hx ∅) (by simp [OnlyHole]) 0 (onlyHole_of_complete hP)
  have hfill : fillUniform hx w (substG x (bsite b) (.hole hx ∅) 0 P) = substG x (bsite b) w 0 P := by
    rw [fill_substG hw hwc, fill_of_complete hP]
    simp [fillUniform, transport_empty]
  exact resume_effectful E hx w hw hwc hb hne n ho hrun m (by rw [hfill]; exact hseq)

/-! ## (3) Nested distribution: staged = flat (coassociativity of assembly, with transport) -/

/-- **Nested distribution.** A component that distributes its own work: assemble the trunk with
the components `F₁` and resume, then assemble with their sub-components `F₂` and resume. This is
equivalent to the flat distribution, which assembles with `F₂` transported into `F₁`'s pieces at
once: syntactically (associativity of assembly) and observationally (the composition lemma,
Thm 3). -/
theorem distribute_nested (E : EffCtx) (hI : SymmIndep E) {F₁ F₂ : Nat → Option Tm}
    (hF₁ : NestedGood E F₁) (hF₂ : NestedGood E F₂) {T : Tm}
    {n : Nat} {r : Tm} {lp : List Nat} (h0 : eval E n T = some (r, lp))
    {n₁ : Nat} {r₁ : Tm} {l₁ : List Nat} (h₁ : eval E n₁ (plug F₁ r) = some (r₁, l₁))
    {n₁₂ : Nat} {r₁₂ : Tm} {l₁₂ : List Nat} (h₁₂ : eval E n₁₂ (plug F₂ r₁) = some (r₁₂, l₁₂))
    {nc : Nat} {rc : Tm} {lc : List Nat}
    (hc : eval E nc (plug (plugAfter F₂ F₁) r) = some (rc, lc)) :
    plug F₂ (plug F₁ T) = plug (plugAfter F₂ F₁) T ∧
      ObsEq E (plug F₂ (plug F₁ T)) r₁₂ (lp ++ l₁ ++ l₁₂) rc (lp ++ lc) :=
  ⟨plug_plug F₂ F₁ T, fill_fill_obsEq E hI hF₁ hF₂ h0 h₁ h₁₂ hc⟩

/-! ## Negative results -/

/-- the piece `eff 5 0` under a box used twice: `letbox x = box (eff 5 0) in (x, x)` -/
def n10 : Tm := number (.letbox 0 0 (.box (.eff 5 (.const 0))) (.pair (.var 0) (.var 0)))
/-- distributed once, its result shared: `letbox x = box 0 in (x, x)` -/
def n10shared : Tm := number (.letbox 0 0 (.box (.const 0)) (.pair (.var 0) (.var 0)))
/-- the trunk, with the piece pruned to a puncture `?1` whose bound is the piece's footprint -/
def n10trunk : Tm := number (.letbox 0 0 (.box (.hole 1 ∅)) (.pair (.var 0) (.var 0)))
def E10 : EffCtx := ⟨fun u => if u = 1 then [5] else [], fun _ _ => true⟩

/-- **N10. Distributing once and sharing the result fires an effectful piece once; a rerun fires
it once per copy.** Sequential: [5, 5]. Shared: the component fires [5] and the trunk nothing.
Per-copy distribution: the trunk runs ahead to two copies of the puncture, named {(0,0)} and
{(0,1)}, one component each: [5] + [5]. -/
theorem N10_shared_component :
    (eval E₀ 40 n10).map (·.2) = some [5, 5] ∧
    (eval E₀ 40 (.eff 5 (.const 0))).map (·.2) = some [5] ∧
    (eval E₀ 40 n10shared).map (·.2) = some [] ∧
    (eval E10 40 n10trunk).map (fun p => (instances 1 p.1, p.2)) =
      some ([{(0, 0)}, {(0, 1)}], []) := by
  decide

/-- labels 2 (the trunk's) and 3 (the piece's) are dependent -/
def E11 (bnd : List Nat) : EffCtx :=
  ⟨fun u => if u = 7 then bnd else [], fun a c => !(a = 2 && c = 3 || a = 3 && c = 2)⟩

/-- sequential: `letbox x = eff 2 (box (box 0)) in (letbox y = x in eff 3 0)` -/
def n11 : Tm := .letbox 0 0 (.eff 2 (.box (.box (.const 0)))) (.letbox 1 1 (.var 0) (.eff 3 (.const 0)))
/-- the open piece `letbox y = x in eff 3 0`, distributed with `x` as a hole `?7` -/
def n11piece : Tm := .letbox 1 1 (.hole 7 {(0, 0)}) (.eff 3 (.const 0))

/-- **N11. Distributing an open piece without bounding its free variables reorders dependent
effects.** Sequential: [2, 3]. With the hole for `x` unbounded, the component runs ahead and
fires 3 before the trunk fires 2; 2 and 3 are dependent, so no reordering of independent events
reconciles them. Bounded by what the trunk may still fire ({2}), the component waits. -/
theorem N11_unbounded_open_piece :
    (eval (E11 [2]) 40 n11).map (·.2) = some [2, 3] ∧
    (eval (E11 []) 40 n11piece).map (·.2) = some [3] ∧
    ¬ TraceEq (E11 []).indep ([3] ++ [2]) [2, 3] ∧
    (eval (E11 [2]) 40 n11piece).map (·.2) = some [] := by
  refine ⟨by decide, by decide, fun h => ?_, by decide⟩
  have := TraceEq.proj (a := 2) (b := 3) (by decide) (by decide) h
  simp at this

end Hopfkin
