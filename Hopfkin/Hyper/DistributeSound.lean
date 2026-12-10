-- Soundness of distribution for every independent pruning, with pruning in the statement.
import Hopfkin.Hyper.Distribute
import Hopfkin.Hyper.Address
import Hopfkin.Core.PlugResumeThm
import Hopfkin.Core.ObsEq

namespace Hopfkin

/-! ## Small facts -/

theorem footAll_noBounds_sub (E : EffCtx) (t : Tm) :
    ∀ e ∈ footAll E.noBounds t, e ∈ footAll E t := by
  induction t <;> simp_all [footAll, EffCtx.noBounds] <;>
    (intro e he; rcases he with he | he <;> simp_all)

theorem compMap_some {base : Nat} {cs : List Tm} {w : Nat} {d : Tm}
    (h : compMap base cs w = some d) : ∃ j, ∃ hj : j < cs.length, w = base + j ∧ cs[j] = d := by
  unfold compMap at h
  split at h
  · obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨w - base, hj, by omega, he⟩
  · simp at h

/-- if filling completes `t`, every hole of `t` is filled -/
theorem holesOK_of_plug_complete {G : Nat → Option Tm} :
    ∀ {t : Tm}, Complete (plug G t) → HolesOK (Covers G) t := by
  intro t
  induction t with
  | hole w i =>
    intro h; simp only [HolesOK, Covers]
    cases hw : G w with
    | none => simp [plug, hw, Complete] at h
    | some d => exact ⟨d, rfl⟩
  | fam w i => intro h; simp [plug, Complete] at h
  | _ => simp_all [plug, Complete, HolesOK]

/-! ## Assemble ∘ Distribute = id, by address -/

/-- **Distribute by address**: prune at the addresses `c`, punctures numbered from `base` -/
def distributeA (c : List Addr) (base : Nat) (t : Tm) : HState :=
  ⟨(pruneA c base t).1, (pruneA c base t).2, base⟩

private theorem pruneA_hyps {F : Nat → Option Tm} {n : Nat} {A B : List Tm}
    (hF : ∀ j, j < (A ++ B).length → F (n + j) = (A ++ B)[j]?) :
    (∀ j, j < A.length → F (n + j) = A[j]?) ∧
    (∀ j, j < B.length → F (n + A.length + j) = B[j]?) := by
  constructor
  · intro j hj; rw [hF j (by simp; omega), List.getElem?_append_left hj]
  · intro j hj
    rw [Nat.add_assoc, hF _ (by simp; omega), List.getElem?_append_right (by omega)]
    simp

theorem plug_pruneA_pos {c : List Addr} {t : Tm} {n : Nat} {F : Nat → Option Tm}
    (hc : ([] : Addr) ∈ c)
    (hF : ∀ j, j < (pruneA c n t).2.length → F (n + j) = (pruneA c n t).2[j]?) :
    plug F (pruneA c n t).1 = t := by
  rw [pruneA.eq_def] at hF ⊢
  simp only [hc, ↓reduceIte] at hF ⊢
  have h0 := hF 0 (by simp)
  simp only [Nat.add_zero, List.getElem?_cons_zero] at h0
  simp [plug, h0, transport_empty]

/-- **Assemble ∘ Distribute = id, by address.** -/
theorem plug_pruneA (t : Tm) : ∀ (c : List Addr) (n : Nat) (F : Nat → Option Tm),
    (∀ w ∈ holeNames t, F w = none) →
    (∀ j, j < (pruneA c n t).2.length → F (n + j) = (pruneA c n t).2[j]?) →
    plug F (pruneA c n t).1 = t := by
  induction t with
  | pair a b iha ihb | letbox _ _ a b iha ihb | ite _ a b iha ihb | app a b iha ihb
  | beta _ a b iha ihb =>
    intro c n F hH hF
    by_cases hc : ([] : Addr) ∈ c
    · exact plug_pruneA_pos hc hF
    · rw [pruneA.eq_def] at hF ⊢; simp only [hc, ↓reduceIte] at hF ⊢
      obtain ⟨h1, h2⟩ := pruneA_hyps hF
      simp only [plug]
      rw [iha _ n F (fun w hw => hH w (by simp [holeNames, hw])) h1,
        ihb _ _ F (fun w hw => hH w (by simp [holeNames, hw])) h2]
  | box a ih | eff _ a ih | rep _ _ _ a ih | lam _ a ih | opn a ih =>
    intro c n F hH hF
    by_cases hc : ([] : Addr) ∈ c
    · exact plug_pruneA_pos hc hF
    · rw [pruneA.eq_def] at hF ⊢; simp only [hc, ↓reduceIte] at hF ⊢
      simp only [plug]; rw [ih _ n F (by simpa [holeNames] using hH) hF]
  | hole w i =>
    intro c n F hH hF
    by_cases hc : ([] : Addr) ∈ c
    · exact plug_pruneA_pos hc hF
    · rw [pruneA.eq_def]; simp only [hc, ↓reduceIte]
      simp [plug, hH w (by simp [holeNames])]
  | const k | var k | fam _ k =>
    intro c n F hH hF
    by_cases hc : ([] : Addr) ∈ c
    · exact plug_pruneA_pos hc hF
    · rw [pruneA.eq_def]; simp [hc, plug]

theorem assemble_distributeA (c : List Addr) (base : Nat) (t : Tm)
    (hfresh : ∀ w ∈ holeNames t, w < base) : assemble (distributeA c base t) = t := by
  apply plug_pruneA t c base
  · intro w hw; have := hfresh w hw; simp [compMap, distributeA]; omega
  · intro j _; simp [compMap, distributeA]

/-! ## Soundness of distribution -/

/-- **Independent pruning.** Every label a piece may fire is independent of every label any
piece may fire and of every label the trunk may fire (its punctures counted at their bounds). -/
def IndepPruning (E : EffCtx) (s : HState) : Prop :=
  ∀ y ∈ s.comps.flatMap (footAll E), ∀ x ∈ s.comps.flatMap (footAll E) ++ footAll E s.trunk,
    E.indep x y = true

/-- **Distribution is sound (general form).** The trunk of a distributed state runs ahead to
`rT`; the pieces run as components to `vals` (component `j` logs `logs (base + j)`); assembling
`rT` with the values and resuming reaches the sequential value, with log trace-equivalent to:
trunk events, one run of each component per copy of its puncture, the resumed trunk. Hypotheses:
the components form a good fill of the punctures; the assembled program is complete; the
punctures are active in `rT`; component events commute with trunk and component events. -/
theorem distribute_sound_gen (E : EffCtx) (hI : SymmIndep E) (comp trunk : Nat → Prop)
    (hind : ∀ x y, comp y → (comp x ∨ trunk x) → E.indep x y = true)
    (s : HState) (hG : GoodFill E (compMap s.base s.comps))
    (hcomp : ∀ c ∈ s.comps, ∀ e ∈ footAll E c, comp e)
    (hc : Complete (assemble s))
    {n : Nat} {rT : Tm} {lT : List Nat} (hT : eval E n s.trunk = some (rT, lT))
    (hact : Active (compMap s.base s.comps) rT)
    (htr : ∀ e ∈ footAll E.noBounds rT, trunk e)
    (vals : List Tm) (logs : Nat → List Nat)
    (hrun : ∀ j (hj : j < s.comps.length), ∃ nd v, vals[j]? = some v ∧
      eval E nd s.comps[j] = some (v, logs (s.base + j)))
    {m : Nat} {vs : Tm} {Ls : List Nat} (hseq : eval E m (assemble s) = some (vs, Ls)) :
    ∃ m' L', eval E m' (assemble ⟨rT, vals, s.base⟩) = some (vs, L') ∧
      TraceEq E.indep (lT ++ ((holeNames rT).flatMap logs ++ L')) Ls := by
  simp only [assemble] at hc hseq ⊢
  obtain ⟨m₁, lr, h₁, t₁⟩ := resume_plug E _ hG n (holesOK_of_plug_complete hc) hT m hseq
  obtain ⟨m', L', h₂, t₂⟩ := eval_replace E comp trunk hind
    (F := compMap s.base s.comps) (V := compMap s.base vals) (logs := logs)
    (fun w c hcw => by
      obtain ⟨hcc, -, -, -⟩ := hG _ _ hcw
      obtain ⟨j, hj, rfl, rfl⟩ := compMap_some hcw
      obtain ⟨nd, v, hv, hev⟩ := hrun j hj
      exact ⟨hcc, hcomp _ (List.getElem_mem hj), v, nd, by simp [compMap, hv], hev⟩)
    hact htr h₁
  exact ⟨m', L', h₂, ((TraceEq.refl' E.indep lT).append (TraceEq.symm' hI t₂)).trans' t₁⟩

/-- **Distribution is sound for every independent pruning (state form).** -/
theorem distribute_sound (E : EffCtx) (hI : SymmIndep E) (s : HState)
    (hG : GoodFill E (compMap s.base s.comps)) (hind : IndepPruning E s)
    (hc : Complete (assemble s))
    {n : Nat} {rT : Tm} {lT : List Nat} (hT : eval E n s.trunk = some (rT, lT))
    (hact : Active (compMap s.base s.comps) rT)
    (vals : List Tm) (logs : Nat → List Nat)
    (hrun : ∀ j (hj : j < s.comps.length), ∃ nd v, vals[j]? = some v ∧
      eval E nd s.comps[j] = some (v, logs (s.base + j)))
    {m : Nat} {vs : Tm} {Ls : List Nat} (hseq : eval E m (assemble s) = some (vs, Ls)) :
    ∃ m' L', eval E m' (assemble ⟨rT, vals, s.base⟩) = some (vs, L') ∧
      TraceEq E.indep (lT ++ ((holeNames rT).flatMap logs ++ L')) Ls :=
  distribute_sound_gen E hI (· ∈ s.comps.flatMap (footAll E)) (· ∈ footAll E s.trunk)
    (fun x y hy hx => hind y hy x (by
      rcases hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ hx))
    s hG (fun c hc e he => List.mem_flatMap.mpr ⟨c, hc, he⟩) hc hT hact
    (fun e he => (eval_foot E n hT).2 e (footAll_noBounds_sub E rT e he))
    vals logs hrun hseq

/-- **Every address pruning.** Distributing a complete program `t` at any addresses `c` whose
pruning is independent is sound: the sequential run of `t` itself is the reference. Uses only
Assemble ∘ Distribute = id (`assemble_distributeA`). -/
theorem distributeA_sound (E : EffCtx) (hI : SymmIndep E) (c : List Addr) (base : Nat)
    {t : Tm} (ht : Complete t)
    (hG : GoodFill E (compMap base (distributeA c base t).comps))
    (hind : IndepPruning E (distributeA c base t))
    {n : Nat} {rT : Tm} {lT : List Nat} (hT : eval E n (distributeA c base t).trunk = some (rT, lT))
    (hact : Active (compMap base (distributeA c base t).comps) rT)
    (vals : List Tm) (logs : Nat → List Nat)
    (hrun : ∀ j (hj : j < (distributeA c base t).comps.length), ∃ nd v, vals[j]? = some v ∧
      eval E nd (distributeA c base t).comps[j] = some (v, logs (base + j)))
    {m : Nat} {vs : Tm} {Ls : List Nat} (hseq : eval E m t = some (vs, Ls)) :
    ∃ m' L', eval E m' (assemble ⟨rT, vals, base⟩) = some (vs, L') ∧
      TraceEq E.indep (lT ++ ((holeNames rT).flatMap logs ++ L')) Ls := by
  have ha : assemble (distributeA c base t) = t :=
    assemble_distributeA c base t (by simp [complete_holeNames ht])
  exact distribute_sound E hI (distributeA c base t) hG hind (by rw [ha]; exact ht) hT hact
    vals logs hrun (by rw [ha]; exact hseq)

/-- **Every canonical factorisation is an address pruning** (`prune_complete`). A trunk `R` with
canonically named punctures and pieces `Ps`, assembled, is pruned at `R`'s puncture addresses back
to exactly `(R, Ps)`. So `distributeA_sound` covers every factorisation `t = Assemble(R, Ps)`. -/
theorem factorisation_is_pruning (base : Nat) (R : Tm) (Ps : List Tm) (hR : Canon base base R)
    (hl : Ps.length = (punctAddrs base R).length) :
    distributeA (punctAddrs base R) base (assemble ⟨R, Ps, base⟩) = ⟨R, Ps, base⟩ := by
  have h := prune_complete base R base (compMap base Ps) Ps hR
    (fun w _ hw => by simp [compMap, Nat.not_le.mpr hw]) hl
    (fun j _ => by simp [compMap])
  simp only [distributeA, assemble] at h ⊢
  rw [h]

end Hopfkin
