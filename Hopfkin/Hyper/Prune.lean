-- Minimal Δ: prunings, Distribute / Assemble, and their laws. Mix only: components are
-- independent; no communication rule.
import Hopfkin.Core.Fill

namespace Hopfkin

/-! ## Definitions -/

/-- names of the holes occurring in a term -/
def holeNames : Tm → List Nat
  | .pair a b       => holeNames a ++ holeNames b
  | .box t          => holeNames t
  | .letbox _ _ t u => holeNames t ++ holeNames u
  | .ite _ t u      => holeNames t ++ holeNames u
  | .hole w _       => [w]
  | .eff _ t        => holeNames t
  | .rep _ _ _ t    => holeNames t
  | .lam _ t        => holeNames t
  | .app f a        => holeNames f ++ holeNames a
  | .beta _ s a     => holeNames s ++ holeNames a
  | .opn t          => holeNames t
  | _               => []

/-- Parallel fill (grafting, the GL side): each hole `w` with `F w = some d` receives `d`,
transported to the hole's instance. Uniform fill is the one-hole case (`fill_eq_plug`). -/
def plug (F : Nat → Option Tm) : Tm → Tm
  | .hole w i       => match F w with
                       | some d => transport i d
                       | none => .hole w i
  | .pair a b       => .pair (plug F a) (plug F b)
  | .box t          => .box (plug F t)
  | .letbox b x t u => .letbox b x (plug F t) (plug F u)
  | .ite c t u      => .ite c (plug F t) (plug F u)
  | .eff k t        => .eff k (plug F t)
  | .rep b k x t    => .rep b k x (plug F t)
  | .lam x t        => .lam x (plug F t)
  | .app f a        => .app (plug F f) (plug F a)
  | .beta x s a     => .beta x (plug F s) (plug F a)
  | .opn t          => .opn (plug F t)
  | t               => t

/-- Prune (Δ) at the maximal subterms selected by `P` (an antichain: a selected subterm is
not searched further). The trunk gets punctures `n, n+1, …`, which are fresh holes (holes are
postponed Cuts); the pruned forest lists the pieces in puncture order. -/
def pruneAt (P : Tm → Bool) (n : Nat) (t : Tm) : Tm × List Tm :=
  if P t then (.hole n ∅, [t]) else
  match t with
  | .pair a b =>
      let r := pruneAt P n a; let s := pruneAt P (n + r.2.length) b
      (.pair r.1 s.1, r.2 ++ s.2)
  | .box t => let r := pruneAt P n t; (.box r.1, r.2)
  | .letbox c x t u =>
      let r := pruneAt P n t; let s := pruneAt P (n + r.2.length) u
      (.letbox c x r.1 s.1, r.2 ++ s.2)
  | .ite c t u =>
      let r := pruneAt P n t; let s := pruneAt P (n + r.2.length) u
      (.ite c r.1 s.1, r.2 ++ s.2)
  | .eff k t => let r := pruneAt P n t; (.eff k r.1, r.2)
  | .rep b k x t => let r := pruneAt P n t; (.rep b k x r.1, r.2)
  | .lam x t => let r := pruneAt P n t; (.lam x r.1, r.2)
  | .app f a =>
      let r := pruneAt P n f; let s := pruneAt P (n + r.2.length) a
      (.app r.1 s.1, r.2 ++ s.2)
  | .beta x s₀ a =>
      let r := pruneAt P n s₀; let s := pruneAt P (n + r.2.length) a
      (.beta x r.1 s.1, r.2 ++ s.2)
  | .opn t => let r := pruneAt P n t; (.opn r.1, r.2)
  | t => (t, [])

/-- A concurrent completion state: a trunk with punctures `base + j` and a hypersequent of open
components (component `j` fills puncture `base + j`). Components are independent (Mix); there is
no communication. A component's interface is its effect footprint (typing comes with T0). -/
structure HState where
  trunk : Tm
  comps : List Tm
  base  : Nat

/-- the filling that sends puncture `base + j` to component `j` -/
def compMap (base : Nat) (cs : List Tm) : Nat → Option Tm :=
  fun w => if base ≤ w then cs[w - base]? else none

/-- **Distribute** (Δ): prune at `P`, sending the pruned pieces out as components -/
def distribute (P : Tm → Bool) (base : Nat) (t : Tm) : HState :=
  ⟨(pruneAt P base t).1, (pruneAt P base t).2, base⟩

/-- **Assemble** (Cut + Mix): plug every component back into its puncture -/
def assemble (s : HState) : Tm := plug (compMap s.base s.comps) s.trunk

/-- each open component's interface: the effects it may still fire -/
def interface (E : EffCtx) (s : HState) : List (List Nat) := s.comps.map (footAll E)

/-- two-stage filling as one: `plug F ∘ plug G = plug (plugAfter F G)` -/
def plugAfter (F G : Nat → Option Tm) : Nat → Option Tm :=
  fun w => match G w with
    | some d => some (plug F d)
    | none => F w

-- example: send the effectful piece of `(eff 1 0, box ?u)` out as a component
private def exT : Tm := .pair (.eff 1 (.const 0)) (.box (.hole 0 ∅))
private def isEff : Tm → Bool | .eff _ _ => true | _ => false
#guard (distribute isEff 10 exT).trunk == .pair (.hole 10 ∅) (.box (.hole 0 ∅))
#guard (distribute isEff 10 exT).comps == [.eff 1 (.const 0)]
#guard assemble (distribute isEff 10 exT) == exT

/-! ## Theorems -/

theorem mapNames_comp (f g : Inst → Inst) (t : Tm) :
    mapNames f (mapNames g t) = mapNames (f ∘ g) t := by
  induction t <;> simp_all [mapNames]

theorem mapNames_id (t : Tm) : mapNames id t = t := by
  induction t <;> simp_all [mapNames]

theorem transport_empty (d : Tm) : transport ∅ d = d := by
  have h : (fun j : Inst => j ∪ ∅) = id := funext fun j => by ext; simp
  simp only [transport, h, mapNames_id]

theorem transport_transport (i j : Inst) (d : Tm) :
    transport i (transport j d) = transport (j ∪ i) d := by
  simp only [transport, mapNames_comp]
  congr 1; funext k; ext; simp [or_assoc]

theorem plug_transport (F : Nat → Option Tm) (i : Inst) (d : Tm) :
    plug F (transport i d) = transport i (plug F d) := by
  induction d with
  | hole w j =>
    show plug F (.hole w (j ∪ i)) = transport i (plug F (.hole w j))
    rcases h : F w with _ | e
    · simp [plug, h, transport, mapNames]
    · simp only [plug, h]; exact (transport_transport i j e).symm
  | _ => simp_all [transport, mapNames, plug]

/-- **Lemma 2 (associativity of Assemble; the GL dual of coassociativity).** Filling in two
stages is filling once with the combined map. -/
theorem plug_plug (F G : Nat → Option Tm) (t : Tm) :
    plug F (plug G t) = plug (plugAfter F G) t := by
  induction t with
  | hole w i =>
    rcases h : G w with _ | d
    · simp [plug, h, plugAfter]
    · simp [plug, h, plugAfter, plug_transport]
  | _ => simp_all [plug]

theorem plug_none {F : Nat → Option Tm} {t : Tm} (h : ∀ w ∈ holeNames t, F w = none) :
    plug F t = t := by
  induction t <;> simp_all [plug, holeNames]

theorem fill_eq_plug (u : Nat) (d : Tm) :
    fillUniform u d = plug (fun w => if w = u then some d else none) := by
  funext t
  induction t with
  | hole w i => by_cases h : w = u <;> simp [fillUniform, plug, h]
  | _ => simp_all [fillUniform, plug]

private theorem prune_hyps {F : Nat → Option Tm} {n : Nat} {A B : List Tm}
    (hF : ∀ j, j < (A ++ B).length → F (n + j) = (A ++ B)[j]?) :
    (∀ j, j < A.length → F (n + j) = A[j]?) ∧
    (∀ j, j < B.length → F (n + A.length + j) = B[j]?) := by
  constructor
  · intro j hj; rw [hF j (by simp; omega), List.getElem?_append_left hj]
  · intro j hj
    rw [Nat.add_assoc, hF _ (by simp; omega), List.getElem?_append_right (by omega)]
    simp

theorem plug_prune_pos {P : Tm → Bool} {t : Tm} {n : Nat} {F : Nat → Option Tm}
    (hP : P t = true)
    (hF : ∀ j, j < (pruneAt P n t).2.length → F (n + j) = (pruneAt P n t).2[j]?) :
    plug F (pruneAt P n t).1 = t := by
  rw [pruneAt.eq_def] at hF ⊢
  simp only [hP, ↓reduceIte] at hF ⊢
  have h0 := hF 0 (by simp)
  simp only [Nat.add_zero, List.getElem?_cons_zero] at h0
  simp [plug, h0, transport_empty]

/-- **Lemma 1 (Assemble ∘ Distribute = id).** Plugging the pieces back into their punctures
restores the term, for any filling that sends puncture `n + j` to piece `j` and leaves the
term's own holes alone. -/
theorem plug_prune (P : Tm → Bool) (t : Tm) : ∀ (n : Nat) (F : Nat → Option Tm),
    (∀ w ∈ holeNames t, F w = none) →
    (∀ j, j < (pruneAt P n t).2.length → F (n + j) = (pruneAt P n t).2[j]?) →
    plug F (pruneAt P n t).1 = t := by
  induction t with
  | pair a b iha ihb =>
    intro n F hH hF; cases hP : P (.pair a b)
    · rw [pruneAt.eq_def] at hF ⊢; simp only [hP, Bool.false_eq_true, ↓reduceIte] at hF ⊢
      obtain ⟨h1, h2⟩ := prune_hyps hF
      simp only [plug]
      rw [iha n F (fun w hw => hH w (by simp [holeNames, hw])) h1,
        ihb _ F (fun w hw => hH w (by simp [holeNames, hw])) h2]
    · exact plug_prune_pos hP hF
  | letbox c x a b iha ihb =>
    intro n F hH hF; cases hP : P (.letbox c x a b)
    · rw [pruneAt.eq_def] at hF ⊢; simp only [hP, Bool.false_eq_true, ↓reduceIte] at hF ⊢
      obtain ⟨h1, h2⟩ := prune_hyps hF
      simp only [plug]
      rw [iha n F (fun w hw => hH w (by simp [holeNames, hw])) h1,
        ihb _ F (fun w hw => hH w (by simp [holeNames, hw])) h2]
    · exact plug_prune_pos hP hF
  | ite c a b iha ihb =>
    intro n F hH hF; cases hP : P (.ite c a b)
    · rw [pruneAt.eq_def] at hF ⊢; simp only [hP, Bool.false_eq_true, ↓reduceIte] at hF ⊢
      obtain ⟨h1, h2⟩ := prune_hyps hF
      simp only [plug]
      rw [iha n F (fun w hw => hH w (by simp [holeNames, hw])) h1,
        ihb _ F (fun w hw => hH w (by simp [holeNames, hw])) h2]
    · exact plug_prune_pos hP hF
  | app a b iha ihb =>
    intro n F hH hF; cases hP : P (.app a b)
    · rw [pruneAt.eq_def] at hF ⊢; simp only [hP, Bool.false_eq_true, ↓reduceIte] at hF ⊢
      obtain ⟨h1, h2⟩ := prune_hyps hF
      simp only [plug]
      rw [iha n F (fun w hw => hH w (by simp [holeNames, hw])) h1,
        ihb _ F (fun w hw => hH w (by simp [holeNames, hw])) h2]
    · exact plug_prune_pos hP hF
  | beta x a b iha ihb =>
    intro n F hH hF; cases hP : P (.beta x a b)
    · rw [pruneAt.eq_def] at hF ⊢; simp only [hP, Bool.false_eq_true, ↓reduceIte] at hF ⊢
      obtain ⟨h1, h2⟩ := prune_hyps hF
      simp only [plug]
      rw [iha n F (fun w hw => hH w (by simp [holeNames, hw])) h1,
        ihb _ F (fun w hw => hH w (by simp [holeNames, hw])) h2]
    · exact plug_prune_pos hP hF
  | box a ih =>
    intro n F hH hF; cases hP : P (.box a)
    · rw [pruneAt.eq_def] at hF ⊢; simp only [hP, Bool.false_eq_true, ↓reduceIte] at hF ⊢
      simp only [plug]; rw [ih n F (by simpa [holeNames] using hH) hF]
    · exact plug_prune_pos hP hF
  | eff k a ih =>
    intro n F hH hF; cases hP : P (.eff k a)
    · rw [pruneAt.eq_def] at hF ⊢; simp only [hP, Bool.false_eq_true, ↓reduceIte] at hF ⊢
      simp only [plug]; rw [ih n F (by simpa [holeNames] using hH) hF]
    · exact plug_prune_pos hP hF
  | rep b k x a ih =>
    intro n F hH hF; cases hP : P (.rep b k x a)
    · rw [pruneAt.eq_def] at hF ⊢; simp only [hP, Bool.false_eq_true, ↓reduceIte] at hF ⊢
      simp only [plug]; rw [ih n F (by simpa [holeNames] using hH) hF]
    · exact plug_prune_pos hP hF
  | lam x a ih =>
    intro n F hH hF; cases hP : P (.lam x a)
    · rw [pruneAt.eq_def] at hF ⊢; simp only [hP, Bool.false_eq_true, ↓reduceIte] at hF ⊢
      simp only [plug]; rw [ih n F (by simpa [holeNames] using hH) hF]
    · exact plug_prune_pos hP hF
  | opn a ih =>
    intro n F hH hF; cases hP : P (.opn a)
    · rw [pruneAt.eq_def] at hF ⊢; simp only [hP, Bool.false_eq_true, ↓reduceIte] at hF ⊢
      simp only [plug]; rw [ih n F (by simpa [holeNames] using hH) hF]
    · exact plug_prune_pos hP hF
  | hole w i =>
    intro n F hH hF; cases hP : P (.hole w i)
    · rw [pruneAt.eq_def]; simp only [hP, Bool.false_eq_true, ↓reduceIte]
      simp [plug, hH w (by simp [holeNames])]
    · exact plug_prune_pos hP hF
  | _ =>
    intro n F hH hF
    rename_i a
    first
    | (cases hP : P (.const a)
       · rw [pruneAt.eq_def]; simp [hP, plug]
       · exact plug_prune_pos hP hF)
    | (cases hP : P (.var a)
       · rw [pruneAt.eq_def]; simp [hP, plug]
       · exact plug_prune_pos hP hF)
    | (rename_i w; cases hP : P (.fam w a)
       · rw [pruneAt.eq_def]; simp [hP, plug]
       · exact plug_prune_pos hP hF)

theorem plug_compMap_fresh {base : Nat} {d : Tm} (hd : ∀ w ∈ holeNames d, w < base)
    (cs : List Tm) : plug (compMap base cs) d = d :=
  plug_none fun w hw => by simp [compMap, Nat.not_le.mpr (hd w hw)]

/-- **Lemma 1, as rules.** Assemble ∘ Distribute = id, when the punctures are fresh (every hole
of `t` is named below `base`). -/
theorem assemble_distribute (P : Tm → Bool) (base : Nat) (t : Tm)
    (hfresh : ∀ w ∈ holeNames t, w < base) :
    assemble (distribute P base t) = t := by
  apply plug_prune P t base
  · intro w hw; have := hfresh w hw; simp [compMap, distribute]; omega
  · intro j _; simp [compMap, distribute]

/-- **Lemma 3 (fill commutes with pruning).** Filling hole `u` in the assembled program equals
assembling the filled trunk with the filled components; transport keeps instance names
aligned. `u` is not a puncture and the filler mentions no puncture. -/
theorem fill_assemble (u : Nat) (d : Tm) (s : HState) (hu : u < s.base)
    (hd : ∀ w ∈ holeNames d, w < s.base) :
    fillUniform u d (assemble s) =
      assemble ⟨fillUniform u d s.trunk, s.comps.map (fillUniform u d), s.base⟩ := by
  simp only [assemble, fill_eq_plug, plug_plug]
  congr 1
  funext w
  by_cases hw : w = u
  · subst hw
    have h1 : compMap s.base s.comps w = none := by simp [compMap, Nat.not_le.mpr hu]
    simp [plugAfter, h1, plug_compMap_fresh hd]
  · by_cases hb : s.base ≤ w
    · simp only [plugAfter, compMap, hb, ↓reduceIte, hw, List.getElem?_map]
      cases s.comps[w - s.base]? <;> rfl
    · simp [plugAfter, compMap, hb, hw]

end Hopfkin
