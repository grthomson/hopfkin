-- Closing substitutions: lists of single substitutions applied in order (infrastructure for
-- normalisation). Sites and offsets are carried along but only the variable-term pairs matter.
import Hopfkin.Core.Equivariance
import Hopfkin.Core.Types
import Hopfkin.Core.Plug

namespace Hopfkin

/-- one substitution step: `x := w`, copies tagged by `st`, occurrences counted from `k` -/
structure Bnd where
  x : Nat
  st : Nat → List Site
  w : Tm
  k : Nat

def close (σ : List Bnd) (t : Tm) : Tm := σ.foldl (fun t b => substG b.x b.st b.w b.k t) t

def Bnd.vw (b : Bnd) : Nat × Tm := (b.x, b.w)
def pairs (σ : List Bnd) : List (Nat × Tm) := σ.map Bnd.vw

theorem pairs_cons (b : Bnd) (σ : List Bnd) : pairs (b :: σ) = b.vw :: pairs σ := rfl
theorem pairs_append (σ τ : List Bnd) : pairs (σ ++ τ) = pairs σ ++ pairs τ := by
  simp [pairs]
theorem close_append (σ τ : List Bnd) (t : Tm) : close (σ ++ τ) t = close τ (close σ t) := by
  simp [close, List.foldl_append]
theorem close_single (b : Bnd) (t : Tm) : close [b] t = substG b.x b.st b.w b.k t := rfl

/-! ## Structure -/

theorem close_const : ∀ (σ : List Bnd) (k : Nat), close σ (.const k) = .const k
  | [], _ => rfl
  | _ :: σ, k => close_const σ k
theorem close_hole : ∀ (σ : List Bnd) (u : Nat) (i : Inst), close σ (.hole u i) = .hole u i
  | [], _, _ => rfl
  | _ :: σ, u, i => close_hole σ u i
theorem close_fam : ∀ (σ : List Bnd) (u : Nat) (i : Inst), close σ (.fam u i) = .fam u i
  | [], _, _ => rfl
  | _ :: σ, u, i => close_fam σ u i
theorem close_box : ∀ (σ : List Bnd) (t : Tm), close σ (.box t) = .box (close σ t)
  | [], _ => rfl
  | b :: σ, t => close_box σ (substG b.x b.st b.w b.k t)
theorem close_eff : ∀ (σ : List Bnd) (e : Nat) (t : Tm), close σ (.eff e t) = .eff e (close σ t)
  | [], _, _ => rfl
  | b :: σ, e, t => close_eff σ e (substG b.x b.st b.w b.k t)
theorem close_opn : ∀ (σ : List Bnd) (t : Tm), close σ (.opn t) = .opn (close σ t)
  | [], _ => rfl
  | b :: σ, t => close_opn σ (substG b.x b.st b.w b.k t)

theorem close_pair : ∀ (σ : List Bnd) (a c : Tm), ∃ σ', pairs σ' = pairs σ ∧
    close σ (.pair a c) = .pair (close σ a) (close σ' c)
  | [], _, _ => ⟨[], rfl, rfl⟩
  | b :: σ, a, c => by
    obtain ⟨σ', h1, h2⟩ := close_pair σ (substG b.x b.st b.w b.k a)
      (substG b.x b.st b.w (b.k + occ b.x a) c)
    exact ⟨⟨b.x, b.st, b.w, b.k + occ b.x a⟩ :: σ', by rw [pairs_cons, h1]; rfl, h2⟩

theorem close_ite : ∀ (σ : List Bnd) (q : Bool) (a c : Tm), ∃ σ', pairs σ' = pairs σ ∧
    close σ (.ite q a c) = .ite q (close σ a) (close σ' c)
  | [], _, _, _ => ⟨[], rfl, rfl⟩
  | b :: σ, q, a, c => by
    obtain ⟨σ', h1, h2⟩ := close_ite σ q (substG b.x b.st b.w b.k a)
      (substG b.x b.st b.w (b.k + occ b.x a) c)
    exact ⟨⟨b.x, b.st, b.w, b.k + occ b.x a⟩ :: σ', by rw [pairs_cons, h1]; rfl, h2⟩

theorem close_app : ∀ (σ : List Bnd) (f a : Tm), ∃ σ', pairs σ' = pairs σ ∧
    close σ (.app f a) = .app (close σ f) (close σ' a)
  | [], _, _ => ⟨[], rfl, rfl⟩
  | b :: σ, f, a => by
    obtain ⟨σ', h1, h2⟩ := close_app σ (substG b.x b.st b.w b.k f)
      (substG b.x b.st b.w (b.k + occ b.x f) a)
    exact ⟨⟨b.x, b.st, b.w, b.k + occ b.x f⟩ :: σ', by rw [pairs_cons, h1]; rfl, h2⟩

/-- the bindings that survive under a binder for `y` -/
def unbind (y : Nat) (L : List (Nat × Tm)) : List (Nat × Tm) := L.filter (fun p => p.1 ≠ y)

theorem unbind_cons_self {y : Nat} {b : Bnd} (h : b.x = y) (σ : List Bnd) :
    unbind y (pairs (b :: σ)) = unbind y (pairs σ) := by
  simp [unbind, pairs_cons, Bnd.vw, h]

theorem unbind_cons_ne {y : Nat} {b : Bnd} (h : b.x ≠ y) (σ : List Bnd) :
    unbind y (pairs (b :: σ)) = b.vw :: unbind y (pairs σ) := by
  simp [unbind, pairs_cons, Bnd.vw, h]

theorem close_letbox : ∀ (σ : List Bnd) (c y : Nat) (t u : Tm), ∃ σ',
    pairs σ' = unbind y (pairs σ) ∧ close σ (.letbox c y t u) = .letbox c y (close σ t) (close σ' u)
  | [], _, _, _, _ => ⟨[], rfl, rfl⟩
  | b :: σ, c, y, t, u => by
    by_cases hb : b.x = y
    · obtain ⟨σ', h1, h2⟩ := close_letbox σ c y (substG b.x b.st b.w b.k t) u
      refine ⟨σ', by rw [h1, unbind_cons_self hb], ?_⟩
      show close σ (substG b.x b.st b.w b.k (.letbox c y t u)) = _
      simp only [substG, if_pos hb]; exact h2
    · obtain ⟨σ', h1, h2⟩ := close_letbox σ c y (substG b.x b.st b.w b.k t)
        (substG b.x b.st b.w (b.k + occ b.x t) u)
      refine ⟨⟨b.x, b.st, b.w, b.k + occ b.x t⟩ :: σ', ?_, ?_⟩
      · rw [pairs_cons, h1, unbind_cons_ne hb]; rfl
      · show close σ (substG b.x b.st b.w b.k (.letbox c y t u)) = _
        simp only [substG, if_neg hb]; exact h2

theorem close_rep : ∀ (σ : List Bnd) (c n y : Nat) (t : Tm), ∃ σ',
    pairs σ' = unbind y (pairs σ) ∧ close σ (.rep c n y t) = .rep c n y (close σ' t)
  | [], _, _, _, _ => ⟨[], rfl, rfl⟩
  | b :: σ, c, n, y, t => by
    by_cases hb : b.x = y
    · obtain ⟨σ', h1, h2⟩ := close_rep σ c n y t
      refine ⟨σ', by rw [h1, unbind_cons_self hb], ?_⟩
      show close σ (substG b.x b.st b.w b.k (.rep c n y t)) = _
      simp only [substG, if_pos hb]; exact h2
    · obtain ⟨σ', h1, h2⟩ := close_rep σ c n y (substG b.x b.st b.w b.k t)
      refine ⟨b :: σ', by rw [pairs_cons, h1, unbind_cons_ne hb], ?_⟩
      show close σ (substG b.x b.st b.w b.k (.rep c n y t)) = _
      simp only [substG, if_neg hb]; exact h2

theorem close_lam : ∀ (σ : List Bnd) (y : Nat) (t : Tm), ∃ σ',
    pairs σ' = unbind y (pairs σ) ∧ close σ (.lam y t) = .lam y (close σ' t)
  | [], _, _ => ⟨[], rfl, rfl⟩
  | b :: σ, y, t => by
    by_cases hb : b.x = y
    · obtain ⟨σ', h1, h2⟩ := close_lam σ y t
      refine ⟨σ', by rw [h1, unbind_cons_self hb], ?_⟩
      show close σ (substG b.x b.st b.w b.k (.lam y t)) = _
      simp only [substG, if_pos hb]; exact h2
    · obtain ⟨σ', h1, h2⟩ := close_lam σ y (substG b.x b.st b.w b.k t)
      refine ⟨b :: σ', by rw [pairs_cons, h1, unbind_cons_ne hb], ?_⟩
      show close σ (substG b.x b.st b.w b.k (.lam y t)) = _
      simp only [substG, if_neg hb]; exact h2

theorem close_beta : ∀ (σ : List Bnd) (y : Nat) (s a : Tm), ∃ σ₁ σ₂,
    pairs σ₁ = unbind y (pairs σ) ∧ pairs σ₂ = pairs σ ∧
      close σ (.beta y s a) = .beta y (close σ₁ s) (close σ₂ a)
  | [], _, _, _ => ⟨[], [], rfl, rfl, rfl⟩
  | b :: σ, y, s, a => by
    by_cases hb : b.x = y
    · obtain ⟨σ₁, σ₂, h1, h2, h3⟩ := close_beta σ y s (substG b.x b.st b.w b.k a)
      refine ⟨σ₁, b :: σ₂, by rw [h1, unbind_cons_self hb], by rw [pairs_cons, h2]; rfl, ?_⟩
      show close σ (substG b.x b.st b.w b.k (.beta y s a)) = _
      simp only [substG, if_pos hb, Nat.add_zero]; exact h3
    · obtain ⟨σ₁, σ₂, h1, h2, h3⟩ := close_beta σ y (substG b.x b.st b.w b.k s)
        (substG b.x b.st b.w (b.k + occ b.x s) a)
      refine ⟨b :: σ₁, ⟨b.x, b.st, b.w, b.k + occ b.x s⟩ :: σ₂,
        by rw [pairs_cons, h1, unbind_cons_ne hb], by rw [pairs_cons, h2]; rfl, ?_⟩
      show close σ (substG b.x b.st b.w b.k (.beta y s a)) = _
      simp only [substG, if_neg hb]; exact h3

/-! ## Variables, closed code, tagging -/

theorem close_closed {t : Tm} (h : Closed t) : ∀ σ : List Bnd, close σ t = t
  | [] => rfl
  | b :: σ => by
    show close σ (substG b.x b.st b.w b.k t) = t
    rw [substG_occ_zero b.k (h b.x)]; exact close_closed h σ

theorem close_var_none {z : Nat} : ∀ σ : List Bnd, z ∉ σ.map Bnd.x → close σ (.var z) = .var z
  | [], _ => rfl
  | b :: σ, h => by
    have hb : b.x ≠ z := fun e => h (by simp [e])
    show close σ (substG b.x b.st b.w b.k (.var z)) = _
    simp only [substG, hb, ↓reduceIte]
    exact close_var_none σ (fun h' => h (by simp [h']))

theorem close_var : ∀ σ : List Bnd, (∀ b ∈ σ, Closed b.w) → (σ.map Bnd.x).Nodup →
    ∀ b ∈ σ, ∃ c, close σ (.var b.x) = tagC c b.w
  | [], _, _, _, hb => by simp at hb
  | b' :: σ, hc, hn, b, hb => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hb with rfl | hb
    · refine ⟨b.st b.k, ?_⟩
      show close σ (substG b.x b.st b.w b.k (.var b.x)) = _
      simp only [substG, ↓reduceIte]
      exact close_closed (fun y => by rw [occ_tagC]; exact hc b (by simp) y) σ
    · have hne : b'.x ≠ b.x := fun e => hn.1 (e ▸ List.mem_map_of_mem hb)
      show ∃ c, close σ (substG b'.x b'.st b'.w b'.k (.var b.x)) = _
      simp only [substG, hne, ↓reduceIte]
      exact close_var σ (fun b'' h => hc b'' (by simp [h])) hn.2 b hb

theorem tagC_substG (c : List Site) : ∀ {x : Nat} {st : Nat → List Site} {w s : Tm} {k : Nat},
    tagC c (substG x st w k s) = substG x st (tagC c w) k (tagC c s) := by
  induction c with
  | nil => intros; rfl
  | cons p c ih => intro x st w s k; show tagC c (tag p _) = _; rw [tag_substG, ih]; rfl

/-- tag every substituted term -/
def Bnd.tg (c : List Site) (b : Bnd) : Bnd := ⟨b.x, b.st, tagC c b.w, b.k⟩

theorem pairs_tg (c : List Site) (σ : List Bnd) :
    pairs (σ.map (Bnd.tg c)) = (pairs σ).map (fun p => (p.1, tagC c p.2)) := by
  simp [pairs, Bnd.vw, Bnd.tg]

theorem tagC_close (c : List Site) : ∀ (σ : List Bnd) (t : Tm),
    tagC c (close σ t) = close (σ.map (Bnd.tg c)) (tagC c t)
  | [], _ => rfl
  | b :: σ, t => by
    show tagC c (close σ (substG b.x b.st b.w b.k t)) = close (σ.map (Bnd.tg c))
      (substG b.x b.st (tagC c b.w) b.k (tagC c t))
    rw [tagC_close c σ, tagC_substG]

theorem tagC_tagC (c c' : List Site) (t : Tm) : tagC c' (tagC c t) = tagC (c ++ c') t := by
  simp [tagC, List.foldl_append]

/-- tags distribute over the term structure: `tagC c` renames instances by `· ∪ c` -/
theorem tagC_eq (c : List Site) : ∀ t, tagC c t = mapNames (fun i => i.union c) t := by
  induction c with
  | nil => intro t; rw [show (fun i : Inst => i.union []) = id from rfl, mapNames_id]; rfl
  | cons p c ih =>
    intro t
    show tagC c (tag p t) = _
    rw [ih, show tag p t = mapNames (Inst.add p) t by induction t <;> simp_all [tag, mapNames],
      mapNames_comp]
    rfl

/-! ## Typing closed-off terms -/

def Ctx.del (Γ : Ctx) (x : Nat) : Ctx := fun y => if y = x then none else Γ y

theorem HasType.close {Δ : Nat → Ty} : ∀ (σ : List Bnd) {Γ : Ctx} {t : Tm} {A : Ty},
    HasType Δ Γ t A → (σ.map Bnd.x).Nodup →
    (∀ b ∈ σ, ∃ B, Γ b.x = some B ∧ HasType Δ Ctx.empty b.w B) →
    ∀ Γ' : Ctx, (∀ z B, Γ z = some B → z ∉ σ.map Bnd.x → Γ' z = some B) →
      HasType Δ Γ' (Hopfkin.close σ t) A
  | [], _, _, _, h, _, _, Γ', hΓ => h.weaken fun z B hz => hΓ z B hz (by simp)
  | b :: σ, Γ, t, A, h, hn, hb, Γ', hΓ => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨B, hbx, hw⟩ := hb b (by simp)
    have hs := HasType.substG (x := b.x) (st := b.st) hw h (Γ.del b.x) b.k (by
      funext z; by_cases hz : z = b.x
      · subst hz; simp [Ctx.upd, hbx]
      · simp [Ctx.upd, Ctx.del, hz])
    refine HasType.close σ hs hn.2 (fun b' h' => ?_) Γ' (fun z C hz hz' => ?_)
    · have hne : b'.x ≠ b.x := fun e => hn.1 (e ▸ List.mem_map_of_mem h')
      obtain ⟨B', h1, h2⟩ := hb b' (by simp [h'])
      exact ⟨B', by simp [Ctx.del, hne, h1], h2⟩
    · by_cases hzb : z = b.x
      · simp [Ctx.del, hzb] at hz
      · simp only [Ctx.del, hzb, ↓reduceIte] at hz
        exact hΓ z C hz (by simp [hzb, hz'])

/-- typed in the empty context ⇒ closed -/
theorem HasType.occ_none {Δ : Nat → Ty} {Γ : Ctx} {t : Tm} {A : Ty} (h : HasType Δ Γ t A) :
    ∀ y, Γ y = none → occ y t = 0 := by
  induction h with
  | var hx => intro y hy; simp only [occ]; split <;> simp_all
  | letbox _ _ iht ihu =>
    intro y hy; rename_i x _ _ _ _ _ _ _
    simp only [occ, iht y hy, Nat.zero_add]
    split; · rfl
    · exact ihu y (by simp [Ctx.upd, *])
  | rep _ ih =>
    intro y hy; rename_i x _ _ _ _ _
    simp only [occ]; split; · rfl
    · exact ih y (by simp [Ctx.upd, *])
  | lam _ ih =>
    intro y hy; rename_i x _ _ _ _
    simp only [occ]; split; · rfl
    · exact ih y (by simp [Ctx.upd, *])
  | beta _ _ iha ihs =>
    intro y hy; rename_i x _ _ _ _ _
    simp only [occ, iha y hy, Nat.add_zero]
    split; · rfl
    · exact ihs y (by simp [Ctx.upd, *])
  | _ => intro y hy; simp_all [occ]

theorem HasType.closed {Δ : Nat → Ty} {t : Tm} {A : Ty} (h : HasType Δ Ctx.empty t A) :
    Closed t := fun y => h.occ_none y rfl

end Hopfkin
