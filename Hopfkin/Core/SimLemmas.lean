-- Pure holes: closedness without known callees, value heads along chains, chain congruences.
import Hopfkin.Core.SimEval
import Hopfkin.Core.InstancesThm

namespace Hopfkin

/-! ## Closedness of results (no known-callee hypothesis) -/

theorem closed_app {f a : Tm} : Closed (.app f a) ↔ Closed f ∧ Closed a := by
  simp only [Closed, occ, Nat.add_eq_zero_iff]
  exact ⟨fun h => ⟨fun y => (h y).1, fun y => (h y).2⟩, fun h y => ⟨h.1 y, h.2 y⟩⟩

theorem closed_lam_body {x : Nat} {s : Tm} (h : Closed (.lam x s)) : ∀ y, y ≠ x → occ y s = 0 :=
  fun y hy => by have := h y; simpa [occ, hy] using this

/-- evaluation preserves closedness -/
theorem eval_closed (E : EffCtx) : ∀ (n : Nat) {t r : Tm} {l : List Nat},
    Closed t → eval E n t = some (r, l) → Closed r
  | 0, _, _, _, _, h => by simp [eval, evalG] at h
  | n + 1, t, r, l, hc, h => by
    cases t with
    | pair a c =>
      rw [closed_pair] at hc
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        split at h
        · cases h
        · next rb lb hb =>
          have iha := eval_closed E n hc.1 ha
          split at h
          · cases h; exact closed_pair.mpr ⟨iha, eval_closed E n hc.2 hb⟩
          · cases h; exact closed_pair.mpr ⟨iha, hc.2⟩
    | letbox b x t s =>
      rw [closed_letbox] at hc
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := eval_closed E n hc.1 ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs => cases h; exact eval_closed E n (closed_subst (closed_box.mp iht) hc.2 0) hs
          · cases h
        · split at h
          · split at h
            · split at h
              · next v l₂ hs =>
                cases h; exact eval_closed E n (closed_subst (closed_opn.mpr iht) hc.2 0) hs
              · cases h
            · cases h; exact closed_letbox.mpr ⟨iht, hc.2⟩
          · cases h
    | beta x s a =>
      rw [closed_beta] at hc
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la ha =>
        have iha := eval_closed E n hc.2 ha
        split at h
        · split at h
          · cases h
          · next v lb hs => cases h; exact eval_closed E n (closed_subst iha hc.1 0) hs
        · cases h; exact closed_beta.mpr ⟨hc.1, iha⟩
    | app f a =>
      rw [closed_app] at hc
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next rf lf hf =>
        have ihf := eval_closed E n hc.1 hf
        split at h
        · cases h
        · next ra la ha =>
          have iha := eval_closed E n hc.2 ha
          split at h
          · split at h
            · next x s hl =>
              rw [unlam_eq_some] at hl; subst hl
              split at h
              · split at h
                · cases h
                · next v lb hs =>
                  cases h; exact eval_closed E n (closed_subst iha (closed_lam_body ihf) 0) hs
              · cases h; exact closed_app.mpr ⟨ihf, iha⟩
            · split at h
              · cases h; exact closed_app.mpr ⟨ihf, iha⟩
              · cases h
          · cases h; exact closed_app.mpr ⟨ihf, hc.2⟩
    | opn t =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ ht =>
        have iht := eval_closed E n (t := t) hc ht
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hs => cases h; exact eval_closed E n (t := w) iht hs
          · cases h
        · split at h
          · cases h; exact iht
          · cases h
    | ite c t s => cases c <;> exact eval_closed E n (by simp_all [closed_ite]) h
    | eff e t =>
      simp only [eval, evalG] at h; split at h
      · next v l' ht => cases h; exact eval_closed E n (t := t) hc ht
      · cases h
    | rep b k x t => exact eval_closed E n (closed_tuple (closed_copies hc)) h
    | _ => simp [eval, evalG] at h <;> (try rw [← h.1]) <;> exact hc

theorem occ_fill_closed {u : Nat} {d : Tm} (hdc : Closed d) (y : Nat) :
    ∀ t, occ y (fillUniform u d t) = occ y t := by
  intro t
  induction t with
  | hole w i =>
    by_cases h : w = u
    · simp [fillUniform, h, transport, occ_mapNames, hdc y, occ]
    · simp [fillUniform, h]
  | _ => simp_all [fillUniform, occ]

theorem closed_fill {u : Nat} {d t : Tm} (hdc : Closed d) (ht : Closed t) :
    Closed (fillUniform u d t) := fun y => by rw [occ_fill_closed hdc]; exact ht y

/-! ## Value heads are preserved forward -/

/-- the head of a completed value (0 for other terms) -/
def vhead : Tm → Nat
  | .const _ => 1
  | .pair _ _ => 2
  | .box _ => 3
  | .lam _ _ => 4
  | _ => 0

theorem eval_vhead (E : EffCtx) {n : Nat} {t r : Tm} {l : List Nat} (h : eval E n t = some (r, l))
    (ht : vhead t ≠ 0) : vhead r = vhead t := by
  cases n with
  | zero => simp [eval, evalG] at h
  | succ n =>
    cases t <;> simp [vhead] at ht
    · simp only [eval, evalG] at h; cases h; rfl
    · simp only [eval, evalG] at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> (cases h; rfl)
    · simp only [eval, evalG] at h; cases h; rfl
    · simp only [eval, evalG] at h; cases h; rfl

theorem Sim.vhead_eq {E : EffCtx} {a b : Tm} (h : Sim E a b) (ha : vhead a ≠ 0) :
    vhead b = vhead a := by
  cases h with
  | evalTo _ _ _ _ _ hev => obtain ⟨n, hn⟩ := hev; exact eval_vhead E hn ha
  | opnBox => simp [vhead] at ha
  | _ => simp_all [vhead]

theorem SimS.vhead_eq {E : EffCtx} {a b : Tm} (h : SimS E a b) (ha : vhead a ≠ 0) :
    vhead b = vhead a := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => rw [hbc.vhead_eq (by rw [ih]; exact ha), ih]

theorem Sim.box_fwd {E : EffCtx} {a X : Tm} (h : Sim E (.box a) X) : ∃ b, X = .box b ∧ SimS E a b := by
  cases h with
  | box h => exact ⟨_, rfl, .single h⟩
  | evalTo _ _ _ _ _ hev =>
    obtain ⟨n, hn⟩ := hev
    cases n with
    | zero => simp [eval, evalG] at hn
    | succ n => simp only [eval, evalG, Option.some.injEq, Prod.mk.injEq] at hn
                exact ⟨_, hn.1.symm, .refl⟩

theorem Sim.lam_fwd {E : EffCtx} {x : Nat} {a X : Tm} (h : Sim E (.lam x a) X) :
    ∃ b, X = .lam x b ∧ SimS E a b := by
  cases h with
  | lam h => exact ⟨_, rfl, .single h⟩
  | evalTo _ _ _ _ _ hev =>
    obtain ⟨n, hn⟩ := hev
    cases n with
    | zero => simp [eval, evalG] at hn
    | succ n => simp only [eval, evalG, Option.some.injEq, Prod.mk.injEq] at hn
                exact ⟨_, hn.1.symm, .refl⟩

theorem SimS.box_fwd {E : EffCtx} {a X : Tm} (h : SimS E (.box a) X) :
    ∃ b, X = .box b ∧ SimS E a b := by
  induction h with
  | refl => exact ⟨a, rfl, .refl⟩
  | tail _ hyx ih =>
    obtain ⟨b, rfl, hab⟩ := ih
    obtain ⟨c, rfl, hbc⟩ := hyx.box_fwd
    exact ⟨c, rfl, hab.trans hbc⟩

theorem SimS.lam_fwd {E : EffCtx} {x : Nat} {a X : Tm} (h : SimS E (.lam x a) X) :
    ∃ b, X = .lam x b ∧ SimS E a b := by
  induction h with
  | refl => exact ⟨a, rfl, .refl⟩
  | tail _ hyx ih =>
    obtain ⟨b, rfl, hab⟩ := ih
    obtain ⟨c, rfl, hbc⟩ := hyx.lam_fwd
    exact ⟨c, rfl, hab.trans hbc⟩

/-- a completed value related to a box is a box with related contents -/
theorem SimS.box_of_done {E : EffCtx} {R W : Tm} (hR : Done R) (h : SimS E R (.box W)) :
    ∃ w, R = .box w ∧ SimS E w W := by
  have hv := h.vhead_eq (by cases R <;> simp_all [Done, vhead])
  cases R <;> simp [vhead] at hv
  next w => obtain ⟨b, hb, hwb⟩ := h.box_fwd; cases hb; exact ⟨w, rfl, hwb⟩

theorem SimS.lam_of_done {E : EffCtx} {R S : Tm} {x : Nat} (hR : Done R) (h : SimS E R (.lam x S)) :
    ∃ s, R = .lam x s ∧ SimS E s S := by
  have hv := h.vhead_eq (by cases R <;> simp_all [Done, vhead])
  cases R <;> simp [vhead] at hv
  next y s =>
    obtain ⟨b, hb, hsb⟩ := h.lam_fwd
    simp only [Tm.lam.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨s, rfl, hsb⟩

/-! ## Chains: congruences -/

theorem SimS.complete_right {E : EffCtx} {a b : Tm} (h : SimS E a b) (ha : Complete a) : Complete b := by
  induction h with
  | refl => exact ha
  | tail _ hbc _ => exact hbc.complete.2

theorem SimS.substG {E : EffCtx} {x : Nat} {st : Nat → List Site} {w₁ w₂ s₁ s₂ : Tm}
    (hw : SimS E w₁ w₂) (hs : SimS E s₁ s₂) (hs₁ : Complete s₁) (hw₂ : Complete w₂) (k : Nat) :
    SimS E (Hopfkin.substG x st w₁ k s₁) (Hopfkin.substG x st w₂ k s₂) := by
  have h1 : SimS E (Hopfkin.substG x st w₁ k s₁) (Hopfkin.substG x st w₂ k s₁) := by
    clear hw₂ hs
    induction hw with
    | refl => exact .refl
    | tail _ hyz ih => exact ih.tail (Sim.substG hyz (Sim.refl hs₁) k)
  have h2 : SimS E (Hopfkin.substG x st w₂ k s₁) (Hopfkin.substG x st w₂ k s₂) := by
    induction hs with
    | refl => exact .refl
    | tail _ hyz ih => exact ih.tail (Sim.substG (Sim.refl hw₂) hyz k)
  exact h1.trans h2

theorem SimS.pair {E : EffCtx} {a₁ a₂ b₁ b₂ : Tm} (ha : SimS E a₁ a₂) (hb : SimS E b₁ b₂)
    (hb₁ : Complete b₁) (ha₂ : Complete a₂) : SimS E (.pair a₁ b₁) (.pair a₂ b₂) := by
  have h1 : SimS E (.pair a₁ b₁) (.pair a₂ b₁) := by
    clear ha₂ hb
    induction ha with
    | refl => exact .refl
    | tail _ hyz ih => exact ih.tail (.pair hyz (Sim.refl hb₁))
  have h2 : SimS E (.pair a₂ b₁) (.pair a₂ b₂) := by
    induction hb with
    | refl => exact .refl
    | tail _ hyz ih => exact ih.tail (.pair (Sim.refl ha₂) hyz)
  exact h1.trans h2

end Hopfkin
