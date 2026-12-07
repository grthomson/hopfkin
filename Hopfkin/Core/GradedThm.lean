-- Graded T0: grade soundness. The typing grade of a hole is preserved by evaluation (bounds
-- it with conditionals), agrees with Thm 1's static count on known callees, and counts the
-- runtime instances of first-order results, including through unknown callees.
import Hopfkin.Core.GradedSubst
import Hopfkin.Core.SymbolicThm

namespace Hopfkin

variable {Δ : Nat → GTy} {u : Nat}

/-- **Graded preservation.** Evaluation preserves graded types; the hole grade never grows, and
without conditionals it is preserved exactly. -/
theorem graded_result (E : EffCtx) : ∀ (n : Nat) {t r : Tm} {l : List Nat} {A : GTy} {γ : Use}
    {c : Nat}, GHasType Δ u GCtx.empty t A γ c → eval E n t = some (r, l) →
      ∃ γ' c', GHasType Δ u GCtx.empty r A γ' c' ∧ c' ≤ c ∧ (NoIte t → NoIte r ∧ c' = c)
  | 0, _, _, _, _, _, _, _, h => by simp [eval, evalG] at h
  | n + 1, t, r, l, A, γ, c, ht, h => by
    cases ht with
    | const => simp only [eval, evalG] at h; cases h; exact ⟨_, _, .const, le_rfl, fun hn => ⟨hn, rfl⟩⟩
    | var hx => simp [GCtx.empty] at hx
    | box ht₀ =>
      simp only [eval, evalG] at h; cases h; exact ⟨_, _, .box ht₀, le_rfl, fun hn => ⟨hn, rfl⟩⟩
    | lam ht₀ hr =>
      simp only [eval, evalG] at h; cases h; exact ⟨_, _, .lam ht₀ hr, le_rfl, fun hn => ⟨hn, rfl⟩⟩
    | hole => simp only [eval, evalG] at h; cases h; exact ⟨_, _, .hole, le_rfl, fun hn => ⟨hn, rfl⟩⟩
    | fam => simp only [eval, evalG] at h; cases h; exact ⟨_, _, .fam, le_rfl, fun hn => ⟨hn, rfl⟩⟩
    | pair ha hb =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la hra =>
        split at h
        · cases h
        · next rb lb hrb =>
          obtain ⟨_, _, ha', lea, exa⟩ := graded_result E n ha hra
          split at h
          · cases h
            obtain ⟨_, _, hb', leb, exb⟩ := graded_result E n hb hrb
            exact ⟨_, _, .pair ha' hb', Nat.add_le_add lea leb,
              fun hn => ⟨⟨(exa hn.1).1, (exb hn.2).1⟩, by rw [(exa hn.1).2, (exb hn.2).2]⟩⟩
          · cases h
            exact ⟨_, _, .pair ha' hb, Nat.add_le_add_right lea _,
              fun hn => ⟨⟨(exa hn.1).1, hn.2⟩, by rw [(exa hn.1).2]⟩⟩
    | @letbox _ b x t₀ s q A₀ B₀ γt γs ct cs ht₀ hs hq =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ hr =>
        obtain ⟨_, c1, hr', le1, ex1⟩ := graded_result E n ht₀ hr
        have hm := Nat.mul_le_mul_left q le1
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l₂ hv =>
            cases h
            cases hr' with
            | box hw =>
              obtain ⟨_, c2, hv', le2, ex2⟩ := graded_result E n
                (GHasType.substG (x := x) (st := bsite b) hw hs GCtx.empty 0 rfl) hv
              rw [hq] at le2 ex2
              refine ⟨_, _, hv', by omega, fun hn => ?_⟩
              have ⟨e1n, e1⟩ := ex1 hn.1
              have ⟨e2n, e2⟩ := ex2 (noIte_subst (w := w) e1n 0 hn.2)
              exact ⟨e2n, by rw [e2, e1]; ring⟩
          · cases h
        · split at h
          · split at h
            · split at h
              · next v l₂ hv =>
                cases h
                obtain ⟨_, c2, hv', le2, ex2⟩ := graded_result E n
                  (GHasType.substG (x := x) (st := bsite b) (.opn hr') hs GCtx.empty 0 rfl) hv
                rw [hq] at le2 ex2
                refine ⟨_, _, hv', by omega, fun hn => ?_⟩
                have ⟨e1n, e1⟩ := ex1 hn.1
                have ⟨e2n, e2⟩ := ex2 (noIte_subst (w := .opn r') e1n 0 hn.2)
                exact ⟨e2n, by rw [e2, e1]; ring⟩
              · cases h
            · cases h
              exact ⟨_, _, .letbox hr' hs hq, by omega,
                fun hn => ⟨⟨(ex1 hn.1).1, hn.2⟩, by rw [(ex1 hn.1).2]⟩⟩
          · cases h
    | @app _ f a r A₀ B₀ γf γa cf ca hf ha =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next rf lf hrf =>
        obtain ⟨_, cf1, hf', lef, exf⟩ := graded_result E n hf hrf
        split at h
        · cases h
        · next ra la hra =>
          obtain ⟨_, ca1, ha', lea, exa⟩ := graded_result E n ha hra
          have hm := Nat.mul_le_mul_left r lea
          split at h
          · split at h
            · next x s hx =>
              rw [unlam_eq_some] at hx; subst hx
              split at h
              · split at h
                · cases h
                · next v lb hv =>
                  cases h
                  cases hf' with
                  | lam hs' hr =>
                    obtain ⟨_, c2, hv', le2, ex2⟩ := graded_result E n
                      (GHasType.substG (x := x) (st := lsite) ha' hs' GCtx.empty 0 rfl) hv
                    rw [hr] at le2 ex2
                    refine ⟨_, _, hv', by omega, fun hn => ?_⟩
                    have ⟨e1n, e1⟩ := exf hn.1
                    have ⟨ean, ea⟩ := exa hn.2
                    have ⟨e2n, e2⟩ := ex2 (noIte_subst (w := ra) ean 0 e1n)
                    exact ⟨e2n, by rw [e2, e1, ea]⟩
              · cases h
                exact ⟨_, _, .app hf' ha', by omega, fun hn =>
                  ⟨⟨(exf hn.1).1, (exa hn.2).1⟩, by rw [(exf hn.1).2, (exa hn.2).2]⟩⟩
            · split at h
              · cases h
                exact ⟨_, _, .app hf' ha', by omega, fun hn =>
                  ⟨⟨(exf hn.1).1, (exa hn.2).1⟩, by rw [(exf hn.1).2, (exa hn.2).2]⟩⟩
              · cases h
          · cases h
            exact ⟨_, _, .app hf' ha, by omega,
              fun hn => ⟨⟨(exf hn.1).1, hn.2⟩, by rw [(exf hn.1).2]⟩⟩
    | @beta _ x s a r A₀ B₀ γa γs ca cs ha hs hr =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next ra la hra =>
        obtain ⟨_, ca1, ha', lea, exa⟩ := graded_result E n ha hra
        have hm := Nat.mul_le_mul_left r lea
        split at h
        · split at h
          · cases h
          · next v lb hv =>
            cases h
            obtain ⟨_, c2, hv', le2, ex2⟩ := graded_result E n
              (GHasType.substG (x := x) (st := lsite) ha' hs GCtx.empty 0 rfl) hv
            rw [hr] at le2 ex2
            refine ⟨_, _, hv', by omega, fun hn => ?_⟩
            have ⟨ean, ea⟩ := exa hn.2
            have ⟨e2n, e2⟩ := ex2 (noIte_subst (w := ra) ean 0 hn.1)
            exact ⟨e2n, by rw [e2, ea]; ring⟩
        · cases h
          exact ⟨_, _, .beta ha' hs hr, by omega,
            fun hn => ⟨⟨hn.1, (exa hn.2).1⟩, by rw [(exa hn.2).2]⟩⟩
    | opn ht₀ =>
      simp only [eval, evalG] at h
      split at h
      · cases h
      · next r' l₁ hr =>
        obtain ⟨_, c1, hr', le1, ex1⟩ := graded_result E n ht₀ hr
        split at h
        · next w hw =>
          rw [unbox_eq_some] at hw; subst hw
          split at h
          · next v l' hv =>
            cases h
            cases hr' with
            | box hw =>
              obtain ⟨_, c2, hv', le2, ex2⟩ := graded_result E n hw hv
              refine ⟨_, _, hv', by omega, fun hn => ?_⟩
              have ⟨e1n, e1⟩ := ex1 hn
              have ⟨e2n, e2⟩ := ex2 e1n
              exact ⟨e2n, by omega⟩
          · cases h
        · split at h
          · cases h; exact ⟨_, _, .opn hr', le1, fun hn => ex1 hn⟩
          · cases h
    | @ite _ c₀ t₀ s₀ _ γt γs ct cs ht₀ hs₀ =>
      simp only [eval, evalG] at h
      cases c₀
      · obtain ⟨_, _, h', le', _⟩ := graded_result E n hs₀ (by simpa using h)
        exact ⟨_, _, h', by omega, fun hn => absurd hn id⟩
      · obtain ⟨_, _, h', le', _⟩ := graded_result E n ht₀ (by simpa using h)
        exact ⟨_, _, h', by omega, fun hn => absurd hn id⟩
    | eff ht₀ =>
      simp only [eval, evalG] at h
      split at h
      · next v l' hv =>
        cases h
        obtain ⟨_, _, h', le', ex'⟩ := graded_result E n ht₀ hv
        exact ⟨_, _, h', le', fun hn => ex' hn⟩
      · cases h
    | rep ht₀ =>
      simp only [eval, evalG] at h
      obtain ⟨_, _, h', le', ex'⟩ := graded_result E n ht₀.copies h
      exact ⟨_, _, h', le', fun hn => ex' (tuple_all (fun _ _ => Iff.rfl) trivial (noIte_copies hn))⟩

/-- **Grades are Thm 1's counts on known callees.** For callee-known code the hole grade is the
size of the static instance set and the usage of each variable is its syntactic `grade`. -/
theorem GHasType.static {Γ : GCtx} {t : Tm} {A : GTy} {γ : Use} {c : Nat}
    (h : GHasType Δ u Γ t A γ c) : Known t → c = (staticInst u t).length ∧ ∀ y, γ y = grade y t := by
  induction h with
  | const => intro _; exact ⟨rfl, fun _ => rfl⟩
  | var _ => intro _; exact ⟨rfl, fun y => by simp [Use.one, grade, eq_comm]⟩
  | pair _ _ iha ihb =>
    intro hk
    obtain ⟨ca, ga⟩ := iha hk.1; obtain ⟨cb, gb⟩ := ihb hk.2
    exact ⟨by simp [staticInst, ca, cb], fun y => by simp [grade, ga, gb]⟩
  | box _ ih => intro hk; exact ih hk
  | @letbox Γ₀ b x t s q A₀ B₀ γt γs ct cs _ _ hq iht ihs =>
    intro hk
    obtain ⟨c1, g1⟩ := iht hk.1; obtain ⟨c2, g2⟩ := ihs hk.2
    rw [g2] at hq; subst hq
    refine ⟨by simp [staticInst, length_cross, chains_length, c1, c2, Nat.mul_comm], fun y => ?_⟩
    by_cases hyx : y = x
    · subst hyx; simp [grade, g1, Nat.mul_comm]
    · simp [grade, g1, Use.del_ne _ hyx, g2, hyx, Nat.mul_comm]
  | ite _ _ iht ihs =>
    intro hk
    obtain ⟨c1, g1⟩ := iht hk.1; obtain ⟨c2, g2⟩ := ihs hk.2
    exact ⟨by simp [staticInst, c1, c2], fun y => by simp [grade, g1, g2]⟩
  | @hole _ w _ => intro _; exact ⟨by by_cases hw : w = u <;> simp [staticInst, hw], fun _ => rfl⟩
  | fam => intro _; exact ⟨rfl, fun _ => rfl⟩
  | eff _ ih => intro hk; exact ih hk
  | @rep Γ₀ b k x t A₀ γ₀ c₀ _ ih =>
    intro hk
    obtain ⟨c1, g1⟩ := ih hk
    refine ⟨by simp [staticInst, length_cross, iters, c1, Nat.mul_comm], fun y => ?_⟩
    by_cases hyx : y = x
    · subst hyx; simp [grade]
    · simp [grade, Use.del_ne _ hyx, g1, hyx]
  | @lam Γ₀ x t r A₀ B₀ γ₀ c₀ _ _ ih =>
    intro hk
    obtain ⟨c1, g1⟩ := ih hk
    refine ⟨by simp [staticInst, c1], fun y => ?_⟩
    by_cases hyx : y = x
    · subst hyx; simp [grade]
    · simp [grade, Use.del_ne _ hyx, g1, hyx]
  | app _ _ _ _ => intro hk; exact hk.elim
  | @beta Γ₀ x s a r A₀ B₀ γa γs ca cs _ _ hr iha ihs =>
    intro hk
    obtain ⟨c1, g1⟩ := iha hk.2; obtain ⟨c2, g2⟩ := ihs hk.1
    rw [g2] at hr; subst hr
    refine ⟨by simp [staticInst, length_cross, chains_length, c1, c2, Nat.mul_comm], fun y => ?_⟩
    by_cases hyx : y = x
    · subst hyx; simp [grade, g1, Nat.mul_comm]
    · simp [grade, g1, Use.del_ne _ hyx, g2, hyx, Nat.mul_comm]
  | opn _ ih => intro hk; exact ih hk

/-- on completed first-order data the hole grade is the number of instances -/
theorem GHasType.flat {Γ : GCtx} {r : Tm} {A : GTy} {γ : Use} {c : Nat}
    (h : GHasType Δ u Γ r A γ c) : Flat r → c = (instances u r).length := by
  induction h with
  | const => intro _; rfl
  | pair _ _ iha ihb => intro hf; simp [instances, iha hf.1, ihb hf.2]
  | @hole _ w _ => intro _; by_cases hw : w = u <;> simp [instances, hw]
  | fam => intro _; rfl
  | _ => intro hf; exact hf.elim

/-- **Grade soundness.** For a closed graded-typed program — unknown callees allowed — whose
result is first-order, the number of runtime instances of `?u` is bounded by the typing grade,
and equals it without conditionals. -/
theorem grade_sound (E : EffCtx) (n : Nat) {t r : Tm} {l : List Nat} {A : GTy} {γ : Use}
    {c : Nat} (ht : GHasType Δ u GCtx.empty t A γ c) (h : eval E n t = some (r, l))
    (hf : Flat r) : (instances u r).length ≤ c ∧ (NoIte t → (instances u r).length = c) := by
  obtain ⟨_, c', hr, le, ex⟩ := graded_result E n ht h
  rw [← hr.flat hf]
  exact ⟨le, fun hn => (ex hn).2⟩

/-- `?u` boxed and passed to an unknown callee `λx. letbox y = x in (y, y)` -/
def unknownDup : Tm := .app (.lam 5 dupBody) (.box (.hole 0 ∅))

/-- **Counts from types (N7).** Through an unknown callee the static set undercounts (1), while
the typing grade, read off the callee's type `□₂ base →₂ base × base`, is the runtime count (2). -/
theorem counts_from_types :
    GHasType (fun _ => .base) 0 GCtx.empty unknownDup (.prod .base .base) Use.zero 2 ∧
    (staticInst 0 unknownDup).length = 1 ∧
    (eval E₀ 40 unknownDup).map (fun p => (instances 0 p.1).length) = some 2 := by
  refine ⟨?_, by decide, by decide⟩
  have hbody : GHasType (fun _ => .base) 0 (GCtx.empty.upd 5 (.box 2 .base)) dupBody
      (.prod .base .base) (Use.one 5 |>.smul 2 |>.add ((Use.add (Use.one 6) (Use.one 6)).del 6))
      (2 * 0 + (0 + 0)) :=
    .letbox (.var rfl) (.pair (.var rfl) (.var rfl)) rfl
  exact (GHasType.app (.lam hbody rfl) (.box .hole)).cast (by use_eq) (by decide)

end Hopfkin
