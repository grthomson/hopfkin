-- Pure holes: the simulation relating filler code to its value (one step), and its algebra.
import Hopfkin.Core.Equivariance
import Hopfkin.Core.ResumeLemmas

namespace Hopfkin

/-- **One step of the pure-hole simulation.** `Sim E t₁ t₂`: `t₁` is `t₂` with some closed,
complete code that evaluates silently replaced by what it evaluates to, on the right. Two
generating rules, both forced by N9/N9b:
* `evalTo`: closed code `e` that evaluates silently to a value `v` is related to `v`;
* `opnBox`: `opn e` is related to `w` when `e` evaluates silently to `box w`.
Otherwise the relation is a congruence. No hole or placeholder is related to anything: the
relation is used on filled (complete) programs. There is no transitivity rule; chains are taken
at the level of the theorems (`SimS`), where fuel no longer matters. -/
inductive Sim (E : EffCtx) : Tm → Tm → Prop
  | const (k : Nat) : Sim E (.const k) (.const k)
  | var (x : Nat) : Sim E (.var x) (.var x)
  | pair {a₁ a₂ b₁ b₂ : Tm} : Sim E a₁ a₂ → Sim E b₁ b₂ → Sim E (.pair a₁ b₁) (.pair a₂ b₂)
  | box {a b : Tm} : Sim E a b → Sim E (.box a) (.box b)
  | letbox {c x : Nat} {t₁ t₂ u₁ u₂ : Tm} : Sim E t₁ t₂ → Sim E u₁ u₂ →
      Sim E (.letbox c x t₁ u₁) (.letbox c x t₂ u₂)
  | ite {c : Bool} {t₁ t₂ u₁ u₂ : Tm} : Sim E t₁ t₂ → Sim E u₁ u₂ →
      Sim E (.ite c t₁ u₁) (.ite c t₂ u₂)
  | eff {k : Nat} {t₁ t₂ : Tm} : Sim E t₁ t₂ → Sim E (.eff k t₁) (.eff k t₂)
  | rep {c k x : Nat} {t₁ t₂ : Tm} : Sim E t₁ t₂ → Sim E (.rep c k x t₁) (.rep c k x t₂)
  | lam {x : Nat} {t₁ t₂ : Tm} : Sim E t₁ t₂ → Sim E (.lam x t₁) (.lam x t₂)
  | app {f₁ f₂ a₁ a₂ : Tm} : Sim E f₁ f₂ → Sim E a₁ a₂ → Sim E (.app f₁ a₁) (.app f₂ a₂)
  | beta {x : Nat} {s₁ s₂ a₁ a₂ : Tm} : Sim E s₁ s₂ → Sim E a₁ a₂ →
      Sim E (.beta x s₁ a₁) (.beta x s₂ a₂)
  | opn {t₁ t₂ : Tm} : Sim E t₁ t₂ → Sim E (.opn t₁) (.opn t₂)
  | evalTo {e v : Tm} : Closed e → Complete e → Closed v → Complete v → Done v →
      (∃ n, eval E n e = some (v, [])) → Sim E e v
  | opnBox {e w : Tm} : Closed e → Complete e → Closed w → Complete w →
      (∃ n, eval E n e = some (.box w, [])) → Sim E (.opn e) w

/-- head-related completed values: same head, components related by one step -/
def HS (E : EffCtx) : Tm → Tm → Prop
  | .const k, .const k' => k = k'
  | .pair a₁ b₁, .pair a₂ b₂ => Sim E a₁ a₂ ∧ Sim E b₁ b₂
  | .box a, .box b => Sim E a b
  | .lam x a, .lam y b => x = y ∧ Sim E a b
  | _, _ => False

/-- the simulation up to chains -/
abbrev SimS (E : EffCtx) : Tm → Tm → Prop := Relation.ReflTransGen (Sim E)

namespace Sim

variable {E : EffCtx}

theorem complete {a b : Tm} (h : Sim E a b) : Complete a ∧ Complete b := by
  induction h <;> simp_all [Complete]

theorem occ_eq {a b : Tm} (h : Sim E a b) : ∀ y, occ y a = occ y b := by
  induction h with
  | evalTo he _ hv => intro y; rw [he y, hv y]
  | opnBox he _ hw => intro y; simp only [occ]; rw [he y, hw y]
  | _ => intro y; simp_all [occ]

theorem refl {t : Tm} (h : Complete t) : Sim E t t := by
  induction t with
  | const k => exact .const k
  | var x => exact .var x
  | pair a b iha ihb => exact .pair (iha h.1) (ihb h.2)
  | box a ih => exact .box (ih h)
  | letbox c x a b iha ihb => exact .letbox (iha h.1) (ihb h.2)
  | ite c a b iha ihb => exact .ite (iha h.1) (ihb h.2)
  | hole => exact h.elim
  | fam => exact h.elim
  | eff k a ih => exact .eff (ih h)
  | rep c k x a ih => exact .rep (ih h)
  | lam x a ih => exact .lam (ih h)
  | app a b iha ihb => exact .app (iha h.1) (ihb h.2)
  | beta x a b iha ihb => exact .beta (iha h.1) (ihb h.2)
  | opn a ih => exact .opn (ih h)

theorem done_tag {v : Tm} (h : Done v) (p : Site) : Done (tag p v) := by
  induction v <;> simp_all [Done, tag]

theorem closed_tag {t : Tm} (h : Closed t) (p : Site) : Closed (tag p t) := fun y => by
  rw [occ_tag]; exact h y

theorem tag {a b : Tm} (h : Sim E a b) (p : Site) : Sim E (Hopfkin.tag p a) (Hopfkin.tag p b) := by
  induction h with
  | const k => exact .const k
  | var x => exact .var x
  | pair _ _ iha ihb => exact .pair iha ihb
  | box _ ih => exact .box ih
  | letbox _ _ iht ihu => exact .letbox iht ihu
  | ite _ _ iht ihu => exact .ite iht ihu
  | eff _ ih => exact .eff ih
  | rep _ ih => exact .rep ih
  | lam _ ih => exact .lam ih
  | app _ _ ihf iha => exact .app ihf iha
  | beta _ _ ihs iha => exact .beta ihs iha
  | opn _ ih => exact .opn ih
  | evalTo he hce hv hcv hd hev =>
    obtain ⟨n, hn⟩ := hev
    exact .evalTo (closed_tag he p) (complete_tag hce p) (closed_tag hv p) (complete_tag hcv p)
      (done_tag hd p) ⟨n, eval_tag E p n hn⟩
  | opnBox he hce hw hcw hev =>
    obtain ⟨n, hn⟩ := hev
    exact .opnBox (closed_tag he p) (complete_tag hce p) (closed_tag hw p) (complete_tag hcw p)
      ⟨n, by simpa [Hopfkin.tag] using eval_tag E p n hn⟩

theorem tagC (c : List Site) : ∀ {a b : Tm}, Sim E a b → Sim E (Hopfkin.tagC c a) (Hopfkin.tagC c b) := by
  induction c with
  | nil => intro a b h; exact h
  | cons p c ih => intro a b h; exact ih (h.tag p)

/-- **Substitution.** Related closed code substituted into related terms gives related terms. -/
theorem substG {x : Nat} {st : Nat → List Site} {w₁ w₂ : Tm} (hw : Sim E w₁ w₂) :
    ∀ {s₁ s₂ : Tm}, Sim E s₁ s₂ → ∀ k,
      Sim E (Hopfkin.substG x st w₁ k s₁) (Hopfkin.substG x st w₂ k s₂) := by
  intro s₁ s₂ h
  induction h with
  | const k => intro _; exact .const k
  | var y =>
    intro k
    by_cases hxy : x = y
    · simp only [Hopfkin.substG, hxy, ↓reduceIte]; exact hw.tagC _
    · simp only [Hopfkin.substG, hxy, ↓reduceIte]; exact .var y
  | pair ha _ iha ihb =>
    intro k; simp only [Hopfkin.substG]; rw [ha.occ_eq x]; exact .pair (iha k) (ihb _)
  | box _ ih => intro k; exact .box (ih k)
  | @letbox c y t₁ t₂ u₁ u₂ ht hu iht ihu =>
    intro k
    simp only [Hopfkin.substG]; rw [ht.occ_eq x]
    by_cases hxy : x = y
    · simp only [if_pos hxy]; exact .letbox (iht k) hu
    · simp only [if_neg hxy]; exact .letbox (iht k) (ihu _)
  | ite ht _ iht ihu =>
    intro k; simp only [Hopfkin.substG]; rw [ht.occ_eq x]; exact .ite (iht k) (ihu _)
  | eff _ ih => intro k; exact .eff (ih k)
  | @rep c n y t₁ t₂ ht ih =>
    intro k
    by_cases hxy : x = y
    · simp only [Hopfkin.substG, if_pos hxy]; exact .rep ht
    · simp only [Hopfkin.substG, if_neg hxy]; exact .rep (ih k)
  | @lam y t₁ t₂ ht ih =>
    intro k
    by_cases hxy : x = y
    · simp only [Hopfkin.substG, if_pos hxy]; exact .lam ht
    · simp only [Hopfkin.substG, if_neg hxy]; exact .lam (ih k)
  | app hf _ ihf iha =>
    intro k; simp only [Hopfkin.substG]; rw [hf.occ_eq x]; exact .app (ihf k) (iha _)
  | @beta y s₁ s₂ a₁ a₂ hs ha ihs iha =>
    intro k
    by_cases hxy : x = y
    · simp only [Hopfkin.substG, if_pos hxy]; exact .beta hs (iha _)
    · simp only [Hopfkin.substG, if_neg hxy]; rw [hs.occ_eq x]; exact .beta (ihs k) (iha _)
  | opn _ ih => intro k; exact .opn (ih k)
  | evalTo he hce hv hcv hd hev =>
    intro k
    rw [substG_occ_zero k (he x), substG_occ_zero k (hv x)]
    exact .evalTo he hce hv hcv hd hev
  | opnBox he hce hw' hcw hev =>
    intro k
    show Sim E (.opn (Hopfkin.substG x st w₁ k _)) _
    rw [substG_occ_zero k (he x), substG_occ_zero k (hw' x)]
    exact .opnBox he hce hw' hcw hev

theorem tuple : ∀ {ts₁ ts₂ : List Tm}, List.Forall₂ (Sim E) ts₁ ts₂ →
    Sim E (Hopfkin.tuple ts₁) (Hopfkin.tuple ts₂)
  | [], [], .nil => .const 0
  | _ :: _, _ :: _, .cons h hs => .pair h (tuple hs)

theorem copies {b k x : Nat} {t₁ t₂ : Tm} (h : Sim E t₁ t₂) :
    Sim E (Hopfkin.tuple (repCopies b k x t₁)) (Hopfkin.tuple (repCopies b k x t₂)) := by
  apply tuple
  simp only [repCopies]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply List.forall₂_same.mpr
  intro i _
  exact (substG (.const i) h 0).tag _

end Sim

namespace HS

variable {E : EffCtx}

theorem sim {r₁ r₂ : Tm} (h : HS E r₁ r₂) : Sim E r₁ r₂ := by
  cases r₁ <;> cases r₂ <;> simp only [HS] at h
  · subst h; exact .const _
  · exact .pair h.1 h.2
  · exact .box h
  · obtain ⟨rfl, h⟩ := h; exact .lam h

theorem refl {v : Tm} (hd : Done v) (hc : Complete v) : HS E v v := by
  cases v <;> simp_all [HS, Done, Complete, Sim.refl]

end HS

end Hopfkin
