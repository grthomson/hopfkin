-- Fresh binder ids for fillers, and injectivity of transport on disjoint namespaces.
import Hopfkin.Core.Syntax

namespace Hopfkin

/-- the node ids of the let-box and `rep` binders of a term (the first components of the sites
evaluation can add) -/
def binders : Tm → List Nat
  | .pair a b       => binders a ++ binders b
  | .box t          => binders t
  | .letbox b _ t u => b :: (binders t ++ binders u)
  | .ite _ t u      => binders t ++ binders u
  | .eff _ t        => binders t
  | .rep b _ _ t    => b :: binders t
  | .lam _ t        => binders t
  | .app f a        => binders f ++ binders a
  | .beta _ s a     => binders s ++ binders a
  | .opn t          => binders t
  | _               => []

/-- **Numbering is fresh.** `numberFrom n t` uses ids in `[n, next)`, where `next` is the id it
returns. So a program numbered from `0` and a filler numbered from the program's `next` (or any
later counter) have disjoint binder ids. -/
theorem binders_numberFrom : ∀ (t : Tm) (n : Nat),
    n ≤ (numberFrom n t).2 ∧ ∀ b ∈ binders (numberFrom n t).1, n ≤ b ∧ b < (numberFrom n t).2 := by
  intro t
  induction t with
  | pair a c iha ihc | ite _ a c iha ihc | app a c iha ihc | beta _ a c iha ihc =>
    intro n
    obtain ⟨ha1, ha2⟩ := iha n
    rcases hA : numberFrom n a with ⟨a', n₁⟩
    obtain ⟨hc1, hc2⟩ := ihc n₁
    rcases hC : numberFrom n₁ c with ⟨c', n₂⟩
    rw [hA] at ha1 ha2; rw [hC] at hc1 hc2
    simp only at ha1 ha2 hc1 hc2
    simp only [numberFrom, hA, hC, binders, List.mem_append]
    refine ⟨by omega, ?_⟩
    rintro b (hb | hb)
    · have := ha2 b hb; omega
    · have := hc2 b hb; omega
  | letbox _ _ a c iha ihc =>
    intro n
    obtain ⟨ha1, ha2⟩ := iha (n + 1)
    rcases hA : numberFrom (n + 1) a with ⟨a', n₁⟩
    obtain ⟨hc1, hc2⟩ := ihc n₁
    rcases hC : numberFrom n₁ c with ⟨c', n₂⟩
    rw [hA] at ha1 ha2; rw [hC] at hc1 hc2
    simp only at ha1 ha2 hc1 hc2
    simp only [numberFrom, hA, hC, binders, List.mem_cons, List.mem_append]
    refine ⟨by omega, ?_⟩
    rintro b (rfl | hb | hb)
    · omega
    · have := ha2 b hb; omega
    · have := hc2 b hb; omega
  | rep _ _ _ a ih =>
    intro n
    obtain ⟨h1, h2⟩ := ih (n + 1)
    rcases hA : numberFrom (n + 1) a with ⟨a', n₁⟩
    rw [hA] at h1 h2; simp only at h1 h2
    simp only [numberFrom, hA, binders, List.mem_cons]
    refine ⟨by omega, ?_⟩
    rintro b (rfl | hb)
    · omega
    · have := h2 b hb; omega
  | box a ih | eff _ a ih | lam _ a ih | opn a ih =>
    intro n
    obtain ⟨h1, h2⟩ := ih n
    rcases hA : numberFrom n a with ⟨a', n₁⟩
    rw [hA] at h1 h2; simp only at h1 h2
    simp only [numberFrom, hA, binders]
    exact ⟨h1, h2⟩
  | const _ | var _ | hole _ _ | fam _ _ => intro n; simp [numberFrom, binders]

/-- a program numbered from `0` and a filler numbered from the program's next free id have
disjoint binder ids -/
theorem binders_disjoint_numbered (t d : Tm) :
    ∀ b ∈ binders (number t), ∀ b' ∈ binders (numberFrom (numberFrom 0 t).2 d).1, b ≠ b' := by
  intro b hb b' hb'
  have h1 := ((binders_numberFrom t 0).2 b hb).2
  have h2 := ((binders_numberFrom d _).2 b' hb').1
  omega

/-- **Transport is injective on disjoint namespaces.** If the outer names use only sites whose
binder id satisfies `P`, the inner names only sites whose binder id satisfies `Q`, and no id
satisfies both, then `i ∪ j` determines `i` and `j`. -/
theorem union_inj {P Q : Nat → Prop} (hPQ : ∀ b, P b → ¬ Q b) {i i' j j' : Inst}
    (hi : ∀ s ∈ i, P s.1) (hi' : ∀ s ∈ i', P s.1) (hj : ∀ s ∈ j, Q s.1) (hj' : ∀ s ∈ j', Q s.1)
    (h : i ∪ j = i' ∪ j') : i = i' ∧ j = j' := by
  have side : ∀ {a b c d : Inst}, (∀ s ∈ a, P s.1) → (∀ s ∈ d, Q s.1) → a ∪ b = c ∪ d →
      ∀ s ∈ a, s ∈ c := by
    intro a b c d ha hd hab s hs
    have : s ∈ c ∪ d := hab ▸ Finset.mem_union_left _ hs
    rcases Finset.mem_union.mp this with h1 | h1
    · exact h1
    · exact absurd (hd s h1) (hPQ _ (ha s hs))
  have side' : ∀ {a b c d : Inst}, (∀ s ∈ b, Q s.1) → (∀ s ∈ c, P s.1) → a ∪ b = c ∪ d →
      ∀ s ∈ b, s ∈ d := by
    intro a b c d hb hc hab s hs
    have : s ∈ c ∪ d := hab ▸ Finset.mem_union_right _ hs
    rcases Finset.mem_union.mp this with h1 | h1
    · exact absurd (hb s hs) (hPQ _ (hc s h1))
    · exact h1
  refine ⟨Finset.ext fun s => ⟨side hi hj' h s, side hi' hj h.symm s⟩,
    Finset.ext fun s => ⟨side' hj hi' h s, side' hj' hi h.symm s⟩⟩

end Hopfkin
