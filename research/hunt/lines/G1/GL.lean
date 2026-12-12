-- G1 scratch: the block gluing lemma (GL). For any labellings g : α → Prog, h : β → Prog of two
-- nonempty blocks, every cross pair is allowed iff the pair of block classes is allowed.
import Hopfkin.Dissect.Classifier

namespace Hopfkin.Dissect.G1

theorem gl {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (g : α → Prog) (h : β → Prog) :
    (∀ a b, ok3 (g a) (h b) = true) ↔ ok3 (cls g) (cls h) = true := by
  by_cases hg : ∀ a, g a = .done
  · have : cls g = .done := (cls_eq_done g).2 hg
    simp [this, ok3, hg]
  · have hcg : cls g ≠ .done := fun e => hg ((cls_eq_done g).1 e)
    push_neg at hg
    obtain ⟨a₀, ha₀⟩ := hg
    -- lhs ⇔ every position of h pending ⇔ cls h = pending
    have hl : (∀ a b, ok3 (g a) (h b) = true) ↔ ∀ b, h b = .pending := by
      constructor
      · intro H b
        have := H a₀ b
        cases e : g a₀ <;> cases f : h b <;> simp_all [ok3]
      · intro H a b; rw [H b]; cases g a <;> rfl
    have hr : ok3 (cls g) (cls h) = true ↔ cls h = .pending := by
      cases e : cls g <;> cases f : cls h <;> simp_all [ok3]
    rw [hl, hr]
    constructor
    · intro H; unfold cls
      obtain ⟨b₀⟩ := ‹Nonempty β›
      rw [if_neg (fun h' => by have := h' b₀; rw [H b₀] at this; cases this), if_pos H]
    · intro H b
      by_contra hb
      exact (cls_ne_pending h).2 ⟨b, hb⟩ H

end Hopfkin.Dissect.G1
