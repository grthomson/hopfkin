-- P17, Δ6, A6b′: the converse of the fold theorem. An interpretation is *resumable* when the fold
-- commutes with splitting for every shape. Given the unit laws on folded values, resumable ⇔ the
-- split laws (unit, leaf, bialgebra, infinitesimal, cocycle) hold on folded values
-- (`resumable_iff_laws`). The unit laws are not implied (`FoldInst.flag_*`). Also: the fold
-- theorem on the par/rule fragment needs only the bialgebra and cocycle laws.
import Hopfkin.Dissect.Fold

namespace Hopfkin.Dissect

universe u

variable {M : Type u} {A : ResAlg M}

/-- terms without `seq` (the par/rule fragment) -/
def NoSeq : SP → Prop
  | .seq _ _ => False
  | .sum p q => NoSeq p ∧ NoSeq q
  | .par p q => NoSeq p ∧ NoSeq q
  | .rule _ p => NoSeq p
  | _ => True

/-- **the fold theorem on the par/rule fragment**: only the bialgebra and cocycle laws are needed -/
theorem fold_split_noSeq (hs : A.seqM A.unit A.unit = A.unit) (hp : A.parM A.unit A.unit = A.unit)
    (hu : SplitUnit A) (hl : SplitLeaf A) (hb : BialgLaw A (Img A)) (hc : CocycleLaw A (Img A)) :
    ∀ (t : SP), NoSeq t → ∀ (s : Shape t) (d p : M), A.split (den A t s) d p ↔ Spl A t s d p
  | .K, _, s, d, p => (hu d p).trans (spl_K s d p).symm
  | .I, _, s, d, p => (hl d p).trans (spl_I s d p).symm
  | .sum p _, h, .inl a, d, q => fold_split_noSeq hs hp hu hl hb hc p h.1 a d q
  | .sum _ q, h, .inr b, d, p => fold_split_noSeq hs hp hu hl hb hc q h.2 b d p
  | .par p q, h, s, d, r => by
    rw [spl_par]
    refine (hb _ _ (img_fold _) (img_fold _) d r).trans ?_
    exact par_congr (fold_split_noSeq hs hp hu hl hb hc p h.1 s.1)
      (fold_split_noSeq hs hp hu hl hb hc q h.2 s.2)
  | .rule r p, h, s, d, q => by
    rw [spl_rule (fold_false hs hp)]
    refine (hc r _ (img_fold _) d q).trans ?_
    exact rule_congr (fold_split_noSeq hs hp hu hl hb hc p h s)

/-! ### Every term is a shape, so every folded value is a denotation -/

def SPTerm.toSP : SPTerm → SP
  | .nil => .K
  | .leaf => .I
  | .seq a b => .seq a.toSP b.toSP
  | .par a b => .par a.toSP b.toSP
  | .rule r a => .rule r a.toSP

def SPTerm.toShape : (u : SPTerm) → Shape u.toSP
  | .nil => ()
  | .leaf => ()
  | .seq a b => (a.toShape, b.toShape)
  | .par a b => (a.toShape, b.toShape)
  | .rule _ a => a.toShape

theorem embed_toSP : ∀ u : SPTerm, embed u.toSP u.toShape = u
  | .nil => rfl
  | .leaf => rfl
  | .seq a b => by
    show SPTerm.seq (embed a.toSP a.toShape) (embed b.toSP b.toShape) = _
    rw [embed_toSP a, embed_toSP b]
  | .par a b => by
    show SPTerm.par (embed a.toSP a.toShape) (embed b.toSP b.toShape) = _
    rw [embed_toSP a, embed_toSP b]
  | .rule r a => by
    show SPTerm.rule r (embed a.toSP a.toShape) = _
    rw [embed_toSP a]

theorem img_den {m : M} (h : Img A m) : ∃ t s, m = den A t s := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u.toSP, u.toShape, by show _ = (embed u.toSP u.toShape).fold A; rw [embed_toSP]⟩

/-! ### The converse -/

variable (A) in
/-- the fold commutes with splitting for every shape -/
def Resumable : Prop := ∀ t s d p, A.split (den A t s) d p ↔ Spl A t s d p

/-- **A6b′.** If the fold commutes with splitting, the split laws hold on folded values (given
the unit laws there) -/
theorem laws_of_resumable (hR : Resumable A) (hU : UnitLaws A (Img A)) : Laws A (Img A) where
  units := hU
  split_unit d p := (hR .K () d p).trans (spl_K () d p)
  split_leaf d p := (hR .I () d p).trans (spl_I () d p)
  bialg x y hx hy d r := by
    obtain ⟨t, s, rfl⟩ := img_den hx
    obtain ⟨t', s', rfl⟩ := img_den hy
    exact (hR (.par t t') (s, s') d r).trans ((spl_par t t' (s, s') d r).trans
      (par_congr (fun a b => (hR t s a b).symm) (fun a b => (hR t' s' a b).symm)))
  inf x y hx hy d r := by
    obtain ⟨t, s, rfl⟩ := img_den hx
    obtain ⟨t', s', rfl⟩ := img_den hy
    exact (hR (.seq t t') (s, s') d r).trans ((spl_seq hU t t' (s, s') d r).trans
      (seq_congr (fun a b => (hR t s a b).symm) (fun a b => (hR t' s' a b).symm)))
  cocycle r x hx d q := by
    obtain ⟨t, s, rfl⟩ := img_den hx
    exact (hR (.rule r t) s d q).trans ((spl_rule hU.fold_false r t s d q).trans
      (rule_congr fun a b => (hR t s a b).symm))

/-- **resumable ⇔ laws on folded terms** (with the unit laws there) -/
theorem resumable_iff_laws (hU : UnitLaws A (Img A)) : Resumable A ↔ Laws A (Img A) :=
  ⟨fun h => laws_of_resumable h hU, fold_split⟩

end Hopfkin.Dissect
