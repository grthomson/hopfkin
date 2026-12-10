-- N12: copies are not distinctly named without affine λ (contraction only at boxes and rep).
import Hopfkin.Core.Instances

namespace Hopfkin

/-- **Affine λ.** Every λ- or β-bound variable occurs at most once in its body. Contraction is
then possible only at let-box (□) and `rep`, which tag copies with sites. -/
def affine : Tm → Bool
  | .lam x t        => decide (occ x t ≤ 1) && affine t
  | .beta x s a     => decide (occ x s ≤ 1) && affine s && affine a
  | .pair a b       => affine a && affine b
  | .box t          => affine t
  | .letbox _ _ t u => affine t && affine u
  | .ite _ t u      => affine t && affine u
  | .eff _ t        => affine t
  | .rep _ _ _ t    => affine t
  | .app f a        => affine f && affine a
  | .opn t          => affine t
  | _               => true

/-- the N12 witness: `(λg. (λx. (g x, g x)) (box ?u)) (λy. letbox z = y in z)`. It is simply
typed (hand-checked; no typing derivation in Lean); `x` is used twice, so β copies `box ?u`
without a site. -/
def n12 : Tm := number (.beta 0 (.beta 1 (.pair (.app (.var 0) (.var 1)) (.app (.var 0) (.var 1)))
  (.box (.hole 0 ∅))) (.lam 2 (.letbox 0 3 (.var 2) (.var 3))))

/-- an effectful hole `?u` (= 0) -/
def n12Ctx : EffCtx := ⟨fun u => if u = 0 then [5] else [], fun _ _ => true⟩

/-- **N12. Without affine λ, live copies share a name.** A non-linear λ duplicates a hole with no
site (β and application substitute with `lsite`), so two first-order runtime copies of `?u` get
the same instance name. The witness is not affine. -/
theorem N12_nonaffine_shared_names :
    (eval n12Ctx 60 n12).map (fun r => instances 0 r.1) = some [{(0, 0)}, {(0, 0)}] ∧
      affine n12 = false := by
  decide

end Hopfkin
