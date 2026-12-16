/- P17, §8.1. A change of algebra on the image of a fold, and its action
on the operational states of RecursiveRun. No assumption that every member
of the original result type is produced by a tree. -/
import Hopfkin.Dissect.RecursiveRun

namespace Hopfkin.Dissect.OBif

variable {F : OBif} {A B C : Type} {φ : F.Obj A B → B} {ψ : F.Obj A C → C}

/-- Only results of finite inputs are admitted. -/
def Results (φ : F.Obj A B → B) := {b : B // ∃ v, cata φ v = b}

def resultOf (φ : F.Obj A B → B) (v : F.Mu A) : Results φ :=
  ⟨cata φ v, v, rfl⟩

/-- Restriction of the algebra to its closed set of reachable results. -/
def resultAlg (φ : F.Obj A B → B) : F.Obj A (Results φ) → Results φ
  | ⟨s, e, b⟩ => ⟨φ ⟨s, e, fun i => (b i).val⟩, by
      let c := fun i => Classical.choose (b i).property
      have hc : (fun i => cata φ (c i)) = fun i => (b i).val :=
        funext fun i => Classical.choose_spec (b i).property
      exact ⟨.mk s e c, by rw [cata, hc]⟩⟩

def HomOnResults (φ : F.Obj A B → B) (ψ : F.Obj A C → C)
    (g : Results φ → Results ψ) : Prop :=
  ∀ x, g (resultAlg φ x) = resultAlg ψ (F.bimap id g x)

theorem HomOnResults.commutes {g : Results φ → Results ψ} (hg : HomOnResults φ ψ g)
    (v : F.Mu A) : g (resultOf φ v) = resultOf ψ v := by
  induction v with
  | mk s e c ih =>
    have h := hg ⟨s, e, fun i => resultOf φ (c i)⟩
    have eq : (g ∘ fun i => resultOf φ (c i)) = fun i => resultOf ψ (c i) := funext ih
    rw [bimap, eq] at h
    exact h

/-- The information criterion is equivalent to a unique morphism of the
two result algebras. The chosen representatives are used only for existence. -/
theorem result_hom_iff (φ : F.Obj A B → B) (ψ : F.Obj A C → C) :
    (∀ v w, cata φ v = cata φ w → cata ψ v = cata ψ w) ↔
    ∃! g, HomOnResults φ ψ g := by
  constructor
  · intro agrees
    let rep (b : Results φ) := Classical.choose b.property
    have spec (b : Results φ) : cata φ (rep b) = b.val := Classical.choose_spec b.property
    let g (b : Results φ) := resultOf ψ (rep b)
    refine ⟨g, ?_, ?_⟩
    · rintro ⟨s, e, b⟩
      apply Subtype.ext
      change cata ψ (rep (resultAlg φ ⟨s, e, b⟩)) = cata ψ (.mk s e (rep ∘ b))
      apply agrees
      have he : (fun i => cata φ ((rep ∘ b) i)) = fun i => (b i).val :=
        funext fun i => spec (b i)
      rw [spec, cata, he]
      rfl
    · intro k hk
      funext b
      have eq : resultOf φ (rep b) = b := Subtype.ext (spec b)
      exact (congrArg k eq.symm).trans (hk.commutes (rep b))
  · rintro ⟨g, hg, _⟩ v w he
    have eq : resultOf φ v = resultOf φ w := Subtype.ext he
    have hh := congrArg g eq
    rw [hg.commutes, hg.commutes] at hh
    exact congrArg Subtype.val hh

/-- Migrate saved results, including the arguments of an application
between its start and its finish. Pending inputs remain untouched. -/
def PS.migrate (g : B → C) : PS F A B → PS F A C
  | .pend v => .pend v
  | .done b => .done (g b)
  | .run x => .run (F.bimap id g x)
  | .wait s e k => .wait s e fun i => (k i).migrate g

theorem PS.st_migrate (g : B → C) (x : PS F A B) : (x.migrate g).st = x.st := by
  cases x <;> rfl

private theorem migrate_update (g : B → C) {s : F.Sh} (k : F.Rec s → PS F A B)
    (i : F.Rec s) (x : PS F A B) :
    (fun j => (Function.update k i x j).migrate g) =
      Function.update (fun j => (k j).migrate g) i (x.migrate g) := by
  funext j
  by_cases h : j = i
  · subst j; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

theorem Step.migrate {g : B → C} (hg : ∀ x, g (φ x) = ψ (F.bimap id g x))
    {x y : PS F A B} (st : Step φ x y) : Step ψ (x.migrate g) (y.migrate g) := by
  induction st with
  | leaf s e c h =>
    have eq : (g ∘ fun i => (h.false i).elim : F.Rec s → C) =
        fun i => (h.false i).elim := funext fun i => (h.false i).elim
    rw [PS.migrate, PS.migrate, bimap, eq]
    exact .leaf s e c h
  | enter s e c i x hmin _ ih =>
    rw [PS.migrate, PS.migrate, migrate_update]
    exact .enter s e c i (x.migrate g) hmin ih
  | inner s e k i x hen _ ih =>
    rw [PS.migrate, PS.migrate, migrate_update]
    refine .inner s e _ i _ ?_ ih
    simpa only [PS.st_migrate] using hen
  | apply s e b => exact .apply s e (g ∘ b)
  | finish x =>
    rw [PS.migrate, PS.migrate, hg]
    exact .finish _

/-- The same result map works before and after any finite continuation. -/
theorem migrate_continuation {g : Results φ → Results ψ} (hg : HomOnResults φ ψ g)
    {x y : PS F A (Results φ)}
    (h : Relation.ReflTransGen (Step (resultAlg φ)) x y) :
    Relation.ReflTransGen (Step (resultAlg ψ)) (x.migrate g) (y.migrate g) := by
  induction h with
  | refl => exact .refl
  | tail _ st ih => exact .tail ih (st.migrate hg)

end Hopfkin.Dissect.OBif
