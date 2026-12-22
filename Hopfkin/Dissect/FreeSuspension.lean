import Hopfkin.Dissect.RecursiveResume

namespace Hopfkin.Dissect.OBif
variable {F : OBif} {A B C D : Type}

/-- The free terms for the one-layer functor F.Obj A. -/
inductive Term (F : OBif) (A B : Type) where
  | var (b : B)
  | node (s : F.Sh) (e : F.El s → A) (k : F.Rec s → Term F A B)

def Term.bind (g : B → Term F A C) : Term F A B → Term F A C
  | .var b => g b
  | .node s e k => .node s e fun i => (k i).bind g

theorem Term.bind_var (t : Term F A B) : t.bind Term.var = t := by
  induction t with
  | var => rfl
  | node s e k ih => simp [bind, ih]

theorem Term.var_bind (b : B) (g : B → Term F A C) : (Term.var b).bind g = g b := rfl

theorem Term.bind_assoc (t : Term F A B) (g : B → Term F A C) (f : C → Term F A D) :
    (t.bind g).bind f = t.bind (fun b => (g b).bind f) := by
  induction t with
  | var => rfl
  | node s e k ih => simp [bind, ih]

/-- An application may be waiting for children even when none is running. -/
def PS.quiet : PS F A B → Prop
  | .pend _ | .done _ => True
  | .run _ => False
  | .wait _ _ k => ∀ i, (k i).quiet

def PS.tree : (x : PS F A B) → x.st = .pending → F.Mu A
  | .pend v, _ => v
  | .done _, h | .wait _ _ _, h | .run _, h => by cases h

/-- A node whose children are all fresh is itself fresh. -/
def pack (s : F.Sh) (e : F.El s → A) (k : F.Rec s → PS F A B) : PS F A B :=
  if h : ∀ i, (k i).st = .pending then .pend (.mk s e fun i => (k i).tree (h i))
  else .wait s e k

theorem pack_pend (s : F.Sh) (e : F.El s → A) (c : F.Rec s → F.Mu A) :
    pack s e (fun i => PS.pend (c i) : F.Rec s → PS F A B) = .pend (.mk s e c) := by
  have h : ∀ i, (PS.pend (c i) : PS F A B).st = .pending := fun _ => rfl
  rw [pack, dif_pos h]
  rfl

theorem pack_wait {s : F.Sh} {e : F.El s → A} {k : F.Rec s → PS F A B}
    (h : ∃ i, (k i).st ≠ .pending) : pack s e k = .wait s e k := by
  rw [pack, dif_neg (not_forall.mpr h)]

def Term.decode : Term F A B → PS F A B
  | .var b => .done b
  | .node s e k => pack s e fun i => (k i).decode

def expand : F.Mu A → Term F A B
  | .mk s e c => .node s e fun i => expand (c i)

def PS.encode : (x : PS F A B) → x.quiet → Term F A B
  | .done b, _ => .var b
  | .pend v, _ => expand v
  | .run _, h => False.elim h
  | .wait s e k, h => .node s e fun i => (k i).encode (h i)

theorem decode_expand (v : F.Mu A) : (expand v : Term F A B).decode = .pend v := by
  induction v with
  | mk s e c ih => simp only [expand, Term.decode, ih, pack_pend]

theorem PS.decode_encode (x : PS F A B) (h : x.valid) (q : x.quiet) :
    (x.encode q).decode = x := by
  induction x with
  | pend v => exact decode_expand v
  | done => rfl
  | run => cases q
  | wait s e k ih =>
    change pack s e (fun i => ((k i).encode (q i)).decode) = _
    rw [funext (fun i => ih i (h.2.2 i) (q i)), pack_wait h.2.1]

theorem Term.decode_quiet (t : Term F A B) : t.decode.quiet := by
  induction t with
  | var => trivial
  | node s e k ih =>
    rw [decode, pack]
    split
    · trivial
    · exact ih

theorem Term.decode_valid (hF : ∀ s i j, F.lt s i j = false) (t : Term F A B) :
    t.decode.valid := by
  induction t with
  | var => trivial
  | node s e k ih =>
    rw [decode, pack]
    split
    · trivial
    · next h => exact ⟨fun i j hij => by simp [hF] at hij, not_forall.mp h, ih⟩

theorem encode_pack (s : F.Sh) (e : F.El s → A) (k : F.Rec s → PS F A B)
    (q : ∀ i, (k i).quiet) (p : (pack s e k).quiet) :
    (pack s e k).encode p = .node s e (fun i => (k i).encode (q i)) := by
  unfold pack at *
  split at *
  · next h =>
      apply congrArg (Term.node s e)
      funext i
      have aux (x : PS F A B) (hx : x.st = .pending) (qx : x.quiet) :
          expand (x.tree hx) = x.encode qx := by cases x <;> first | rfl | cases hx
      exact aux (k i) (h i) (q i)
  · rfl

theorem Term.encode_decode (t : Term F A B) : t.decode.encode t.decode_quiet = t := by
  induction t with
  | var => rfl
  | node s e k ih =>
    exact (encode_pack s e (fun i => (k i).decode) (fun i => (k i).decode_quiet) _).trans
      (congrArg (Term.node s e) (funext ih))

/-- This is a type of suspensions over all inputs, not the reachable subset for one tree. -/
def quietEquiv (hF : ∀ s i j, F.lt s i j = false) :
    {x : PS F A B // x.valid ∧ x.quiet} ≃ Term F A B where
  toFun x := x.val.encode x.property.2
  invFun t := ⟨t.decode, t.decode_valid hF, t.decode_quiet⟩
  left_inv x := Subtype.ext (x.val.decode_encode x.property.1 x.property.2)
  right_inv t := t.encode_decode

/-- Ordinary derivative in the recursive positions. -/
abbrev Siblings (F : OBif) (A Y : Type) :=
  Σ s : F.Sh, (F.El s → A) × (Σ i : F.Rec s, ({j : F.Rec s // j ≠ i} → Y))

def quietFrame (hF : ∀ s i j, F.lt s i j = false) :
    Siblings F A {x : PS F A B // x.valid ∧ x.quiet} ≃ Siblings F A (Term F A B) :=
  Equiv.sigmaCongrRight fun _ => Equiv.prodCongr (Equiv.refl _)
    (Equiv.sigmaCongrRight fun _ => Equiv.arrowCongr (Equiv.refl _) (quietEquiv hF))

end Hopfkin.Dissect.OBif
