-- Parallel fill (grafting, the GL side) and its laws.
import Hopfkin.Core.Fill

namespace Hopfkin

/-- names of the holes occurring in a term -/
def holeNames : Tm → List Nat
  | .pair a b       => holeNames a ++ holeNames b
  | .box t          => holeNames t
  | .letbox _ _ t u => holeNames t ++ holeNames u
  | .ite _ t u      => holeNames t ++ holeNames u
  | .hole w _       => [w]
  | .eff _ t        => holeNames t
  | .rep _ _ _ t    => holeNames t
  | .lam _ t        => holeNames t
  | .app f a        => holeNames f ++ holeNames a
  | .beta _ s a     => holeNames s ++ holeNames a
  | .opn t          => holeNames t
  | _               => []

/-- Parallel fill (grafting, the GL side): each hole `w` with `F w = some d` receives `d`,
transported to the hole's instance. Uniform fill is the one-hole case (`fill_eq_plug`). -/
def plug (F : Nat → Option Tm) : Tm → Tm
  | .hole w i       => match F w with
                       | some d => transport i d
                       | none => .hole w i
  | .pair a b       => .pair (plug F a) (plug F b)
  | .box t          => .box (plug F t)
  | .letbox b x t u => .letbox b x (plug F t) (plug F u)
  | .ite c t u      => .ite c (plug F t) (plug F u)
  | .eff k t        => .eff k (plug F t)
  | .rep b k x t    => .rep b k x (plug F t)
  | .lam x t        => .lam x (plug F t)
  | .app f a        => .app (plug F f) (plug F a)
  | .beta x s a     => .beta x (plug F s) (plug F a)
  | .opn t          => .opn (plug F t)
  | t               => t

/-- two-stage filling as one: `plug F ∘ plug G = plug (plugAfter F G)` -/
def plugAfter (F G : Nat → Option Tm) : Nat → Option Tm :=
  fun w => match G w with
    | some d => some (plug F d)
    | none => F w


theorem mapNames_comp (f g : Inst → Inst) (t : Tm) :
    mapNames f (mapNames g t) = mapNames (f ∘ g) t := by
  induction t <;> simp_all [mapNames]

theorem mapNames_id (t : Tm) : mapNames id t = t := by
  induction t <;> simp_all [mapNames]

theorem transport_empty (d : Tm) : transport ∅ d = d := by
  have h : (fun j : Inst => j ∪ ∅) = id := funext fun j => by ext; simp
  simp only [transport, h, mapNames_id]

theorem transport_transport (i j : Inst) (d : Tm) :
    transport i (transport j d) = transport (j ∪ i) d := by
  simp only [transport, mapNames_comp]
  congr 1; funext k; ext; simp [or_assoc]

theorem plug_transport (F : Nat → Option Tm) (i : Inst) (d : Tm) :
    plug F (transport i d) = transport i (plug F d) := by
  induction d with
  | hole w j =>
    show plug F (.hole w (j ∪ i)) = transport i (plug F (.hole w j))
    rcases h : F w with _ | e
    · simp [plug, h, transport, mapNames]
    · simp only [plug, h]; exact (transport_transport i j e).symm
  | _ => simp_all [transport, mapNames, plug]

/-- **Lemma 2 (associativity of Assemble; the GL dual of coassociativity).** Filling in two
stages is filling once with the combined map. -/
theorem plug_plug (F G : Nat → Option Tm) (t : Tm) :
    plug F (plug G t) = plug (plugAfter F G) t := by
  induction t with
  | hole w i =>
    rcases h : G w with _ | d
    · simp [plug, h, plugAfter]
    · simp [plug, h, plugAfter, plug_transport]
  | _ => simp_all [plug]

theorem plug_none {F : Nat → Option Tm} {t : Tm} (h : ∀ w ∈ holeNames t, F w = none) :
    plug F t = t := by
  induction t <;> simp_all [plug, holeNames]

theorem fill_eq_plug (u : Nat) (d : Tm) :
    fillUniform u d = plug (fun w => if w = u then some d else none) := by
  funext t
  induction t with
  | hole w i => by_cases h : w = u <;> simp [fillUniform, plug, h]
  | _ => simp_all [fillUniform, plug]

end Hopfkin
