-- P17 stage-1 tests: exact kernel checks (`decide`), no random generation.
import Hopfkin.Dissect.Diagonal
import Hopfkin.Dissect.CellLaws
import Hopfkin.Dissect.Comp

namespace Hopfkin.Dissect

open SP

/-! ### The `I ∥ I` counterexample to `∂F(x,x) = F′(x)` once parallelism is present -/

/-- `I ∥ I` has 4 dissections (focus on either leaf; the other leaf pending or done) … -/
theorem parII_diss : Fintype.card (DissT (par I I)) = 4 := by decide

/-- … but only 2 causal splits (= 2 positions × 1 shape) -/
theorem parII_causal : Fintype.card (CausalSplitT (par I I)) = 2 := by decide

/-- so the diagonal law fails for `I ∥ I`: 4 ≠ 2 · 1 -/
theorem parII_counterexample :
    Fintype.card {d : DissT (par I I) // sz d.1 = 2} ≠
      2 * Fintype.card {s : Shape (par I I) // sz s = 2} := by decide

/-- the excess is the concurrent position: every focus of `I ∥ I` has one concurrent position, none past or future -/
theorem parII_wCausal : ∀ d : CausalSplitT (par I I),
    wCausal d .past = 0 ∧ wCausal d .active = 1 ∧ wCausal d .future = 0 ∧ wCausal d .concurrent = 1 := by
  decide

/-- three-component weights `(done, active, pending)`: every dissection of `I ∥ I` has one active
position, and the four are `(0,1,1)` twice and `(1,1,0)` twice -/
theorem parII_wD : ∀ d : DissT (par I I), Prog.tri (wD d) = (0, 1, 1) ∨ Prog.tri (wD d) = (1, 1, 0) := by
  decide

/-- for `I ; I` the diagonal law holds (parallel-free) -/
theorem seqII_diss : Fintype.card (DissT (seq I I)) = 2 ∧ Fintype.card (CausalSplitT (seq I I)) = 2 :=
  by decide

/-! ### Rule instances (B₊ cocycle `σ(r p) = σp · j + p(c) · c`) -/

theorem rule_I_config : Fintype.card (ConfigT (rule 0 I)) = 3 := by decide
theorem rule_parII_config : Fintype.card (ConfigT (rule 0 (par I I))) = 5 := by decide
theorem rule_seqII_config : Fintype.card (ConfigT (rule 0 (seq I I))) = 4 := by decide
theorem rule_I_diss : Fintype.card (DissT (rule 0 I)) = 2 := by decide

/-- the general cocycle count, from the equivalence `configRule` -/
theorem card_configRule (p : SP) (r : Nat) :
    Fintype.card (ConfigT (rule r p)) = Fintype.card (ConfigT p) + Fintype.card (Shape p) := by
  rw [Fintype.card_congr (configRule p r), Fintype.card_sum]

theorem card_configPar (p q : SP) :
    Fintype.card (ConfigT (par p q)) = Fintype.card (ConfigT p) * Fintype.card (ConfigT q) := by
  rw [Fintype.card_congr (configParT p q), Fintype.card_prod]

/-- Loday–Ronco instance: `σ(I;I) + 1 = σI · 1 + 1 · σI`, i.e. `3 + 1 = 2 + 2` -/
theorem LR_II : Fintype.card (ConfigT (seq I I)) + 1 = 2 + 2 := by decide

/-! ### Complete binary proof trees: parallel vs sequential premises -/

/-- `Tₙ₊₁ = r(Tₙ ∥ Tₙ)` -/
def T : Nat → SP
  | 0 => I
  | n + 1 => rule 0 (par (T n) (T n))

/-- `Sₙ₊₁ = r(Sₙ ; Sₙ)` -/
def S : Nat → SP
  | 0 => I
  | n + 1 => rule 0 (seq (S n) (S n))

/-- progress states `a(d)`: `a(0) = 2`, `a(d+1) = a(d)² + 1` -/
theorem configs_T : Fintype.card (ConfigT (T 1)) = 5 ∧ Fintype.card (ConfigT (T 2)) = 26 := by
  decide

theorem configs_T3 : Fintype.card (ConfigT (T 3)) = 677 := by
  change Fintype.card (ConfigT (rule 0 (par (T 2) (T 2)))) = 677
  rw [card_configRule, card_configPar, configs_T.2]
  have : Fintype.card (Shape (par (T 2) (T 2))) = 1 := by decide
  rw [this]

/-- the leftmost leaf (the hole) -/
def holeT : (n : Nat) → (s : Shape (T n)) → Pos (T n) s
  | 0, _ => ()
  | n + 1, s => .inl (.inl (holeT n s.1))

def holeS : (n : Nat) → (s : Shape (S n)) → Pos (S n) s
  | 0, _ => ()
  | n + 1, s => .inl (.inl (holeS n s.1))

/-- progress states with the hole still pending, depth 2: 10 in parallel, 1 in sequence -/
theorem hole_pending_2 :
    Fintype.card {x : ConfigT (T 2) // x.2.1 (holeT 2 x.1) = false} = 10 ∧
      Fintype.card {x : ConfigT (S 2) // x.2.1 (holeS 2 x.1) = false} = 1 := by
  decide +kernel

/-! ### Cells (A2e) -/

theorem cell_I : Fintype.card (CellT I) = 3 := by decide
/-- multiplicative: `3 · 3` -/
theorem cell_parII : Fintype.card (CellT (par I I)) = 9 := by decide
/-- `(A_I − P(d))·Q(p) + P(d)·A_I = 2 + 3` -/
theorem cell_seqII : Fintype.card (CellT (seq I I)) = 5 := by decide

/-! ### Composition (A2c): two parallel chains = (I ∥ I) ∘ (I ; I) -/

abbrev two : Type := Pos (par I I) ((), ())
abbrev ltTwo := ord (par I I) ((), ())
abbrev ltChain : two → Pos (seq I I) ((), ()) → Pos (seq I I) ((), ()) → Bool :=
  fun _ => ord (seq I I) ((), ())

/-- `A_{p∘q} = A_p(1, 1, A_q − 2) = (1 + 1 + 3)²` -/
theorem comp_cells : Fintype.card (Cell (lexR ltTwo ltChain)) = 25 ∧
    Fintype.card {f : ∀ i : two, Cell (ltChain i) // IsCell ltTwo fun i => cls (f i).1} = 25 := by
  decide

/-- an empty block breaks the composition law: `a < b`, block `a` a point, block `b` empty -/
def blk2 : Bool → Type
  | false => Unit
  | true => Empty
instance : ∀ b, Fintype (blk2 b)
  | false => inferInstanceAs (Fintype Unit)
  | true => inferInstanceAs (Fintype Empty)
instance : ∀ b, DecidableEq (blk2 b)
  | false => inferInstanceAs (DecidableEq Unit)
  | true => inferInstanceAs (DecidableEq Empty)

def lt2 (a b : Bool) : Bool := !a && b

theorem comp_needs_nonempty :
    Fintype.card (Cell (lexR lt2 fun (i : Bool) (_ _ : blk2 i) => false)) = 3 ∧
      Fintype.card {f : ∀ i, Cell (fun (_ _ : blk2 i) => false) //
        IsCell lt2 fun i => cls (f i).1} = 1 := by
  decide

end Hopfkin.Dissect
