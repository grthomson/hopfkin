-- P17, Δ8b(b): without autoconcurrency, interleaving logs are resumable. When every event carries
-- its own key (for example a hopfkin site name), so that no two concurrent events share a label,
-- an interleaving log is a linear arrangement of the keys. We represent it by its strict total
-- "before" relation. The logs of a dependence order `lt` are its linear extensions `Lin lt`.
-- Results, for any strict order (finiteness is not needed):
--   * `lin_determines`: `x` precedes `y` in every log iff `lt x y`. So the set of logs determines
--     the order (`lin_injective`), which is Szpilrajn's theorem applied twice (`exists_log`, then
--     an ordinal sum that puts `↓y` first);
--   * `lin_restrict`, `lin_restrict_compl`: for a down-closed `D`, restricting the logs to `D`, or
--     to its complement, gives exactly the logs of the done part, or of the pending part;
--   * `keyed_split`: the split relation `splitK`, computed from the set of logs alone, holds
--     exactly for (configuration, logs of the done part, logs of the pending part). This is the
--     fold theorem for keyed logs; on SP shapes, `keyed_split_sp` takes `lt = ord t s`, keyed by
--     position.
-- Statement change: the keyed log fold is *positional* (events are keyed by position, so leaves are
-- not all the same), so it is not a `ResAlg`. It is defined as the set of linear extensions, not by
-- the shuffle/concatenation recursion; that the recursion computes this set is standard and not
-- mechanised here. Contrast `LogsFail` and `StepLogs`: without keys, logs and step logs fail.
--
-- Δ8b(c), cited, not mechanised. Aceto (1991, "Full abstraction for series-parallel pomsets"):
-- ST-traces determine SP pomsets, even with autoconcurrency. In an ST-trace each event is split
-- into a start and a termination. A run of the cell machine (`Machine.MStep`: start an enabled
-- pending position, or finish an active one) is an ST-trace by construction, once positions are
-- read through `posLab`. Hence (conjectured, by Aceto) labelled cell-machine runs from all-pending
-- to all-done determine the dependence order up to isomorphism without keys. So the machine's
-- start/finish granularity, not interleavings or steps, is what makes unkeyed checkpoints sound.
import Hopfkin.Dissect.Three
import Mathlib.Order.Extension.Linear

namespace Hopfkin.Dissect

variable {α : Type}

/-- `o` is a log of `lt` on the elements satisfying `P`: a strict total order extending `lt` -/
structure IsLogOn (lt : α → α → Bool) (P : α → Bool) (o : α → α → Prop) : Prop where
  irrefl : ∀ x, P x = true → ¬ o x x
  trans : ∀ x y z, P x = true → P y = true → P z = true → o x y → o y z → o x z
  total : ∀ x y, P x = true → P y = true → x ≠ y → o x y ∨ o y x
  ext : ∀ x y, P x = true → P y = true → lt x y = true → o x y

/-- the keyed logs of `lt`: its linear extensions -/
def Lin (lt : α → α → Bool) : Set (α → α → Prop) := {o | IsLogOn lt (fun _ => true) o}

/-- the order read off a set of logs: `x` before `y` in every log -/
def ordOf (L : Set (α → α → Prop)) (x y : α) : Prop := ∀ o ∈ L, o x y

/-- the order on a part -/
def subR (lt : α → α → Bool) (D : α → Bool) (a b : {x // D x = true}) : Bool := lt a.1 b.1

/-- restricting a set of logs to a part -/
def resL (D : α → Bool) (L : Set (α → α → Prop)) : Set ({x // D x = true} → {x // D x = true} → Prop) :=
  (fun o a b => o a.1 b.1) '' L

variable {lt : α → α → Bool}

/-- **Szpilrajn**: every strict order has a log -/
theorem exists_log (hs : IsStrict lt) : ∃ o, o ∈ Lin lt := by
  let r : α → α → Prop := fun x y => x = y ∨ lt x y = true
  haveI : IsPartialOrder α r :=
    { refl := fun _ => .inl rfl
      trans := fun x y z hxy hyz => by
        rcases hxy with rfl | hxy
        · exact hyz
        · rcases hyz with rfl | hyz
          exacts [.inr hxy, .inr (hs.2 _ _ _ hxy hyz)]
      antisymm := fun x y hxy hyx => by
        rcases hxy with rfl | hxy
        · rfl
        · rcases hyx with rfl | hyx
          · rfl
          · have := hs.2 _ _ _ hxy hyx; rw [hs.1] at this; cases this }
  obtain ⟨s, hlin, hrs⟩ := extend_partialOrder r
  refine ⟨fun x y => s x y ∧ x ≠ y, fun _ _ h => h.2 rfl,
    fun x y z _ _ _ hxy hyz => ⟨_root_.trans hxy.1 hyz.1, fun hxz => ?_⟩,
    fun x y _ _ hne => ?_, fun x y _ _ h => ⟨hrs _ _ (.inr h), fun e => ?_⟩⟩
  · subst hxz; exact hxy.2 (antisymm hxy.1 hyz.1)
  · rcases total_of s x y with h | h
    exacts [.inl ⟨h, hne⟩, .inr ⟨h, hne.symm⟩]
  · subst e; rw [hs.1] at h; cases h

/-- the ordinal sum: `D` first, ordered by `a`, then the rest, ordered by `b` -/
def osum (D : α → Bool) (a b : α → α → Prop) (x y : α) : Prop :=
  (D x = true ∧ D y = false) ∨ (D x = true ∧ D y = true ∧ a x y) ∨ (D x = false ∧ D y = false ∧ b x y)

theorem osum_log {D : α → Bool} (hD : DownClosed lt D) {a b : α → α → Prop}
    (ha : IsLogOn lt D a) (hb : IsLogOn lt (fun x => !D x) b) : osum D a b ∈ Lin lt := by
  have hb' : ∀ x, D x = false → (fun x => !D x) x = true := fun x h => by simp [h]
  refine ⟨fun x _ h => ?_, fun x y z _ _ _ hxy hyz => ?_, fun x y _ _ hne => ?_,
    fun x y _ _ h => ?_⟩
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, -, h⟩ | ⟨h₁, -, h⟩
    · rw [h₁] at h₂; cases h₂
    · exact ha.irrefl x h₁ h
    · exact hb.irrefl x (hb' x h₁) h
  · unfold osum at *
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩ <;>
    rcases hyz with ⟨hy', hz⟩ | ⟨hy', hz, h'⟩ | ⟨hy', hz, h'⟩ <;>
    simp only [hx, hy, hz, Bool.false_eq_true, Bool.true_eq_false] at hy' ⊢ <;> simp only [true_and, and_true, false_and, and_false, or_false, false_or]
    · exact ha.trans x y z hx hy hz h h'
    · exact hb.trans x y z (hb' x hx) (hb' y hy) (hb' z hz) h h'
  · unfold osum
    cases hx : D x <;> cases hy : D y <;> simp only [Bool.false_eq_true, Bool.true_eq_false, true_and, and_true, false_and, and_false, or_false, false_or]
    · exact hb.total x y (hb' x hx) (hb' y hy) hne
    · exact ha.total x y hx hy hne
  · unfold osum
    cases hy : D y
    · cases hx : D x
      · exact .inr (.inr ⟨rfl, rfl, hb.ext x y (hb' x hx) (hb' y hy) h⟩)
      · exact .inl ⟨rfl, rfl⟩
    · have hx := hD x y h hy
      exact .inr (.inl ⟨hx, rfl, ha.ext x y hx hy h⟩)

theorem log_on (h : o ∈ Lin lt) (P : α → Bool) : IsLogOn lt P o :=
  ⟨fun x _ => h.irrefl x rfl, fun x y z _ _ _ => h.trans x y z rfl rfl rfl,
    fun x y _ _ => h.total x y rfl rfl, fun x y _ _ => h.ext x y rfl rfl⟩

/-- **keyed logs determine the order** -/
theorem lin_determines (hs : IsStrict lt) (x y : α) : ordOf (Lin lt) x y ↔ lt x y = true := by
  refine ⟨fun h => ?_, fun h o ho => ho.ext x y rfl rfl h⟩
  obtain ⟨o₀, h₀⟩ := exists_log hs
  by_contra hxy
  by_cases e : x = y
  · subst e; exact h₀.irrefl x rfl (h o₀ h₀)
  let D : α → Bool := fun z => @decide (z = y ∨ lt z y = true) (Classical.propDecidable _)
  have hD : ∀ z, D z = true ↔ z = y ∨ lt z y = true := fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)
  have hDc : DownClosed lt D := fun u v huv hv => (hD u).2 <| .inr <| by
    rcases (hD v).1 hv with rfl | hv
    exacts [huv, hs.2 _ _ _ huv hv]
  have ho := osum_log hDc (log_on h₀ D) (log_on h₀ _)
  have hyx : osum D o₀ o₀ y x := .inl ⟨(hD y).2 (.inl rfl), Bool.eq_false_iff.2 fun hx =>
    ((hD x).1 hx).elim e (by simpa using hxy)⟩
  exact ho.irrefl x rfl (ho.trans x y x rfl rfl rfl (h _ ho) hyx)

/-- the set of logs determines the order -/
theorem lin_injective {lt' : α → α → Bool} (hs : IsStrict lt) (hs' : IsStrict lt')
    (h : Lin lt = Lin lt') : lt = lt' := by
  funext x y; apply Bool.eq_iff_iff.2
  rw [← lin_determines hs, ← lin_determines hs', h]

/-- a log restricts to a log of any part -/
theorem res_log {D : α → Bool} (h : o ∈ Lin lt) : (fun a b : {x // D x = true} => o a.1 b.1) ∈ Lin (subR lt D) :=
  ⟨fun a _ => h.irrefl a.1 rfl, fun a b c _ _ _ => h.trans a.1 b.1 c.1 rfl rfl rfl,
    fun a b _ _ hne => h.total a.1 b.1 rfl rfl fun e => hne (Subtype.ext e),
    fun a b _ _ hab => h.ext a.1 b.1 rfl rfl hab⟩

/-- a log of a part, as a relation on the whole -/
def liftR (D : α → Bool) (o : {x // D x = true} → {x // D x = true} → Prop) (x y : α) : Prop :=
  ∃ hx : D x = true, ∃ hy : D y = true, o ⟨x, hx⟩ ⟨y, hy⟩

theorem lift_log {D : α → Bool} {o} (h : o ∈ Lin (subR lt D)) : IsLogOn lt D (liftR D o) :=
  ⟨fun _ _ ⟨_, _, h'⟩ => h.irrefl _ rfl h',
    fun _ _ _ hx _ hz ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ => ⟨hx, hz, h.trans _ _ _ rfl rfl rfl h₁ h₂⟩,
    fun x y hx hy hne => (h.total ⟨x, hx⟩ ⟨y, hy⟩ rfl rfl fun e => hne (congrArg Subtype.val e)).imp
      (fun h' => ⟨hx, hy, h'⟩) (fun h' => ⟨hy, hx, h'⟩),
    fun x y hx hy hxy => ⟨hx, hy, h.ext ⟨x, hx⟩ ⟨y, hy⟩ rfl rfl hxy⟩⟩

/-- **restriction to the done part** gives exactly the logs of the done part -/
theorem lin_restrict (hs : IsStrict lt) {D : α → Bool} (hD : DownClosed lt D) :
    resL D (Lin lt) = Lin (subR lt D) := by
  ext o; refine ⟨fun ⟨o', h, e⟩ => e ▸ res_log h, fun h => ?_⟩
  obtain ⟨o₀, h₀⟩ := exists_log hs
  refine ⟨_, osum_log hD (lift_log h) (log_on h₀ _), ?_⟩
  funext a b; apply propext
  simp only [osum, a.2, b.2, Bool.true_eq_false, false_and, and_false, or_false, true_and, false_or]
  exact ⟨fun ⟨_, _, h'⟩ => h', fun h' => ⟨a.2, b.2, h'⟩⟩

/-- **restriction to the pending part** gives exactly the logs of the pending part -/
theorem lin_restrict_compl (hs : IsStrict lt) {D : α → Bool} (hD : DownClosed lt D) :
    resL (fun x => !D x) (Lin lt) = Lin (subR lt fun x => !D x) := by
  ext o; refine ⟨fun ⟨o', h, e⟩ => e ▸ res_log h, fun h => ?_⟩
  obtain ⟨o₀, h₀⟩ := exists_log hs
  have hl := lift_log h
  refine ⟨_, osum_log hD (log_on h₀ D) hl, ?_⟩
  funext a b; apply propext
  have ha : D a.1 = false := by simpa using a.2
  have hb : D b.1 = false := by simpa using b.2
  simp only [osum, ha, hb, Bool.false_eq_true, false_and, and_false, true_and, false_or]
  exact ⟨fun ⟨_, _, h'⟩ => h', fun h' => ⟨a.2, b.2, h'⟩⟩

/-- the split relation on sets of keyed logs, computed from the set alone -/
def splitK (L : Set (α → α → Prop)) (D : α → Bool) (d : Set ({x // D x = true} → {x // D x = true} → Prop))
    (p : Set ({x // (!D x) = true} → {x // (!D x) = true} → Prop)) : Prop :=
  (∀ x y, ordOf L x y → D y = true → D x = true) ∧ d = resL D L ∧ p = resL (fun x => !D x) L

/-- **the keyed log fold is resumable**: the splits read off the logs are exactly the
configurations, with the logs of the done and the pending part -/
theorem keyed_split (hs : IsStrict lt) (D : α → Bool) (d p) :
    splitK (Lin lt) D d p ↔
      DownClosed lt D ∧ d = Lin (subR lt D) ∧ p = Lin (subR lt fun x => !D x) := by
  have hc : (∀ x y, ordOf (Lin lt) x y → D y = true → D x = true) ↔ DownClosed lt D := by
    simp only [lin_determines hs]; rfl
  refine ⟨fun ⟨h₁, h₂, h₃⟩ => ?_, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
  · have hD := hc.1 h₁; exact ⟨hD, h₂.trans (lin_restrict hs hD), h₃.trans (lin_restrict_compl hs hD)⟩
  · exact ⟨hc.2 h₁, h₂.trans (lin_restrict hs h₁).symm, h₃.trans (lin_restrict_compl hs h₁).symm⟩

/-- on SP shapes, keyed by position -/
theorem keyed_split_sp (t : SP) (s : Shape t) (D : Pos t s → Bool) (d p) :
    splitK (Lin (ord t s)) D d p ↔
      DownClosed (ord t s) D ∧ d = Lin (subR (ord t s) D) ∧ p = Lin (subR (ord t s) fun x => !D x) :=
  keyed_split (ord_strict t s) D d p

end Hopfkin.Dissect
