import Hopfkin.Dissect.GenStack
import Hopfkin.Dissect.FreeSuspension

namespace Hopfkin.Dissect.OBif

variable {F : OBif} {A B R : Type}

/-- A sibling in a stack with just one running application (at the focus). -/
abbrev QuietSlot (F : OBif) (A B R : Type) :=
  Σ u, {x : FSlot F A B R u // x.running = 0}

mutual
def Fr.eraseToken : Fr F A B R → PS F A B
  | .run s e b _ => .run ⟨s,e,b⟩
  | .wait s e _ _ _ k => .wait s e fun i => (k i).eraseToken
def FSlot.eraseToken : {u : Prog} → FSlot F A B R u → PS F A B
  | _, .pending v => .pend v
  | _, .done b => .done b
  | _, .active f => f.eraseToken
end

theorem FSlot.erase_st {u : Prog} (x : FSlot F A B R u) : x.eraseToken.st = u := by
  cases x with
  | active f => cases f <;> rfl
  | _ => rfl

mutual
theorem Fr.erase_spec : ∀ f : Fr F A B R, f.running = 0 →
    f.eraseToken.valid ∧ f.eraseToken.quiet
  | .run .., h => by cases h
  | .wait s e t ht hn k, h => by
    have hz (i) := (Finset.sum_eq_zero_iff.mp (show ∑ i, (k i).running = 0 from h)) i
      (Finset.mem_univ i)
    change (PS.wait s e (fun i => (k i).eraseToken)).valid ∧
      (PS.wait s e (fun i => (k i).eraseToken)).quiet
    refine ⟨⟨?_,?_,fun i => ((k i).erase_spec (hz i)).1⟩,fun i => ((k i).erase_spec (hz i)).2⟩
    · simp_rw [FSlot.erase_st]; exact ht
    · simp_rw [FSlot.erase_st]; exact hn
theorem FSlot.erase_spec : ∀ {u} (x : FSlot F A B R u), x.running = 0 →
    x.eraseToken.valid ∧ x.eraseToken.quiet
  | _, .pending _, _ => ⟨trivial,trivial⟩
  | _, .done _, _ => ⟨trivial,trivial⟩
  | _, .active f, h => f.erase_spec h
end

/-- Reinsert the status indices. The impossible run branch needs no token. -/
def PS.indexQuiet (R : Type) : (x : PS F A B) → x.valid → x.quiet → FSlot F A B R x.st
  | .pend v, _, _ => .pending v
  | .done b, _, _ => .done b
  | .run _, _, h => False.elim h
  | .wait s e k, h, q => .active (.wait s e (fun i => (k i).st) h.1 h.2.1
      fun i => (k i).indexQuiet R (h.2.2 i) (q i))

theorem PS.index_spec (x : PS F A B) (h : x.valid) (q : x.quiet) :
    (x.indexQuiet R h q).running = 0 ∧ (x.indexQuiet R h q).eraseToken = x := by
  induction x with
  | pend | done => exact ⟨rfl,rfl⟩
  | run => cases q
  | wait s e k ih =>
    let z := fun i => (k i).indexQuiet R (h.2.2 i) (q i)
    change (∑ i, (z i).running) = 0 ∧ PS.wait s e (fun i => (z i).eraseToken) = .wait s e k
    exact ⟨Finset.sum_eq_zero fun i _ => (ih i _ _).1,
      congrArg (PS.wait s e) (funext fun i => (ih i _ _).2)⟩

mutual
theorem Fr.erase_inj : ∀ (f g : Fr F A B R), f.running = 0 → g.running = 0 →
    f.eraseToken = g.eraseToken → f = g
  | .run .., _, h, _, _ => by cases h
  | _, .run .., _, h, _ => by cases h
  | .wait s e t ht hn k, .wait s' e' t' ht' hn' k', h, h', he => by
    simp only [Fr.eraseToken, PS.wait.injEq] at he
    obtain ⟨rfl,he,hk⟩ := he
    cases he
    have eq := eq_of_heq hk
    have et : t = t' := funext fun i =>
      (k i).erase_st.symm.trans ((congrArg PS.st (congrFun eq i)).trans (k' i).erase_st)
    subst t'
    have ek : k = k' := by
      funext i
      exact FSlot.erase_inj (k i) (k' i)
        ((Finset.sum_eq_zero_iff.mp (show ∑ i, (k i).running = 0 from h)) i (Finset.mem_univ i))
        ((Finset.sum_eq_zero_iff.mp (show ∑ i, (k' i).running = 0 from h')) i (Finset.mem_univ i))
        (congrFun eq i)
    subst k'; rfl
theorem FSlot.erase_inj : ∀ {u} (x y : FSlot F A B R u), x.running = 0 → y.running = 0 →
    x.eraseToken = y.eraseToken → x = y
  | _, .pending _, .pending _, _, _, he => congrArg FSlot.pending (PS.pend.inj he)
  | _, .done _, .done _, _, _, he => congrArg FSlot.done (PS.done.inj he)
  | _, .active f, .active g, h, h', he => congrArg FSlot.active (Fr.erase_inj f g h h' he)
end

noncomputable def quietSlotEquiv :
    QuietSlot F A B R ≃ {x : PS F A B // x.valid ∧ x.quiet} :=
  Equiv.ofBijective (fun k => ⟨k.2.val.eraseToken,k.2.val.erase_spec k.2.property⟩) (by
    constructor
    · rintro ⟨u,x,h⟩ ⟨v,y,g⟩ he
      have eq : x.eraseToken = y.eraseToken := congrArg Subtype.val he
      have uv := x.erase_st.symm.trans ((congrArg PS.st eq).trans y.erase_st)
      subst v
      cases FSlot.erase_inj x y h g eq
      rfl
    · rintro ⟨x,h,q⟩
      have p := PS.index_spec (R := R) x h q
      exact ⟨⟨x.st, x.indexQuiet R h q,p.1⟩,Subtype.ext p.2⟩)

def GDis.sibling (d : GDis F A B R) (j : {j // j ≠ d.i}) : QuietSlot F A B R :=
  ⟨d.t j.val,FSlot.build _ (d.done j.val) (d.pend j.val) (fun h => d.act j.val h j.property), by
    by_cases a : d.t j.val = .active
    · rw [FSlot.build_running_active a]; exact d.hact _ _ _
    · exact FSlot.build_running_ne a _ _ _⟩

def GDis.siblings (d : GDis F A B R) : Siblings F A (QuietSlot F A B R) :=
  ⟨d.s,d.e,d.i,d.sibling⟩

theorem GDis.siblings_inj : Function.Injective (GDis.siblings (F := F) (A := A) (B := B) (R := R)) := by
  rintro ⟨s,e,t,h,i,hi,d,p,a,ha⟩ ⟨s',e',t',h',i',hi',d',p',a',ha'⟩ eq
  simp only [siblings,Sigma.mk.injEq] at eq
  obtain ⟨rfl,he⟩ := eq
  have g := eq_of_heq he
  simp only [Prod.mk.injEq,Sigma.mk.injEq] at g
  obtain ⟨rfl,rfl,hk⟩ := g
  have et : t = t' := by
    funext j
    by_cases b : j = i
    · subst j; exact hi.trans hi'.symm
    · exact congrArg Sigma.fst (congrFun (eq_of_heq hk) ⟨j,b⟩)
  subst t'
  have eqs (j) (b : j ≠ i) :=
    FSlot.build_inj (u := t j) (d := d j) (d' := d' j) (p := p j) (p' := p' j)
      (a := fun x => a j x b) (a' := fun x => a' j x b)
      (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (congrFun (eq_of_heq hk) ⟨j,b⟩)).2))
  have ed : d = d' := by
    funext j hj
    exact (eqs j (by intro b; subst j; simp [hi] at hj)).1 hj
  have ep : p = p' := by
    funext j hj
    exact (eqs j (by intro b; subst j; simp [hi] at hj)).2.1 hj
  have ea : a = a' := funext fun j => funext fun hj => funext fun b => (eqs j b).2.2 hj
  subst d'; subst p'; subst a'; rfl

theorem GDis.siblings_surj (hF : ∀ s i j, F.lt s i j = false) :
    Function.Surjective (GDis.siblings (F := F) (A := A) (B := B) (R := R)) := by
  rintro ⟨s,e,i,k⟩
  let t (j) := if b : j ≠ i then (k ⟨j,b⟩).1 else Prog.active
  have hi : t i = .active := by simp [t]
  have aux (j) (b : j ≠ i) : ∃ x : {w : FSlot F A B R (t j) // w.running = 0},
      (⟨t j,x⟩ : QuietSlot F A B R) = k ⟨j,b⟩ := by
    have lift (w : QuietSlot F A B R) (u : Prog) (he : u = w.1) :
        ∃ x : {z : FSlot F A B R u // z.running = 0}, (⟨u,x⟩ : QuietSlot F A B R) = w := by
      subst u; exact ⟨w.2,rfl⟩
    exact lift (k ⟨j,b⟩) (t j) (dif_pos b)
  choose z hz using aux
  let dn := fun j (h : t j = .done) =>
    (z j (by intro b; subst j; simp [hi] at h)).val.getDone h
  let pn := fun j (h : t j = .pending) =>
    (z j (by intro b; subst j; simp [hi] at h)).val.getPend h
  let ac := fun j (h : t j = .active) (b : j ≠ i) => (z j b).val.getAct h
  have hac : ∀ j h b, (ac j h b).running = 0 :=
    fun j h b => ((z j b).val.getAct_running h).trans (z j b).property
  let d : GDis F A B R := ⟨s,e,t,fun x y h => by simp [hF] at h,i,hi,dn,pn,ac,hac⟩
  refine ⟨d,?_⟩
  suffices eq : d.sibling = k by exact congrArg (fun f => (⟨s,e,i,f⟩ : Siblings F A _)) eq
  funext ⟨j,b⟩
  refine Eq.trans ?_ (hz j b)
  apply congrArg (fun x => (⟨t j,x⟩ : QuietSlot F A B R))
  apply Subtype.ext
  have build {u} (w : FSlot F A B R u) :
      FSlot.build u w.getDone w.getPend w.getAct = w := by cases w <;> rfl
  exact build (z j b).val

/-- Antichains and chains now specialise the very same GDis (compare gdisEquivDis). -/
noncomputable def gdisEquivFree (hF : ∀ s i j, F.lt s i j = false) :
    GDis F A B R ≃ Siblings F A (Term F A B) :=
  (Equiv.ofBijective GDis.siblings ⟨GDis.siblings_inj,GDis.siblings_surj hF⟩).trans
    ((Equiv.sigmaCongrRight fun _ => Equiv.prodCongr (Equiv.refl _)
      (Equiv.sigmaCongrRight fun _ => Equiv.arrowCongr (Equiv.refl _) quietSlotEquiv)).trans
        (quietFrame hF))

end Hopfkin.Dissect.OBif
