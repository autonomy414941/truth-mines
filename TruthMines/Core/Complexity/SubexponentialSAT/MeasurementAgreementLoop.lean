module

public import TruthMines.Core.Complexity.SubexponentialSAT.MeasurementAgreementStep

/-! Exact universal comparison across all copies for one fixed
exceptional mode. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.MeasurementMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression GroupLabel
open scoped Classical

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def AgreementRoles.modified (r : AgreementRoles S A) : List S :=
  [r.base.addr.idx,r.scanRem,r.scanAcc,r.flag,r.base.targetCopy,r.copyRem]

def AgreementRoles.fixed (r : AgreementRoles S A) : List S :=
  [r.base.addr.literals,r.base.addr.vcount,r.base.addr.fcount,r.base.group,r.base.modulus,r.one,r.copies,r.span]

structure AgreementFrame (r : AgreementRoles S A) (M N : Registers S A) : Prop where
  scalar : ∀ s : S,s∉r.modified→N.scalar s=M.scalar s
  array : N.array=M.array

theorem allCopies_run {d k Q g b : ℕ} (hd : 0 < d) (hg : 0 < g) (hb : 0 < b) (r : AgreementRoles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (R : ℕ) (m : ↥(exceptionalModes (Fin g) Q R)) (M : Registers S A) (B : ℕ)
    (w : Fin ((clauseBase (2*d))^k*(2*d)))
    (h : Data hd hg r.base G vs es t a x suffix ⟨0,hb⟩ R (M.setScalar r.base.addr.idx w.val) B w)
    (hM : BoundedLanguage.Bounded B M) (hcontrols : Function.Injective r.controls)
    (hne : ∀ s∈r.fixed,s∉r.modified)
    (hQ : Q≤B) (hB : 2*(2*((g*g)^Q)+1)≤B)
    (hSpan : M.scalar r.span=(clauseBase (2*d))^k*(2*d))
    (hCopies : M.scalar r.copies=b) (ho : M.scalar r.one=1)
    (hI : M.scalar r.base.targetCopy=0) (hRem : M.scalar r.copyRem=b)
    (flag : Bool) (hf : M.scalar r.flag=flag.toNat)
    (y : Fin g→GroupMeasurements (Fin g) Q b R)
    (hWord : ArraySpec (MeasurementTable.value R y) (M.array r.candidates)) :
    ∃ N u,u≤(setManyCost (scanSetup r ((g*g)^Q))+
        (((term r.base ((g*g)^Q) t.val (MeasurementTable.modeEquiv R m).val).slots+14)*
          ((clauseBase (2*d))^k*(2*d))+1)+
          (compareExpr r (exceptionalModes (Fin g) Q R).card (MeasurementTable.modeEquiv R m).val).slots+10)*b+1 ∧
      Run B (allCopies r ((g*g)^Q) (exceptionalModes (Fin g) Q R).card t.val (MeasurementTable.modeEquiv R m).val) M N u ∧
      BoundedLanguage.Bounded B N ∧ AgreementFrame r M N ∧
      N.scalar r.flag=(flag && decide
        (∀ c : Fin b,groupMeasurements (scanIncidenceLayout hd hg G hw vs es hCounts) R t a x (c,m)=y a (c,m))).toNat := by
  let D := (g*g)^Q
  let E := (exceptionalModes (Fin g) Q R).card
  let mi := MeasurementTable.modeEquiv R m
  let L := scanIncidenceLayout hd hg G hw vs es hCounts
  let q (c : Fin b) := groupMeasurements L R t a x (c,m)=y a (c,m)
  let P (j : ℕ) (N : Registers S A) := AgreementFrame r M N ∧
    N.scalar r.flag=(flag && decide (∀ c : Fin b,c.val<j→q c)).toNat
  let cost := (setManyCost (scanSetup r D)+
      (((term r.base D t.val mi.val).slots+14)*((clauseBase (2*d))^k*(2*d))+1))+
      (compareExpr r E mi.val).slots+1
  have hTC : r.base.targetCopy≠r.copyRem := r.ne hcontrols (by decide : (8:Fin 9)≠4)
  have hTO : r.base.targetCopy≠r.one := r.ne hcontrols (by decide : (8:Fin 9)≠3)
  have hCO : r.copyRem≠r.one := r.ne hcontrols (by decide : (4:Fin 9)≠3)
  have hne' : ∀ s∈staticScalars r.base,s≠r.base.addr.idx ∧ s≠r.scanRem ∧ s≠r.scanAcc := by
    intro s hs
    by_cases ht : s=r.base.targetCopy
    · subst s
      exact ⟨r.ne hcontrols (by decide : (8:Fin 9)≠0),r.ne hcontrols (by decide : (8:Fin 9)≠1),
        r.ne hcontrols (by decide : (8:Fin 9)≠2)⟩
    · have hfix : s∈r.fixed := by
        simp only [staticScalars,AgreementRoles.fixed,List.mem_cons,List.not_mem_nil,or_false] at hs ⊢
        tauto
      have hN := hne s hfix
      simp only [AgreementRoles.modified,List.mem_cons,List.not_mem_nil,or_false,not_or] at hN
      exact ⟨hN.1,hN.2.1,hN.2.2.1⟩
  have hbB : b≤B := hRem ▸ hM.scalar r.copyRem
  have hStep : ∀ j<b,∀ N : Registers S A,N.scalar r.base.targetCopy=j→N.scalar r.copyRem=b-j→N.scalar r.one=1→
      BoundedLanguage.Bounded B N→P j N→
      ∃ Z u,u≤cost ∧ Run B (step r D E t.val mi.val) N Z u ∧
        Z.scalar r.base.targetCopy=j ∧ Z.scalar r.copyRem=b-j ∧ Z.scalar r.one=1 ∧
        P (j+1) ((Z.setScalar r.base.targetCopy (j+1)).setScalar r.copyRem (b-(j+1))) := by
    intro j hj N hj' hr hn hNb hP
    let c : Fin b := ⟨j,hj⟩
    let V := N.setScalar r.base.addr.idx w.val
    have hwB : w.val≤B := h.addresses.idx ▸ h.addresses.bounded.scalar _
    have hV := hNb.setScalar r.base.addr.idx w.val hwB
    have hScalar (s : S) (hs : s∈r.fixed) : V.scalar s=(M.setScalar r.base.addr.idx w.val).scalar s := by
      have hN := hne s hs
      have hi : s≠r.base.addr.idx := fun hh => hN (by simp [AgreementRoles.modified,hh])
      rw [Registers.scalar_set_ne _ hi,Registers.scalar_set_ne _ hi]
      exact hP.1.scalar _ hN
    have hArray : V.array=(M.setScalar r.base.addr.idx w.val).array := hP.1.array
    have hDat : Data hd hg r.base G vs es t a x suffix c R V B w := by
      refine ⟨⟨hV,?_,?_,by simp [V],?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa [hArray] using h.addresses.vTable
      · simpa [hArray] using h.addresses.eTable
      · exact (hScalar _ (by simp [AgreementRoles.fixed])).trans h.addresses.literals
      · exact (hScalar _ (by simp [AgreementRoles.fixed])).trans h.addresses.vcount
      · exact (hScalar _ (by simp [AgreementRoles.fixed])).trans h.addresses.fcount
      · rw [show V.scalar r.base.targetCopy=N.scalar r.base.targetCopy from Registers.scalar_set_ne _
          (r.ne hcontrols (by decide : (8:Fin 9)≠0)) _]
        exact hj'
      · exact (hScalar _ (by simp [AgreementRoles.fixed])).trans h.group
      · exact (hScalar _ (by simp [AgreementRoles.fixed])).trans h.modulus
      · simpa [hArray] using h.active
      · simpa [hArray] using h.label
      · simpa [hArray] using h.rankLength
      · simpa [hArray] using h.rankValue
      · simpa [hArray] using h.groupRanks
      · simpa [hArray] using h.digits
      · simpa [hArray] using h.magnitudes
      · simpa [hArray] using h.signs
    have hSpanN := (hP.1.scalar _ (hne _ (by simp [AgreementRoles.fixed]))).trans hSpan
    have hCopiesN := (hP.1.scalar _ (hne _ (by simp [AgreementRoles.fixed]))).trans hCopies
    obtain ⟨Z,u,hu,hZ,hZb,hZF,hFlag⟩ := step_run hd hg r G hw vs es hCounts t a x suffix c R m N B w hDat hNb
      hcontrols hne' hQ hB hSpanN hCopiesN hn (flag && decide (∀ c : Fin b,c.val<j→q c)) hP.2 y
      (by simpa [hP.1.array] using hWord)
    have hs (s : S) (h1 : s≠r.base.addr.idx) (h2 : s≠r.scanRem) (h3 : s≠r.scanAcc) (h4 : s≠r.flag) :=
      hZF.scalar s h1 h2 h3 h4
    have hZt : Z.scalar r.base.targetCopy=j := (hs _ (r.ne hcontrols (by decide : (8:Fin 9)≠0))
      (r.ne hcontrols (by decide : (8:Fin 9)≠1)) (r.ne hcontrols (by decide : (8:Fin 9)≠2))
      (r.ne hcontrols (by decide : (8:Fin 9)≠5))).trans hj'
    have hZr : Z.scalar r.copyRem=b-j := (hs _ (r.ne hcontrols (by decide : (4:Fin 9)≠0))
      (r.ne hcontrols (by decide : (4:Fin 9)≠1)) (r.ne hcontrols (by decide : (4:Fin 9)≠2))
      (r.ne hcontrols (by decide : (4:Fin 9)≠5))).trans hr
    have hZo : Z.scalar r.one=1 := (hs _ (r.ne hcontrols (by decide : (3:Fin 9)≠0))
      (r.ne hcontrols (by decide : (3:Fin 9)≠1)) (r.ne hcontrols (by decide : (3:Fin 9)≠2))
      (r.ne hcontrols (by decide : (3:Fin 9)≠5))).trans hn
    refine ⟨Z,u,hu,hZ,hZt,hZr,hZo,⟨⟨?_,hZF.array.trans hP.1.array⟩,?_⟩⟩
    · intro s hns
      have hn' := hns
      simp only [AgreementRoles.modified,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn'
      rw [Registers.scalar_set_ne _ hn'.2.2.2.2.2,Registers.scalar_set_ne _ hn'.2.2.2.2.1]
      exact (hs _ hn'.1 hn'.2.1 hn'.2.2.1 hn'.2.2.2.1).trans (hP.1.scalar _ hns)
    · rw [Registers.scalar_set_ne _ (show r.flag≠r.copyRem from r.ne hcontrols (by decide : (5:Fin 9)≠4)),
        Registers.scalar_set_ne _ (show r.flag≠r.base.targetCopy from r.ne hcontrols (by decide : (5:Fin 9)≠8)),hFlag]
      change ((flag && decide (∀ c : Fin b,c.val<j→q c)) && decide (q c)).toNat=
        (flag && decide (∀ c : Fin b,c.val<j+1→q c)).toNat
      have he : (∀ c : Fin b,c.val<j+1→q c)↔(∀ c : Fin b,c.val<j→q c) ∧ q c := by
        constructor
        · intro h
          exact ⟨fun c hc => h c (by omega),h c (by simp [c])⟩
        · rintro ⟨h,hc⟩ u hu
          by_cases he : u.val=j
          · have he' : u=c := Fin.ext he
            simpa [he'] using hc
          · exact h u (by omega)
      simp only [he]
      by_cases hA : ∀ c : Fin b,c.val<j→q c <;> by_cases hB : q c <;> simp [hA,hB]
  obtain ⟨N,u,hu,hN,_,_,_,hP⟩ := forRange_run r.base.targetCopy r.copyRem r.one hTC hTO hCO
    (step r D E t.val mi.val) B b cost hbB P hStep M 0 (by omega) hI (by simpa) ho hM
    ⟨⟨fun _ _ => rfl,rfl⟩,by simp [hf]⟩
  refine ⟨N,u,?_,hN,hN.bounded hM,hP.1,?_⟩
  · change u≤(setManyCost (scanSetup r D)+
      (((term r.base D t.val mi.val).slots+14)*((clauseBase (2*d))^k*(2*d))+1)+
      (compareExpr r E mi.val).slots+10)*b+1
    exact hu.trans_eq (by simp [cost,Nat.add_assoc])
  · rw [hP.2]
    simp [q,L]

end TruthMines.Core.Complexity.SubexponentialSAT.MeasurementMachine
