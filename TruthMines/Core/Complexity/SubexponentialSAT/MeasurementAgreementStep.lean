module

public import TruthMines.Core.Complexity.SubexponentialSAT.MeasurementAgreement

/-! Actual copy-level measurement test, preserving the candidate and
every source table. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.MeasurementMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression GroupLabel
open scoped Classical

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def AgreementRoles.controls (r : AgreementRoles S A) : Fin 9→S :=
  ![r.base.addr.idx,r.scanRem,r.scanAcc,r.one,r.copyRem,r.flag,r.copies,r.span,r.base.targetCopy]

omit [DecidableEq S] [DecidableEq A] in
theorem AgreementRoles.ne (r : AgreementRoles S A) (h : Function.Injective r.controls) {i j : Fin 9}
    (hne : i≠j) : r.controls i≠r.controls j := fun he => hne (h he)

structure StepFrame (r : AgreementRoles S A) (M N : Registers S A) : Prop where
  scalar : ∀ x : S,x≠r.base.addr.idx→x≠r.scanRem→x≠r.scanAcc→x≠r.flag→N.scalar x=M.scalar x
  array : N.array=M.array

theorem step_run {d k Q g b : ℕ} (hd : 0 < d) (hg : 0 < g) (r : AgreementRoles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (c : Fin b) (R : ℕ) (m : ↥(exceptionalModes (Fin g) Q R)) (M : Registers S A) (B : ℕ)
    (w : Fin ((clauseBase (2*d))^k*(2*d)))
    (h : Data hd hg r.base G vs es t a x suffix c R (M.setScalar r.base.addr.idx w.val) B w)
    (hM : BoundedLanguage.Bounded B M) (hcontrols : Function.Injective r.controls)
    (hne : ∀ u∈staticScalars r.base,u≠r.base.addr.idx ∧ u≠r.scanRem ∧ u≠r.scanAcc)
    (hQ : Q≤B) (hB : 2*(2*((g*g)^Q)+1)≤B)
    (hSpan : M.scalar r.span=(clauseBase (2*d))^k*(2*d))
    (hCopies : M.scalar r.copies=b) (ho : M.scalar r.one=1)
    (flag : Bool) (hf : M.scalar r.flag=flag.toNat)
    (y : Fin g→GroupMeasurements (Fin g) Q b R)
    (hWord : ArraySpec (MeasurementTable.value R y) (M.array r.candidates)) :
    ∃ N u,u≤(setManyCost (scanSetup r ((g*g)^Q))+
        (((term r.base ((g*g)^Q) t.val (MeasurementTable.modeEquiv R m).val).slots+14)*
          ((clauseBase (2*d))^k*(2*d))+1))+
          (compareExpr r (exceptionalModes (Fin g) Q R).card (MeasurementTable.modeEquiv R m).val).slots+1 ∧
      Run B (step r ((g*g)^Q) (exceptionalModes (Fin g) Q R).card t.val (MeasurementTable.modeEquiv R m).val) M N u ∧
      BoundedLanguage.Bounded B N ∧ StepFrame r M N ∧
      N.scalar r.flag=(flag && decide
        (groupMeasurements (scanIncidenceLayout hd hg G hw vs es hCounts) R t a x (c,m)=y a (c,m))).toNat := by
  let n := (clauseBase (2*d))^k*(2*d)
  let D := (g*g)^Q
  let E := (exceptionalModes (Fin g) Q R).card
  let mi := MeasurementTable.modeEquiv R m
  have hD : D≤B := by omega
  have hOne : 1≤B := by omega
  have hn : 0 < n := by
    dsimp [n]
    unfold clauseBase
    positivity
  have hnB : n≤B := by change (clauseBase (2*d))^k*(2*d)≤B; rw [← hSpan]; exact hM.scalar r.span
  let j : Fin n := ⟨0,hn⟩
  have hIR : r.base.addr.idx≠r.scanRem := r.ne hcontrols (by decide : (0:Fin 9)≠1)
  have hIA : r.base.addr.idx≠r.scanAcc := r.ne hcontrols (by decide : (0:Fin 9)≠2)
  have hIO : r.base.addr.idx≠r.one := r.ne hcontrols (by decide : (0:Fin 9)≠3)
  have hRA : r.scanRem≠r.scanAcc := r.ne hcontrols (by decide : (1:Fin 9)≠2)
  have hRO : r.scanRem≠r.one := r.ne hcontrols (by decide : (1:Fin 9)≠3)
  have hOA : r.one≠r.scanAcc := r.ne hcontrols (by decide : (3:Fin 9)≠2)
  let P := ((M.setScalar r.base.addr.idx 0).setScalar r.scanRem n).setScalar r.scanAcc D
  have hSP : r.span≠r.base.addr.idx := r.ne hcontrols (by decide : (7:Fin 9)≠0)
  have hSetupGood : setManyGood B (scanSetup r D) M := by
    change 0≤B ∧ (M.setScalar r.base.addr.idx 0).scalar r.span≤B ∧ D≤B ∧ True
    rw [Registers.scalar_set_ne _ hSP]
    exact ⟨Nat.zero_le _,hM.scalar _,hD,trivial⟩
  have hSetup : Run B (setMany (scanSetup r D)) M P (setManyCost (scanSetup r D)) := by
    simpa only [scanSetup,setManyState,Expr.eval,Registers.scalar_set_ne _ hSP,hSpan,P] using
      setMany_run (scanSetup r D) M B hSetupGood
  have hP := hSetup.bounded hM
  have hFr : SumFrame r.base.addr.idx r.scanRem r.scanAcc M P := ⟨by
    intro s hi hr ha
    simp [P,Registers.scalar_set_ne _ hi,Registers.scalar_set_ne _ hr,Registers.scalar_set_ne _ ha],rfl⟩
  have hFr' : SumFrame r.base.addr.idx r.scanRem r.scanAcc (M.setScalar r.base.addr.idx w.val) P :=
    ⟨fun s hi hr ha => (hFr.scalar s hi hr ha).trans (Registers.scalar_set_ne M hi _).symm,hFr.array⟩
  have hPI : P.scalar r.base.addr.idx=0 := by simp [P,Registers.scalar_set_ne _ hIR,Registers.scalar_set_ne _ hIA]
  have hPR : P.scalar r.scanRem=n := by simp [P,Registers.scalar_set_ne _ hRA]
  have hPA : P.scalar r.scanAcc=D := by simp [P]
  have hPO : P.scalar r.one=1 := by
    rw [hFr.scalar _ hIO.symm hRO.symm hOA,ho]
  have hData := h.transfer hd hg r.base G vs es t a x suffix c R (M.setScalar r.base.addr.idx w.val) P B w j
    r.scanRem r.scanAcc hP hPI hFr' hne
  obtain ⟨Z,u,hu,hZ,hZb,hZF,hAcc⟩ := loop_run hd hg r.base G hw vs es hCounts t a x suffix c R m P B j
    r.scanRem r.one r.scanAcc hData hQ hB hIR hIO hRO hIA hRA hOA hne hPI hPR hPO hPA
  have hFZ : SumFrame r.base.addr.idx r.scanRem r.scanAcc M Z :=
    ⟨fun s hi hr ha => (hZF.scalar s hi hr ha).trans (hFr.scalar s hi hr ha),hZF.array.trans hFr.array⟩
  let L := scanIncidenceLayout hd hg G hw vs es hCounts
  let z := MeasurementTable.measurementCast (groupMeasurements L R t a x (c,m))
  have hs (s : S) (hs : s∈staticScalars r.base) : Z.scalar s=P.scalar s :=
    hZF.scalar _ (hne _ hs).1 (hne _ hs).2.1 (hne _ hs).2.2
  have hZg : Z.scalar r.base.group=a.val := (hs _ (by simp [staticScalars])).trans hData.group
  have hZc : Z.scalar r.base.targetCopy=c.val := (hs _ (by simp [staticScalars])).trans hData.targetCopy
  have hZb' : Z.scalar r.copies=b := (hFZ.scalar _
    (r.ne hcontrols (by decide : (6:Fin 9)≠0)) (r.ne hcontrols (by decide : (6:Fin 9)≠1))
    (r.ne hcontrols (by decide : (6:Fin 9)≠2))).trans hCopies
  have hZf : Z.scalar r.flag=flag.toNat := (hFZ.scalar _
    (r.ne hcontrols (by decide : (5:Fin 9)≠0)) (r.ne hcontrols (by decide : (5:Fin 9)≠1))
    (r.ne hcontrols (by decide : (5:Fin 9)≠2))).trans hf
  obtain ⟨hCG,hCV⟩ := comparison_eval r R a c m y z Z B hZb hOne hZg hZc hZb' hAcc
    (by simpa [hFZ.array] using hWord) flag hZf
  have he : z=MeasurementTable.measurementCast (y a (c,m))↔groupMeasurements L R t a x (c,m)=y a (c,m) :=
    ⟨fun he => Subtype.ext (congrArg (fun u : MeasurementValue D => u.val) he),fun he => congrArg MeasurementTable.measurementCast he⟩
  have hCV' : (compareExpr r E mi.val).eval Z=
      (flag && decide (groupMeasurements L R t a x (c,m)=y a (c,m))).toNat := by
    rw [hCV]
    simp only [he]
  let N := Z.setScalar r.flag ((flag && decide (groupMeasurements L R t a x (c,m)=y a (c,m))).toNat)
  have hComp : Run B (.set r.flag (compareExpr r E mi.val)) Z N ((compareExpr r E mi.val).slots+1) := by
    simpa only [N,hCV'] using Run.set Z r.flag (compareExpr r E mi.val) hCG
  have hNb := hComp.bounded hZb
  refine ⟨N,setManyCost (scanSetup r D)+(u+((compareExpr r E mi.val).slots+1)),?_,
    Run.seq hSetup (Run.seq hZ hComp),hNb,⟨?_,hFZ.array⟩,?_⟩
  · change setManyCost (scanSetup r D)+(u+((compareExpr r E mi.val).slots+1))≤
      setManyCost (scanSetup r D)+(((term r.base D t.val mi.val).slots+14)*n+1)+(compareExpr r E mi.val).slots+1
    change u≤((term r.base D t.val mi.val).slots+14)*n+1 at hu
    omega
  · intro s hi hr ha hf'
    rw [show N.scalar s=Z.scalar s from Registers.scalar_set_ne Z hf' _]
    exact hFZ.scalar s hi hr ha
  · simp [N,L]

end TruthMines.Core.Complexity.SubexponentialSAT.MeasurementMachine
