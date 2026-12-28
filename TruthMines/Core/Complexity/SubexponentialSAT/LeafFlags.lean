module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafSumUpdate

/-! Test support admissibility and every exceptional measurement of
the current assignment in the actual finite register machine. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression
open scoped Classical

def measureIndex : Scalar := 50
def measureCopy : Scalar := 51
def measureModulus : Scalar := 52
def measureRem : Scalar := 53
def measureAcc : Scalar := 54
def measureCopyRem : Scalar := 55
def measureFlag : Scalar := 56
def admissibleIndex : Scalar := 57
def admissibleRem : Scalar := 58
def admissibleFlag : Scalar := 59
def accepted : Scalar := 60

def measurementRoles : MeasurementMachine.Roles Scalar Buffer :=
  ⟨⟨measureIndex,literalCount,variableCount,factorCount⟩,measureCopy,group,measureModulus,
    bitmap,labels,ranks,varColors,factorColors,groupRanks,assignment,modeMagnitudes,modeSigns⟩
def agreementRoles : MeasurementMachine.AgreementRoles Scalar Buffer :=
  ⟨measurementRoles,measureRem,measureAcc,one,measureCopyRem,measureFlag,copies,slotCount,measurements⟩
def admissibleRoles : GroupAdmissibleMachine.Roles Scalar Buffer :=
  ⟨admissibleIndex,variableCount,group,varColors,groupRanks,assignment,support⟩

def admissibleSetup : List (Scalar×Expr Scalar Buffer) :=
  [(admissibleIndex,.constant 0),(admissibleRem,.reg variableCount),(admissibleFlag,.reg one)]
def measurementSetup (D : ℕ) : List (Scalar×Expr Scalar Buffer) :=
  [(measureCopy,.constant 0),(measureModulus,.constant (2*D+1)),(measureFlag,.reg one)]

def flagExpr : Expr Scalar Buffer :=
  .binary .mul (.binary .eq (.reg admissibleFlag) (.reg one)) (.reg measureFlag)

def flagsCompute (D E t : ℕ) : Stmt Scalar Buffer :=
  .seq (setMany admissibleSetup) (.seq
    (GroupAdmissibleMachine.loop admissibleRoles t admissibleRem one admissibleFlag) (.seq
      (setMany (measurementSetup D)) (.seq
        (MeasurementMachine.allModes agreementRoles D E t) (.set accepted flagExpr))))

def flagCost (D E t d K b : ℕ) : ℕ :=
  setManyCost admissibleSetup+((GroupAdmissibleMachine.term admissibleRoles t).slots+12)*d+1+
    setManyCost (measurementSetup D)+(univ : Finset (Fin E)).sup
      (fun j => MeasurementMachine.modeCost agreementRoles D E t j.val K b)*E+1+flagExpr.slots+1

def flagModified : List Scalar :=
  [admissibleIndex,admissibleRem,admissibleFlag,measureCopy,measureModulus,measureFlag,accepted]++
    agreementRoles.modified

structure FlagFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s∉flagModified→N.scalar s=M.scalar s
  array : N.array=M.array

theorem flagsCompute_run {d k Q g b R p J B : ℕ} (C : Context d k Q g b) (G : GroupContext C R)
    (M : Registers Scalar Buffer) (h : BaseData C R p J B M)
    (hGroup : M.scalar group=G.a.val)
    (hDigit : ArraySpec (paddedGroupBit C.hd C.hg C.vs G.t G.a G.x G.suffix) (M.array assignment))
    (hSupport : M.array support=supportPairWord G.H G.U)
    (hMeasure : ArraySpec (MeasurementTable.value R G.y) (M.array measurements)) :
    let D := (g*g)^Q
    let E := (exceptionalModes (Fin g) Q R).card
    let K := (clauseBase (2*d))^k*(2*d)
    ∃ N u,u≤flagCost D E G.t.val d K b ∧ Run B (flagsCompute D E G.t.val) M N u ∧
      BoundedLanguage.Bounded B N ∧ FlagFrame M N ∧
      N.scalar accepted=(decide (groupAdmissible C.L G.t G.H G.a G.x ∧ groupMeasurements C.L R G.t G.a G.x=G.y G.a)).toNat := by
  dsimp only
  let D := (g*g)^Q
  let E := (exceptionalModes (Fin g) Q R).card
  let K := (clauseBase (2*d))^k*(2*d)
  let V := ((M.setScalar admissibleIndex 0).setScalar admissibleRem d).setScalar admissibleFlag 1
  have hAG : setManyGood B admissibleSetup M := by
    change 0≤B ∧ (M.setScalar admissibleIndex 0).scalar variableCount≤B ∧
      ((M.setScalar admissibleIndex 0).setScalar admissibleRem ((M.setScalar admissibleIndex 0).scalar variableCount)).scalar one≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : variableCount≠admissibleIndex),
      Registers.scalar_set_ne _ (by decide : one≠admissibleRem),Registers.scalar_set_ne _ (by decide : one≠admissibleIndex)]
    exact ⟨Nat.zero_le _,h.bounded.scalar _,h.bounded.scalar _,trivial⟩
  have hV : Run B (setMany admissibleSetup) M V (setManyCost admissibleSetup) := by
    simpa only [V,admissibleSetup,setManyState,Expr.eval,Registers.scalar_set_ne _ (by decide : variableCount≠admissibleIndex),
      Registers.scalar_set_ne _ (by decide : one≠admissibleRem),Registers.scalar_set_ne _ (by decide : one≠admissibleIndex),
      h.variables',h.one'] using setMany_run admissibleSetup M B hAG
  have hVb := hV.bounded h.bounded
  have hVF (s : Scalar) (h1 : s≠admissibleIndex) (h2 : s≠admissibleRem) (h3 : s≠admissibleFlag) : V.scalar s=M.scalar s := by
    simp [V,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2,Registers.scalar_set_ne _ h3]
  have hVI : V.scalar admissibleIndex=0 := by simp [V,Registers.scalar_set_ne _ (by decide : admissibleIndex≠admissibleRem),
    Registers.scalar_set_ne _ (by decide : admissibleIndex≠admissibleFlag)]
  have hVR : V.scalar admissibleRem=d := by simp [V,Registers.scalar_set_ne _ (by decide : admissibleRem≠admissibleFlag)]
  have hVA : V.scalar admissibleFlag=1 := by simp [V]
  obtain ⟨W,u,hu,hW,hWb,hWF,hWA⟩ := GroupAdmissibleMachine.loop_run C.hd C.hg admissibleRoles C.vs G.t G.a G.x G.suffix G.H G.U V B
    admissibleRem one admissibleFlag hVb (by have := h.boundMeasurement; omega) h.boundQ hVI
    ((hVF variableCount (by decide) (by decide) (by decide)).trans h.variables')
    ((hVF group (by decide) (by decide) (by decide)).trans hGroup) hVR
    ((hVF one (by decide) (by decide) (by decide)).trans h.one') hVA h.vTable h.groupRanks' hDigit hSupport
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hWS (s : Scalar) (h1 : s≠admissibleIndex) (h2 : s≠admissibleRem) (h3 : s≠admissibleFlag) : W.scalar s=M.scalar s :=
    (hWF.scalar s h1 h2 h3).trans (hVF s h1 h2 h3)
  have hWArr : W.array=M.array := hWF.array
  have hMO : W.scalar one=1 := (hWS one (by decide) (by decide) (by decide)).trans h.one'
  let X := ((W.setScalar measureCopy 0).setScalar measureModulus (2*D+1)).setScalar measureFlag 1
  have hMG : setManyGood B (measurementSetup D) W := by
    change 0≤B ∧ 2*D+1≤B ∧ ((W.setScalar measureCopy 0).setScalar measureModulus (2*D+1)).scalar one≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : one≠measureModulus),Registers.scalar_set_ne _ (by decide : one≠measureCopy)]
    exact ⟨Nat.zero_le _,by have := h.boundMeasurement; dsimp [D]; omega,hWb.scalar _,trivial⟩
  have hX : Run B (setMany (measurementSetup D)) W X (setManyCost (measurementSetup D)) := by
    simpa only [X,measurementSetup,setManyState,Expr.eval,Registers.scalar_set_ne _ (by decide : one≠measureModulus),
      Registers.scalar_set_ne _ (by decide : one≠measureCopy),hMO] using setMany_run (measurementSetup D) W B hMG
  have hXb := hX.bounded hWb
  have hXF (s : Scalar) (h1 : s≠measureCopy) (h2 : s≠measureModulus) (h3 : s≠measureFlag) : X.scalar s=W.scalar s := by
    simp [X,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2,Registers.scalar_set_ne _ h3]
  have hXS (s : Scalar) (h1 : s≠measureCopy) (h2 : s≠measureModulus) (h3 : s≠measureFlag)
      (h4 : s≠admissibleIndex) (h5 : s≠admissibleRem) (h6 : s≠admissibleFlag) : X.scalar s=M.scalar s :=
    (hXF s h1 h2 h3).trans (hWS s h4 h5 h6)
  have hXCopy : X.scalar measureCopy=0 := by simp [X,Registers.scalar_set_ne _ (by decide : measureCopy≠measureModulus),
    Registers.scalar_set_ne _ (by decide : measureCopy≠measureFlag)]
  have hXM : X.scalar measureModulus=2*D+1 := by simp [X,Registers.scalar_set_ne _ (by decide : measureModulus≠measureFlag)]
  have hXFlag : X.scalar measureFlag=true.toNat := by simp [X]
  let w := (incidenceSlot (k:=k) C.hd C.G C.hw C.ref).val
  have hwB : w.val≤B := w.isLt.le.trans (h.span ▸ h.bounded.scalar slotCount)
  have hb : 0<b := (C.L.copy C.ref).isLt.pos
  let Y := X.setScalar measureIndex w.val
  have hYb := hXb.setScalar measureIndex _ hwB
  have hYS (s : Scalar) (h0 : s≠measureIndex) (h1 : s≠measureCopy) (h2 : s≠measureModulus) (h3 : s≠measureFlag)
      (h4 : s≠admissibleIndex) (h5 : s≠admissibleRem) (h6 : s≠admissibleFlag) : Y.scalar s=M.scalar s :=
    (Registers.scalar_set_ne _ h0 _).trans (hXS s h1 h2 h3 h4 h5 h6)
  have hYArr : Y.array=M.array := hWArr
  have hD : MeasurementMachine.Data C.hd C.hg measurementRoles C.G C.vs C.es G.t G.a G.x G.suffix ⟨0,hb⟩ R Y B w := by
    refine ⟨⟨hYb,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [hYArr,measurementRoles] using h.vTable
    · simpa [hYArr,measurementRoles] using h.eTable
    · simp [Y,measurementRoles]
    · exact (hYS literalCount (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.literals
    · exact (hYS variableCount (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.variables'
    · exact (hYS factorCount (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.factors
    · simpa [Y,measurementRoles,Registers.scalar_set_ne _ (by decide : measureCopy≠measureIndex)] using hXCopy
    · exact (hYS group (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hGroup
    · simpa [Y,measurementRoles,Registers.scalar_set_ne _ (by decide : measureModulus≠measureIndex),D] using hXM
    · simpa [hYArr,measurementRoles] using h.active
    · simpa [hYArr,measurementRoles] using h.label
    · simpa [hYArr,measurementRoles] using h.rankLength
    · simpa [hYArr,measurementRoles] using h.rankValue
    · simpa [hYArr,measurementRoles] using h.groupRanks'
    · simpa [hYArr,measurementRoles] using hDigit
    · simpa [hYArr,measurementRoles] using h.modeMagnitude
    · simpa [hYArr,measurementRoles] using h.modeSign
  have hFixed : ∀ s∈agreementRoles.fixed,s∉agreementRoles.modified := by
    intro s hs
    simp only [MeasurementMachine.AgreementRoles.fixed,agreementRoles,measurementRoles,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨Z,v,hv,hZ,hZb,hZF,hZA⟩ := MeasurementMachine.allModes_run C.hd C.hg hb agreementRoles C.G C.hw C.vs C.es C.counts
    G.t G.a G.x G.suffix R X B w hD hXb (by decide) hFixed h.boundQ h.boundMeasurement
    ((hXS slotCount (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.span)
    ((hXS copies (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.copies')
    ((hXS one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.one') true hXFlag G.y
    (by simpa [X,hWArr,agreementRoles] using hMeasure)
  have hZAdm : Z.scalar admissibleFlag=1↔groupAdmissible C.L G.t G.H G.a G.x := by
    rw [hZF.scalar admissibleFlag (by decide),hXF admissibleFlag (by decide) (by decide) (by decide)]
    exact hWA
  have hZMeas : Z.scalar measureFlag=(decide (groupMeasurements C.L R G.t G.a G.x=G.y G.a)).toNat := by
    by_cases hm : groupMeasurements C.L R G.t G.a G.x=G.y G.a
    · have hm' : groupMeasurements (scanIncidenceLayout C.hd C.hg C.G C.hw C.vs C.es C.counts) R G.t G.a G.x=G.y G.a := hm
      simpa only [hm,decide_true,Bool.toNat_true] using (show Z.scalar measureFlag=1 by simpa [agreementRoles,hm'] using hZA)
    · have hm' : ¬groupMeasurements (scanIncidenceLayout C.hd C.hg C.G C.hw C.vs C.es C.counts) R G.t G.a G.x=G.y G.a := hm
      simpa only [hm,decide_false,Bool.toNat_false] using (show Z.scalar measureFlag=0 by simpa [agreementRoles,hm'] using hZA)
  have hZone : Z.scalar one=1 := (hZF.scalar one (by decide)).trans
    ((hXS one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.one')
  have hEq := eq_good (A:=Buffer) (.reg admissibleFlag) (.reg one) Z B (hZb.scalar _) (hZb.scalar _) (hZone ▸ hZb.scalar one)
  have hEqV : (Expr.binary .eq (.reg admissibleFlag) (.reg one) : Expr Scalar Buffer).eval Z=
      (decide (groupAdmissible C.L G.t G.H G.a G.x)).toNat := by
    change (if Z.scalar admissibleFlag=Z.scalar one then 1 else 0)=_
    rw [hZone]
    by_cases ha : groupAdmissible C.L G.t G.H G.a G.x <;> simp [hZAdm,ha]
  have hValue : flagExpr.eval Z=(decide (groupAdmissible C.L G.t G.H G.a G.x ∧ groupMeasurements C.L R G.t G.a G.x=G.y G.a)).toNat := by
    change (Expr.binary .eq (.reg admissibleFlag) (.reg one) : Expr Scalar Buffer).eval Z*Z.scalar measureFlag=_
    rw [hEqV,hZMeas]
    by_cases h1 : groupAdmissible C.L G.t G.H G.a G.x <;>
      by_cases h2 : groupMeasurements C.L R G.t G.a G.x=G.y G.a <;> simp [h1,h2]
  have hGood : flagExpr.Good B Z := ⟨hEq,hZb.scalar _,by
    change flagExpr.eval Z≤B
    rw [hValue]; cases decide (groupAdmissible C.L G.t G.H G.a G.x ∧ groupMeasurements C.L R G.t G.a G.x=G.y G.a) <;>
      simp [show 1≤B from hZone ▸ hZb.scalar one]⟩
  let N := Z.setScalar accepted (flagExpr.eval Z)
  have hN := Run.set Z accepted flagExpr hGood
  refine ⟨N,setManyCost admissibleSetup+(u+(setManyCost (measurementSetup D)+(v+(flagExpr.slots+1)))),?_,
    Run.seq hV (Run.seq hW (Run.seq hX (Run.seq hZ hN))),hN.bounded hZb,?_,?_⟩
  · unfold flagCost
    dsimp only [D,E,K]
    omega
  · refine ⟨?_,?_⟩
    · intro s hs
      simp only [flagModified,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
      rw [show N.scalar s=Z.scalar s from Registers.scalar_set_ne _ hs.1.2.2.2.2.2.2 _,
        hZF.scalar s hs.2]
      exact hXS s hs.1.2.2.2.1 hs.1.2.2.2.2.1 hs.1.2.2.2.2.2.1 hs.1.1 hs.1.2.1 hs.1.2.2.1
    · exact hZF.array.trans hWArr
  · simp [N,hValue]

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
