module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafGroupProduct
public import TruthMines.Core.Complexity.SubexponentialSAT.MeasurementAgreementModes
public import TruthMines.Core.Complexity.SubexponentialSAT.GroupAdmissibleLoop

/-! Shared leaf arrays independent of the candidate assignment,
support pair, and measurement word. This invariant lets the outer
enumerations vary only their own physical buffers. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression
open scoped Polynomial Classical

def baseScalars : List Scalar := [variableCount,literalCount,factorCount,slotCount,copies,modulus,polyLength,one,scale]
def baseArrays : List Buffer :=
  [family,bitmap,labels,ranks,varColors,factorColors,groupRanks,localMagnitudes,localSigns,
    taylorMagnitudes,taylorSigns,exceptionMagnitudes,exceptionSigns,modeMagnitudes,modeSigns]

structure BaseFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s∈baseScalars,N.scalar s=M.scalar s
  array : ∀ a∈baseArrays,N.array a=M.array a

structure BaseData {d k Q g b : ℕ} (C : Context d k Q g b)
    (R p J B : ℕ) (M : Registers Scalar Buffer) : Prop where
  bounded : BoundedLanguage.Bounded B M
  variables' : M.scalar variableCount=d
  literals : M.scalar literalCount=2*d
  factors : M.scalar factorCount=(clauseBase (2*d))^k
  span : M.scalar slotCount=(clauseBase (2*d))^k*(2*d)
  copies' : M.scalar copies=b
  prime : M.scalar modulus=p
  length : M.scalar polyLength=J
  one' : M.scalar one=1
  scale' : M.scalar scale=((localScale (α:=Fin g) (Q:=Q) R : ℕ) : ZMod p).val
  family' : FamilyBits k (indexedFamily C.G) (M.array family)
  active : ArraySpec (fun j => (rectActive (k:=k) C.G j).toNat) (M.array bitmap)
  label : ArraySpec (fun j => (rectLabel C.hd C.hg C.vs C.es j).val) (M.array labels)
  rankLength : (M.array ranks).length=(clauseBase (2*d))^k*(2*d)
  rankValue : ∀ j : Fin ((clauseBase (2*d))^k*(2*d)),rectActive (k:=k) C.G j=true →
    (M.array ranks)[j.val]?.getD 0=bucketPrefix (rectActive (k:=k) C.G) (rectLabel C.hd C.hg C.vs C.es) j.val
      (rectLabel C.hd C.hg C.vs C.es j)
  vTable : ArraySpec (tableAt C.hd C.vs) (M.array varColors)
  eTable : ArraySpec (tableAt (show 0<(clauseBase (2*d))^k by unfold clauseBase; positivity) C.es) (M.array factorColors)
  groupRanks' : ArraySpec (groupRankAt C.hd C.vs) (M.array groupRanks)
  localMagnitude : ArraySpec (fun j => (CoefficientTable.localValue (Q:=Q) C.hg R j).natAbs) (M.array localMagnitudes)
  localSign : ArraySpec (fun j => negativeBit (CoefficientTable.localValue (Q:=Q) C.hg R j)) (M.array localSigns)
  taylorMagnitude : ArraySpec (fun j => (CoefficientTable.taylorValue (Q:=Q) C.hg R j).natAbs) (M.array taylorMagnitudes)
  taylorSign : ArraySpec (fun j => negativeBit (CoefficientTable.taylorValue (Q:=Q) C.hg R j)) (M.array taylorSigns)
  exceptionMagnitude : ArraySpec (fun j => (ExceptionalMachine.value (Q:=Q) C.hg R j).natAbs) (M.array exceptionMagnitudes)
  exceptionSign : ArraySpec (fun j => negativeBit (ExceptionalMachine.value (Q:=Q) C.hg R j)) (M.array exceptionSigns)
  modeMagnitude : ArraySpec (fun j => (MeasurementMachine.modeValue (Q:=Q) C.hg R j).natAbs) (M.array modeMagnitudes)
  modeSign : ArraySpec (fun j => negativeBit (MeasurementMachine.modeValue (Q:=Q) C.hg R j)) (M.array modeSigns)
  boundQ : Q≤B
  boundP : 2*p≤B
  boundSquare : (p+1)^2≤B
  boundD : (g*g)^Q≤B
  boundG : g≤B
  boundTable : ((Q*((g*g)^Q))*((g*g)^Q))*(2*R+1)≤B
  boundR : 2*R+1≤B
  boundMeasurement : 2*(2*((g*g)^Q)+1)≤B

theorem BaseData.reframe {d k Q g b R p J B : ℕ} {C : Context d k Q g b} {M N : Registers Scalar Buffer}
    (h : BaseData C R p J B M) (hN : BoundedLanguage.Bounded B N) (hF : BaseFrame M N) : BaseData C R p J B N := by
  refine ⟨hN,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    h.boundQ,h.boundP,h.boundSquare,h.boundD,h.boundG,h.boundTable,h.boundR,h.boundMeasurement⟩
  · exact (hF.scalar variableCount (by decide)).trans h.variables'
  · exact (hF.scalar literalCount (by decide)).trans h.literals
  · exact (hF.scalar factorCount (by decide)).trans h.factors
  · exact (hF.scalar slotCount (by decide)).trans h.span
  · exact (hF.scalar copies (by decide)).trans h.copies'
  · exact (hF.scalar modulus (by decide)).trans h.prime
  · exact (hF.scalar polyLength (by decide)).trans h.length
  · exact (hF.scalar one (by decide)).trans h.one'
  · exact (hF.scalar scale (by decide)).trans h.scale'
  · simpa [hF.array family (by decide)] using h.family'
  · simpa [hF.array bitmap (by decide)] using h.active
  · simpa [hF.array labels (by decide)] using h.label
  · simpa [hF.array ranks (by decide)] using h.rankLength
  · simpa [hF.array ranks (by decide)] using h.rankValue
  · simpa [hF.array varColors (by decide)] using h.vTable
  · simpa [hF.array factorColors (by decide)] using h.eTable
  · simpa [hF.array groupRanks (by decide)] using h.groupRanks'
  · simpa [hF.array localMagnitudes (by decide)] using h.localMagnitude
  · simpa [hF.array localSigns (by decide)] using h.localSign
  · simpa [hF.array taylorMagnitudes (by decide)] using h.taylorMagnitude
  · simpa [hF.array taylorSigns (by decide)] using h.taylorSign
  · simpa [hF.array exceptionMagnitudes (by decide)] using h.exceptionMagnitude
  · simpa [hF.array exceptionSigns (by decide)] using h.exceptionSign
  · simpa [hF.array modeMagnitudes (by decide)] using h.modeMagnitude
  · simpa [hF.array modeSigns (by decide)] using h.modeSign

theorem BaseData.input {d k Q g b R p J B : ℕ} {C : Context d k Q g b} (G : GroupContext C R)
    {M : Registers Scalar Buffer} (h : BaseData C R p J B M)
    (hGroup : M.scalar group=G.a.val)
    (hDigit : ArraySpec (paddedGroupBit C.hd C.hg C.vs G.t G.a G.x G.suffix) (M.array assignment))
    (hSupport : M.array support=supportPairWord G.H G.U)
    (hMeasure : ArraySpec (MeasurementTable.value R G.y) (M.array measurements)) :
    InputData C G p J B M := by
  let w := (incidenceSlot (k:=k) C.hd C.G C.hw C.ref).val
  let L := C.L
  let V := LiteralPolynomialMachine.referenceState C.hd C.hg literalRoles C.G C.hw C.vs C.es C.counts G.t C.ref w M
  have hwB : w.val≤B := w.isLt.le.trans (h.span ▸ h.bounded.scalar slotCount)
  have hbB : b≤B := h.copies' ▸ h.bounded.scalar copies
  have hV : BoundedLanguage.Bounded B V :=
    (((h.bounded.setScalar localRoles.targetLabel _ ((labelPack C.hg (L.label C.ref)).isLt.le.trans h.boundD)).setScalar
      localRoles.targetCopy _ ((L.copy C.ref).isLt.le.trans hbB)).setScalar
      localRoles.targetColor _ ((C.es (factorCode C.G C.hw C.ref.1) G.t).isLt.le.trans h.boundG)).setScalar _ _ hwB
  have hSc (s : Scalar) (hs1 : s≠localRoles.targetLabel) (hs2 : s≠localRoles.targetCopy)
      (hs3 : s≠localRoles.targetColor) (hs4 : s≠localRoles.addr.idx) : V.scalar s=M.scalar s := by
    simp [V,LiteralPolynomialMachine.referenceState,LiteralPolynomialMachine.prepared,literalRoles,shiftRoles,shiftCoeffRoles,
      Registers.scalar_set_ne _ hs1,Registers.scalar_set_ne _ hs2,Registers.scalar_set_ne _ hs3,Registers.scalar_set_ne _ hs4]
  have hRef : LocalFormMachine.Data (p:=p) C.hd C.hg localRoles C.G C.hw C.vs C.es C.counts G.t G.a G.x G.suffix C.ref R V B w := by
    refine ⟨⟨hV,h.vTable,h.eTable,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,h.active,h.label,h.rankLength,h.rankValue,
      h.groupRanks',hDigit,h.localMagnitude,h.localSign⟩
    · simp [V,LiteralPolynomialMachine.referenceState,literalRoles,shiftRoles,shiftCoeffRoles]
    · exact (hSc literalCount (by decide) (by decide) (by decide) (by decide)).trans h.literals
    · exact (hSc variableCount (by decide) (by decide) (by decide) (by decide)).trans h.variables'
    · exact (hSc factorCount (by decide) (by decide) (by decide) (by decide)).trans h.factors
    · simp [V,LiteralPolynomialMachine.referenceState,LiteralPolynomialMachine.prepared,literalRoles,shiftRoles,shiftCoeffRoles,
        Registers.scalar_set_ne _ (by decide : localRoles.targetLabel≠localRoles.targetCopy),
        Registers.scalar_set_ne _ (by decide : localRoles.targetLabel≠localRoles.targetColor),
        Registers.scalar_set_ne _ (by decide : localRoles.targetLabel≠localRoles.addr.idx)]
    · simp [V,LiteralPolynomialMachine.referenceState,LiteralPolynomialMachine.prepared,literalRoles,shiftRoles,shiftCoeffRoles,
        Registers.scalar_set_ne _ (by decide : localRoles.targetCopy≠localRoles.targetColor),
        Registers.scalar_set_ne _ (by decide : localRoles.targetCopy≠localRoles.addr.idx)]
    · simp [V,LiteralPolynomialMachine.referenceState,LiteralPolynomialMachine.prepared,literalRoles,shiftRoles,shiftCoeffRoles,
        Registers.scalar_set_ne _ (by decide : localRoles.targetColor≠localRoles.addr.idx)]
    · exact (hSc group (by decide) (by decide) (by decide) (by decide)).trans hGroup
    · exact (hSc modulus (by decide) (by decide) (by decide) (by decide)).trans h.prime
  exact ⟨h.bounded,hRef,h.variables',h.literals,h.factors,h.span,h.copies',hGroup,h.prime,h.length,h.one',h.scale',
    hSupport,h.taylorMagnitude,h.taylorSign,h.exceptionMagnitude,h.exceptionSign,hMeasure,h.boundQ,h.boundP,h.boundSquare,
    h.boundD,h.boundG,h.boundTable,h.boundR⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
