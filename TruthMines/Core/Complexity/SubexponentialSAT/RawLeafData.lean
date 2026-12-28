module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafAllocate

/-! The prepared sparse leaf, independent of the prime modulus.
All schedule and coefficient arrays are the actual computed data and
can be reused during the finite prime scan. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression GroupLabel
open scoped Polynomial

def rawScalars : List Scalar := [variableCount,literalCount,factorCount,slotCount,copies,polyLength,one]
def rawArrays : List Buffer := groupCountTable::baseArrays

structure RawLeafFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s∈rawScalars,N.scalar s=M.scalar s
  array : ∀ a∈rawArrays,N.array a=M.array a

structure RawLeafData {d k Q g b : ℕ} (C : Context d k Q g b) (R J B : ℕ) (M : Registers Scalar Buffer) : Prop where
  bounded : BoundedLanguage.Bounded B M
  variables' : M.scalar variableCount=d
  literals : M.scalar literalCount=2*d
  factors : M.scalar factorCount=(clauseBase (2*d))^k
  span : M.scalar slotCount=(clauseBase (2*d))^k*(2*d)
  copies' : M.scalar copies=b
  length : M.scalar polyLength=J
  one' : M.scalar one=1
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
  counts : ArraySpec (bucketPrefix (fun _ : Fin (Q*d) => true) (groupCode C.hd C.vs) (Q*d)) (M.array groupCountTable)
  localMagnitude : ArraySpec (fun j => (CoefficientTable.localValue (Q:=Q) C.hg R j).natAbs) (M.array localMagnitudes)
  localSign : ArraySpec (fun j => negativeBit (CoefficientTable.localValue (Q:=Q) C.hg R j)) (M.array localSigns)
  taylorMagnitude : ArraySpec (fun j => (CoefficientTable.taylorValue (Q:=Q) C.hg R j).natAbs) (M.array taylorMagnitudes)
  taylorSign : ArraySpec (fun j => negativeBit (CoefficientTable.taylorValue (Q:=Q) C.hg R j)) (M.array taylorSigns)
  exceptionMagnitude : ArraySpec (fun j => (ExceptionalMachine.value (Q:=Q) C.hg R j).natAbs) (M.array exceptionMagnitudes)
  exceptionSign : ArraySpec (fun j => negativeBit (ExceptionalMachine.value (Q:=Q) C.hg R j)) (M.array exceptionSigns)
  modeMagnitude : ArraySpec (fun j => (MeasurementMachine.modeValue (Q:=Q) C.hg R j).natAbs) (M.array modeMagnitudes)
  modeSign : ArraySpec (fun j => negativeBit (MeasurementMachine.modeValue (Q:=Q) C.hg R j)) (M.array modeSigns)
  boundQ : Q≤B
  boundD : (g*g)^Q≤B
  boundG : g≤B
  boundTable : ((Q*((g*g)^Q))*((g*g)^Q))*(2*R+1)≤B
  boundR : 2*R+1≤B
  boundMeasurement : 2*(2*((g*g)^Q)+1)≤B
  boundCopies : g*b≤B
  boundModes : (exceptionalModes (Fin g) Q R).card≤B
  boundWord : measureWordSize g Q b R≤B
  boundJets : Q*J≤B
  boundScale : localScale (α:=Fin g) (Q:=Q) R≤B

theorem RawLeafData.reframe {d k Q g b R J B : ℕ} {C : Context d k Q g b}
    {M N : Registers Scalar Buffer} (h : RawLeafData C R J B M)
    (hN : BoundedLanguage.Bounded B N) (hf : RawLeafFrame M N) : RawLeafData C R J B N := by
  refine ⟨hN,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    h.boundQ,h.boundD,h.boundG,h.boundTable,h.boundR,h.boundMeasurement,h.boundCopies,h.boundModes,h.boundWord,h.boundJets,h.boundScale⟩
  · exact (hf.scalar variableCount (by decide)).trans h.variables'
  · exact (hf.scalar literalCount (by decide)).trans h.literals
  · exact (hf.scalar factorCount (by decide)).trans h.factors
  · exact (hf.scalar slotCount (by decide)).trans h.span
  · exact (hf.scalar copies (by decide)).trans h.copies'
  · exact (hf.scalar polyLength (by decide)).trans h.length
  · exact (hf.scalar one (by decide)).trans h.one'
  · simpa [hf.array family (by decide)] using h.family'
  · simpa [hf.array bitmap (by decide)] using h.active
  · simpa [hf.array labels (by decide)] using h.label
  · simpa [hf.array ranks (by decide)] using h.rankLength
  · simpa [hf.array ranks (by decide)] using h.rankValue
  · simpa [hf.array varColors (by decide)] using h.vTable
  · simpa [hf.array factorColors (by decide)] using h.eTable
  · simpa [hf.array groupRanks (by decide)] using h.groupRanks'
  · simpa [hf.array groupCountTable (by decide)] using h.counts
  · simpa [hf.array localMagnitudes (by decide)] using h.localMagnitude
  · simpa [hf.array localSigns (by decide)] using h.localSign
  · simpa [hf.array taylorMagnitudes (by decide)] using h.taylorMagnitude
  · simpa [hf.array taylorSigns (by decide)] using h.taylorSign
  · simpa [hf.array exceptionMagnitudes (by decide)] using h.exceptionMagnitude
  · simpa [hf.array exceptionSigns (by decide)] using h.exceptionSign
  · simpa [hf.array modeMagnitudes (by decide)] using h.modeMagnitude
  · simpa [hf.array modeSigns (by decide)] using h.modeSign

theorem RawLeafData.toBase {d k Q g b R p J B : ℕ} {C : Context d k Q g b} {M : Registers Scalar Buffer}
    (h : RawLeafData C R J B M) (hp : M.scalar modulus=p)
    (hs : M.scalar scale=((localScale (α:=Fin g) (Q:=Q) R : ℕ) : ZMod p).val)
    (hB : (p+1)^2≤B) : BaseData C R p J B M :=
  ⟨h.bounded,h.variables',h.literals,h.factors,h.span,h.copies',hp,h.length,h.one',hs,h.family',h.active,h.label,h.rankLength,
    h.rankValue,h.vTable,h.eTable,h.groupRanks',h.localMagnitude,h.localSign,h.taylorMagnitude,h.taylorSign,h.exceptionMagnitude,
    h.exceptionSign,h.modeMagnitude,h.modeSign,h.boundQ,by nlinarith,hB,h.boundD,h.boundG,h.boundTable,h.boundR,h.boundMeasurement⟩

theorem RawLeafFrame.trans {M N P : Registers Scalar Buffer} (h : RawLeafFrame M N) (h' : RawLeafFrame N P) : RawLeafFrame M P :=
  ⟨fun s hs => (h'.scalar s hs).trans (h.scalar s hs),fun a ha => (h'.array a ha).trans (h.array a ha)⟩

theorem rawSet {M : Registers Scalar Buffer} {s : Scalar} (v : ℕ) (hs : s∉rawScalars) : RawLeafFrame M (M.setScalar s v) := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro a ha
  have hn : a≠s := fun he => hs (he.symm ▸ ha)
  exact Registers.scalar_set_ne _ hn _

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
