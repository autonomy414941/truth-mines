module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

/-! Mathematical and storage invariants of the separated leaf
evaluator. All coefficients and incidence positions are those of
the original dense clause family. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression
open scoped Polynomial Classical

structure Context (d k Q g b : ℕ) where
  hd : 0 < d
  hg : 0 < g
  G : ClauseFamily (Fin d×Bool)
  hw : ∀ c∈G,c.card≤k
  vs : Fin d→Fin Q→Fin g
  es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g
  counts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b
  ref : LiteralIndex G

noncomputable def Context.L {d k Q g b : ℕ} (c : Context d k Q g b) :
    IncidenceLayout (familyIncidences c.G).variableOf (familyIncidences c.G).clauseOf Q b (Fin g) :=
  scanIncidenceLayout c.hd c.hg c.G c.hw c.vs c.es c.counts

structure GroupContext {d k Q g b : ℕ} (C : Context d k Q g b) (R : ℕ) where
  t : Fin Q
  a : Fin g
  x : GroupVariables (fun v => C.vs v t) a→Bool
  suffix : Fin d→Bool
  H : Finset (Fin d)
  U : Finset (Fin d)
  sub : U⊆H
  y : Fin g→GroupMeasurements (Fin g) Q b R

noncomputable def GroupContext.shift {d k Q g b R : ℕ} {C : Context d k Q g b} (U : GroupContext C R)
    (p : ℕ) : LiteralIndex C.G→Polynomial (ZMod p) :=
  ringGroupedShift (familyIncidences C.G) C.L R U.t U.U U.a U.x U.y

def sourceScalars : List Scalar := [variableCount,literalCount,factorCount,slotCount,copies,group,modulus,polyLength,one,scale]
def sourceArrays : List Buffer := shiftRoles.readArrays

structure StaticFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s∈sourceScalars,N.scalar s=M.scalar s
  array : ∀ a∈sourceArrays,N.array a=M.array a

theorem StaticFrame.trans {M N P : Registers Scalar Buffer} (h : StaticFrame M N) (h' : StaticFrame N P) :
    StaticFrame M P :=
  ⟨fun s hs => (h'.scalar s hs).trans (h.scalar s hs),fun a ha => (h'.array a ha).trans (h.array a ha)⟩

structure InputData {d k Q g b R : ℕ} (C : Context d k Q g b) (G : GroupContext C R)
    (p J B : ℕ) (M : Registers Scalar Buffer) : Prop where
  bounded : BoundedLanguage.Bounded B M
  reference : LocalFormMachine.Data (p:=p) C.hd C.hg localRoles C.G C.hw C.vs C.es C.counts G.t G.a G.x G.suffix C.ref R
    (LiteralPolynomialMachine.referenceState C.hd C.hg literalRoles C.G C.hw C.vs C.es C.counts G.t C.ref
      (incidenceSlot (k:=k) C.hd C.G C.hw C.ref).val M) B (incidenceSlot (k:=k) C.hd C.G C.hw C.ref).val
  variables' : M.scalar variableCount=d
  literals : M.scalar literalCount=2*d
  factors : M.scalar factorCount=(clauseBase (2*d))^k
  span : M.scalar slotCount=(clauseBase (2*d))^k*(2*d)
  copies' : M.scalar copies=b
  group' : M.scalar group=G.a.val
  prime : M.scalar modulus=p
  length : M.scalar polyLength=J
  one' : M.scalar one=1
  scale' : M.scalar scale=((localScale (α:=Fin g) (Q:=Q) R : ℕ) : ZMod p).val
  support' : M.array support=supportPairWord G.H G.U
  taylorMagnitudes' : ArraySpec (fun j => (CoefficientTable.taylorValue (Q:=Q) C.hg R j).natAbs) (M.array taylorMagnitudes)
  taylorSigns' : ArraySpec (fun j => negativeBit (CoefficientTable.taylorValue (Q:=Q) C.hg R j)) (M.array taylorSigns)
  exceptionMagnitudes' : ArraySpec (fun j => (ExceptionalMachine.value (Q:=Q) C.hg R j).natAbs) (M.array exceptionMagnitudes)
  exceptionSigns' : ArraySpec (fun j => negativeBit (ExceptionalMachine.value (Q:=Q) C.hg R j)) (M.array exceptionSigns)
  measurements' : ArraySpec (MeasurementTable.value R G.y) (M.array measurements)
  boundQ : Q≤B
  boundP : 2*p≤B
  boundSquare : (p+1)^2≤B
  boundD : (g*g)^Q≤B
  boundG : g≤B
  boundTable : ((Q*((g*g)^Q))*((g*g)^Q))*(2*R+1)≤B
  boundR : 2*R+1≤B

theorem InputData.reframe {d k Q g b R : ℕ} {C : Context d k Q g b} {G : GroupContext C R}
    {p J B : ℕ} {M N : Registers Scalar Buffer} (h : InputData C G p J B M)
    (hN : BoundedLanguage.Bounded B N) (hF : StaticFrame M N) : InputData C G p J B N := by
  have hRef := LiteralPolynomialMachine.retarget C.hd C.hg literalRoles C.G C.hw C.vs C.es C.counts G.t G.a G.x G.suffix
    C.ref C.ref R M N B (incidenceSlot (k:=k) C.hd C.G C.hw C.ref).val h.reference hN h.boundD
    (h.copies' ▸ h.bounded.scalar _) h.boundG literal_inputs target_controls (by decide)
    (by
      intro s hs
      apply hF.scalar
      simp only [LiteralPolynomialMachine.inputScalars,literalRoles,shiftRoles,shiftCoeffRoles,localRoles,
        List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl <;> decide)
    (by
      intro z hz
      exact hF.array z (List.mem_append.mpr (Or.inl hz)))
  refine ⟨hN,hRef,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    h.boundQ,h.boundP,h.boundSquare,h.boundD,h.boundG,h.boundTable,h.boundR⟩
  · exact (hF.scalar variableCount (by decide)).trans h.variables'
  · exact (hF.scalar literalCount (by decide)).trans h.literals
  · exact (hF.scalar factorCount (by decide)).trans h.factors
  · exact (hF.scalar slotCount (by decide)).trans h.span
  · exact (hF.scalar copies (by decide)).trans h.copies'
  · exact (hF.scalar group (by decide)).trans h.group'
  · exact (hF.scalar modulus (by decide)).trans h.prime
  · exact (hF.scalar polyLength (by decide)).trans h.length
  · exact (hF.scalar one (by decide)).trans h.one'
  · exact (hF.scalar scale (by decide)).trans h.scale'
  · exact (hF.array support (by decide)).trans h.support'
  · simpa [hF.array taylorMagnitudes (by decide)] using h.taylorMagnitudes'
  · simpa [hF.array taylorSigns (by decide)] using h.taylorSigns'
  · simpa [hF.array exceptionMagnitudes (by decide)] using h.exceptionMagnitudes'
  · simpa [hF.array exceptionSigns (by decide)] using h.exceptionSigns'
  · simpa [hF.array measurements (by decide)] using h.measurements'

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
