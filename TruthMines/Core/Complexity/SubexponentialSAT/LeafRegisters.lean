module

public import TruthMines.Core.Complexity.SubexponentialSAT.LiteralRetarget
public import TruthMines.Core.Complexity.SubexponentialSAT.PolynomialProductUpdate

/-! Fixed register allocation for the separated leaf evaluator.
The register file and buffer names are independent of input size.
Nested loops share ordinary polynomial arithmetic scratch but
retain all outer counters and source arrays. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial

abbrev Scalar := Fin 512
abbrev Buffer := Fin 192

-- Common scalar data (0--15).
def variableCount : Scalar := 0
def literalCount : Scalar := 1
def factorCount : Scalar := 2
def slotCount : Scalar := 3
def incidenceCount : Scalar := 4
def copies : Scalar := 5
def group : Scalar := 6
def modulus : Scalar := 7
def polyLength : Scalar := 8
def one : Scalar := 9
def scale : Scalar := 10
def scalePower : Scalar := 11
def slot : Scalar := 12
def clause : Scalar := 13
def slotRem : Scalar := 14
def selected : Scalar := 15

-- Persistent source buffers.
def family : Buffer := 0
def bitmap : Buffer := 1
def labels : Buffer := 2
def ranks : Buffer := 3
def varColors : Buffer := 4
def factorColors : Buffer := 5
def groupRanks : Buffer := 6
def assignment : Buffer := 7
def localMagnitudes : Buffer := 8
def localSigns : Buffer := 9
def support : Buffer := 10
def taylorMagnitudes : Buffer := 11
def taylorSigns : Buffer := 12
def exceptionMagnitudes : Buffer := 13
def exceptionSigns : Buffer := 14
def measurements : Buffer := 15

-- Polynomial buffers.
def shifted : Buffer := 16
def literal : Buffer := 17
def clauseProduct : Buffer := 18
def polyScratch : Buffer := 19
def groupProduct : Buffer := 20
def groupSum : Buffer := 21
def measurementProduct : Buffer := 22
def measurementSum : Buffer := 23
def jets : Buffer := 24
def modeMagnitudes : Buffer := 25
def modeSigns : Buffer := 26
def clauseValue : Buffer := 27

def localRoles : LocalFormMachine.Roles Scalar Buffer :=
  ⟨⟨16,literalCount,variableCount,factorCount⟩,17,18,19,group,modulus,
    bitmap,labels,ranks,varColors,factorColors,groupRanks,assignment,localMagnitudes,localSigns⟩

def shiftCoeffRoles : ShiftCoefficientMachine.Roles Scalar Buffer :=
  ⟨localRoles,20,21,22,one,slotCount,copies,support,taylorMagnitudes,taylorSigns,exceptionMagnitudes,exceptionSigns,measurements⟩

def shiftRoles : ShiftPolynomialMachine.Roles Scalar Buffer := ⟨shiftCoeffRoles,23,shifted⟩

def affineRoles : Affine.Roles Scalar := ⟨24,25,one,modulus,scale,26⟩

def literalRoles : LiteralPolynomialMachine.Roles Scalar Buffer :=
  ⟨shiftRoles,affineRoles,slot,polyLength,literal⟩

def mulRoles : Convolution.Roles Scalar where
  toFun j := if j=3 then one else if j=4 then modulus else ⟨32+j.val,by have := j.isLt; omega⟩
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [one,modulus] at h ⊢

def productRoles : ProductUpdate.Roles Scalar := ⟨mulRoles,polyLength⟩

theorem shift_controls : Function.Injective shiftCoeffRoles.controls := by decide
theorem target_controls : Function.Injective (TargetLoad.controls localRoles slot) := by decide

theorem affine_controls : Function.Injective (![affineRoles.idx,affineRoles.rem,affineRoles.positive,slot,polyLength,
    affineRoles.modulus,affineRoles.scale,affineRoles.one] : Fin 8→Scalar) := by decide

theorem shift_degreeRem : ∀ j : Fin 7,shiftCoeffRoles.controls j≠shiftRoles.degreeRem := by decide

theorem shift_static : ∀ u∈LocalFormMachine.staticScalars localRoles,u∉shiftRoles.modified := by
  intro u hu
  simp only [LocalFormMachine.staticScalars,localRoles,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem shift_arrays : ∀ a∈shiftRoles.readArrays,a≠shiftRoles.dst := by
  intro a ha
  simp only [ShiftPolynomialMachine.Roles.readArrays,LocalFormMachine.staticArrays,shiftRoles,shiftCoeffRoles,localRoles,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem literal_fixed : ∀ s∈[slot,polyLength,slotCount,copies,one,modulus,scale,one],
    s∉LiteralPolynomialMachine.targets literalRoles ∧ s∉shiftRoles.modified := by
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem literal_inputs : ∀ s∈LiteralPolynomialMachine.inputScalars literalRoles,
    s∉LiteralPolynomialMachine.targets literalRoles ∧ s≠localRoles.addr.idx := by
  intro s hs
  simp only [LiteralPolynomialMachine.inputScalars,literalRoles,shiftRoles,shiftCoeffRoles,localRoles,
    List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl <;> decide

theorem mul_length : ∀ j : Fin 12,mulRoles j≠polyLength := by decide

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
