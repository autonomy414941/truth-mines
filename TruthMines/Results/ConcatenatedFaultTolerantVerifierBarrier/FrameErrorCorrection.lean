module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.UniformCutEnergy

/-! Exact single-child correction of a Shor frame's coherent majority
decoder. The two reversible majority stages retain the error syndrome
on discarded wires and do not retain information about the input bit.
The middle Hadamard calculation is the actual complex Fourier identity,
rather than a classical approximation of a quantum decoder. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def innerFrameTriples : List (Fin 9 × Fin 9 × Fin 9) := [(0,1,2),(3,4,5),(6,7,8)]
def outerFrameTriples : List (Fin 9 × Fin 9 × Fin 9) := [(0,3,6)]

def frameRow (k : Fin 9) : Fin 3 := ⟨k.1/3,by omega⟩
def frameRowRoot (a : Fin 3) : Fin 9 := ⟨3*a.1,by have := a.2; omega⟩
def frameUnitMask (i : Fin 9) (q : Fin 2) : Qubits (Fin 9) :=
  fun k => if k=i then q else 0

/-- The exact inner error syndrome does not depend on the encoded word. -/
def innerFrameSyndrome (e : Qubits (Fin 9)) : Qubits (Fin 9) :=
  fun k => if k.1%3=0 then 0 else e (frameRowRoot (frameRow k))+e k

def frameRootWord (s : Qubits (Fin 3)) : Qubits (Fin 9) :=
  fun k => if k.1%3=0 then s (frameRow k) else 0

/-- The reversible computational-basis inner majority recovers every
row bit exactly under an arbitrary single-coordinate X error and writes
only the error syndrome on its other two coordinates. -/
theorem innerFrame_singleX (i : Fin 9) (u : Fin 2) (s : Qubits (Fin 3)) :
    applyMaj3Triples innerFrameTriples (shor9InnerRep s + frameUnitMask i u) =
      frameRootWord s + innerFrameSyndrome (frameUnitMask i u) := by
  funext k
  revert s
  fin_cases i <;> fin_cases u <;> fin_cases k <;> decide

/-- Row parity of the single-coordinate phase error. -/
def framePhaseMask (i : Fin 9) (v : Fin 2) : Qubits (Fin 3) :=
  fun a => if a=frameRow i then v else 0

def outerFrameSyndrome (z : Qubits (Fin 3)) : Qubits (Fin 9) :=
  fun k => if k=3 then z 0+z 1 else if k=6 then z 0+z 2 else 0

def frameRecoveredWord (b : Fin 2) : Qubits (Fin 9) := fun k => if k=0 then b else 0

/-- The real outer majority corrects the single-row phase mask after
the middle Hadamards, leaving the inner syndrome untouched. -/
theorem outerFrame_singleZ (i : Fin 9) (u v γ : Fin 2) :
    applyMaj3Triples outerFrameTriples
      (frameRootWord ((fun _ => γ : Qubits (Fin 3)) + framePhaseMask i v) +
        innerFrameSyndrome (frameUnitMask i u)) =
      frameRecoveredWord γ + outerFrameSyndrome (framePhaseMask i v) +
        innerFrameSyndrome (frameUnitMask i u) := by
  funext k
  fin_cases i <;> fin_cases u <;> fin_cases v <;> fin_cases γ <;> fin_cases k <;> decide

/-- The phase of a physical single-coordinate error on a repeated
codeword is exactly the corresponding row phase. -/
theorem framePhaseMask_dot (i : Fin 9) (v : Fin 2) (s : Qubits (Fin 3)) :
    mod2Dot (frameUnitMask i v) (shor9InnerRep s) = mod2Dot (framePhaseMask i v) s := by
  unfold mod2Dot frameUnitMask framePhaseMask
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  rfl

/-- Following the inner majority, the row Hadamards and the outer
majority, the resulting amplitude of the retained logical coordinate
is the original logical bit's Hadamard transform, for any single
physical X/Z error. This is the exact dual transform summation
in the existing physical decoder. -/
theorem frameMiddleHadamard_singleZ (b : Fin 2) (i : Fin 9) (v : Fin 2)
    (c : Qubits (Fin 3)) :
    (∑ s : Qubits (Fin 3),
      (if s 0+s 1+s 2=b then (2:ℂ)⁻¹ else 0) *
        ((if mod2Dot (frameUnitMask i v) (shor9InnerRep s)=0 then (1:ℂ) else -1) *
          (pmQubit (s 0) (c 0)*pmQubit (s 1) (c 1)*pmQubit (s 2) (c 2)))) =
      ∑ γ : Fin 2, pmQubit b γ * (if ∀ a : Fin 3, c a+framePhaseMask i v a=γ then 1 else 0) := by
  simp only [framePhaseMask_dot]
  exact dual_pmQubit_three_sum b (framePhaseMask i v) c

/-- The single-child syndrome is an actual computational basis vector on
the other eight coordinates. Its value at the surviving root is zero. -/
def frameFaultSyndrome (i : Fin 9) (u v : Fin 2) : Qubits (Fin 9) :=
  outerFrameSyndrome (framePhaseMask i v)+innerFrameSyndrome (frameUnitMask i u)

@[simp] theorem frameFaultSyndrome_root (i : Fin 9) (u v : Fin 2) :
    frameFaultSyndrome i u v 0=0 := rfl

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
