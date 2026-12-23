module

public import TruthMines.BiquadraticDicksonK3.TraceCertificate
public import TruthMines.BiquadraticDicksonK3.Multiplicities

/-!
# Two exact trace calculations

The basis elements of the real field are x = ζ⁵+ζ⁻⁵ and
y = 1-2(ζ¹²+ζ⁻¹²). All traces are computed from the original finite
sums, with the opposite character evaluated at ζ⁻¹. The last identity
removes the phase in the tensor with the opposite second character.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

open Coeff

variable {K : Type*} [Field K] {z : K}

structure TraceData (p g k : ℕ) (a b : Coordinates) (z : K) : Prop where
  first_valid : valid p g 2
  second_valid : valid p g 8
  first : 2*(charSum p g 2 z * charSum p g 2 z⁻¹ - 2*p) = a.atPoint (xval z) (yval z)
  second : 2*(charSum p g 8 z * charSum p g 8 z⁻¹ - 2*p) = b.atPoint (xval z) (yval z)
  phase : charSum p g 2 z * charSum p g 8 z⁻¹ = z^k * (charSum p g 8 z * charSum p g 2 z⁻¹)

def first41 : Coordinates := ⟨-103, 35, 11, 9⟩
def second41 : Coordinates := ⟨-121, -17, -3, 5⟩

theorem trace41 (hz : IsPrimitiveRoot z 40) : TraceData 41 6 4 first41 second41 z where
  first_valid := valid41_2
  second_valid := valid41_8
  first := by
    rw [eval_sum, eval_sum, neg_mul_neg, tally41_2]
    apply norm_spec hz
    unfold normCheck
    decide +kernel
  second := by
    rw [eval_sum, eval_sum, neg_mul_neg, tally41_8]
    apply norm_spec hz
    unfold normCheck
    decide +kernel
  phase := by
    simp only [eval_sum, neg_mul_neg, tally41_2, tally41_8]
    apply phase_spec hz
    unfold phaseCheck
    decide +kernel

def first281 : Coordinates := ⟨-31, -483, 97, 61⟩
def second281 : Coordinates := ⟨-360, 156, 220, 92⟩

theorem trace281 (hz : IsPrimitiveRoot z 40) : TraceData 281 3 32 first281 second281 z where
  first_valid := valid281_2
  second_valid := valid281_8
  first := by
    rw [eval_sum, eval_sum, neg_mul_neg, tally281_2]
    apply norm_spec hz
    unfold normCheck
    decide +kernel
  second := by
    rw [eval_sum, eval_sum, neg_mul_neg, tally281_8]
    apply norm_spec hz
    unfold normCheck
    decide +kernel
  phase := by
    simp only [eval_sum, neg_mul_neg, tally281_2, tally281_8]
    apply phase_spec hz
    unfold phaseCheck
    decide +kernel

end Sample


end TruthMines.BiquadraticDicksonK3
