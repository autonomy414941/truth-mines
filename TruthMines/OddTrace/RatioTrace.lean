module

public import TruthMines.OddTrace.Ratio

/-!
# Field trace of the ratio of the two rational two-forms

The formula uses the ordinary algebra trace between the function
fields. Its value does not depend on either ordinate or on the
polynomial defining the family.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Transfer

open IntermediateField

variable {F L : Type*} [Field F] [Field L] [Algebra F L]
  {z : L} {x : F}

theorem ratio_trace [CharZero F] (r σ : F) (hn : ¬ IsSquare (x^2-4))
    (hz : z^2+1 = algebraMap F L x*z) (hd : Module.finrank F L = 2) :
    Algebra.trace F L (ratio (algebraMap F L r) (algebraMap F L σ)
      (algebraMap F L x) z) = r^3-r^2 := by
  let u := 2*z-algebraMap F L x
  have hu : u^2 = algebraMap F L (x^2-4) := by
    unfold u
    rw [map_sub,map_pow,map_ofNat]
    linear_combination 4*hz
  have h₂ := Branch.degree_two hn hu
  let _ : FiniteDimensional F L := Module.finite_of_finrank_pos (by rw [hd];decide)
  have htr : Algebra.trace F L u = 0 := by
    rw [trace_eq_trace_adjoin F u,radical_trace hu h₂,smul_zero]
  have he : ratio (algebraMap F L r) (algebraMap F L σ) (algebraMap F L x) z =
      algebraMap F L (constantPart r) + linearPart r σ x • u := by
    simp [ratio,u,constantPart,linearPart,Algebra.smul_def,map_ofNat]
  rw [he,map_add,map_smul,htr,smul_zero,add_zero,Algebra.trace_algebraMap,hd,
    two_smul,constantPart]
  ring

end Transfer

end Twist

end

end TruthMines.OddTrace
