module

public import TruthMines.OddTrace.Stages
public import Mathlib.RingTheory.Trace.Basic

/-!
# The trace on the function field of a quadratic correspondence

A nontrivial trace-zero generator is detected by its quadratic equation
and the degree, without a choice of complex embedding.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Transfer

open Polynomial IntermediateField Algebra

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {d : F} {u : L}

theorem radical_trace (hu : u^2 = algebraMap F L d)
    (h : Module.finrank F F⟮u⟯ = 2) :
    Algebra.trace F F⟮u⟯ (AdjoinSimple.gen F u) = 0 := by
  have hi : IsIntegral F u := IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [hu];exact isIntegral_algebraMap)
  have he : X^2-C d = minpoly F u := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
      (monic_X_pow_sub_C d (by decide))
    · apply minpoly.dvd
      simp [hu]
    · rw [natDegree_X_pow_sub_C,← adjoin.finrank hi,h]
  rw [trace_adjoinSimpleGen hi,← he,
    nextCoeff_of_natDegree_pos (by rw [natDegree_X_pow_sub_C];decide),
    natDegree_X_pow_sub_C]
  norm_num [coeff_X_pow]

theorem push (hu : u^2 = algebraMap F L d)
    (h : Module.finrank F F⟮u⟯ = 2) (a b : F) :
    Algebra.trace F F⟮u⟯ (algebraMap F F⟮u⟯ a + b • AdjoinSimple.gen F u) = 2*a := by
  rw [map_add,map_smul,radical_trace hu h,smul_zero,add_zero,Algebra.trace_algebraMap,h]
  simp [two_smul,two_mul]

end Transfer

end Twist

end

end TruthMines.OddTrace
