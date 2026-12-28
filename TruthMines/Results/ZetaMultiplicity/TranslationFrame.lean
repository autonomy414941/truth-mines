module

public import TruthMines.Results.ZetaMultiplicity.ProjectiveReflection
import Mathlib.Tactic.LinearCombination

/-!
# The Weyl element and a translation in characteristic three

The subgroup over the prime field supplies a tetrahedron in which a
translation cycles the involutions. Thus the absence of a loss to the
translation group forces the absence of a loss to the Weyl element.
-/

@[expose] public noncomputable section

open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F] [CharP F 3]

theorem translation_frame :
    ∃ y : PGL(2,F), Frame (weyl F) y (embed F (tr 1)) := by
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  let Y : SL(2,F) := form (-1) (-1) (-1) (by linear_combination h3)
  refine ⟨embed F (proj F Y),weyl_ne,weyl_square,?_,?_,?_⟩
  · have hh : (1:F)+1+1 = 0 := by linear_combination h3
    rw [← map_pow,pow_succ,sq,tr_mul,tr_mul,hh,tr_zero,map_one]
  · rw [weyl,tr,← map_mul,← map_mul,← map_mul,← map_mul]
    refine congrArg (embed F) (congrArg (proj F) ?_)
    apply Subtype.ext
    change (upper 1 1).val * (J F).val = Y.val * (upper 1 1).val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y,upper,J,form]
    linear_combination h3
  · rw [weyl,tr,← map_mul,← map_mul,← map_mul,← map_mul,← map_mul,← map_mul]
    apply congrArg (embed F)
    apply proj_eq_iff.mpr
    right
    apply Subtype.ext
    change (upper 1 1).val * Y.val = -((J F).val * Y.val * (upper 1 1).val)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y,upper,J,form] <;> first | linear_combination h3 | linear_combination -h3

end TruthMines.ZetaMultiplicity.Odd
