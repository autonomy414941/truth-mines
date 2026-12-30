module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Ring.Ultra

/-! The existing ultrametric unit-norm identity shared by Tate and formal-disc proofs. -/

@[expose] public section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- The unit difference of an element of norm less than one has norm one. -/
theorem norm_one_sub_eq_one_of_lt_one {v : K} (hv : ‖v‖ < 1) :
    ‖(1 : K) - v‖ = 1 := by
  have h : ‖-v‖ < ‖(1 : K)‖ := by simpa only [norm_neg, norm_one] using hv
  simpa only [sub_eq_add_neg, norm_one] using
    (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne').trans (max_eq_left h.le)

end TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

end
