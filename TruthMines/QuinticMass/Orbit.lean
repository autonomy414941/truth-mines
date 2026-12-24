module

public import TruthMines.QuinticMass.Columns
public import TruthMines.QuinticMass.Different

/-!
# Periods on a rank-one cyclotomic sublattice
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

omit [NormedSpace ℂ V] in
theorem Rotation.reduce {T : V →ₗ[ℝ] V} {a : ℝ} {x : V} (h : Rotation T a x)
    (e : a^2+a=1) : T (T (T x)) = (-1:ℝ) • T (T x) + (-1-a) • x := by
  have ea : a^2-1 = -a := by linear_combination e
  rw [h.cubic,ea,show T (T x) = a • T x - x from h]
  module

namespace Blocks
variable (s : Blocks V) (x : V)

theorem second :
    s.T (s.T x) = (-1:ℝ) • x + s.b • s.T x + s.d • s.P (s.T x) := by
  rw [s.PT,d]
  conv_lhs => rw [← s.split x,map_add,map_add]
  rw [show s.T (s.T (s.P x)) = s.a • s.T (s.P x) - s.P x from s.rotP x,
    show s.T (s.T (s.Q x)) = s.b • s.T (s.Q x) - s.Q x from s.rotQ x]
  have e : s.Q x = x - s.P x := eq_sub_of_add_eq' (s.split x)
  rw [e,map_sub]
  module

theorem third :
    s.T (s.T (s.T x)) = (-1:ℝ) • s.T (s.T x) + (-1-s.b) • x + (-s.d) • s.P x := by
  conv_lhs => rw [← s.split x,map_add,map_add,map_add]
  rw [(s.rotP x).reduce s.eq_a,(s.rotQ x).reduce s.eq_b,d]
  have e : s.Q x = x - s.P x := eq_sub_of_add_eq' (s.split x)
  rw [e,map_sub,map_sub]
  module

/-- The determinant of the order-five orbit in its two real planes is five. -/
theorem orbit (w : Cov V) :
    val4 w x (s.T x) (s.T (s.T x)) (s.T (s.T (s.T x))) =
    5 * val4 w (s.P x) (s.P (s.T x)) (s.Q x) (s.Q (s.T x)) := by
  rw [s.third]
  simp only [val4_add₄,val4_smul₄,rep34,rep14,mul_zero,zero_add]
  rw [s.second x]
  simp only [val4_add₃,val4_smul₃,rep13,rep23,mul_zero,zero_add]
  have e : val4 w x (s.T x) (s.P (s.T x)) (s.P x) =
      - val4 w (s.P x) (s.P (s.T x)) (s.Q x) (s.Q (s.T x)) := by
    rw [val4_last w x (s.T x) (s.P x),val4_pairs w (s.P x) (s.P (s.T x))]
    conv_lhs =>
      arg 1
      arg 4
      rw [← s.split x]
    conv_lhs =>
      arg 1
      arg 5
      rw [← s.split (s.T x)]
    simp only [val4_add₃,val4_add₄,rep13,rep24,zero_add]
  rw [e,neg_mul,mul_neg,mul_neg,neg_neg,← mul_assoc,← pow_two,s.d_sq]

end Blocks

end

end TruthMines.QuinticMass
