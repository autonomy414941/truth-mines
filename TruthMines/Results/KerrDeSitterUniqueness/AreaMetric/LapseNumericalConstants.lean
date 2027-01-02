module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Exact numerical constants in the lapse comparison

The Myers test uses the radius fraction 9/40. The logarithmic Hardy
comparison uses length 4/7. All numerical comparisons below are
rational inequalities and the established exponential series bound;
there is no floating-point acceptance condition. -/
@[expose] public noncomputable section
open scoped BigOperators
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem lapse_lower_constant :
    (0.0296:ℝ) ≤ (9/40)*(31/40)^Real.sqrt (12:ℝ)/Real.pi := by
  have S:Real.sqrt (12:ℝ)≤(97/28:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have q0: (0:ℝ)≤4134/10000 := by norm_num
  have base0:(0:ℝ)<31/40 := by norm_num
  have A : (4134/10000:ℝ) ≤ (31/40:ℝ)^(97/28:ℝ) := by
    apply (Real.rpow_le_rpow_iff q0 (Real.rpow_nonneg base0.le _) (show (0:ℝ)<28 by norm_num)).mp
    rw [←Real.rpow_mul base0.le,show (97/28:ℝ)*28=97 by norm_num]
    rw [show (28:ℝ)=↑(28:ℕ) by norm_num,show (97:ℝ)=↑(97:ℕ) by norm_num]
    norm_num [Real.rpow_natCast]
  have B := A.trans (Real.rpow_le_rpow_of_exponent_ge base0 (by norm_num : (31/40:ℝ)≤1) S)
  apply (le_div_iff₀ Real.pi_pos).mpr
  nlinarith only [Real.pi_lt_d4,B]

theorem lapse_upper_constant :
    2*Real.exp (-(4/7:ℝ)+2/(4/7)+(4/7)/6+2*Real.sqrt (12:ℝ)*(4/7))≤2156 := by
  let x:ℝ:=872849/1000000
  have S:Real.sqrt (12:ℝ)≤433013/125000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have X0:0≤x:=by norm_num [x]
  have X1:x≤1:=by norm_num [x]
  have E:-(4/7:ℝ)+2/(4/7)+(4/7)/6+2*Real.sqrt (12:ℝ)*(4/7)≤8*x := by dsimp [x];linarith
  have R:Real.exp x≤(239373/100000:ℝ) := by
    apply (Real.exp_bound' X0 X1 (n:=12) (by norm_num)).trans
    norm_num [x,Finset.sum_range_succ,Nat.factorial]
  calc _ ≤ 2*Real.exp (8*x) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr E) (by norm_num)
       _ = 2*(Real.exp x)^8 := by rw [←Real.exp_nat_mul];norm_num
       _ ≤ 2*(239373/100000:ℝ)^8 := by gcongr
       _ ≤ _ := by norm_num

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
