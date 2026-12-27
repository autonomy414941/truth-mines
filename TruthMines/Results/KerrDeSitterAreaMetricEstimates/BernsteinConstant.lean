module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.TwistBallControl
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # Certified rational value of the all-J Bernstein constant.
The length scale is converted back to the two-dimensional orbit metric,
and the meridian length bound to the geometric horizon area. -/
@[expose] public noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison

def bernsteinConstant : ℝ := 7*8*16*(53/47:ℝ)^4*(50/47)^8*2156^2*(50/3)

theorem bernstein_area_constant {Λ m J:ℝ}(l0:0<Λ)(m0:0<m):
    bernsteinConstant*|J|/(((37/1250:ℝ)*Real.sqrt Λ)^5*m^4)≤
      (1.3e22:ℝ)*|J|/(Λ^2*Real.sqrt Λ*(2*Real.pi*m)^4):=by
  have sp:=Real.sqrt_pos.2 l0
  have pp:=Real.pi_pos
  have sq:=Real.sq_sqrt l0.le
  have H:((Real.sqrt Λ)^5)=Λ^2*Real.sqrt Λ:=by nlinarith only [congrArg (fun x:ℝ=>x^2*Real.sqrt Λ) sq]
  have K:0<(37/1250:ℝ)^5:=by norm_num
  have N:0≤bernsteinConstant:=by unfold bernsteinConstant;positivity
  have P:(2*Real.pi)^4≤(44/7:ℝ)^4:=pow_le_pow_left₀ (by positivity)
    (by linarith only [Real.pi_lt_d22_div_7]) 4
  have V:bernsteinConstant*(2*Real.pi)^4/(37/1250:ℝ)^5≤1.3e22:=by
    apply (div_le_iff₀ K).2
    exact (mul_le_mul_of_nonneg_left P N).trans (by norm_num [bernsteinConstant])
  have D0:0<Λ^2*Real.sqrt Λ*(2*Real.pi*m)^4:=by positivity
  have E:bernsteinConstant*|J|/(((37/1250:ℝ)*Real.sqrt Λ)^5*m^4)=
      (bernsteinConstant*(2*Real.pi)^4/(37/1250:ℝ)^5)*|J|/(Λ^2*Real.sqrt Λ*(2*Real.pi*m)^4):=by
    rw [mul_pow,H]
    field_simp [l0.ne',sp.ne',m0.ne',pp.ne'];ring
  rw [E]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right V (abs_nonneg _)) D0.le

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
