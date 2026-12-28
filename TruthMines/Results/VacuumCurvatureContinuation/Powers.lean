module

public import TruthMines.Results.VacuumCurvatureContinuation.Growth
public import TruthMines.Results.VacuumCurvatureContinuation.Expense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Primitive calculus for powers of remaining time -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

namespace Time

variable {R t d : ℝ} {f : ℝ → ℝ}

theorem power_derivative (ht : t < 0) (d : ℝ) :
    HasDerivAt (power d) (d * power (d+1) t) t := by
  have he := weight_diff ht (-d)
  rw [neg_neg,show -d-1 = -(d+1) by ring] at he
  exact he

theorem integrate_power (ht : t ∈ span R) (d : ℝ) :
    d * total R (power (d+1)) t = power d t - power d (-R) := by
  rw [total,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
    ((local_int (power_cont _ _) ht).const_mul d)
  rw [uIcc_of_le ht.1]
  exact fun _ hu => power_derivative (earlier ht hu).2 _

theorem power_bound (ht : t ∈ span R) (hd : 0 < d) :
    total R (power (d+1)) t ≤ d⁻¹ * power d t := by
  rw [le_inv_mul_iff₀ hd,integrate_power ht]
  exact sub_le_self _ (power_pos (ht.1.trans_lt ht.2) _).le

theorem root_budget (hR : 0 < R) : Budget R (power (1/2)) := by
  refine ⟨hR,power_cont _ _,fun t ht => (power_pos ht.2 _).le,
    2*power (-1/2) (-R),fun t ht => ?_⟩
  have he := integrate_power ht (-1/2)
  norm_num at he
  linarith [power_pos ht.2 (-1/2)]

theorem Budget.weighted (hf : Budget R f) (hd : 0 ≤ d) :
    Growth (total R (fun s => f s * power d s)) d := by
  obtain ⟨A,hA⟩ := hf.finite
  refine ⟨|A|+1,by positivity,?_⟩
  filter_upwards [on_tail hf.positive] with t ht
  have hc := local_int (hf.smooth.mul (power_cont R d)) ht
  have he : total R (fun s => f s * power d s) t ≤ total R f t * power d t := by
    rw [total,total,← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on ht.1 hc ((local_int hf.smooth ht).mul_const _)
      fun s hs => mul_le_mul_of_nonneg_left (power_axis hs.2 ht.2 hd) (hf.sign s (earlier ht hs))
  exact he.trans (mul_le_mul_of_nonneg_right ((hA t ht).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) (power_pos ht.2 _).le)

theorem total_scale (R t c : ℝ) (f : ℝ → ℝ) :
    total R (fun s => c * f s) t = c * total R f t :=
  intervalIntegral.integral_const_mul c f

theorem constant_growth (hd : 0 ≤ d) : Growth (fun _ => 1) d := by
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [close_to_end] with t ht
  exact (power_ge ht.1 ht.2 hd).trans_eq (one_mul _).symm

end Time

end TruthMines.Results.VacuumCurvatureContinuation
