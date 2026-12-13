module

public import TruthMines.PlanarSlicing.Endpoint
public import TruthMines.PlanarSlicing.LogTest
public import TruthMines.PlanarSlicing.Exponential

/-!
# An inverse inequality with a logarithmic displacement cost

At each scale h, use the same smooth approximation to a quadratic
dual test for every line. All line penalties combined cost O(h) by
the exponential estimate, independently of the two measures.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PlanarSlicing

variable {h : ℝ} {g : ℂ → ℝ} {z : ℂ}

variable (μ ν : Measure Disk) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def expCost := 8*(π*10) + 60*4

private lemma exp_integral (hh : 0 < h) (hg : Bounded g) :
    (∫ z, ∫ x, exponentialPenalty h g z x ∂ν ∂directions) ≤ expCost := by
  have hI := angle_disk_int ν (exponentialPenalty_continuous hh hg)
  rw [integral_integral_swap hI]
  refine (integral_mono hI.integral_prod_right (integrable_const expCost) ?_).trans (by simp)
  intro x
  have hf : Continuous (fun z => field h g z ⟪(x:ℂ),z⟫) :=
    (field_continuous hh hg).comp (show Continuous (fun z => (z, ⟪(x:ℂ),z⟫)) by fun_prop)
  have he : Integrable (fun z => exp (|field h g z ⟪(x:ℂ),z⟫|/60)) directions :=
    angular_integrable (by apply Continuous.continuousOn; fun_prop)
  simp only [Function.uncurry_apply_pair, exponentialPenalty, linePenalty]
  rw [integral_add (integrable_const _) (he.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (angular_exp hh hg x) (by norm_num : (0:ℝ) ≤ 60))

lemma log_regularized (hh : 0 < h) (hg : Bounded g) :
    (∫ x, regularized h g x ∂μ) - (∫ x, regularized h g x ∂ν) ≤
      logPrice * slicedCost μ ν (logCharge hh) + h * expCost := by
  have hi := angle_disk_int μ (observed_continuous hh hg)
  have hj := angle_disk_int ν (observed_continuous hh hg)
  have hk := angle_disk_int ν (exponentialPenalty_continuous hh hg)
  have hμ : Integrable (fun z => ∫ x, observed h g z x ∂μ) directions := hi.integral_prod_left
  have hν : Integrable (fun z => ∫ x, observed h g z x ∂ν) directions := hj.integral_prod_left
  have hp : Integrable (fun z => ∫ x, exponentialPenalty h g z x ∂ν) directions :=
    hk.integral_prod_left
  have hd := projectionCost_int μ ν (logCharge hh)
  have H := integral_mono_ae (hμ.sub hν)
    ((hd.const_mul logPrice).add (hp.const_mul h))
    (unit_ae.mono fun _ hz => log_observed_test μ ν hh hg hz)
  simp only [Pi.sub_apply, Pi.add_apply] at H
  rw [integral_sub hμ hν, integral_integral_swap hi, integral_integral_swap hj,
    integral_add (hd.const_mul _) (hp.const_mul _), integral_const_mul, integral_const_mul] at H
  simp_rw [observed_average hh hg] at H
  exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (exp_integral ν hh hg) hh.le))

def modularConstant := 4 + (logPrice + expCost + 2*errorCost)/mass

lemma modularConstant_four : 4 ≤ modularConstant := by
  have := mass_pos
  have := errorCost_pos
  have := logPrice_pos
  unfold modularConstant expCost
  exact le_add_of_nonneg_right (by positivity)

lemma modularConstant_pos : 0 < modularConstant := lt_of_lt_of_le (by norm_num) modularConstant_four

/-- At every scale h, W₂² is controlled by h plus the mean optimal line
cost for displacement charge d log(1 + d/h). -/
theorem modular (hh : 0 < h) :
    full μ ν ≤ modularConstant * (h + slicedCost μ ν (logCharge hh)) := by
  have hc := slicedCost_nonneg μ ν (logCharge hh)
  have hm := mass_pos
  have he := errorCost_pos
  have ht := logPrice_pos
  have hx : 0 < expCost := by unfold expCost; positivity
  rcases le_total h 1 with h1|h1
  · apply ciSup_le
    intro p
    obtain ⟨g,hg,H⟩ := payoff_approximation μ ν hh h1 p
    have I := log_regularized μ ν hh hg
    apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc, modularConstant, mul_add mass, mul_div_cancel₀ _ hm.ne']
    have A := mul_nonneg (add_nonneg hx.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he.le)) hc
    have B := mul_nonneg hm.le (add_nonneg hh.le hc)
    linarith only [H,I,A,B,mul_nonneg ht.le hh.le]
  · exact (full_le μ ν).trans (by
      simpa using mul_le_mul modularConstant_four (h1.trans (le_add_of_nonneg_right hc))
        zero_le_one modularConstant_pos.le)

end TruthMines.PlanarSlicing
