module

public import TruthMines.Results.CancellativeStability.Calculus

/-!
# A remainder for the cancellative entropy inequality

The scalar loss at x controls x(1−2x)². Divide by x first.
To the right of one half the second-order term of the
logarithm produces a perfect square in the derivative test.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Stability

open Finset Real Filter
open TruthMines.Core.InformationTheory
open scoped Classical
open TruthMines.Sandglass

private theorem log_small {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    log u ≤ (u-1)-(1-u)^2/2 := by
  let f (z : ℝ) := log z - (z-1) + (1-z)^2/2
  have hh : MonotoneOn f (Set.Ioc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun z ↦ z⁻¹-1-(1-z)) (convex_Ioc ..)
    · exact ((continuousOn_id.log (fun _ hz ↦ hz.1.ne')).sub (by fun_prop)).add (by fun_prop)
    · rw [interior_Ioc]
      intro z hz
      have ha := hasDerivAt_id' z
      have he := ((hasDerivAt_log hz.1.ne').sub (ha.sub_const 1)).add
        (((ha.const_sub 1).pow 2).div_const 2)
      convert he.hasDerivWithinAt using 1
      ring
    rw [interior_Ioc]
    intro z hz
    apply nonneg_of_mul_nonneg_right _ hz.1
    rw [mul_sub,mul_sub,mul_inv_cancel₀ hz.1.ne']
    linarith only [sq_nonneg (1-z)]
  have he := hh ⟨hu,hu'⟩ ⟨zero_lt_one,le_rfl⟩ hu'
  unfold f at he
  rw [log_one] at he
  linarith only [he]

private def residual (x : ℝ) :=
  phi (2*x)/x - binEntropy x/x - (3/8)*(1-2*x)^2

private def slope (x : ℝ) :=
  -log ((1+2*x)*(1-x))/x^2 + (3/2)*(1-2*x)

private theorem deriv {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    HasDerivAt residual (slope x) x := by
  have hl := ((hasDerivAt_id' x).const_mul 2).const_sub 1
  convert ((phi_ratio hx).sub (entropy_ratio hx hu)).sub
    ((hl.pow 2).const_mul (3/8)) using 1
  · rfl
  unfold slope
  rw [log_mul (by positivity) (sub_pos.mpr hu).ne']
  ring

private theorem left (x : ℝ) (hx : 0 < x) (hu : x < 1/2) : slope x ≤ 0 := by
  have hp : 0 < (1+2*x)*(1-x) := mul_pos (by positivity) (by linarith)
  have he : x*(1-2*x) ≤ (1+2*x)*(1-x) * log ((1+2*x)*(1-x)) := by
    have hh := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp) hp.le
    rw [mul_sub,mul_inv_cancel₀ hp.ne'] at hh
    linarith only [hh]
  have hs : (3/2)*x*((1+2*x)*(1-x)) ≤ 1 := by
    have hz : (1+2*x)*(1-x) ≤ 9/8 := by nlinarith [sq_nonneg (4*x-1)]
    nlinarith [mul_le_mul hu.le hz hp.le (by norm_num)]
  unfold slope
  rw [neg_div,neg_add_eq_sub,sub_nonpos,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [he,mul_le_mul_of_nonneg_right hs
    (show 0 ≤ x*(1-2*x) from mul_nonneg hx.le (by linarith))]

private theorem right (x : ℝ) (hx : 1/2 < x) (hu : x < 1) : 0 ≤ slope x := by
  have hp : 0 < x := by linarith
  have he := log_small (u := (1+2*x)*(1-x))
    (mul_pos (by positivity) (by linarith)) (by nlinarith)
  unfold slope
  rw [neg_div,neg_add_eq_sub,sub_nonneg,div_le_iff₀ (by positivity)]
  linarith only [he,mul_nonneg (show 0 ≤ x*(2*x-1) from mul_nonneg hp.le (by linarith))
    (sq_nonneg (1-x))]

def gap (x : ℝ) := phi (2*x) - binEntropy x - 2*x*log 2

theorem remainder {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    3/8*x*(1-2*x)^2 ≤ gap x := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [gap]
  have hc : ContinuousOn residual (Set.Ioc 0 1) := by
    have he : Continuous (fun x : ℝ ↦ phi (2*x)) := continuous_phi.comp (by fun_prop)
    exact ((he.continuousOn.div continuousOn_id (fun _ h ↦ h.1.ne')).sub
      (binEntropy_continuous.continuousOn.div continuousOn_id
        (fun _ h ↦ h.1.ne'))).sub (by fun_prop)
  have hm := minimum_half hc (fun _ h g ↦ deriv h g) left right hx hu
  have hh : residual (1/2) = 2*log 2 := by
    have h₀ : binEntropy (1/2) = log 2 := by rw [one_div,binEntropy_two_inv]
    rw [residual,h₀,show (2:ℝ)*(1/2) = 1 by norm_num,phi,log_one]
    rw [one_add_one_eq_two]
    ring
  rw [hh,residual] at hm
  have ht := mul_le_mul_of_nonneg_right hm hx.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne',div_mul_cancel₀ _ hx.ne'] at ht
  unfold gap
  linarith


end TruthMines.Cancellative.Stability
