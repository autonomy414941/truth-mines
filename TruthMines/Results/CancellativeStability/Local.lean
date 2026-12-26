module

public import TruthMines.Results.CancellativeStability.Directional
public import TruthMines.Core.InformationTheory.BinaryEntropy

/-!
# Absorbing the asymmetric term

Each direction receives one copy of the balanced allowance.
The signed perturbation costs a term linear in the deviations.
Use the quadratic remainder on each side and then the quadratic
remainder in the tangent for the mask entropy.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Stability

open Finset Real Filter
open scoped Classical
open TruthMines.Sandglass

variable {a b s : ℝ}

private theorem absorb (hs : 0 ≤ s) (hu : s ≤ 1/25) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    4*s*a*log 2*|1-2*a| ≤ (1-3*s)*gap a + 5.95*s^2*a := by
  have he : 2.8*s*|1-2*a| ≤ 0.33*(1-2*a)^2 + 5.95*s^2 := by
    linarith only [sq_nonneg (33*|1-2*a|-140*s),sq_abs (1-2*a),sq_nonneg s]
  have hg := mul_le_mul_of_nonneg_right (show 0.88 ≤ 1-3*s by linarith)
    (loss_nonneg ha ha')
  have hh := mul_le_mul_of_nonneg_right high_two (show 0 ≤ s*a*|1-2*a| by positivity)
  linarith only [hg,hh,remainder ha ha',mul_le_mul_of_nonneg_right he ha]

theorem local_bound (hs : 0 ≤ s) (hu : s ≤ 1/25)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (1+s)*oneWay a b + (1-s)*oneWay b a ≤ 5.95*s^2*(2*a*b) := by
  have h₀ : oneWay a b + oneWay b a = -(b*gap a + a*gap b) := by
    unfold oneWay gap
    ring
  have he := mul_le_mul_of_nonneg_left (directional ha ha' hb hb') hs
  have hh := mul_nonneg (mul_nonneg hs ha) (loss_nonneg hb hb')
  linarith only [he,hh,mul_le_mul_of_nonneg_left (absorb hs hu ha ha') hb,
    mul_le_mul_of_nonneg_left (absorb hs hu hb hb') ha,h₀,congrArg (s*·) h₀]

theorem mask_bound (hs : 0 ≤ s) (hu : s ≤ 1/25) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    2*binEntropy a - 2*log 2*a + 5.95*s^2*a ≤ 2*log (3/2)+2*s^2 := by
  have hh := Core.InformationTheory.binEntropy_tangent ha ha' (y := 1/3) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-1/3=2/3 by norm_num,log_div (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num),log_one] at hh
  rw [log_div (by norm_num) (by norm_num)]
  have he : s^2 ≤ (1/25:ℝ)^2 := pow_le_pow_left₀ hs hu 2
  linarith only [hh,sq_nonneg (a-1/3-5.95*s^2/4),sq_nonneg s,
    mul_le_mul_of_nonneg_left he (sq_nonneg s)]


end TruthMines.Cancellative.Stability
