module

public import TruthMines.Results.BlackwellPayload.Statement
import TruthMines.Results.BlackwellPayload.Upgrade

/-!
# A cubic lower bound for symmetric zero-error feedback capacity

The unique positive root α of α³ = α + 2 gives the lower bound
log₂ α on the rate, in bits per use in each direction.
-/

noncomputable section

namespace TruthMines.Results.BlackwellPayload

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real TruthMines.BMC TruthMines.BMC.Payload
open scoped Classical

open TruthMines.Core.InformationTheory.Grid

private theorem mono_cubic {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x^3-x ≤ y^3-y := by
  have ht : 0 ≤ y^2+x*y+x^2-1 := by nlinarith
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) ht]

/-- Every rate strictly below log₂ α is available with fixed-length
zero-error feedback, where α is the positive root of α³=α+2. -/
public theorem cubic_lower : Claim.cubic_lower := by
  have hb : 1 ≤ exp best := one_le_exp (by linarith only [best_lower,ln2_pos])
  have hs := (log_le_iff_le_exp (by positivity)).mp fixed_point
  have he : exp (-price best) * (exp best * (1 + exp best)) = 2 := by
    rw [price,neg_sub,exp_sub,exp_add,exp_log (by norm_num),exp_log (by positivity),
      div_mul_cancel₀ _ (by positivity)]
  have hh := mul_le_mul_of_nonneg_right hs (show 0 ≤ exp best * (1 + exp best) by positivity)
  dsimp only [Claim.cubic_lower]
  linarith only [he,hh,mono_cubic hb (exp_le_exp.mpr best_upper)]

public theorem zero_error_lower : Claim.zero_error_lower := by
  have hx : 1 ≤ exp (zeroErrorCapacity*log 2) :=
    one_le_exp (by linarith only [best_lower,best_upper,ln2_pos])
  have hh : 15213796/10000000 ≤ exp (zeroErrorCapacity*log 2) := by
    by_contra! h
    have hc := cubic_lower
    dsimp only [Claim.cubic_lower] at hc
    linarith only [hc,mono_cubic hx h.le]
  have hl := log_lower (n := 15213796) (d := 10000000) (x := 419617540) (by decide +kernel)
  have hu := log_upper (n := 2) (d := 1) (x := 693147190) (by decide +kernel)
  norm_num [TruthMines.Core.InformationTheory.Grid.val,scale] at hl hu
  have hg := (log_le_iff_le_exp (by norm_num)).mpr hh
  norm_num at hg
  apply le_of_mul_le_mul_right _ ln2_pos
  linarith

end TruthMines.Results.BlackwellPayload
