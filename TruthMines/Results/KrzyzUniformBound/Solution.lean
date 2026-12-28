module

public import TruthMines.Results.KrzyzUniformBound.Statement
import TruthMines.Results.KrzyzUniformBound.KrzyzUniformBound

/-!
# Proofs for the Uniform All-n Krzyż Coefficient Bound
-/

set_option autoImplicit false

namespace TruthMines.Results.KrzyzUniformBound

/-- Proof of `KrzyzEighthCoefficientSubSeventySix`. -/
public theorem krzyzEighthCoefficientSubSeventySix_proved :
    Claim.krzyzEighthCoefficientSubSeventySix_proved :=
  fun f hf_diff hf_nz hf_le =>
    krzyz_eighth_coefficient_lt_nineteen_twentyfifths f hf_diff hf_nz hf_le

/-- Proof of `KrzyzEighthCoefficientOutsideWindowTwoDivE`. -/
public theorem krzyzEighthCoefficientOutsideWindowTwoDivE_proved :
    Claim.krzyzEighthCoefficientOutsideWindowTwoDivE_proved :=
  fun f hf_diff hf_nz hf_le hwin =>
    krzyz_eighth_coefficient_lt_two_div_exp_one_outside_window f hf_diff hf_nz hf_le hwin

/-- Proof of `KrzyzUniformBoundMultiBandExact`. -/
public theorem krzyzUniformBoundMultiBandExact_proved :
    Claim.krzyzUniformBoundMultiBandExact_proved :=
  fun f hf_diff hf_nz hf_le n hn =>
    krzyz_uniform_bound_multiband_exact f hf_diff hf_nz hf_le n hn

/-- Proof of `KrzyzUniformBoundMultiBandRational`. -/
public theorem krzyzUniformBoundMultiBandRational_proved :
    Claim.krzyzUniformBoundMultiBandRational_proved :=
  fun f hf_diff hf_nz hf_le n hn =>
    krzyz_uniform_bound_multiband_lt f hf_diff hf_nz hf_le n hn

/-- Proof of `KrzyzUniformBoundExact`. -/
public theorem krzyzUniformBoundExact_proved :
    Claim.krzyzUniformBoundExact_proved :=
  fun f hf_diff hf_nz hf_le n hn =>
    krzyz_uniform_bound_exact f hf_diff hf_nz hf_le n hn

/-- Proof of `KrzyzUniformBoundRational`. -/
public theorem krzyzUniformBoundRational_proved :
    Claim.krzyzUniformBoundRational_proved :=
  fun f hf_diff hf_nz hf_le n hn =>
    krzyz_uniform_bound_lt f hf_diff hf_nz hf_le n hn

end TruthMines.Results.KrzyzUniformBound
