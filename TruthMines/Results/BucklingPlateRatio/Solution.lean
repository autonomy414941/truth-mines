module

public import TruthMines.Results.BucklingPlateRatio.Statement
import TruthMines.Results.BucklingPlateRatio.PlanarRatioBounds
import TruthMines.Results.BucklingPlateRatio.HigherDimRatioBounds

/-!
# Proofs for Buckling and Clamped Plate Eigenvalue Ratios (`2 ≤ n ≤ 10`)
-/

set_option autoImplicit false

namespace TruthMines.Results.BucklingPlateRatio

/-- Proof of `PlanarBucklingEigenvalueRatioBound`. -/
public theorem planarBucklingEigenvalueRatioBound_proved :
    Claim.planarBucklingEigenvalueRatioBound_proved :=
  fun hΩ sys => planar_buckling_eigenvalue_ratio_lt hΩ sys

/-- Proof of `PlanarClampedPlateEigenvalueRatioBound`. -/
public theorem planarClampedPlateEigenvalueRatioBound_proved :
    Claim.planarClampedPlateEigenvalueRatioBound_proved :=
  fun hΩ sys => planar_clamped_plate_eigenvalue_ratio_lt hΩ sys

/-- Proof of `Dim3BucklingEigenvalueRatioBound`. -/
public theorem dim3BucklingEigenvalueRatioBound_proved :
    Claim.dim3BucklingEigenvalueRatioBound_proved :=
  fun hΩ sys => buckling_dim3_eigenvalue_ratio_lt hΩ sys

/-- Proof of `Dim4BucklingEigenvalueRatioBound`. -/
public theorem dim4BucklingEigenvalueRatioBound_proved :
    Claim.dim4BucklingEigenvalueRatioBound_proved :=
  fun hΩ sys => buckling_dim4_eigenvalue_ratio_lt hΩ sys

/-- Proof of `Dim5BucklingEigenvalueRatioBound`. -/
public theorem dim5BucklingEigenvalueRatioBound_proved :
    Claim.dim5BucklingEigenvalueRatioBound_proved :=
  fun hΩ sys => buckling_dim5_eigenvalue_ratio_lt hΩ sys

/-- Proof of `Dim6BucklingEigenvalueRatioBound`. -/
public theorem dim6BucklingEigenvalueRatioBound_proved :
    Claim.dim6BucklingEigenvalueRatioBound_proved :=
  fun hΩ sys => buckling_dim6_eigenvalue_ratio_lt hΩ sys

/-- Proof of `Dim7BucklingEigenvalueRatioBound`. -/
public theorem dim7BucklingEigenvalueRatioBound_proved :
    Claim.dim7BucklingEigenvalueRatioBound_proved :=
  fun hΩ sys => buckling_dim7_eigenvalue_ratio_lt hΩ sys

/-- Proof of `Dim8BucklingEigenvalueRatioBound`. -/
public theorem dim8BucklingEigenvalueRatioBound_proved :
    Claim.dim8BucklingEigenvalueRatioBound_proved :=
  fun hΩ sys => buckling_dim8_eigenvalue_ratio_lt hΩ sys

/-- Proof of `Dim9BucklingEigenvalueRatioBound`. -/
public theorem dim9BucklingEigenvalueRatioBound_proved :
    Claim.dim9BucklingEigenvalueRatioBound_proved :=
  fun hΩ sys => buckling_dim9_eigenvalue_ratio_lt hΩ sys

/-- Proof of `Dim10BucklingEigenvalueRatioBound`. -/
public theorem dim10BucklingEigenvalueRatioBound_proved :
    Claim.dim10BucklingEigenvalueRatioBound_proved :=
  fun hΩ sys => buckling_dim10_eigenvalue_ratio_lt hΩ sys

/-- Proof of `Dim3ClampedPlateEigenvalueRatioBound`. -/
public theorem dim3ClampedPlateEigenvalueRatioBound_proved :
    Claim.dim3ClampedPlateEigenvalueRatioBound_proved :=
  fun hΩ sys => clamped_plate_dim3_eigenvalue_ratio_lt hΩ sys

/-- Proof of `Dim4ClampedPlateEigenvalueRatioBound`. -/
public theorem dim4ClampedPlateEigenvalueRatioBound_proved :
    Claim.dim4ClampedPlateEigenvalueRatioBound_proved :=
  fun hΩ sys => clamped_plate_dim4_eigenvalue_ratio_lt hΩ sys

/-- Proof of `Dim5ClampedPlateEigenvalueRatioBound`. -/
public theorem dim5ClampedPlateEigenvalueRatioBound_proved :
    Claim.dim5ClampedPlateEigenvalueRatioBound_proved :=
  fun hΩ sys => clamped_plate_dim5_eigenvalue_ratio_lt hΩ sys

/-- Proof of `Dim6ClampedPlateEigenvalueRatioBound`. -/
public theorem dim6ClampedPlateEigenvalueRatioBound_proved :
    Claim.dim6ClampedPlateEigenvalueRatioBound_proved :=
  fun hΩ sys => clamped_plate_dim6_eigenvalue_ratio_lt hΩ sys

/-- Proof of `Dim7ClampedPlateEigenvalueRatioBound`. -/
public theorem dim7ClampedPlateEigenvalueRatioBound_proved :
    Claim.dim7ClampedPlateEigenvalueRatioBound_proved :=
  fun hΩ sys => clamped_plate_dim7_eigenvalue_ratio_lt hΩ sys

/-- Proof of `Dim8ClampedPlateEigenvalueRatioBound`. -/
public theorem dim8ClampedPlateEigenvalueRatioBound_proved :
    Claim.dim8ClampedPlateEigenvalueRatioBound_proved :=
  fun hΩ sys => clamped_plate_dim8_eigenvalue_ratio_lt hΩ sys

/-- Proof of `Dim9ClampedPlateEigenvalueRatioBound`. -/
public theorem dim9ClampedPlateEigenvalueRatioBound_proved :
    Claim.dim9ClampedPlateEigenvalueRatioBound_proved :=
  fun hΩ sys => clamped_plate_dim9_eigenvalue_ratio_lt hΩ sys

/-- Proof of `Dim10ClampedPlateEigenvalueRatioBound`. -/
public theorem dim10ClampedPlateEigenvalueRatioBound_proved :
    Claim.dim10ClampedPlateEigenvalueRatioBound_proved :=
  fun hΩ sys => clamped_plate_dim10_eigenvalue_ratio_lt hΩ sys

end TruthMines.Results.BucklingPlateRatio
