/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKTransportClosedBound5

@[expose] public noncomputable section

open scoped BigOperators
namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- The squared direct-sum estimate yields the ordinary Frobenius
norm inequality with the sum of the three input norms. -/
theorem ikTransportNorm_le_of_energy5 (X : IKTransportBundle5) (d : IKTransportData5)
    {K : ℝ} (hK : 0≤K)
    (h : ikTransportBundleEnergy5 X≤K^2*ikTransportSourceEnergy5 d) :
    Real.sqrt (ikTransportBundleEnergy5 X) ≤
      K*(Real.sqrt (ikTransportBundleEnergy5 (fun q=>d q.tag))+
        Real.sqrt (ikFrameTensorEnergy5 (d .W))+Real.sqrt (ikFrameTensorEnergy5 (d .dW))) := by
  let A := ikTransportBundleEnergy5 (fun q=>d q.tag)
  let B := ikFrameTensorEnergy5 (d .W)
  let C := ikFrameTensorEnergy5 (d .dW)
  let S := Real.sqrt A+Real.sqrt B+Real.sqrt C
  have hA : 0≤A := ikTransportBundleEnergy_nonneg5 _
  have hB : 0≤B := ikFrameTensorEnergy_nonneg5 _
  have hC : 0≤C := ikFrameTensorEnergy_nonneg5 _
  have hS : 0≤S := by dsimp only [S]; positivity
  have hS2 : ikTransportSourceEnergy5 d≤S^2 := by
    change A+B+C≤S^2
    dsimp only [S]
    nlinarith only [Real.sq_sqrt hA,Real.sq_sqrt hB,Real.sq_sqrt hC,
      mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B),
      mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg C),
      mul_nonneg (Real.sqrt_nonneg B) (Real.sqrt_nonneg C)]
  change _≤K*S
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hK hS)).mp
  rw [Real.sq_sqrt (ikTransportBundleEnergy_nonneg5 X),mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_left hS2 (sq_nonneg K))

/-- Explicit common norm estimate from the proved ordinary six-field
energy bound. Apply to the actual derivative bundle via
`nativeIKTransport_ordinary_energy_le5`. -/
theorem ikTransportOrdinary_norm_le5 (X : IKTransportBundle5) (d : IKTransportData5)
    {C : ℝ} (hC : 1≤C)
    (h : ikTransportBundleEnergy5 X≤3750*(100100:ℝ)^2*C^6*ikTransportSourceEnergy5 d) :
    Real.sqrt (ikTransportBundleEnergy5 X) ≤
      (62*100100*C^3)*(Real.sqrt (ikTransportBundleEnergy5 (fun q=>d q.tag))+
        Real.sqrt (ikFrameTensorEnergy5 (d .W))+Real.sqrt (ikFrameTensorEnergy5 (d .dW))) := by
  have hC0 : 0≤C := le_trans zero_le_one hC
  apply ikTransportNorm_le_of_energy5 X d (by positivity)
  refine h.trans ?_
  have hprod : 0≤C^6*ikTransportSourceEnergy5 d :=
    mul_nonneg (pow_nonneg hC0 _) (ikTransportSourceEnergy_nonneg5 d)
  nlinarith only [hprod]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
