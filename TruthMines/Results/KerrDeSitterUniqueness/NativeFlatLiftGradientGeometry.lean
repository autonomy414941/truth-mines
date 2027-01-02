/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialLiftFlatKernelBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeDoubleRadialEuclidean22
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSingleRadialAxialProduct3
import Mathlib.Tactic

/-! Exact Euclidean projection and derivative norm alignment for the
two-plus-two and normal-first two-plus-signed-one radial lifts.
These are geometric identities, including zero radial coordinates. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped ContDiff Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem doubleRadialFlatProjection22_eq (z:E₄):
    doubleRadialFlatProjection 0 0 z=microscopicEuclidean (radialPoint22 z):=by
  have hA:(euclideanTwoBlockSplit 2 2 z).1=radialProj22Left z:=by
    ext i
    rw [euclideanTwoBlockSplit_fst_apply,radialProj22Left_apply]
  have hB:(euclideanTwoBlockSplit 2 2 z).2=radialProj22Right z:=by
    ext i
    rw [euclideanTwoBlockSplit_snd_apply,radialProj22Right_apply]
  unfold doubleRadialFlatProjection radialPoint22
  rw [hA,hB]
  rfl

theorem radialSignedFlatProjection3_eq (z:E₃):
    radialSignedFlatProjection 0 z=microscopicEuclidean (radialPoint z):=by
  have hA:(euclideanTwoBlockSplit 2 1 z).1=radialProj z:=by
    ext i
    fin_cases i <;> rfl
  have hB:euclideanOneSignedIso ((euclideanTwoBlockSplit 2 1 z).2)=z 2:=rfl
  unfold radialSignedFlatProjection euclideanRadialSignedSplit radialPoint
  change microscopicEuclidean (‖(euclideanTwoBlockSplit 2 1 z).1‖,
    euclideanOneSignedIso (euclideanTwoBlockSplit 2 1 z).2)=_
  rw [hA,hB]

theorem doubleRadialFlatProjection22_norm (z:E₄):
    ‖doubleRadialFlatProjection 0 0 z‖=‖z‖:=by
  have HD:=euclideanTwoBlockSplit_distance 2 2 z 0
  rw [sub_zero] at HD
  rw [←HD]
  unfold doubleRadialFlatProjection orbitProductDistance
  have H:euclideanTwoBlockSplit 2 2 0=(0,0):=by
    unfold euclideanTwoBlockSplit
    rw [map_zero]
    rfl
  rw [H,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp [microscopicEuclidean]

theorem radialSignedFlatProjection3_norm (z:E₃):
    ‖radialSignedFlatProjection 0 z‖=‖z‖:=by
  have HD:=euclideanRadialSignedSplit_distance 2 z 0
  rw [sub_zero] at HD
  rw [←HD]
  unfold radialSignedFlatProjection orbitProductDistance
  have H:euclideanRadialSignedSplit 2 0=(0,0):=by
    unfold euclideanRadialSignedSplit euclideanTwoBlockSplit
    rw [map_zero]
    rfl
  rw [H,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp [microscopicEuclidean,Real.norm_eq_abs,sq_abs]

theorem doubleRadialFlatProjection22_nonneg (z:E₄)(i:Fin 2):
    0≤doubleRadialFlatProjection 0 0 z i:=by
  rw [doubleRadialFlatProjection22_eq]
  fin_cases i
  · exact norm_nonneg _
  · exact norm_nonneg _

theorem radialSignedFlatProjection3_nonneg (z:E₃):
    0≤radialSignedFlatProjection 0 z 0:=by
  rw [radialSignedFlatProjection3_eq]
  exact norm_nonneg _

theorem euclidean_coordinate_ae_ne_zero_all {n:ℕ}(i:Fin n):
    ∀ᵐ z:EuclideanSpace ℝ (Fin n) ∂volume,z i≠0:=by
  have H:(volume:Measure (Fin n→ℝ)) {x|x i=0}=0:=by
    exact Measure.pi_hyperplane (μ:=fun _ : Fin n=>(volume:Measure ℝ)) i 0
  have hm:MeasurableSet {z:EuclideanSpace ℝ (Fin n)|z i=0}:=
    measurableSet_eq_fun (EuclideanSpace.proj (𝕜:=ℝ) i).measurable measurable_const
  have hp:volume {z:EuclideanSpace ℝ (Fin n)|z i=0}=0:=by
    rw [←(PiLp.volume_preserving_toLp (Fin n)).measure_preimage hm.nullMeasurableSet]
    exact H
  rw [ae_iff]
  simpa only [not_ne_iff] using hp

theorem doubleRadialFlatProjection22_normal_ae_ne_zero:
    ∀ᵐ z:E₄ ∂volume,(doubleRadialFlatProjection 0 0 z) 1≠0:=by
  filter_upwards [euclidean_coordinate_ae_ne_zero_all (2:Fin 4)] with z hz
  rw [doubleRadialFlatProjection22_eq]
  change ‖radialProj22Right z‖≠0
  intro h
  have hR:=norm_eq_zero.mp h
  apply hz
  have he:=congrArg (fun w:E₂=>w 0) hR
  rw [radialProj22Right_apply] at he
  exact he

theorem radialSignedFlatProjection3_normal_ae_ne_zero:
    ∀ᵐ z:E₃ ∂volume,(radialSignedFlatProjection 0 z) 0≠0:=by
  filter_upwards [euclidean_coordinate_ae_ne_zero_all (0:Fin 3)] with z hz
  rw [radialSignedFlatProjection3_eq]
  change ‖radialProj z‖≠0
  intro h
  have hR:=norm_eq_zero.mp h
  apply hz
  have he:=congrArg (fun w:E₂=>w 0) hR
  rw [radialProj_zero] at he
  exact he

/-- The genuine Euclidean dual squared norm in any finite dimension. -/
theorem euclidean_fderiv_norm_sq {n:ℕ}(u:EuclideanSpace ℝ (Fin n)→ℝ)(x:EuclideanSpace ℝ (Fin n)):
    ‖fderiv ℝ u x‖^2=∑ i:Fin n,(partialDeriv i u x)^2:=by
  unfold partialDeriv
  simpa [stdBasis,EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin n) ℝ).norm_dual (fderiv ℝ u x)

theorem lift22_fderiv_norm {q:OrbitPlane→ℝ}(qs:ContDiff ℝ ∞ q)(qe:DoublyEven q)(z:E₄):
    ‖fderiv ℝ (lift22 q) z‖=
      ‖fderiv ℝ (q∘euclideanPlane) (doubleRadialFlatProjection 0 0 z)‖:=by
  have hp:euclideanPlane (doubleRadialFlatProjection 0 0 z)=radialPoint22 z:=by
    rw [doubleRadialFlatProjection22_eq,microscopicEuclidean_plane]
  have h(i:Fin 2):partialDeriv i (q∘euclideanPlane) (doubleRadialFlatProjection 0 0 z)=
      orbD i q (radialPoint22 z):=by
    rw [plane_partial (qs.differentiable (by simp) _),hp]
  have H:‖fderiv ℝ (lift22 q) z‖^2=
      ‖fderiv ℝ (q∘euclideanPlane) (doubleRadialFlatProjection 0 0 z)‖^2:=by
    rw [euclidean_fderiv_norm_sq,euclidean_fderiv_norm_sq,Fin.sum_univ_two,h 0,h 1]
    simpa only [pow_two] using lift22_gradientDot qs qe qs qe z
  exact (Real.sqrt_sq (norm_nonneg (fderiv ℝ (lift22 q) z))).symm.trans
    ((congrArg Real.sqrt H).trans (Real.sqrt_sq (norm_nonneg _)))

theorem lift3_fderiv_norm {q:OrbitPlane→ℝ}(qs:ContDiff ℝ ∞ q)
    (qe:∀x y,q (-x,y)=q (x,y))(z:E₃):
    ‖fderiv ℝ (lift3 q) z‖=
      ‖fderiv ℝ (q∘euclideanPlane) (radialSignedFlatProjection 0 z)‖:=by
  have hp:euclideanPlane (radialSignedFlatProjection 0 z)=radialPoint z:=by
    rw [radialSignedFlatProjection3_eq,microscopicEuclidean_plane]
  have h(i:Fin 2):partialDeriv i (q∘euclideanPlane) (radialSignedFlatProjection 0 z)=
      orbD i q (radialPoint z):=by
    rw [plane_partial (qs.differentiable (by simp) _),hp]
  have H:‖fderiv ℝ (lift3 q) z‖^2=
      ‖fderiv ℝ (q∘euclideanPlane) (radialSignedFlatProjection 0 z)‖^2:=by
    rw [euclidean_fderiv_norm_sq,euclidean_fderiv_norm_sq,Fin.sum_univ_two,h 0,h 1]
    simpa only [pow_two] using lift3_gradientDot_regular qs qe qs qe z
  exact (Real.sqrt_sq (norm_nonneg (fderiv ℝ (lift3 q) z))).symm.trans
    ((congrArg Real.sqrt H).trans (Real.sqrt_sq (norm_nonneg _)))

theorem lift22_meridian_partial_le_norm {q:OrbitPlane→ℝ}(qs:ContDiff ℝ ∞ q)
    (z:E₄)(i:Fin 2):
    |orbD i q (radialPoint22 z)|≤‖fderiv ℝ (q∘euclideanPlane) (doubleRadialFlatProjection 0 0 z)‖:=by
  have hp:euclideanPlane (doubleRadialFlatProjection 0 0 z)=radialPoint22 z:=by
    rw [doubleRadialFlatProjection22_eq,microscopicEuclidean_plane]
  rw [←hp,←plane_partial (qs.differentiable (by simp) _)]
  unfold partialDeriv
  simpa [Real.norm_eq_abs,norm_stdBasis] using
    (fderiv ℝ (q∘euclideanPlane) (doubleRadialFlatProjection 0 0 z)).le_opNorm (stdBasis i)

theorem lift3_meridian_partial_le_norm {q:OrbitPlane→ℝ}(qs:ContDiff ℝ ∞ q)
    (z:E₃)(i:Fin 2):
    |orbD i q (radialPoint z)|≤‖fderiv ℝ (q∘euclideanPlane) (radialSignedFlatProjection 0 z)‖:=by
  have hp:euclideanPlane (radialSignedFlatProjection 0 z)=radialPoint z:=by
    rw [radialSignedFlatProjection3_eq,microscopicEuclidean_plane]
  rw [←hp,←plane_partial (qs.differentiable (by simp) _)]
  unfold partialDeriv
  simpa [Real.norm_eq_abs,norm_stdBasis] using
    (fderiv ℝ (q∘euclideanPlane) (radialSignedFlatProjection 0 z)).le_opNorm (stdBasis i)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
