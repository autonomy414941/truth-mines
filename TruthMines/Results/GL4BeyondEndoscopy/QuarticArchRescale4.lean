-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.OrbitalDilation4
public import TruthMines.Results.GL4BeyondEndoscopy.TrivialTraceEntryShell4

/-! # The exact determinant-shell dilation of the normalized orbital density -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial
open scoped Classical Matrix Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Results.HigherRankBeyondEndoscopy

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- The actual frozen quartic discriminant is weighted homogeneous
of degree twelve under root dilation. -/
theorem quarticDiscPoly_dilate4 (r : ℝ) (b : Fin 3 → ℝ) (c : ℝ) :
    quarticDiscPoly (scaledQuarticCoefficients4 r b) (r^4*c)=r^12*quarticDiscPoly b c := by
  norm_num [quarticDiscPoly,scaledQuarticCoefficients4]
  ring

/-- The genuine normalized orbital density scales with weight six;
the test is invariant under the actual positive center. -/
theorem normalizedOrbital_dilate4 (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f)
    (r : ℝ) (hr : 0<r) (b : Fin 3 → ℝ) (c : ℝ) (hc : c≠0)
    (hD : quarticDiscPoly b c≠0) :
    archNormalizedOrbital4 f (r^4*c) (scaledQuarticCoefficients4 r b) =
      (r^6:ℝ) • archNormalizedOrbital4 f c b := by
  have hc' := mul_ne_zero (pow_ne_zero 4 hr.ne') hc
  have hD' : quarticDiscPoly (scaledQuarticCoefficients4 r b) (r^4*c)≠0 := by
    rw [quarticDiscPoly_dilate4]
    exact mul_ne_zero (pow_ne_zero _ hr.ne') hD
  have hm := (admissibleArchTest4_continuous f hf).measurable
  rw [archNormalizedOrbital4_eq_frameIntegral f hm _ _ hc' hD',
    archNormalizedOrbital4_eq_frameIntegral f hm _ _ hc hD]
  exact companionFrameIntegral4_dilate f hm hf.center_inv r hr b c hc

/-- The prescribed arithmetic rescaling is exactly the root dilation
by the positive fourth root of the inverse determinant magnitude. -/
theorem rescaleQuarticCoeff4_eq_dilation (p k : ℕ) (hp : p.Prime) (b : Fin 3 → ℝ) :
    rescaleQuarticCoeff4 p k b =
      scaledQuarticCoefficients4 ((p:ℝ)^(-(k:ℝ)/4)) b := by
  funext i
  unfold rescaleQuarticCoeff4 scaledQuarticCoefficients4
  congr 1
  have hpR : (0:ℝ)<p := by exact_mod_cast hp.pos
  rw [←Real.rpow_mul_natCast hpR.le]
  push_cast
  congr 1
  ring

theorem quarticRootDilation4_det (p k : ℕ) (hp : p.Prime) (ε : ℝ) :
    (((p:ℝ)^(-(k:ℝ)/4))^4)*(ε*(p:ℝ)^k)=ε := by
  rw [←Real.rpow_mul_natCast (by positivity),show -(k:ℝ)/4*(4:ℕ)=-(k:ℝ) by norm_num,
    Real.rpow_neg (by positivity),Real.rpow_natCast]
  have hp0 : (p:ℝ)^k≠0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  field_simp

end TruthMines.Results.GL4BeyondEndoscopy
