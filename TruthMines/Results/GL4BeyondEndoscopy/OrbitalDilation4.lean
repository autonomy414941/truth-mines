-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealOrbitalFrameFormula4

/-! # Positive-center homogeneity of the actual normalized orbital density

Scaling the four roots scales the three free characteristic coefficients
with weights 1, 2, 3. The cyclic-frame transformation has ordinary
Lebesgue determinant rho^24 and transforms its Haar density by rho^-18.
These exact factors give the rho^6 homogeneity needed in the determinant
slice, without assuming a Weyl trace formula. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology Module
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Results.HigherRankBeyondEndoscopy

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ
local notation "U4" => Fin 3 → V4

def scaledQuarticCoefficients4 (r : ℝ) (b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => r^(i.val+1)*b i

def frameScaleLinear4 (r : ℝ) : U4 →ₗ[ℝ] U4 :=
  LinearMap.pi (fun j : Fin 3 => (r^(j.val+1) • (LinearMap.id : V4 →ₗ[ℝ] V4)).comp
    (LinearMap.proj j))

theorem frameScaleLinear4_apply (r : ℝ) (u : U4) (j : Fin 3) (i : Fin 4) :
    frameScaleLinear4 r u j i = r^(j.val+1)*u j i := rfl

theorem frameScaleLinear4_det (r : ℝ) : (frameScaleLinear4 r).det = r^24 := by
  rw [frameScaleLinear4,LinearMap.det_pi]
  simp only [LinearMap.det_smul,LinearMap.det_id,mul_one,Module.finrank_pi,Fintype.card_fin]
  rw [Fin.prod_univ_three]
  norm_num
  ring

/-- Matrix diag(1,r,r²,r³) fixing the first cyclic vector. -/
def frameDilationMatrix4 (r : ℝ) : M4 := Matrix.diagonal (fun j : Fin 4 => r^j.val)

theorem frameDilationMatrix4_det (r : ℝ) : (frameDilationMatrix4 r).det = r^6 := by
  rw [frameDilationMatrix4,Matrix.det_diagonal,Fin.prod_univ_four]
  norm_num
  ring

theorem freeFrame4_scale (r : ℝ) (u : U4) :
    freeFrame4 (frameScaleLinear4 r u) = freeFrame4 u * frameDilationMatrix4 r := by
  ext i j
  rw [frameDilationMatrix4,Matrix.mul_diagonal]
  refine Fin.cases ?_ (fun j => ?_) j
  · change (if i = 0 then 1 else 0) = (if i = 0 then 1 else 0)*r^0
    simp
  · change frameScaleLinear4 r u j i = u j i * r^(j.val+1)
    rw [frameScaleLinear4_apply,mul_comm]

/-- Actual companion similarity under scaling all roots. -/
theorem companionDilation4 (r : ℝ) (b : Fin 3 → ℝ) (c : ℝ) :
    frameDilationMatrix4 r * companionMatrix4 (quarticCompanionCoeff4
      (scaledQuarticCoefficients4 r b) (r^4*c)) =
      r • companionMatrix4 (quarticCompanionCoeff4 b c) * frameDilationMatrix4 r := by
  ext i j
  rw [frameDilationMatrix4,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [companionMatrix4,quarticCompanionCoeff4,scaledQuarticCoefficients4,smul_eq_mul] <;> ring

private theorem freeFrame_det_scale4 (r : ℝ) (u : U4) :
    (freeFrame4 (frameScaleLinear4 r u)).det = (freeFrame4 u).det*r^6 := by
  rw [freeFrame4_scale,Matrix.det_mul,frameDilationMatrix4_det]

private theorem frameDilation_weight4 (r : ℝ) (hr : 0 < r) (u : U4) :
    |(freeFrame4 (frameScaleLinear4 r u)).det|⁻¹ ^ 3 =
      r⁻¹^18 * |(freeFrame4 u).det|⁻¹ ^ 3 := by
  rw [freeFrame_det_scale4,abs_mul,abs_of_nonneg (pow_nonneg hr.le _),mul_inv,mul_pow,inv_pow,inv_pow,← pow_mul]
  ring

/-- The native frame orbit at the scaled polynomial is the positive-center
translate of the original orbit, at every invertible frame. -/
theorem companionFrameOrbit4_scale (r : ℝ) (hr : 0 < r)
    (b : Fin 3 → ℝ) (c : ℝ) (hc : c ≠ 0) (u : U4) (hu : (freeFrame4 u).det ≠ 0) :
    companionFrameOrbit4 (scaledQuarticCoefficients4 r b) (r^4*c)
      (mul_ne_zero (pow_ne_zero _ hr.ne') hc) (frameScaleLinear4 r u) =
      scalarGL4Hom (Units.mk0 r hr.ne') * companionFrameOrbit4 b c hc u := by
  let P := unitsOfMatrix4 (freeFrame4 u)
  let Q := unitsOfMatrix4 (freeFrame4 (frameScaleLinear4 r u))
  let D := Matrix.GeneralLinearGroup.mkOfDetNeZero (frameDilationMatrix4 r)
    (by rw [frameDilationMatrix4_det]; exact pow_ne_zero _ hr.ne')
  let C := quarticCompanionGL4 b c hc
  let C' := quarticCompanionGL4 (scaledQuarticCoefficients4 r b) (r^4*c)
    (mul_ne_zero (pow_ne_zero _ hr.ne') hc)
  let Z := scalarGL4Hom (Units.mk0 r hr.ne')
  have hQ : Q = P*D := by
    apply Units.ext
    change Q.val = P.val * D.val
    rw [show Q.val = freeFrame4 (frameScaleLinear4 r u) from unitsOfMatrix4_val _
        (by rw [freeFrame_det_scale4]; exact mul_ne_zero hu (pow_ne_zero _ hr.ne')),
      show P.val = freeFrame4 u from unitsOfMatrix4_val _ hu,freeFrame4_scale]
    rfl
  have hDC : D*C' = Z*C*D := by
    apply Units.ext
    change frameDilationMatrix4 r * C'.val = Matrix.scalar (Fin 4) r * C.val * frameDilationMatrix4 r
    rw [Matrix.scalar_apply,← Matrix.smul_eq_diagonal_mul]
    exact companionDilation4 r b c
  have hZP : P*Z = Z*P := by
    apply Units.ext
    change P.val*Matrix.scalar (Fin 4) r = Matrix.scalar (Fin 4) r*P.val
    exact (Matrix.scalar_commute r (fun a => mul_comm r a) P.val).symm
  change Q*C'*Q⁻¹ = Z*(P*C*P⁻¹)
  calc
    _ = P*(D*C')*D⁻¹*P⁻¹ := by rw [hQ]; group
    _ = P*Z*C*P⁻¹ := by rw [hDC]; group
    _ = _ := by rw [hZP]; group

theorem companionFrameIntegral4_dilate (f : RealGL4 → ℂ) (hf : Measurable f)
    (hcent : ∀ (z : posCenterSubgroup4) (g : RealGL4), f (z.val*g) = f g)
    (r : ℝ) (hr : 0 < r) (b : Fin 3 → ℝ) (c : ℝ) (hc : c ≠ 0) :
    companionFrameIntegral4 f (scaledQuarticCoefficients4 r b) (r^4*c)
      (mul_ne_zero (pow_ne_zero _ hr.ne') hc) =
      (r^6 : ℝ) • companionFrameIntegral4 f b c hc := by
  let hc' := mul_ne_zero (pow_ne_zero 4 hr.ne') hc
  let A := frameScaleLinear4 r
  let G (u : U4) : ℂ := (|(freeFrame4 u).det|⁻¹ ^ 3 : ℝ) •
    f (companionFrameOrbit4 (scaledQuarticCoefficients4 r b) (r^4*c) hc' u)
  let F (u : U4) : ℂ := (|(freeFrame4 u).det|⁻¹ ^ 3 : ℝ) •
    f (companionFrameOrbit4 b c hc u)
  have hmA : Measurable A := A.toContinuousLinearMap.continuous.measurable
  have hmeasOrb (b : Fin 3 → ℝ) (c : ℝ) (hc : c ≠ 0) : Measurable (companionFrameOrbit4 b c hc) :=
    (((continuous_id.mul continuous_const).mul continuous_inv :
      Continuous (fun P : RealGL4 => P*quarticCompanionGL4 b c hc*P⁻¹))).measurable.comp
      (measurable_unitsOfMatrix4.comp continuous_freeFrame4.measurable)
  have hG : Measurable G := (continuous_freeFrame4.matrix_det.abs.measurable.inv.pow_const 3).smul
    (hf.comp (hmeasOrb _ _ hc'))
  have hmap : Measure.map A (volume : Measure U4) = ENNReal.ofReal (r^24)⁻¹ • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (show A.det ≠ 0 by rw [show A.det = r^24 from frameScaleLinear4_det r]; exact pow_ne_zero _ hr.ne')]
    rw [show A.det = r^24 from frameScaleLinear4_det r,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
  have hchange : (∫ u, G (A u)) = (r^24)⁻¹ • ∫ u, G u := by
    rw [← integral_map hmA.aemeasurable hG.aestronglyMeasurable,hmap,integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity)]
  have hpoint : (fun u => G (A u)) = fun u => r⁻¹^18 • F u := by
    funext u
    change (|(freeFrame4 (frameScaleLinear4 r u)).det|⁻¹ ^ 3 : ℝ) • _ = _
    rw [frameDilation_weight4 r hr]
    by_cases hu : (freeFrame4 u).det ≠ 0
    · let z : posCenterSubgroup4 := ⟨scalarGL4Hom (Units.mk0 r hr.ne'),⟨Units.mk0 r hr.ne',hr,rfl⟩⟩
      rw [companionFrameOrbit4_scale r hr b c hc u hu,hcent z (companionFrameOrbit4 b c hc u)]
      exact mul_smul _ _ _
    · rw [not_ne_iff.mp hu,abs_zero,_root_.inv_zero]
      simp [F,not_ne_iff.mp hu]
  rw [hpoint,integral_smul] at hchange
  have hG' : (∫ u, G u) = r^6 • ∫ u, F u := by
    have h := congrArg (fun v : ℂ => r^24 • v) hchange
    rw [smul_smul,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_smul] at h
    rw [← h]
    congr 1
    rw [inv_pow]
    field_simp [hr.ne']
  have hform (g : U4 → ℂ) : (∫ u, g u ∂frameHaarMeasure4) =
      ∫ u, (|(freeFrame4 u).det|⁻¹ ^ 3 : ℝ) • g u := by
    rw [frameHaarMeasure4,integral_withDensity_eq_integral_toReal_smul measurable_frameHaarDensity4
      (Filter.Eventually.of_forall frameHaarDensity4_lt_top)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by
      change (ENNReal.ofReal (|(freeFrame4 u).det|⁻¹ ^ 3)).toReal • g u = _
      rw [ENNReal.toReal_ofReal (by positivity)]
  simp only [companionFrameIntegral4,hform]
  exact hG'

end TruthMines.Results.GL4BeyondEndoscopy
