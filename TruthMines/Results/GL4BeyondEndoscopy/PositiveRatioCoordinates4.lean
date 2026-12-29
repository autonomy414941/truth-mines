-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealTwoBlockHaar4
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # The genuine inverse diagonal to radial/ratio Jacobian in GL2 -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory Set
open scoped Classical ENNReal Matrix BigOperators
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V2" => Fin 2→ℝ
local notation "P2" => positiveDiagonal 2

def inverseRatioMap4 (q : V2) : V2 := ![(q 0*q 1)⁻¹,(q 0)⁻¹]

def ratioOfInverseMap4 (a : V2) : V2 := ![(a 1)⁻¹,a 1/a 0]

theorem inverseRatioMap4_mem (q : V2) (hq : q∈P2) :
    inverseRatioMap4 q∈P2 := by
  intro i
  fin_cases i
  · exact inv_pos.mpr (mul_pos (hq 0) (hq 1))
  · exact inv_pos.mpr (hq 0)

theorem ratioOfInverseMap4_mem (a : V2) (ha : a∈P2) :
    ratioOfInverseMap4 a∈P2 := by
  intro i
  fin_cases i
  · exact inv_pos.mpr (ha 1)
  · exact div_pos (ha 1) (ha 0)

theorem inverseRatioMap4_left (q : V2) (hq : q∈P2) :
    ratioOfInverseMap4 (inverseRatioMap4 q)=q := by
  ext i
  fin_cases i <;> simp [inverseRatioMap4,ratioOfInverseMap4] 
  field_simp [(hq 0).ne',(hq 1).ne']

theorem inverseRatioMap4_right (a : V2) (ha : a∈P2) :
    inverseRatioMap4 (ratioOfInverseMap4 a)=a := by
  ext i
  fin_cases i <;> simp [inverseRatioMap4,ratioOfInverseMap4]
  field_simp [(ha 0).ne',(ha 1).ne']

theorem inverseRatioMap4_injOn : InjOn inverseRatioMap4 P2 :=
  fun q hq q' hq' h=>by rw [←inverseRatioMap4_left q hq,←inverseRatioMap4_left q' hq',h]

theorem inverseRatioMap4_image : inverseRatioMap4 '' P2=P2 := by
  ext a
  constructor
  · rintro ⟨q,hq,rfl⟩; exact inverseRatioMap4_mem q hq
  · intro ha
    exact ⟨ratioOfInverseMap4 a,ratioOfInverseMap4_mem a ha,inverseRatioMap4_right a ha⟩

def inverseRatioDiffMat4 (q : V2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(q 0*q 1)⁻¹^2*q 1,-(q 0*q 1)⁻¹^2*q 0;
      -(q 0)⁻¹^2,0]

def inverseRatioDiff4 (q : V2) : V2→L[ℝ]V2 :=
  (Matrix.toLin' (inverseRatioDiffMat4 q)).toContinuousLinearMap

private def ratioProj4 (i : Fin 2) : V2→L[ℝ]ℝ := ContinuousLinearMap.proj i

theorem inverseRatioMap4_hasFDerivAt (q : V2) (hq : q∈P2) :
    HasFDerivAt inverseRatioMap4 (inverseRatioDiff4 q) q := by
  have h0 := (ratioProj4 0).hasFDerivAt (x:=q)
  have h1 := (ratioProj4 1).hasFDerivAt (x:=q)
  have h01 := h0.mul h1
  have hleft := (hasFDerivAt_inv (𝕜:=ℝ) (mul_ne_zero (hq 0).ne' (hq 1).ne')).comp q h01
  have hright := (hasFDerivAt_inv (𝕜:=ℝ) (hq 0).ne').comp q h0
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · change HasFDerivAt (fun q : V2=>(q 0*q 1)⁻¹) _ q
    apply hleft.congr_fderiv
    ext v
    simp [inverseRatioDiff4,inverseRatioDiffMat4,ratioProj4,Matrix.toLin'_apply,dotProduct,
      Fin.sum_univ_two,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply]
    ring
  · change HasFDerivAt (fun q : V2=>(q 0)⁻¹) _ q
    apply hright.congr_fderiv
    ext v
    simp [inverseRatioDiff4,inverseRatioDiffMat4,ratioProj4,Matrix.toLin'_apply,dotProduct,
      Fin.sum_univ_two,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply]
    ring

theorem inverseRatioDiff4_abs_det (q : V2) (hq : q∈P2) :
    |(inverseRatioDiff4 q).det|=(q 0^3*q 1^2)⁻¹ := by
  rw [show (inverseRatioDiff4 q).det=(inverseRatioDiffMat4 q).det from by
    exact LinearMap.det_toLin' _]
  rw [Matrix.det_fin_two]
  simp [inverseRatioDiffMat4]
  rw [abs_of_pos (hq 0),abs_of_pos (hq 1)]
  field_simp [(hq 0).ne',(hq 1).ne']

/-- The exact radial/ratio change of variables in the upper Iwasawa
density after inversion. No singular endpoint is included. -/
theorem inverseRatio_density_lintegral4 (F : V2→ℝ≥0∞) :
    (∫⁻ a in P2,ENNReal.ofReal ((a 0^2)⁻¹)*F a)=
      ∫⁻ q in P2,ENNReal.ofReal (q 0)⁻¹*F (inverseRatioMap4 q) := by
  rw [←inverseRatioMap4_image]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure V2)
    (isOpen_positiveDiagonal 2).measurableSet
    (fun q hq=>(inverseRatioMap4_hasFDerivAt q hq).hasFDerivWithinAt) inverseRatioMap4_injOn]
  rw [inverseRatioMap4_image]
  apply setLIntegral_congr_fun (isOpen_positiveDiagonal 2).measurableSet
  intro q hq
  change ENNReal.ofReal |(inverseRatioDiff4 q).det| * (ENNReal.ofReal ((inverseRatioMap4 q 0)^2)⁻¹*F (inverseRatioMap4 q))=_
  rw [inverseRatioDiff4_abs_det q hq,←mul_assoc,←ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg (pow_nonneg (hq 0).le _) (sq_nonneg _)))]
  congr 2
  simp [inverseRatioMap4]
  field_simp [(hq 0).ne',(hq 1).ne']

end TruthMines.Results.GL4BeyondEndoscopy
