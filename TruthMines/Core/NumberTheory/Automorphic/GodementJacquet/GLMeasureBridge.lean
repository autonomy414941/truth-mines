/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.MatrixHaar
public import TruthMines.Core.NumberTheory.Automorphic.LocalMeasure

import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The determinant-density bridge from additive matrix Haar to group Haar. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set NumberField Topology TopologicalSpace
open scoped ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Mv" => Matrix (Fin n) (Fin n) Fv
local notation "Kset" => (finitePlaceIntegralSubgroup n v : Set Gv)

theorem matrixVal_isOpenEmbedding (n : ℕ) :
    IsOpenEmbedding (fun g : FinitePlaceGL n v => g.val) := by
  refine ⟨generalLinearGroup_val_isEmbedding n, ?_⟩
  have h : Set.range (fun g : FinitePlaceGL n v => g.val) =
      {A : Matrix (Fin n) (Fin n) Fv | A.det ≠ 0} := by
    ext A
    exact ⟨fun ⟨g, hg⟩ => hg ▸ g.det_ne_zero,
      fun hA => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hA, rfl⟩⟩
  rw [h]
  exact isOpen_ne_fun (by fun_prop) continuous_const

/-- Restrict the additive matrix measure to the actual open invertible locus,
using the matrix entries of the native group. -/
def invertibleMatrixMeasure (n : ℕ) : Measure (FinitePlaceGL n v) :=
  (matrixMeasure v n).comap (fun g : FinitePlaceGL n v => g.val)

/-- The positive density of multiplicative Haar relative to additive
Haar on invertible matrices; the volume normalization is separate. -/
def determinantDensity (g : Gv) : ℝ≥0∞ :=
  determinantInverseModule v g.val ^ n

@[fun_prop] theorem determinantDensity_measurable : Measurable (determinantDensity (n := n) v) := by
  unfold determinantDensity determinantInverseModule
  have h := (matrixVal_isOpenEmbedding v n).continuous
  fun_prop

theorem determinantDensity_mul (g h : Gv) :
    determinantDensity v (g * h) = determinantDensity v g * determinantDensity v h := by
  simp only [determinantDensity, Units.val_mul, determinantInverseModule_mul, mul_pow]

@[simp] theorem determinantDensity_one : determinantDensity (n := n) v 1 = 1 := by
  simp [determinantDensity, determinantInverseModule]

/-- The unnormalized determinant-weighted matrix measure on the native group. -/
def determinantWeightedMatrixMeasure (n : ℕ) : Measure (FinitePlaceGL n v) :=
  (invertibleMatrixMeasure v n).withDensity (determinantDensity v)

/-- The additive restriction has the same multiplier under native left
multiplication as the ambient matrix measure. -/
theorem map_invertibleMatrixMeasure_mul_left (g : Gv) :
    (invertibleMatrixMeasure v n).map (g * ·) =
      determinantDensity v g • invertibleMatrixMeasure v n := by
  let f : Gv → Mv := fun g => g.val
  let l : Mv → Mv := fun A => g.val * A
  have hf : MeasurableEmbedding f := (matrixVal_isOpenEmbedding v n).measurableEmbedding
  have hl : Measurable l := continuous_const.mul continuous_id |>.measurable
  have hg : Measurable (g * ·) := (MeasurableEquiv.mulLeft g).measurable
  ext S hS
  have hpre : f '' ((g * ·) ⁻¹' S) = l ⁻¹' (f '' S) := by
    ext A
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨g * h, hh, rfl⟩
    · rintro ⟨h, hh, hEq⟩
      have hcancel : g⁻¹.val * (g.val * A) = A := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      refine ⟨g⁻¹ * h, ?_, ?_⟩
      · change g * (g⁻¹ * h) ∈ S
        simpa [← mul_assoc] using hh
      · exact (congrArg (g⁻¹.val * ·) hEq).trans hcancel
  change ((matrixMeasure v n).comap f).map (g * ·) S =
    (determinantDensity v g • (matrixMeasure v n).comap f) S
  rw [Measure.map_apply hg hS, hf.comap_apply, hpre,
    ← Measure.map_apply hl (hf.measurableSet_image' hS)]
  change ((matrixMeasure v n).map (fun A : Mv => g.val * A)) (f '' S) = _
  rw [map_matrixMeasure_left v g, Measure.smul_apply, Measure.smul_apply, hf.comap_apply]
  rfl

private theorem map_withDensity_equiv {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)
    (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext S hS
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
    withDensity_apply _ hS, setLIntegral_map hS (hf.comp e.symm.measurable) e.measurable]
  simp

instance determinantWeightedMatrixMeasure_isMulLeftInvariant (n : ℕ) :
    IsMulLeftInvariant (determinantWeightedMatrixMeasure v n) := by
  constructor
  intro g
  let e := MeasurableEquiv.mulLeft g
  change ((invertibleMatrixMeasure v n).withDensity (determinantDensity v)).map e =
    (invertibleMatrixMeasure v n).withDensity (determinantDensity v)
  rw [map_withDensity_equiv e _ (determinantDensity_measurable v)]
  change ((invertibleMatrixMeasure v n).map (g * ·)).withDensity
    (fun h => determinantDensity v (g⁻¹ * h)) = _
  rw [map_invertibleMatrixMeasure_mul_left v g, withDensity_smul_measure]
  have he : (fun h => determinantDensity v (g⁻¹ * h)) =
      determinantDensity v g⁻¹ • determinantDensity v := by
    funext h
    exact determinantDensity_mul v g⁻¹ h
  rw [he, withDensity_smul _ (determinantDensity_measurable v), smul_smul,
    ← determinantDensity_mul, mul_inv_cancel, determinantDensity_one, one_smul]

theorem determinant_order_eq_zero_of_integral (g : Gv)
    (hg : g ∈ finitePlaceIntegralSubgroup n v) : v.ord (Matrix.GeneralLinearGroup.det g) = 0 := by
  obtain ⟨k, rfl⟩ := hg
  let f := (Place.fin v).subring.subtype
  let a : Fvˣ := Units.map f.toMonoidHom (Matrix.GeneralLinearGroup.det k)
  have hd : (Matrix.GeneralLinearGroup.map f k).val.det = (a : Fv) := by
    change (k.val.map f).det = f k.val.det
    exact (RingHom.map_det f k.val).symm
  have h₁ : 0 ≤ v.ord a := (v.ord_nonneg_iff a).2
    (Local.norm_coe_le_one (Matrix.GeneralLinearGroup.det k).val)
  have h₂ : 0 ≤ v.ord a⁻¹ := (v.ord_nonneg_iff a⁻¹).2
    (Local.norm_coe_le_one ((Matrix.GeneralLinearGroup.det k)⁻¹).val)
  have hzero : v.ord a = 0 := by rw [v.ord_inv] at h₂; omega
  have he : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map f k) = a := Units.ext hd
  change v.ord (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map f k)) = 0
  rw [he, hzero]

theorem determinantDensity_eq_one_of_integral (g : Gv)
    (hg : g ∈ finitePlaceIntegralSubgroup n v) : determinantDensity v g = 1 := by
  change ENNReal.ofReal (((Place.fin v).moduleCharacter
    ((Matrix.GeneralLinearGroup.det g : Fvˣ) : Fv))⁻¹) ^ n = 1
  rw [finitePlace_moduleCharacter_eq_zpow, determinant_order_eq_zero_of_integral v g hg]
  simp

/-- No volume is asserted by definition: on the integer subgroup the matrix
density is one, so its mass is exactly the additive mass of its matrix image. -/
theorem determinantWeightedMatrixMeasure_integralGroup :
    determinantWeightedMatrixMeasure v n Kset =
      matrixMeasure v n ((fun g : Gv => g.val) '' Kset) := by
  have hK : MeasurableSet Kset := (finitePlaceIntegralSubgroup_isOpen n v).measurableSet
  rw [determinantWeightedMatrixMeasure, withDensity_apply _ hK]
  calc
    _ = ∫⁻ g in Kset, (1 : ℝ≥0∞) ∂invertibleMatrixMeasure v n :=
      setLIntegral_congr_fun hK (determinantDensity_eq_one_of_integral v)
    _ = _ := by
      simp [invertibleMatrixMeasure, (matrixVal_isOpenEmbedding v n).measurableEmbedding.comap_apply]

instance determinantWeightedMatrixMeasure_isHaar :
    IsHaarMeasure (determinantWeightedMatrixMeasure v n) := by
  have hO := finitePlaceIntegralSubgroup_isOpen n v
  have hK := finitePlaceIntegralSubgroup_isCompact n v
  have hN : (Kset).Nonempty := ⟨1, (finitePlaceIntegralSubgroup n v).one_mem⟩
  have hI := (matrixVal_isOpenEmbedding v n).isOpenMap _ hO
  have hC := hK.image (matrixVal_isOpenEmbedding v n).continuous
  refine isHaarMeasure_of_isCompact_nonempty_interior _ Kset hK
    (by simpa only [hO.interior_eq] using hN) ?_ ?_
  · rw [determinantWeightedMatrixMeasure_integralGroup v]
    exact (hI.measure_pos (matrixMeasure v n) (hN.image _)).ne'
  · rw [determinantWeightedMatrixMeasure_integralGroup v]
    exact hC.measure_ne_top

/-- Every genuinely normalized left Haar measure on the actual local group
is the additive-matrix measure with the determinant density, divided by
the additive mass of the actual integer group. -/
theorem normalizedHaar_eq_matrixDensity (μ : Measure Gv) [IsHaarMeasure μ] (hμ : μ Kset = 1) :
    μ = (matrixMeasure v n ((fun g : Gv => g.val) '' Kset))⁻¹ •
      determinantWeightedMatrixMeasure v n := by
  have : LocallyCompactSpace Mv := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → Fv))
  have : LocallyCompactSpace Gv := (matrixVal_isOpenEmbedding v n).locallyCompactSpace
  have : SecondCountableTopology Gv := generalLinearGroup_secondCountable n
  let C : PositiveCompacts Gv :=
    ⟨⟨Kset, finitePlaceIntegralSubgroup_isCompact n v⟩, by
      rw [(finitePlaceIntegralSubgroup_isOpen n v).interior_eq]
      exact ⟨1, (finitePlaceIntegralSubgroup n v).one_mem⟩⟩
  have h1 := haarMeasure_unique μ C
  have h2 := haarMeasure_unique (determinantWeightedMatrixMeasure v n) C
  change μ = μ Kset • haarMeasure C at h1
  change determinantWeightedMatrixMeasure v n =
    determinantWeightedMatrixMeasure v n Kset • haarMeasure C at h2
  rw [hμ, one_smul] at h1
  rw [determinantWeightedMatrixMeasure_integralGroup v] at h2
  let c := matrixMeasure v n ((fun g : Gv => g.val) '' Kset)
  have hc : c ≠ 0 := by
    change matrixMeasure v n ((fun g : Gv => g.val) '' Kset) ≠ 0
    rw [← determinantWeightedMatrixMeasure_integralGroup v]
    exact ((finitePlaceIntegralSubgroup_isOpen n v).measure_pos _
      ⟨1, (finitePlaceIntegralSubgroup n v).one_mem⟩).ne'
  have hc' : c ≠ ∞ := by
    change matrixMeasure v n ((fun g : Gv => g.val) '' Kset) ≠ ∞
    rw [← determinantWeightedMatrixMeasure_integralGroup v]
    exact (finitePlaceIntegralSubgroup_isCompact n v).measure_ne_top
  rw [h1, h2]
  change haarMeasure C = c⁻¹ • c • haarMeasure C
  rw [smul_smul, ENNReal.inv_mul_cancel hc hc', one_smul]

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
