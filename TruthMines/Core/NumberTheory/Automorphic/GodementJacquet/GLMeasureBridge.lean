/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.MatrixHaar
public import TruthMines.Core.NumberTheory.Automorphic.LocalMeasure

import TruthMines.Core.NumberTheory.Transcendence.Shared.MatOp
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TruthMines.Core.MeasureTheory.WithDensityMap

/-!
The determinant-density bridge from additive matrix Haar to group Haar.

The unified left/right Jacobian and the right-Haar argument are due to
contributor w-0a73 (research revision 9b559b3109f1b7bac47526bd65d72b45b58e4156).
-/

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

open scoped Matrix.Norms.Operator in
theorem matrixVal_isOpenEmbedding (n : ℕ) :
    IsOpenEmbedding (fun g : FinitePlaceGL n v => g.val) :=
  Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) Fv)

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

private theorem map_invertibleMatrixMeasure_equiv (e : Gv ≃ᵐ Gv) (E : Mv ≃ᵐ Mv)
    (h : ∀ g : Gv, (e g).val = E g.val) (c : ℝ≥0∞)
    (hE : (matrixMeasure v n).map E = c • matrixMeasure v n) :
    (invertibleMatrixMeasure v n).map e = c • invertibleMatrixMeasure v n := by
  let f : Gv → Mv := fun g => g.val
  have hf : MeasurableEmbedding f := (matrixVal_isOpenEmbedding v n).measurableEmbedding
  ext S hS
  have hpre : f '' (e ⁻¹' S) = E ⁻¹' (f '' S) := by
    ext A
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨e g, hg, h g⟩
    · rintro ⟨g, hg, he⟩
      refine ⟨e.symm g, ?_, E.injective ?_⟩
      · simpa only [Set.mem_preimage, MeasurableEquiv.apply_symm_apply] using hg
      · rw [← h, MeasurableEquiv.apply_symm_apply]
        exact he
  change ((matrixMeasure v n).comap f).map e S =
    (c • (matrixMeasure v n).comap f) S
  rw [Measure.map_apply e.measurable hS, hf.comap_apply, hpre,
    ← Measure.map_apply E.measurable (hf.measurableSet_image' hS), hE,
    Measure.smul_apply, Measure.smul_apply, hf.comap_apply]

/-- Native left multiplication on the additive restriction has the same
multiplier as it does on the ambient matrix space. -/
theorem map_invertibleMatrixMeasure_mul_left (g : Gv) :
    (invertibleMatrixMeasure v n).map (g * ·) =
      determinantDensity v g • invertibleMatrixMeasure v n := by
  let L := Units.mulLeftLinearEquiv Fv Mv g
  let E : Mv ≃ᵐ Mv :=
    { toEquiv := L.toEquiv
      measurable_toFun := L.toContinuousLinearEquiv.continuous.measurable
      measurable_invFun := L.toContinuousLinearEquiv.symm.continuous.measurable }
  exact map_invertibleMatrixMeasure_equiv v (MeasurableEquiv.mulLeft g) E
    (fun _ => rfl) (determinantDensity v g) (map_matrixMeasure_left v g)

/-- Native right multiplication on the additive restriction has the same
multiplier as on the ambient matrix space. -/
theorem map_invertibleMatrixMeasure_mul_right (g : Gv) :
    (invertibleMatrixMeasure v n).map (· * g) =
      determinantDensity v g • invertibleMatrixMeasure v n := by
  let L := g.mulRightLinearEquiv Fv
  let E : Mv ≃ᵐ Mv :=
    { toEquiv := L.toEquiv
      measurable_toFun := L.toContinuousLinearEquiv.continuous.measurable
      measurable_invFun := L.toContinuousLinearEquiv.symm.continuous.measurable }
  exact map_invertibleMatrixMeasure_equiv v (MeasurableEquiv.mulRight g) E
    (fun _ => rfl) (determinantDensity v g) (map_matrixMeasure_right v g)

private theorem determinantWeightedMatrixMeasure_map_eq_self
    (e : Gv ≃ᵐ Gv) (g : Gv)
    (hmap : (invertibleMatrixMeasure v n).map e =
      determinantDensity v g • invertibleMatrixMeasure v n)
    (hdensity : (determinantDensity v ∘ e.symm) =
      determinantDensity v g⁻¹ • determinantDensity v) :
    (determinantWeightedMatrixMeasure v n).map e = determinantWeightedMatrixMeasure v n := by
  unfold determinantWeightedMatrixMeasure
  rw [TruthMines.Core.MeasureTransport.map_withDensity_equiv e _ (determinantDensity_measurable v),
    hmap, withDensity_smul_measure,
    hdensity, withDensity_smul _ (determinantDensity_measurable v), smul_smul,
    ← determinantDensity_mul, mul_inv_cancel, determinantDensity_one, one_smul]

instance determinantWeightedMatrixMeasure_isMulLeftInvariant (n : ℕ) :
    IsMulLeftInvariant (determinantWeightedMatrixMeasure v n) := by
  constructor
  intro g
  let e := MeasurableEquiv.mulLeft g
  change (determinantWeightedMatrixMeasure v n).map e = _
  apply determinantWeightedMatrixMeasure_map_eq_self v e g (map_invertibleMatrixMeasure_mul_left v g)
  funext h
  exact determinantDensity_mul v g⁻¹ h

/-- The same determinant density cancels the right matrix Jacobian.
This is the right-invariance part of unimodularity of the native GL. -/
instance determinantWeightedMatrixMeasure_isMulRightInvariant (n : ℕ) :
    IsMulRightInvariant (determinantWeightedMatrixMeasure v n) := by
  constructor
  intro g
  let e := MeasurableEquiv.mulRight g
  change (determinantWeightedMatrixMeasure v n).map e = _
  apply determinantWeightedMatrixMeasure_map_eq_self v e g (map_invertibleMatrixMeasure_mul_right v g)
  funext h
  change determinantDensity v (h * g⁻¹) = determinantDensity v g⁻¹ * determinantDensity v h
  rw [determinantDensity_mul, mul_comm]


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

/-- A normalized Haar measure on the actual finite-place GL is right invariant. -/
theorem normalizedHaar_isMulRightInvariant (μ : Measure Gv) [IsHaarMeasure μ]
    (hμ : μ Kset = 1) : IsMulRightInvariant μ := by
  rw [normalizedHaar_eq_matrixDensity v μ hμ]
  infer_instance

/-- Every left Haar measure on the actual finite-place GL is right
invariant, independently of its scalar normalization. -/
theorem finitePlaceGL_haar_isMulRightInvariant (μ : Measure Gv) [IsHaarMeasure μ] :
    IsMulRightInvariant μ := by
  let _ : LocallyCompactSpace Mv := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → Fv))
  let _ : LocallyCompactSpace Gv := (matrixVal_isOpenEmbedding v n).locallyCompactSpace
  let _ : SecondCountableTopology Gv := generalLinearGroup_secondCountable n
  let C : PositiveCompacts Gv :=
    ⟨⟨Kset, finitePlaceIntegralSubgroup_isCompact n v⟩, by
      rw [(finitePlaceIntegralSubgroup_isOpen n v).interior_eq]
      exact ⟨1, (finitePlaceIntegralSubgroup n v).one_mem⟩⟩
  have h0 : haarMeasure C Kset = 1 := haarMeasure_self
  have inst : IsMulRightInvariant (haarMeasure C) := normalizedHaar_isMulRightInvariant v _ h0
  rw [haarMeasure_unique μ C]
  infer_instance

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
