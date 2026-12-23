/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.IwasawaHaar

import TruthMines.Core.MeasureTheory.WithDensityMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.LinearAlgebra.Determinant

/-!
# Right invariance and involutions of normalized real GL Haar

Left and right multiplication on the additive matrix space have the same
absolute determinant. Their determinant density corrects both Jacobians.
Haar uniqueness transfers the resulting invariances to the same Iwasawa
measure, not to a parallel group measure.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix Set Topology TopologicalSpace
open TruthMines.Core.NumberTheory.Automorphic TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped ENNReal Matrix Matrix.Norms.Operator Pointwise

namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

set_option autoImplicit false

local notation "Mat[" n "]" => Matrix (Fin n) (Fin n) ℝ
local notation "GLR[" n "]" => Gn n ℝ

private instance (n : ℕ) : LocallyCompactSpace (Mat[n]) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))

/-- Entrywise Lebesgue measure on real matrices, with the usual
self-dual normalization in each real entry. -/
abbrev realMatrixMeasure (n : ℕ) : Measure (Mat[n]) :=
  (volume : Measure (Fin n → Fin n → ℝ))

private instance (n : ℕ) : IsAddHaarMeasure (realMatrixMeasure n) := by
  let : IsAddHaarMeasure (volume : Measure (Fin n → ℝ)) := isAddHaarMeasure_volume_pi (Fin n)
  change IsAddHaarMeasure (Measure.pi fun _ : Fin n => (volume : Measure (Fin n → ℝ)))
  infer_instance

private theorem det_realMatrix_mulRight {n : ℕ} (g : GLR[n]) :
    (g.mulRightLinearEquiv ℝ).toLinearMap.det = g.val.det ^ n := by
  let T := Matrix.toLin' g.valᵀ
  have hav : (g.mulRightLinearEquiv ℝ).toLinearMap =
      LinearMap.pi (fun i : Fin n => T.comp (LinearMap.proj i)) := by
    ext1 A
    funext i j
    change (A * g.val) i j = T (A i) j
    simp [T, Matrix.toLin'_apply', Matrix.mul_apply, Matrix.vecMul_apply_eq_sum]
  let P : (Fin n → Fin n → ℝ) →ₗ[ℝ] (Fin n → Fin n → ℝ) :=
    LinearMap.pi (fun i : Fin n => T.comp (LinearMap.proj i))
  have he : P.det = g.val.det ^ n := by
    unfold P
    rw [LinearMap.det_pi]
    change (∏ _ : Fin n, (Matrix.toLin' g.valᵀ).det) = _
    simp [LinearMap.det_toLin', Matrix.det_transpose]
  exact (congrArg LinearMap.det hav).trans he

private theorem det_realMatrix_mulLeft {n : ℕ} (g : GLR[n]) :
    (g.mulLeftLinearEquiv ℝ (Mat[n])).toLinearMap.det = g.val.det ^ n := by
  let T := Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ
  let gt : GLR[n] := ⟨g.valᵀ, g.invᵀ, by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]⟩
  have h : (g.mulLeftLinearEquiv ℝ (Mat[n])).toLinearMap =
      (T : Mat[n] →ₗ[ℝ] Mat[n]).comp ((gt.mulRightLinearEquiv ℝ).toLinearMap.comp T.symm.toLinearMap) := by
    ext1 A
    change g.val * A = (Aᵀ * g.valᵀ)ᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [h, LinearMap.det_conj, det_realMatrix_mulRight]
  change _ = _
  simp [gt]

/-- The real determinant density, also the scaling factor for the
pushforward of entry volume by either multiplication map. -/
def realGLDensity {n : ℕ} (g : GLR[n]) : ℝ≥0∞ :=
  ENNReal.ofReal (|g.val.det|⁻¹ ^ n)

private theorem realGLDensity_pos {n : ℕ} (g : GLR[n]) : 0 < realGLDensity g := by
  apply ENNReal.ofReal_pos.mpr
  exact pow_pos (inv_pos.mpr (abs_pos.mpr g.det_ne_zero)) n

private theorem realGLDensity_real_continuous (n : ℕ) :
    Continuous (fun g : GLR[n] => |g.val.det|⁻¹ ^ n) := by
  have hd : Continuous (fun g : GLR[n] => |g.val.det|) :=
    (generalLinearGroup_val_isEmbedding (F := ℝ) n).continuous.matrix_det.abs
  exact (hd.inv₀ (fun g => (abs_pos.mpr g.det_ne_zero).ne')).pow n

private theorem realGLDensity_measurable (n : ℕ) : Measurable (realGLDensity (n := n)) :=
  (realGLDensity_real_continuous n).measurable.ennreal_ofReal

private theorem realGLDensity_mul {n : ℕ} (a b : GLR[n]) :
    realGLDensity (a*b) = realGLDensity a * realGLDensity b := by
  unfold realGLDensity
  rw [Units.val_mul, Matrix.det_mul, abs_mul, mul_inv, mul_pow, ENNReal.ofReal_mul (by positivity)]

@[simp] private theorem realGLDensity_one (n : ℕ) : realGLDensity (1 : GLR[n]) = 1 := by
  simp [realGLDensity]

private theorem map_realMatrix_linear {n : ℕ} (L : Mat[n] →ₗ[ℝ] Mat[n]) (hL : L.det ≠ 0) :
    (realMatrixMeasure n).map L = ENNReal.ofReal |L.det⁻¹| • realMatrixMeasure n := by
  let Y := Fin n → Fin n → ℝ
  let T : Y →ₗ[ℝ] Y := L
  let μ : Measure Y := realMatrixMeasure n
  let : IsAddHaarMeasure μ := inferInstanceAs (IsAddHaarMeasure (realMatrixMeasure n))
  exact map_linearMap_addHaar_eq_smul_addHaar μ (f := T) hL

/-- Right multiplication pushes entry volume forward with inverse
determinant modulus to the power given by the number of rows. -/
theorem map_realMatrix_mulRight {n : ℕ} (g : GLR[n]) :
    (realMatrixMeasure n).map (g.mulRightLinearEquiv ℝ) =
      realGLDensity g • (realMatrixMeasure n) := by
  have h : (g.mulRightLinearEquiv ℝ).toLinearMap.det ≠ 0 := by
    rw [det_realMatrix_mulRight]
    exact pow_ne_zero _ g.det_ne_zero
  have hl := map_realMatrix_linear _ h
  change (realMatrixMeasure n).map (g.mulRightLinearEquiv ℝ).toLinearMap = _
  rw [hl, det_realMatrix_mulRight, abs_inv, abs_pow, ← inv_pow]
  rfl

/-- Left multiplication pushes entry volume forward with inverse
determinant modulus to the power given by the number of columns. -/
theorem map_realMatrix_mulLeft {n : ℕ} (g : GLR[n]) :
    (realMatrixMeasure n).map (g.mulLeftLinearEquiv ℝ (Mat[n])) =
      realGLDensity g • (realMatrixMeasure n) := by
  have h : (g.mulLeftLinearEquiv ℝ (Mat[n])).toLinearMap.det ≠ 0 := by
    rw [det_realMatrix_mulLeft]
    exact pow_ne_zero _ g.det_ne_zero
  have hl := map_realMatrix_linear _ h
  change (realMatrixMeasure n).map (g.mulLeftLinearEquiv ℝ (Mat[n])).toLinearMap = _
  rw [hl, det_realMatrix_mulLeft, abs_inv, abs_pow, ← inv_pow]
  rfl

/-- The native invertible locus is open in the space of real matrices. -/
theorem realGL_chart (n : ℕ) : IsOpenEmbedding (fun g : GLR[n] => g.val) :=
  Units.isOpenEmbedding_val

/-- Entry Lebesgue restricted along the open embedding of invertible
matrices into all matrices. -/
def realGLAddMeasure (n : ℕ) : Measure (GLR[n]) :=
  (realMatrixMeasure n).comap (fun g : GLR[n] => g.val)

private theorem realGLAddMeasure_relative {n : ℕ}
    (E : GLR[n] ≃ᵐ GLR[n]) (L : Mat[n] ≃ₗ[ℝ] Mat[n]) (c : ℝ≥0∞)
    (hC : (realMatrixMeasure n).map L = c • realMatrixMeasure n)
    (hComm : ∀ g : GLR[n], (E g).val = L g.val) :
    (realGLAddMeasure n).map E = c • realGLAddMeasure n := by
  let j : GLR[n] → Mat[n] := fun g => g.val
  have hj := (realGL_chart n).measurableEmbedding
  have hL : Measurable L := L.toContinuousLinearEquiv.continuous.measurable
  ext S hS
  have hpre : j '' (E ⁻¹' S) = L ⁻¹' (j '' S) := by
    ext A
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨E x,hx,hComm x⟩
    · rintro ⟨x,hx,he⟩
      refine ⟨E.symm x, ?_, ?_⟩
      · change E (E.symm x) ∈ S
        simpa only [E.apply_symm_apply] using hx
      · apply L.injective
        rw [← hComm, E.apply_symm_apply]
        exact he
  change (((realMatrixMeasure n).comap j).map E) S = (c • (realMatrixMeasure n).comap j) S
  rw [Measure.map_apply E.measurable hS, hj.comap_apply, hpre,
    ← Measure.map_apply hL (hj.measurableSet_image' hS)]
  change ((realMatrixMeasure n).map L) (j '' S) = _
  rw [hC, Measure.smul_apply, Measure.smul_apply, hj.comap_apply]

/-- Multiplicative Haar on the actual real general linear group from
entrywise Lebesgue and the density |det|⁻ⁿ, before the compact
Iwasawa normalization has been imposed. -/
def realGLWeighted (n : ℕ) : Measure (GLR[n]) :=
  (realGLAddMeasure n).withDensity realGLDensity

private theorem realGLWeighted_preserved {n : ℕ} (g : GLR[n]) (e : GLR[n] ≃ᵐ GLR[n])
    (hE : (realGLAddMeasure n).map e = realGLDensity g • realGLAddMeasure n)
    (hF : ∀ x, realGLDensity (e.symm x) = realGLDensity g⁻¹ * realGLDensity x) :
    (realGLWeighted n).map e = realGLWeighted n := by
  unfold realGLWeighted
  rw [TruthMines.Core.MeasureTransport.map_withDensity_equiv e _ (realGLDensity_measurable n), hE, withDensity_smul_measure]
  have he : realGLDensity ∘ e.symm = realGLDensity g⁻¹ • realGLDensity := funext hF
  rw [he, withDensity_smul _ (realGLDensity_measurable n), smul_smul, ← realGLDensity_mul,
    mul_inv_cancel, realGLDensity_one, one_smul]

private theorem realGLWeighted_left (n : ℕ) : IsMulLeftInvariant (realGLWeighted n) := by
  constructor
  intro g
  refine realGLWeighted_preserved g (MeasurableEquiv.mulLeft g) ?_ ?_
  · exact realGLAddMeasure_relative _ _ _ (map_realMatrix_mulLeft g) fun _ => rfl
  · exact fun x => realGLDensity_mul g⁻¹ x

private theorem realGLWeighted_right (n : ℕ) : IsMulRightInvariant (realGLWeighted n) := by
  constructor
  intro g
  refine realGLWeighted_preserved g (MeasurableEquiv.mulRight g) ?_ ?_
  · exact realGLAddMeasure_relative _ _ _ (map_realMatrix_mulRight g) fun _ => rfl
  · exact fun x => (realGLDensity_mul x g⁻¹).trans (mul_comm _ _)

private theorem realGLWeighted_isHaar (n : ℕ) : IsHaarMeasure (realGLWeighted n) := by
  let I := realGL_chart n
  let : LocallyCompactSpace (GLR[n]) := I.locallyCompactSpace
  let : IsFiniteMeasureOnCompacts (realGLAddMeasure n) := ⟨fun S hS => by
    change ((realMatrixMeasure n).comap fun g : GLR[n] => g.val) S < ⊤
    rw [I.measurableEmbedding.comap_apply]
    exact (hS.image I.continuous).measure_lt_top⟩
  let : IsLocallyFiniteMeasure (realGLWeighted n) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (realGLDensity_real_continuous n)
  have hac : realGLAddMeasure n ≪ realGLWeighted n :=
    withDensity_absolutelyContinuous' (realGLDensity_measurable n).aemeasurable
      (Filter.Eventually.of_forall fun g => (realGLDensity_pos g).ne')
  have hop : IsOpenPosMeasure (realGLWeighted n) := by
    constructor
    intro S hS hSe hz
    have h0 : realGLAddMeasure n S = 0 := hac hz
    change ((realMatrixMeasure n).comap fun g : GLR[n] => g.val) S = 0 at h0
    rw [I.measurableEmbedding.comap_apply] at h0
    exact ((I.isOpenMap _ hS).measure_pos (realMatrixMeasure n) (hSe.image _)).ne' h0
  exact {
    toIsMulLeftInvariant := realGLWeighted_left n
    lt_top_of_isCompact := fun S hS => hS.measure_lt_top
    toIsOpenPosMeasure := hop }

/-- The canonical compact-normalized Haar is a finite scalar multiple
of the entrywise determinant-density Haar. -/
theorem exists_realGLHaar_eq_smul_matrixDensity (n : ℕ) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ realGLHaar n = c • realGLWeighted n := by
  let : LocallyCompactSpace (GLR[n]) := (realGL_chart n).locallyCompactSpace
  let : SecondCountableTopology (GLR[n]) := generalLinearGroup_secondCountable n
  let μ := realGLHaar n
  let ν := realGLWeighted n
  let : IsHaarMeasure μ := realGLHaar_isHaar n
  let : IsHaarMeasure ν := realGLWeighted_isHaar n
  let C : PositiveCompacts (GLR[n]) := Classical.choice inferInstance
  have hC : ν (C : Set _) ≠ 0 :=
    (measure_pos_of_nonempty_interior _ C.interior_nonempty).ne'
  have hνTop : ν (C : Set _) ≠ ∞ := C.isCompact.measure_lt_top.ne
  have hμTop : μ (C : Set _) ≠ ∞ := C.isCompact.measure_lt_top.ne
  refine ⟨μ C / ν C, ?_, measure_eq_div_smul μ ν hC hνTop⟩
  rw [div_eq_mul_inv]
  exact ENNReal.mul_ne_top hμTop (ENNReal.inv_ne_top.mpr hC)

/-- Inserting exactly |det|ⁿ cancels the density in a Bochner integral. -/
theorem realGLWeighted_integral_matrix {n : ℕ} (F : Mat[n] → ℂ) :
    (∫ g : GLR[n], (|g.val.det| ^ n : ℝ) • F g.val ∂realGLWeighted n) =
      ∫ A in Set.range (fun g : GLR[n] => g.val), F A ∂realMatrixMeasure n := by
  let e := realGL_chart n
  let f : GLR[n] → Mat[n] := fun g => g.val
  have hmap : MeasurePreserving f (realGLAddMeasure n)
      ((realMatrixMeasure n).restrict (Set.range f)) := by
    refine ⟨e.continuous.measurable, ?_⟩
    exact e.measurableEmbedding.map_comap (realMatrixMeasure n)
  rw [realGLWeighted, integral_withDensity_eq_integral_toReal_smul
    (realGLDensity_measurable n) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hF : (fun g : GLR[n] => (realGLDensity g).toReal •
      ((|g.val.det| ^ n : ℝ) • F g.val)) = F ∘ f := by
    funext g
    rw [realGLDensity, ENNReal.toReal_ofReal (by positivity), smul_smul, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ (abs_pos.mpr g.det_ne_zero).ne'), one_smul]
    rfl
  rw [hF]
  exact hmap.integral_comp e.measurableEmbedding F

theorem realGLHaar_rightInvariant (n : ℕ) : IsMulRightInvariant (realGLHaar n) := by
  let : IsMulRightInvariant (realGLWeighted n) := realGLWeighted_right n
  obtain ⟨c, -, hc⟩ := exists_realGLHaar_eq_smul_matrixDensity n
  rw [hc]
  infer_instance

/-- On a unimodular real matrix group, inversion preserves the Iwasawa normalization. -/
theorem realGLHaar_invInvariant (n : ℕ) : IsInvInvariant (realGLHaar n) := by
  let : LocallyCompactSpace (GLR[n]) := (realGL_chart n).locallyCompactSpace
  let : SecondCountableTopology (GLR[n]) := generalLinearGroup_secondCountable n
  let : MeasurableMul₂ (GLR[n]) := ⟨continuous_mul.measurable⟩
  let : MeasurableInv (GLR[n]) := ⟨continuous_inv.measurable⟩
  let μ := realGLHaar n
  let : IsHaarMeasure μ := realGLHaar_isHaar n
  let : IsMulRightInvariant μ := realGLHaar_rightInvariant n
  let C : PositiveCompacts (GLR[n]) := Classical.choice inferInstance
  let S : Set (GLR[n]) := (C : Set _) ∪ (C : Set _)⁻¹
  let P : PositiveCompacts (GLR[n]) := ⟨⟨S, C.isCompact.union C.isCompact.inv⟩,
    C.interior_nonempty.mono (interior_mono subset_union_left)⟩
  have hP : μ.inv (P : Set _) = μ (P : Set _) := by
    rw [Measure.inv_apply]
    change μ (((C : Set _) ∪ (C : Set _)⁻¹)⁻¹) = μ ((C : Set _) ∪ (C : Set _)⁻¹)
    have he : ((C : Set (GLR[n])) ∪ (C : Set _)⁻¹)⁻¹ = (C : Set _) ∪ (C : Set _)⁻¹ := by
      ext x
      change (x⁻¹ ∈ (C : Set _) ∨ (x⁻¹)⁻¹ ∈ (C : Set _)) ↔
        (x ∈ (C : Set _) ∨ x⁻¹ ∈ (C : Set _))
      rw [inv_inv, or_comm]
    rw [he]
  exact ⟨(haarMeasure_unique μ.inv P).trans (hP ▸ (haarMeasure_unique μ P).symm)⟩

/-- Transposition on the actual invertible real matrices, including its
continuous inverse. -/
def realGLTranspose (n : ℕ) : GLR[n] ≃ₜ GLR[n] := by
  let T (g : GLR[n]) : GLR[n] := ⟨g.valᵀ, g.invᵀ,
    by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]⟩
  have hT : Function.Involutive T := fun g => Units.ext (Matrix.transpose_transpose g.val)
  have hc : Continuous T := by
    apply (realGL_chart n).isEmbedding.isInducing.continuous_iff.mpr
    exact (realGL_chart n).continuous.matrix_transpose
  exact ⟨⟨T,T,hT,hT⟩,hc,hc⟩

@[simp] theorem realGLTranspose_val (n : ℕ) (g : GLR[n]) :
    (realGLTranspose n g).val = g.valᵀ := rfl

@[simp] theorem realGLTranspose_mul (n : ℕ) (g h : GLR[n]) :
    realGLTranspose n (g*h) = realGLTranspose n h * realGLTranspose n g :=
  Units.ext (Matrix.transpose_mul _ _)

@[simp] theorem realGLTranspose_involutive (n : ℕ) :
    Function.Involutive (realGLTranspose n) :=
  fun g => Units.ext (Matrix.transpose_transpose g.val)

/-- The Haar scale is unchanged by the transpose involution. -/
theorem realGLHaar_transpose_measurePreserving (n : ℕ) :
    MeasurePreserving (realGLTranspose n) (realGLHaar n) (realGLHaar n) := by
  let : LocallyCompactSpace (GLR[n]) := (realGL_chart n).locallyCompactSpace
  let : SecondCountableTopology (GLR[n]) := generalLinearGroup_secondCountable n
  let μ := realGLHaar n
  let : IsHaarMeasure μ := realGLHaar_isHaar n
  let : IsMulRightInvariant μ := realGLHaar_rightInvariant n
  let e := realGLTranspose n
  let E : GLR[n] ≃ᵐ GLR[n] := ⟨e.toEquiv,e.continuous.measurable,e.symm.continuous.measurable⟩
  let : SigmaFinite (μ.map e) := E.sigmaFinite_map
  have hInv := realGLTranspose_involutive n
  have hm : Measurable e := e.continuous.measurable
  let : IsMulLeftInvariant (μ.map e) := ⟨fun g => by
    have hr : Measurable (· * e g) := (continuous_mul_const (e g)).measurable
    have hl : Measurable (g * ·) := (continuous_const_mul g).measurable
    have heq : ((g * ·) : GLR[n] → GLR[n]) ∘ e = e ∘ (· * e g) := by
      funext x
      change g * e x = e (x * e g)
      rw [realGLTranspose_mul, hInv g]
    rw [Measure.map_map hl hm, heq, ← Measure.map_map hm hr, map_mul_right_eq_self]⟩
  let C : PositiveCompacts (GLR[n]) := Classical.choice inferInstance
  let P : PositiveCompacts (GLR[n]) :=
    ⟨⟨(C : Set _) ∪ e '' (C : Set _), C.isCompact.union (C.isCompact.image e.continuous)⟩,
      C.interior_nonempty.mono (interior_mono subset_union_left)⟩
  have hh : e ⁻¹' (C : Set _) = e '' (C : Set _) := by
    ext x
    constructor
    · intro hx
      exact ⟨e x, hx, hInv x⟩
    · rintro ⟨y, hy, rfl⟩
      show e (e y) ∈ (C : Set _)
      rwa [hInv y]
  have hP : (μ.map e) (P : Set _) = μ (P : Set _) := by
    rw [Measure.map_apply hm P.isCompact.measurableSet]
    change μ (e ⁻¹' ((C : Set _) ∪ e '' (C : Set _))) = _
    rw [Set.preimage_union, hh, Set.preimage_image_eq _ e.injective, Set.union_comm]
    rfl
  exact ⟨hm, (haarMeasure_unique (μ.map e) P).trans (hP ▸ (haarMeasure_unique μ P).symm)⟩


/-- Inversion preserves the same normalized Haar measure on the native group. -/
theorem realGLHaar_inv_measurePreserving (n : ℕ) :
    MeasurePreserving (Inv.inv : GLR[n] → GLR[n]) (realGLHaar n) (realGLHaar n) := by
  let : MeasurableInv (GLR[n]) := ⟨continuous_inv.measurable⟩
  let : IsInvInvariant (realGLHaar n) := realGLHaar_invInvariant n
  exact measurePreserving_inv _

/-- For a left orthogonal-invariant integrand, the lower triangular factor
alone carries the real matrix integral. The lower factor here is literally
the transpose of the positive upper entry chart, with the same normalization. -/
theorem realGLHaar_lower_lintegral (n : ℕ) (f : GLR[n] → ℝ≥0∞) (hf : Measurable f)
    (hK : ∀ (k : orthInGL n) (g : GLR[n]), f (k.val * g) = f g) :
    (∫⁻ g, f g ∂realGLHaar n) =
      ∫⁻ b, f (realGLTranspose n b.val) ∂realPositiveBorelHaar n := by
  let : IsProbabilityMeasure (realCompactHaar n) := realCompactHaar_isProbability n
  let e := realGLTranspose n
  have hOrth (k : orthInGL n) : e k.val ∈ orthInGL n := by
    apply (orthInGL_iff n _).2
    change k.val.valᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ
    apply (Matrix.mem_orthogonalGroup_iff _ _).2
    rw [Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).1 ((orthInGL_iff n _).1 k.property)
  calc
    _ = ∫⁻ g, f (e g) ∂realGLHaar n :=
      ((realGLHaar_transpose_measurePreserving n).lintegral_comp hf).symm
    _ = ∫⁻ b, (∫⁻ k, f (e (b.val * k.val⁻¹)) ∂realCompactHaar n) ∂realPositiveBorelHaar n :=
      realFactorMeasure_lintegral n (actualRealFactors_bijective n) _ (hf.comp e.continuous.measurable)
    _ = _ := by
      apply lintegral_congr
      intro b
      calc
        _ = ∫⁻ _k, f (e b.val) ∂realCompactHaar n := by
          apply lintegral_congr
          intro k
          change f (realGLTranspose n (b.val * k.val⁻¹)) = f (realGLTranspose n b.val)
          rw [realGLTranspose_mul]
          exact hK ⟨e (k⁻¹).val, hOrth k⁻¹⟩ (e b.val)
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
