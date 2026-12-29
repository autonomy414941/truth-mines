-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealCyclicCentralizerJacobian4
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RealHaarDensity

/-! ## Cyclic-vector coordinates for actual real matrix Haar integration -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Module
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "μ₄" => realMatrixMeasure 4
local notation "V4" => Fin 4 → ℝ

theorem isOpen_centralizerProductDomain4 (d : V4) : IsOpen (centralizerProductDomain4 d) := by
  have hp : Continuous chartFrame4 := frameLinear4.toContinuousLinearMap.continuous.add continuous_const
  have ha : Continuous (fun x : M4 => companionCentralizerLinear4 d (x 3)) :=
    (companionCentralizerLinear4 d).toContinuousLinearMap.continuous.comp (continuous_apply 3)
  exact (isClosed_singleton.preimage hp.matrix_det).isOpen_compl.inter
    (isClosed_singleton.preimage ha.matrix_det).isOpen_compl

/-- The product chart has its measured Jacobian on the native entrywise
Lebesgue measure, for the actual full polynomial centralizer. -/
theorem centralizerProduct_integral4 (d : V4) (F : M4 → ℂ) :
    (∫ g in centralizerProductRange4 d, F g ∂μ₄) =
      ∫ x in centralizerProductDomain4 d,
        (|(chartFrame4 x).det| * |(companionCentralizerLinear4 d (x 3)).det| ^ 3 : ℝ) •
          F (centralizerProductChart4 d x) ∂μ₄ := by
  rw [← centralizerProduct_image4]
  let H : NormedAddCommGroup M4 := Matrix.linftyOpNormedAddCommGroup
  let : @BorelSpace M4 H.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ :=
    inferInstanceAs (BorelSpace (Fin 4 → Fin 4 → ℝ))
  let : IsAddHaarMeasure (volume : Measure V4) := isAddHaarMeasure_volume_pi (Fin 4)
  let : @IsAddHaarMeasure M4 H.toAddCommGroup.toAddGroup
      H.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ μ₄ := by
    change IsAddHaarMeasure (Measure.pi (fun _ : Fin 4 => (volume : Measure V4)))
    infer_instance
  have h := integral_image_eq_integral_abs_det_fderiv_smul μ₄
    (isOpen_centralizerProductDomain4 d).measurableSet
    (fun x hx => (centralizerProduct_hasFDerivAt4 d x hx).hasFDerivWithinAt)
    (centralizerProduct_injOn4 d) F
  refine h.trans ?_
  apply setIntegral_congr_fun (isOpen_centralizerProductDomain4 d).measurableSet
  intro x hx
  change |(centralizerProductDiff4 d x).det| • F (centralizerProductChart4 d x) = _
  rw [centralizerProduct_abs_det4 d x hx]

/-- Haar density in the polynomial commutant and its three independent
cyclic-frame columns.  The calculation includes the factor of the
centralizer determinant, not just the additive coordinate Jacobian. -/
theorem centralizerProduct_weighted_integral4 (d : V4) (F : M4 → ℂ) :
    (∫ g in centralizerProductRange4 d, (|g.det|⁻¹ ^ 4 : ℝ) • F g ∂μ₄) =
      ∫ x in centralizerProductDomain4 d,
        (|(chartFrame4 x).det|⁻¹ ^ 3 * |(companionCentralizerLinear4 d (x 3)).det|⁻¹ : ℝ) •
          F (centralizerProductChart4 d x) ∂μ₄ := by
  rw [centralizerProduct_integral4]
  apply setIntegral_congr_fun (isOpen_centralizerProductDomain4 d).measurableSet
  intro x hx
  change (|(chartFrame4 x).det| * |(companionCentralizerLinear4 d (x 3)).det| ^ 3 : ℝ) •
    ((|(centralizerProductChart4 d x).det|⁻¹ ^ 4 : ℝ) • F (centralizerProductChart4 d x)) = _
  rw [smul_smul, centralizerProductChart4, Matrix.det_mul, abs_mul]
  congr 1
  have hp := abs_ne_zero.mpr hx.1
  have ha := abs_ne_zero.mpr hx.2
  field_simp [hp, ha]

private theorem companionCentralizer_column_ae4 (d : V4) :
    ∀ᵐ g : M4 ∂μ₄, (companionCentralizerLinear4 d (fun i => g i 0)).det ≠ 0 := by
  classical
  let e := Fintype.equivFin (Fin 4 × Fin 4)
  let m := Fintype.card (Fin 4 × Fin 4)
  let C : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin m) ℝ) :=
    (companionMatrix4 d).map MvPolynomial.C
  let B : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin m) ℝ) :=
    ∑ j : Fin 4, (MvPolynomial.X (R := ℝ) (e (j,0)) : MvPolynomial (Fin m) ℝ) • C ^ j.val
  let p := B.det
  have heval (g : M4) : MvPolynomial.eval (fun q => g (e.symm q).1 (e.symm q).2) p =
      (companionCentralizerLinear4 d (fun i => g i 0)).det := by
    let φ : MvPolynomial (Fin m) ℝ →+* ℝ := MvPolynomial.eval (fun q => g (e.symm q).1 (e.symm q).2)
    rw [show φ p = (B.map φ).det from RingHom.map_det φ B]
    have hC : C.map φ = companionMatrix4 d := by
      ext i j
      simp [C,φ]
    congr 1
    ext i k
    change φ ((∑ j : Fin 4, (MvPolynomial.X (R := ℝ) (e (j,0)) : MvPolynomial (Fin m) ℝ) • C ^ j.val) i k) =
      (∑ j : Fin 4, (g j 0) • companionMatrix4 d ^ j.val) i k
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, _root_.map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hpow : (C ^ j.val).map φ = companionMatrix4 d ^ j.val := by
      rw [Matrix.map_pow, hC]
    have hi : φ ((C ^ j.val) i k) = (companionMatrix4 d ^ j.val) i k :=
      congrArg (fun A : M4 => A i k) hpow
    rw [hi]
    simp [φ]
  have hp : p ≠ 0 := by
    intro h
    have hC : companionCentralizerLinear4 d (fun i => (1 : M4) i 0) = 1 := by
      apply companionCentralizer_eq_of_col4 d
      · exact companionCentralizerLinear4_commutes d _
      · exact Commute.one_left _
      · intro i
        rw [companionCentralizerLinear4_col]
    have hh := heval 1
    rw [h, map_zero, hC, Matrix.det_one] at hh
    exact zero_ne_one hh
  filter_upwards [ae_matrixPolynomial_ne_zero4 p hp] with g hg
  exact heval g ▸ hg

/-- The complement of the centralizer product chart on the actual unit
matrix group is Haar-null. Inversion preserves Haar, and the exceptional
first-column vectors are the zero set of a nonzero polynomial. -/
theorem ae_centralizerProductRange4 (d : V4) :
    ∀ᵐ g : RealGL4 ∂realGLHaar 4, g.val ∈ centralizerProductRange4 d := by
  let v : RealGL4 → M4 := fun g => g.val
  let h := (realGL_chart 4).measurableEmbedding
  have hm : (realGLAddMeasure 4).map v = (μ₄).restrict (Set.range v) := h.map_comap μ₄
  have ha : ∀ᵐ g : RealGL4 ∂realGLAddMeasure 4,
      (companionCentralizerLinear4 d (fun i => g.val i 0)).det ≠ 0 := by
    apply (h.ae_map_iff (p := fun A : M4 =>
      (companionCentralizerLinear4 d (fun i => A i 0)).det ≠ 0)
      (μ := realGLAddMeasure 4)).mp
    change ∀ᵐ A : M4 ∂(realGLAddMeasure 4).map v, _
    rw [hm]
    exact ae_mono Measure.restrict_le_self (companionCentralizer_column_ae4 d)
  have hc : ∀ᵐ g : RealGL4 ∂realGLWeighted 4,
      (companionCentralizerLinear4 d (fun i => g.val i 0)).det ≠ 0 :=
    (ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _)) ha
  obtain ⟨c, -, hc'⟩ := exists_realGLHaar_eq_smul_matrixDensity 4
  have hh : ∀ᵐ g : RealGL4 ∂realGLHaar 4,
      (companionCentralizerLinear4 d (fun i => g.val i 0)).det ≠ 0 := by
    rw [hc']
    exact (ae_le_iff_absolutelyContinuous.mpr Measure.smul_absolutelyContinuous) hc
  have hinv := (realGLHaar_inv_measurePreserving 4).quasiMeasurePreserving.ae hh
  filter_upwards [hinv] with g hg
  refine ⟨g.det_ne_zero,?_⟩
  simpa only [GeneralLinearGroup.coe_inv] using hg

end TruthMines.Results.GL4BeyondEndoscopy
