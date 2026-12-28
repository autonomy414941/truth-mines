-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.TrivialTraceEntryShell4
public import TruthMines.Results.GL4BeyondEndoscopy.OrbitalDilation4

/-! # Fubini's exact coefficient/frame decomposition of the trivial trace

The normalized determinant-shell test is integrated in the open full
measure cyclic-vector chart. Its genuine Jacobian and absolute
integrability justify the ordinary Fubini decomposition into the
companion characteristic coefficients and cyclic frames. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Results.HigherRankBeyondEndoscopy

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ
local notation "U4" => Fin 3 → V4

def companionCoefficientsToQuartic4 (d : V4) : Fin 3 → ℝ := ![d 3,-d 2,d 1]

theorem companionCoefficientsToQuartic4_inv (d : V4) :
    quarticCompanionCoeff4 (companionCoefficientsToQuartic4 d) (-d 0) = d := by
  funext i
  fin_cases i <;> simp [quarticCompanionCoeff4,companionCoefficientsToQuartic4]

/-- Matrix test after transforming into the genuine full-rank cyclic
frame chart, including the actual twelve-dimensional frame Jacobian. -/
def thickFrameIntegrand4 (f : RealGL4 → ℂ) (p : V4 × U4) : ℂ :=
  (|(freeFrame4 p.2).det|⁻¹ ^ 3 : ℝ) •
    trivialTraceEntryIntegrand4 f (freeFrame4 p.2*companionMatrix4 p.1*(freeFrame4 p.2)⁻¹)

private theorem quarticMatrixChart_integrableOn4 (F : M4 → ℂ)
    (hF : IntegrableOn F quarticMatrixChartRange4 (realMatrixMeasure 4)) :
    IntegrableOn (fun x => (|(chartFrame4 x).det|⁻¹ ^ 3 : ℝ) • F (quarticMatrixChart4 x))
      quarticMatrixChartDomain4 (realMatrixMeasure 4) := by
  let N : NormedAddCommGroup M4 := Matrix.linftyOpNormedAddCommGroup
  let : @BorelSpace M4 N.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ :=
    inferInstanceAs (BorelSpace (Fin 4 → Fin 4 → ℝ))
  let : IsAddHaarMeasure (volume : Measure V4) := isAddHaarMeasure_volume_pi (Fin 4)
  let : @IsAddHaarMeasure M4 N.toAddCommGroup.toAddGroup
      N.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (realMatrixMeasure 4) := by
    change IsAddHaarMeasure (Measure.pi (fun _ : Fin 4 => (volume : Measure V4)))
    infer_instance
  rw [← quarticMatrixChart_image] at hF
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (realMatrixMeasure 4)
    isOpen_quarticMatrixChartDomain4.measurableSet
    (fun x hx => (quarticMatrixChart_hasFDerivAt4 x hx.1).hasFDerivWithinAt)
    quarticMatrixChart_injOn F).mp hF
  exact h.congr (by
    filter_upwards [ae_restrict_mem isOpen_quarticMatrixChartDomain4.measurableSet] with x hx
    rw [quarticMatrixChart_abs_det4 x hx.1])

private theorem traceEntry_indicator_range4 (f : RealGL4 → ℂ) :
    quarticMatrixChartRange4.indicator (trivialTraceEntryIntegrand4 f) =ᵐ[realMatrixMeasure 4]
      trivialTraceEntryIntegrand4 f := by
  filter_upwards [ae_krylovFrame4_det_ne_zero] with A hA
  by_cases hd : A.det ≠ 0
  · exact Set.indicator_of_mem (show A ∈ quarticMatrixChartRange4 from ⟨hd,hA⟩) _
  · rw [Set.indicator_of_notMem (show A ∉ quarticMatrixChartRange4 from fun h => hd h.1),
      trivialTraceEntryIntegrand4]
    symm
    apply ite_eq_right
    intro h
    exact hd (abs_ne_zero.mp (ne_of_gt (zero_lt_one.trans_le h.1)))

private theorem thickFrame_chart4 (f : RealGL4 → ℂ) (x : M4) :
    quarticMatrixChartDomain4.indicator
      (fun y => (|(chartFrame4 y).det|⁻¹ ^ 3 : ℝ) • trivialTraceEntryIntegrand4 f (quarticMatrixChart4 y)) x =
        thickFrameIntegrand4 f (x 3,fun i : Fin 3 => x i.castSucc) := by
  change _ = (|(freeFrame4 (fun i : Fin 3 => x i.castSucc)).det|⁻¹ ^ 3 : ℝ) •
    trivialTraceEntryIntegrand4 f (freeFrame4 (fun i : Fin 3 => x i.castSucc) *
      companionMatrix4 (x 3) * (freeFrame4 (fun i : Fin 3 => x i.castSucc))⁻¹)
  rw [← frame_eq_freeFrame4]
  by_cases hx : x ∈ quarticMatrixChartDomain4
  · rw [Set.indicator_of_mem hx]
    rfl
  · rw [Set.indicator_of_notMem hx]
    by_cases hp : (chartFrame4 x).det ≠ 0
    · have hd : x 3 0 = 0 := by by_contra h; exact hx ⟨hp,h⟩
      have hz : (quarticMatrixChart4 x).det = 0 := by rw [quarticMatrixChart_det x hp,hd,neg_zero]
      change 0 = _ • trivialTraceEntryIntegrand4 f (quarticMatrixChart4 x)
      rw [trivialTraceEntryIntegrand4,ite_eq_right (show quarticMatrixChart4 x ∉ matrixDetShell4 from fun h =>
        (abs_ne_zero.mp (ne_of_gt (zero_lt_one.trans_le h.1))) hz),smul_zero]
    · rw [not_ne_iff.mp hp,abs_zero,_root_.inv_zero]
      norm_num

private def coefficientFrameEquiv4 : M4 ≃ᵐ V4 × U4 :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => V4) (Fin.last 3)

private theorem measurePreserving_coefficientFrameEquiv4 :
    MeasurePreserving coefficientFrameEquiv4 (realMatrixMeasure 4) (volume : Measure (V4 × U4)) := by
  change MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => V4) (Fin.last 3))
    (volume : Measure (Fin 4 → V4)) (volume : Measure (V4 × U4))
  exact volume_preserving_piFinSuccAbove (fun _ : Fin 4 => V4) (Fin.last 3)

private theorem coefficientFrameEquiv_apply4 (x : M4) :
    coefficientFrameEquiv4 x = (x 3,fun i : Fin 3 => x i.castSucc) := by
  change (x 3,fun i : Fin 3 => x ((Fin.last 3).succAbove i)) = _
  rw [Fin.succAbove_last]

/-- Joint absolute integrability of the true coefficient/frame integrand
and exact Fubini formula for the actual trivial-representation trace. -/
theorem archTrivialTrace4_eq_thickFrames (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f) :
    Integrable (thickFrameIntegrand4 f) (volume : Measure (V4 × U4)) ∧
      archTrivialTrace4 f = ∫ d : V4, ∫ u : U4, thickFrameIntegrand4 f (d,u) := by
  let F := trivialTraceEntryIntegrand4 f
  let G := thickFrameIntegrand4 f
  let E := quarticMatrixChartDomain4
  let J := E.indicator (fun x => (|(chartFrame4 x).det|⁻¹ ^ 3 : ℝ) • F (quarticMatrixChart4 x))
  have hF : Integrable F (realMatrixMeasure 4) := trivialTraceEntryIntegrand4_integrable f hf
  have hJ : Integrable J (realMatrixMeasure 4) :=
    (integrable_indicator_iff isOpen_quarticMatrixChartDomain4.measurableSet).mpr
      (quarticMatrixChart_integrableOn4 F hF.integrableOn)
  have he : J = G ∘ coefficientFrameEquiv4 := by
    funext x
    exact (thickFrame_chart4 f x).trans (congrArg G (coefficientFrameEquiv_apply4 x)).symm
  have hG : Integrable G (volume : Measure (V4 × U4)) :=
    (measurePreserving_coefficientFrameEquiv4.integrable_comp_emb
      coefficientFrameEquiv4.measurableEmbedding).mp ((he ▸ hJ))
  refine ⟨hG,?_⟩
  calc
    archTrivialTrace4 f = ∫ A, F A ∂realMatrixMeasure 4 := archTrivialTrace4_eq_entryShell f hf
    _ = ∫ A in quarticMatrixChartRange4, F A ∂realMatrixMeasure 4 := by
      rw [← integral_indicator isOpen_quarticMatrixChartRange4.measurableSet]
      exact integral_congr_ae (traceEntry_indicator_range4 f).symm
    _ = ∫ x in quarticMatrixChartDomain4,
        (|(chartFrame4 x).det|⁻¹ ^ 3 : ℝ) • F (quarticMatrixChart4 x) ∂realMatrixMeasure 4 :=
      quarticMatrixChart_integral4 F
    _ = ∫ x, J x ∂realMatrixMeasure 4 :=
      (integral_indicator isOpen_quarticMatrixChartDomain4.measurableSet).symm
    _ = ∫ p : V4 × U4, G p := by
      rw [he]
      exact measurePreserving_coefficientFrameEquiv4.integral_comp coefficientFrameEquiv4.measurableEmbedding G
    _ = _ := integral_prod G hG

/-- The fixed-coefficient inner integral is the actual companion orbital
integral, times its determinant-density weight. -/
theorem thickFrameIntegrand4_integral (f : RealGL4 → ℂ) (d : V4) :
    (∫ u : U4, thickFrameIntegrand4 f (d,u)) =
      if h : |d 0| ∈ Icc (1:ℝ) (Real.exp 1) then
        (|d 0|⁻¹ ^ 4 : ℝ) • companionFrameIntegral4 f (companionCoefficientsToQuartic4 d) (-d 0)
          (neg_ne_zero.mpr (abs_ne_zero.mp (ne_of_gt (zero_lt_one.trans_le h.1)))) else 0 := by
  by_cases hd : |d 0| ∈ Icc (1:ℝ) (Real.exp 1)
  · let b := companionCoefficientsToQuartic4 d
    let c := -d 0
    let hc : c ≠ 0 := neg_ne_zero.mpr (abs_ne_zero.mp (ne_of_gt (zero_lt_one.trans_le hd.1)))
    rw [dite_eq_left hd,companionFrameIntegral4,frameHaarMeasure4,
      integral_withDensity_eq_integral_toReal_smul measurable_frameHaarDensity4
        (Filter.Eventually.of_forall frameHaarDensity4_lt_top),← integral_smul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by
      change (|(freeFrame4 u).det|⁻¹ ^ 3 : ℝ) •
        trivialTraceEntryIntegrand4 f (freeFrame4 u*companionMatrix4 d*(freeFrame4 u)⁻¹) =
        (|d 0|⁻¹ ^ 4 : ℝ) • (ENNReal.ofReal (|(freeFrame4 u).det|⁻¹ ^ 3)).toReal •
          f (companionFrameOrbit4 b c hc u)
      rw [ENNReal.toReal_ofReal (by positivity)]
      by_cases hu : (freeFrame4 u).det ≠ 0
      · let P := unitsOfMatrix4 (freeFrame4 u)
        let g := companionFrameOrbit4 b c hc u
        have hg : g.val = freeFrame4 u*companionMatrix4 d*(freeFrame4 u)⁻¹ := by
          change P.val * companionMatrix4 (quarticCompanionCoeff4 b c) * P⁻¹.val = _
          rw [companionCoefficientsToQuartic4_inv,GeneralLinearGroup.coe_inv,
            show P.val = freeFrame4 u from unitsOfMatrix4_val _ hu]
        have hdet : g.val.det = -d 0 := by
          change (P.val * companionMatrix4 (quarticCompanionCoeff4 b c) * P⁻¹.val).det = _
          rw [Matrix.det_units_conj,companionCoefficientsToQuartic4_inv,companionMatrix4_det]
        rw [← hg,trivialTraceEntryIntegrand4,ite_eq_left (show g.val ∈ matrixDetShell4 from by
            change |g.val.det| ∈ Icc (1:ℝ) (Real.exp 1)
            rw [hdet,abs_neg]
            exact hd),unitsOfMatrix4_group_val,hdet,abs_neg,smul_smul,smul_smul,mul_comm]
      · rw [not_ne_iff.mp hu,abs_zero,_root_.inv_zero]
        norm_num
  · rw [dite_eq_right hd]
    have he : (fun u : U4 => thickFrameIntegrand4 f (d,u)) = 0 := by
      funext u
      change (|(freeFrame4 u).det|⁻¹ ^ 3 : ℝ) •
        trivialTraceEntryIntegrand4 f (freeFrame4 u*companionMatrix4 d*(freeFrame4 u)⁻¹) = 0
      by_cases hu : (freeFrame4 u).det ≠ 0
      · let P := unitsOfMatrix4 (freeFrame4 u)
        have hdet : (freeFrame4 u*companionMatrix4 d*(freeFrame4 u)⁻¹).det = -d 0 := by
          rw [← unitsOfMatrix4_val _ hu,← GeneralLinearGroup.coe_inv,Matrix.det_units_conj,companionMatrix4_det]
        rw [trivialTraceEntryIntegrand4,ite_eq_right (show freeFrame4 u*companionMatrix4 d*(freeFrame4 u)⁻¹ ∉ matrixDetShell4 from by
          change ¬ |(freeFrame4 u*companionMatrix4 d*(freeFrame4 u)⁻¹).det| ∈ Icc (1:ℝ) (Real.exp 1)
          rw [hdet,abs_neg]
          exact hd),smul_zero]
      · rw [not_ne_iff.mp hu,abs_zero,_root_.inv_zero]
        norm_num
    rw [he]
    exact integral_zero _ _

end TruthMines.Results.GL4BeyondEndoscopy
