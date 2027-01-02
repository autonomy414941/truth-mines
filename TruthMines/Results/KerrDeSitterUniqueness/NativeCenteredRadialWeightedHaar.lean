/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanTwoBlockSplit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeDoubleRadialEuclidean22
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitWindowStage0Moments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialMeasure3
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialOrbitCoarea
import Mathlib.Tactic

/-! # Actual centered Haar bounds with one retained planar radius

The coarea formula on a centered three-dimensional ball retains
the full normal radius factor. For two circular blocks the second
radius is retained and the first is bounded by the actual ball radius.
All measures are ordinary Euclidean Haar measures.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem circleRadius_lintegral {g:ℝ→ℝ≥0∞}(hg:Measurable g):
    (∫⁻ z:E₂,g ‖z‖)=∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (2*Real.pi*r)*g r:=by
  rw [lintegral_radialOrbit (k:=0) (f:=fun z:E₂=>g ‖z‖) (hg.comp continuous_norm.measurable)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [radialOrbit_lintegral_eq (k:=0) r (f:=fun z:E₂=>g ‖z‖) (hg.comp continuous_norm.measurable)]
  have hMass:(surfaceMeasure 2) univ=ENNReal.ofReal (2*Real.pi):=by
    rw [←surfaceMass_eq_two_pi]
    unfold surfaceMass Measure.real
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hnorm(w:UnitSphere 2):‖r•(w:E₂)‖=r:=by
    have hw:‖(w:E₂)‖=1:=by simp
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hw,mul_one]
  simp_rw [hnorm]
  rw [lintegral_const,hMass,pow_one,ENNReal.ofReal_mul (by positivity : 0≤2*Real.pi)]
  ring

private theorem packed_norm_sq (p:OrbitPlane):
    ‖microscopicEuclidean p‖^2=p.1^2+p.2^2:=by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  change ‖p.1‖^2+‖p.2‖^2=_
  simp [Real.norm_eq_abs,sq_abs]

private def centeredFlatCut (R:ℝ)(g:E₂→ℝ≥0∞)(p:OrbitPlane):ℝ≥0∞:=
  (ball (0:E₂) R).indicator g (microscopicEuclidean p)

private theorem centeredFlatCut_measurable (R:ℝ){g:E₂→ℝ≥0∞}(hg:Measurable g):
    Measurable (centeredFlatCut R g):=
  (hg.indicator measurableSet_ball).comp microscopicMeasureEquiv.measurable

private theorem weightedFlat_iterated (R:ℝ){g:E₂→ℝ≥0∞}(hg:Measurable g):
    (∫⁻ x:ℝ,∫⁻ y:ℝ,ENNReal.ofReal y*centeredFlatCut R g (x,y))=
      ∫⁻ z in flatUpperHalfDisk R,ENNReal.ofReal (z 1)*g z:=by
  let P:=centeredFlatCut R g
  let Q: E₂→ℝ≥0∞:=(flatUpperHalfDisk R).indicator (fun z=>ENNReal.ofReal (z 1)*g z)
  have hQ:Measurable Q:=(((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.measurable.ennreal_ofReal).mul hg).indicator
    (flatUpperHalfDisk_measurable R)
  have hP:Measurable (fun p:OrbitPlane=>ENNReal.ofReal p.2*P p):=
    measurable_snd.ennreal_ofReal.mul (centeredFlatCut_measurable R hg)
  rw [←lintegral_prod _ hP.aemeasurable]
  have E:(fun p:OrbitPlane=>ENNReal.ofReal p.2*P p)=Q∘microscopicMeasureEquiv:=by
    funext p
    change ENNReal.ofReal p.2*P p=Q (microscopicEuclidean p)
    by_cases hb:microscopicEuclidean p∈ball (0:E₂) R
    · have H:P p=g (microscopicEuclidean p):=indicator_of_mem hb _
      rw [H]
      by_cases hy:0<p.2
      · have K:microscopicEuclidean p∈flatUpperHalfDisk R:=⟨hb,hy⟩
        unfold Q
        rw [indicator_of_mem K]
        rfl
      · have K:microscopicEuclidean p∉flatUpperHalfDisk R:=fun h=>hy h.2
        rw [show Q (microscopicEuclidean p)=0 from indicator_of_notMem K _,
          ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hy),zero_mul]
    · have K:microscopicEuclidean p∉flatUpperHalfDisk R:=fun h=>hb h.1
      rw [show P p=0 from indicator_of_notMem hb _,mul_zero,
        show Q (microscopicEuclidean p)=0 from indicator_of_notMem K _]
  rw [E]
  change (∫⁻ p:OrbitPlane,Q (microscopicMeasureEquiv p))=_
  rw [microscopicMeasureEquiv_preserving.lintegral_comp hQ,show Q=(flatUpperHalfDisk R).indicator
    (fun z=>ENNReal.ofReal (z 1)*g z) from rfl,lintegral_indicator (flatUpperHalfDisk_measurable R)]

/-- The actual tangential-first meridional projection of the
normal-first three-dimensional lift. -/
def axisHaarFlatPoint (z:E₃):E₂:=microscopicEuclidean ((radialPoint z).2,(radialPoint z).1)

theorem axisHaarFlatPoint_norm (z:E₃):‖axisHaarFlatPoint z‖=‖z‖:=by
  have H:‖axisHaarFlatPoint z‖^2=‖z‖^2:=by
    rw [axisHaarFlatPoint,packed_norm_sq,radialSplit3_norm_sq]
    change (z 2)^2+‖radialProj z‖^2=_
    ring
  nlinarith [norm_nonneg (axisHaarFlatPoint z),norm_nonneg z]

theorem axisHaarFlatPoint_measurable:Measurable axisHaarFlatPoint:=
  microscopicMeasureEquiv.measurable.comp ((continuous_snd.prodMk continuous_fst).comp
    radialPoint_continuous).measurable

/-- True Haar bound with the retained normal Jacobian y, rather
than the unweighted planar moment. -/
theorem axisHaarFlatPoint_weighted_lintegral {g:E₂→ℝ≥0∞}(hg:Measurable g)(R:ℝ):
    (∫⁻ z in ball (0:E₃) R,g (axisHaarFlatPoint z))≤
      ENNReal.ofReal (2*Real.pi)*(∫⁻ z in flatUpperHalfDisk R,ENNReal.ofReal (z 1)*g z):=by
  let P:=centeredFlatCut R g
  have Pm:Measurable P:=centeredFlatCut_measurable R hg
  let F:=fun p:E₂×ℝ=>P (p.2,‖p.1‖)
  have Fm:Measurable F:=Pm.comp (continuous_snd.prodMk continuous_fst.norm).measurable
  have h0:(∫⁻ z in ball (0:E₃) R,g (axisHaarFlatPoint z))=∫⁻ z,F (radialSplit z):=by
    rw [←lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro z
    have E:axisHaarFlatPoint z∈ball (0:E₂) R↔z∈ball (0:E₃) R:=by
      simp only [mem_ball,dist_zero_right,axisHaarFlatPoint_norm]
    by_cases hz:z∈ball (0:E₃) R
    · rw [indicator_of_mem hz]
      exact (indicator_of_mem (E.mpr hz) g).symm
    · rw [indicator_of_notMem hz]
      exact (indicator_of_notMem (fun h=>hz (E.mp h)) g).symm
  rw [h0,radialSplit_measurePreserving.lintegral_comp Fm,lintegral_prod_symm _ Fm.aemeasurable]
  have hPm:Measurable (fun p:OrbitPlane=>ENNReal.ofReal p.2*P p):=
    measurable_snd.ennreal_ofReal.mul Pm
  rw [←weightedFlat_iterated R hg,←lintegral_const_mul _ hPm.lintegral_prod_right']
  apply lintegral_mono
  intro x
  have hm:Measurable (fun y:ℝ=>P (x,y)):=Pm.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ z:E₂,P (x,‖z‖))≤ENNReal.ofReal (2*Real.pi)*(∫⁻ y:ℝ,ENNReal.ofReal y*P (x,y))
  have hm':Measurable (fun y:ℝ=>ENNReal.ofReal y*P (x,y)):=measurable_id.ennreal_ofReal.mul hm
  rw [circleRadius_lintegral hm,←lintegral_const_mul _ hm']
  simp_rw [ENNReal.ofReal_mul (by positivity:0≤2*Real.pi),mul_assoc]
  exact setLIntegral_le_lintegral _ _

def cornerHaarFlatPoint (z:E₄):E₂:=microscopicEuclidean (radialPoint22 z)

theorem cornerHaarFlatPoint_norm (z:E₄):‖cornerHaarFlatPoint z‖=‖z‖:=by
  have H:‖cornerHaarFlatPoint z‖^2=‖z‖^2:=by
    rw [cornerHaarFlatPoint,packed_norm_sq]
    change ‖radialProj22Left z‖^2+‖radialProj22Right z‖^2=‖z‖^2
    rw [radialProj22Left_norm_sq,radialProj22Right_norm_sq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four]
    simp [Real.norm_eq_abs,sq_abs]
    ring
  nlinarith [norm_nonneg (cornerHaarFlatPoint z),norm_nonneg z]

theorem cornerHaarFlatPoint_measurable:Measurable cornerHaarFlatPoint:=
  microscopicMeasureEquiv.measurable.comp radialPoint22_continuous.measurable

private theorem split22_eq (z:E₄):euclideanTwoBlockSplit 2 2 z=(radialProj22Left z,radialProj22Right z):=by
  apply Prod.ext
  · ext i
    rw [euclideanTwoBlockSplit_fst_apply,radialProj22Left_apply]
  · ext i
    rw [euclideanTwoBlockSplit_snd_apply,radialProj22Right_apply]

set_option maxHeartbeats 800000 in
/-- True two-circle Haar bound; the first radial Jacobian is
bounded by the radius of the actual centered Euclidean ball. -/
theorem cornerHaarFlatPoint_weighted_lintegral {g:E₂→ℝ≥0∞}(hg:Measurable g){R:ℝ}(_hR:0<R):
    (∫⁻ z in ball (0:E₄) R,g (cornerHaarFlatPoint z))≤
      ENNReal.ofReal ((2*Real.pi)^2*R)*(∫⁻ z in flatUpperHalfDisk R,ENNReal.ofReal (z 1)*g z):=by
  let P:=centeredFlatCut R g
  have Pm:Measurable P:=centeredFlatCut_measurable R hg
  let F:=fun p:E₂×E₂=>P (‖p.1‖,‖p.2‖)
  have Fm:Measurable F:=Pm.comp (continuous_fst.norm.prodMk continuous_snd.norm).measurable
  have h0:(∫⁻ z in ball (0:E₄) R,g (cornerHaarFlatPoint z))=∫⁻ z,F (euclideanTwoBlockSplit 2 2 z):=by
    rw [←lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro z
    rw [split22_eq]
    have E:cornerHaarFlatPoint z∈ball (0:E₂) R↔z∈ball (0:E₄) R:=by
      simp only [mem_ball,dist_zero_right,cornerHaarFlatPoint_norm]
    by_cases hz:z∈ball (0:E₄) R
    · rw [indicator_of_mem hz]
      exact (indicator_of_mem (E.mpr hz) g).symm
    · rw [indicator_of_notMem hz]
      exact (indicator_of_notMem (fun h=>hz (E.mp h)) g).symm
  rw [h0,(euclideanTwoBlockSplit_measurePreserving 2 2).lintegral_comp Fm,lintegral_prod _ Fm.aemeasurable]
  let H (x:ℝ):ℝ≥0∞:=∫⁻ y in Ioi (0:ℝ),ENNReal.ofReal (2*Real.pi*y)*P (x,y)
  have Hm:Measurable H:=((measurable_const.mul measurable_snd).ennreal_ofReal.mul Pm).lintegral_prod_right'
  have E:(fun z:E₂=>∫⁻ w:E₂,F (z,w))=fun z=>H ‖z‖:=by
    funext z
    change (∫⁻ w:E₂,P (‖z‖,‖w‖))=H ‖z‖
    exact circleRadius_lintegral (g:=fun y=>P (‖z‖,y)) (Pm.comp (measurable_const.prodMk measurable_id))
  rw [E,circleRadius_lintegral Hm]
  have hPm:Measurable (fun p:OrbitPlane=>ENNReal.ofReal p.2*P p):=
    measurable_snd.ennreal_ofReal.mul Pm
  rw [←weightedFlat_iterated R hg,←lintegral_const_mul _ hPm.lintegral_prod_right']
  refine le_trans ?_ (setLIntegral_le_lintegral (Ioi (0:ℝ)) _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hm:Measurable (fun y:ℝ=>P (x,y)):=Pm.comp (measurable_const.prodMk measurable_id)
  have hm':Measurable (fun y:ℝ=>ENNReal.ofReal y*P (x,y)):=measurable_id.ennreal_ofReal.mul hm
  have hH:H x=ENNReal.ofReal (2*Real.pi)*(∫⁻ y in Ioi (0:ℝ),ENNReal.ofReal y*P (x,y)):=by
    unfold H
    rw [←lintegral_const_mul _ hm']
    simp_rw [ENNReal.ofReal_mul (by positivity:0≤2*Real.pi),mul_assoc]
  by_cases hxR:x<R
  · rw [hH,←mul_assoc,←ENNReal.ofReal_mul (mul_nonneg (by positivity : 0≤2*Real.pi) hx.le)]
    have hh:(2*Real.pi*x)*(2*Real.pi)≤(2*Real.pi)^2*R:=by
      nlinarith [mul_nonneg (sq_nonneg (2*Real.pi)) (sub_nonneg.mpr hxR.le)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hh) (setLIntegral_le_lintegral _ _)
  · have Hzero:∀y:ℝ,P (x,y)=0:=by
      intro y
      apply indicator_of_notMem
      intro h
      have hh:‖microscopicEuclidean (x,y)‖<R:=mem_ball_zero_iff.mp h
      have he:=packed_norm_sq (x,y)
      have hy:x≤‖microscopicEuclidean (x,y)‖:=by
        by_contra! H
        have H':=mul_pos (sub_pos.mpr H) (add_pos_of_pos_of_nonneg hx (norm_nonneg (microscopicEuclidean (x,y))))
        nlinarith [sq_nonneg y]
      exact hxR (hy.trans_lt hh)
    rw [hH]
    simp_rw [Hzero,mul_zero,lintegral_zero,mul_zero]
    exact bot_le

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
