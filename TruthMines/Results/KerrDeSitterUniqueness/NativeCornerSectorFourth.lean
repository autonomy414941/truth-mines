/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualCornerFPointwise
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerGradientFourthConsumer
import Mathlib.Tactic

/-! Ordinary planar fourth moments from the true pointwise annular
majorant on a genuine corner sector. The fixed-ball convolution is
finite only almost everywhere, as derived from its actual ordinary
integrable fibers; no global fifth moment of the weighted source. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem flatMoment_restrict_real {f:E₂→ℝ}{p N R:ℝ}(hp:0<p)
    (h:FlatLpMomentBound f p N):
    MemLp f (ENNReal.ofReal p) (volume.restrict (ball 0 R))∧
      (∫z in ball (0:E₂) R,|f z|^p)≤N:=by
  have hI:Integrable (fun z=>|f z|^p):=by
    have H:=(integrable_norm_rpow_iff h.1.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mpr h.2.1
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hp.le] using H
  exact ⟨h.2.1.mono_measure Measure.restrict_le_self,
    (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun z=>Real.rpow_nonneg (abs_nonneg _) _) hI).trans h.2.2⟩

theorem corner_sector_fourth_of_local_inverse {R M N B L b:ℝ}
    (hR:0<R)(hM:0≤M)(hN:0≤N)(hB:0≤B)(hL:0≤L)(hb:0≤b):
    ∃C≥0,∀(Vp h d:E₂→ℝ)(K:Set E₂),CornerFlatFSourceBounds h Vp N M→
      Measurable d→(∀z,0≤d z)→MeasurableSet K→K⊆closedBall 0 (R/2)→
      (∀z∈K,0<‖z‖→
        cornerAnnularInverse B Vp h z≠⊤∧d z≤L*‖z‖^(-(2/5):ℝ)+b*(cornerAnnularInverse B Vp h z).toReal)→
      IntegrableOn (fun z=>d z^4) K∧(∫z in K,d z^4)≤C:=by
  obtain ⟨C,hC,H⟩:=corner_gradient_fourth_from_inverse_majorant hR hM hN hB hL hb
  refine ⟨C,hC,?_⟩
  intro Vp h d K hsource hdm hd0 hK hKD hpoint
  have hVB:FlatLpMomentBound Vp (3/2) M:=FlatLpMomentBound.of_nonnegative_lintegral
    (by norm_num) hM hsource.potential_measurable hsource.potential_nonneg hsource.potential_moment
  have hHB:FlatLpMomentBound h 5 N:=FlatLpMomentBound.of_nonnegative_lintegral
    (by norm_num) hN hsource.drift_measurable hsource.drift_nonneg hsource.drift_moment
  obtain ⟨hVL,hVM⟩:=flatMoment_restrict_real (R:=R) (by norm_num) hVB
  obtain ⟨hHL,hHM⟩:=flatMoment_restrict_real (R:=R) (by norm_num) hHB
  have hKopen:K⊆ball (0:E₂) R:=hKD.trans (closedBall_subset_ball (by linarith))
  let W:=(ball (0:E₂) R).indicator (fun z=>Vp z+B+B*(h z/‖z‖))
  let I:=flatNewtonInverseConvolution (2*R) W
  have hfree:=H Vp h (fun _=>0) ∅ hsource.potential_measurable hsource.drift_measurable measurable_const
    hsource.potential_nonneg hsource.drift_nonneg (fun _=>le_rfl) (by simp) (empty_subset _)
    hVL (by simpa using hHL) hVM hHM (by simp)
  have hfinite:∀ᵐ z ∂(volume:Measure E₂).restrict (ball 0 R),I z≠⊤:=hfree.1.mono fun z hz=>hz.2
  have hComp:∀ᵐ z ∂(volume:Measure E₂).restrict K,d z≤L*‖z‖^(-(2/5):ℝ)+b*(I z).toReal:=by
    filter_upwards [ae_restrict_mem hK,ae_mono (Measure.restrict_mono hKopen le_rfl) hfinite,
      ae_restrict_of_ae (euclidean_coordinate_ae_ne_zero 0)] with z hz hfin hne
    have hr:0<‖z‖:=norm_pos_iff.mpr (by intro E;apply hne;rw [E];rfl)
    have hrR:‖z‖≤R/2:=by simpa only [mem_closedBall,dist_zero_right] using hKD hz
    have hs:∀y,(ball z (‖z‖/4)).indicator (fun w=>Vp w+B+B*h w/‖w‖) y≤W y:=by
      intro y
      by_cases hy:y∈ball z (‖z‖/4)
      · have hyNorm:‖y-z‖<‖z‖/4:=by simpa only [dist_eq_norm] using mem_ball.mp hy
        have hyB:y∈ball (0:E₂) R:=by
          rw [mem_ball_zero_iff]
          have E:‖y‖≤‖y-z‖+‖z‖:=by
            simpa only [sub_add_cancel] using norm_add_le (y-z) z
          linarith
        rw [indicator_of_mem hy,show W y=Vp y+B+B*(h y/‖y‖) from indicator_of_mem hyB _]
        ring_nf
        exact le_rfl
      · rw [indicator_of_notMem hy]
        exact indicator_nonneg (fun w _=>by positivity [hsource.potential_nonneg w,hsource.drift_nonneg w]) y
    have hie:cornerAnnularInverse B Vp h z≤I z:=
      flatNewtonInverseConvolution_le_of_radius_source (by linarith:‖z‖≤2*R) _ _ hs z
    exact (hpoint z hz hr).2.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin hie) hb))
  exact (H Vp h d K hsource.potential_measurable hsource.drift_measurable hdm
    hsource.potential_nonneg hsource.drift_nonneg hd0 hK hKopen hVL (by simpa using hHL)
    hVM hHM (by simpa only [show (-(2/5):ℝ)=(-2/5:ℝ) by ring,I,W] using hComp)).2

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
