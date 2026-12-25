module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickHarmonicMeasure
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickSamplingFactor
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickPoissonTransfer

/-! # Bounded holomorphic traces on the right half-plane

Jensen on the analytic amplifier avoids assuming integrability of the logarithm of
the original function, including when it vanishes on a boundary set. A dominated
radial limit and Cayley transport recover the ordinary Cauchy harmonic measure. -/

@[expose] public section

noncomputable section
open Complex Real Metric Set Filter MeasureTheory MeromorphicOn
open scoped ComplexConjugate Topology

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.HarmonicMeasure

/-- Jensen's submean inequality on an arbitrary positive circle, including zeros on
the circle. No logarithmic boundary value is postulated. -/
private theorem log_center_le_average {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 |r|)) (h0 : f 0 ≠ 0) :
    Real.log ‖f 0‖ ≤ circleAverage (fun z => Real.log ‖f z‖) 0 r := by
  rw [AnalyticOnNhd.circleAverage_log_norm hr.ne' hf h0]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro z
  by_cases hz : z ∈ closedBall (0:ℂ) |r|
  · apply mul_nonneg (mod_cast hf.divisor_nonneg z)
    by_cases he : z = 0
    · simp [he]
    · have hnorm : 0 < ‖(0:ℂ)-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
      have hle : ‖(0:ℂ)-z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm',abs_of_pos hr] using hz
      apply Real.log_nonneg
      simpa only [← div_eq_mul_inv] using (one_le_div hnorm).2 hle
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]

/-- Scaling and adding one avoids singularities of log at boundary zeros. -/
private theorem amplifier {f : ℂ → ℂ} {r k : ℝ} (hr : 0<r) (hk : 0≤k)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 |r|)) :
    Real.log (1+k*‖f 0‖^2) ≤
      circleAverage (fun z => Real.log (1+k*‖f 0‖*‖f z‖)) 0 r := by
  let g := fun z : ℂ => 1 + (k:ℂ)*conj (f 0)*f z
  have ga : AnalyticOnNhd ℂ g (closedBall 0 |r|) := analyticOnNhd_const.add (analyticOnNhd_const.mul hf)
  have e : g 0 = ((1 + k*‖f 0‖^2:ℝ):ℂ) := by
    simp only [g,mul_assoc,Complex.conj_mul',Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_pow]
  have pos : 0 < 1+k*‖f 0‖^2 := by positivity
  have g0 : g 0 ≠ 0 := by rw [e]; exact_mod_cast pos.ne'
  have j := log_center_le_average hr ga g0
  rw [e,Complex.norm_real,Real.norm_of_nonneg pos.le] at j
  apply j.trans
  apply circleAverage_mono ((ga.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm)
  · apply ContinuousOn.circleIntegrable'
    apply ContinuousOn.log
    · exact continuousOn_const.add (continuousOn_const.mul ((hf.mono sphere_subset_closedBall).continuousOn.norm))
    · intro z _
      positivity
  · intro z _
    have hn : ‖g z‖ ≤ 1+k*‖f 0‖*‖f z‖ := by
      simpa [g,norm_mul,Real.norm_of_nonneg hk] using norm_add_le (1:ℂ) ((k:ℂ)*conj (f 0)*f z)
    by_cases hz : g z=0
    · simp only [hz,norm_zero,Real.log_zero]
      apply Real.log_nonneg
      linarith [mul_nonneg (mul_nonneg hk (norm_nonneg (f 0))) (norm_nonneg (f z))]
    · exact Real.log_le_log (norm_pos_iff.mpr hz) hn

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.HarmonicMeasure
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.HarmonicMeasure

private theorem log_one_add_submean {f : ℂ → ℂ} {r k : ℝ} (hr : 0<r) (hk : 0≤k)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 |r|)) :
    Real.log (1+k*‖f 0‖) ≤ circleAverage (fun z => Real.log (1+k*‖f z‖)) 0 r := by
  by_cases h0 : f 0=0
  · simp only [h0,norm_zero,mul_zero,add_zero,Real.log_one]
    apply circleAverage_nonneg_of_nonneg
    intro z _
    exact Real.log_nonneg (by linarith [mul_nonneg hk (norm_nonneg (f z))])
  · have hn := norm_pos_iff.mpr h0
    have e1 : k/‖f 0‖*‖f 0‖=k := div_mul_cancel₀ k hn.ne'
    have e2 : k/‖f 0‖*‖f 0‖^2=k*‖f 0‖ := by rw [sq,← mul_assoc,e1]
    simpa only [e1,e2] using amplifier hr (div_nonneg hk hn.le) hf

private def rad (j : ℕ) : ℝ := 1-1/((j:ℝ)+2)

private theorem rad_mem (j : ℕ) : 0<rad j ∧ rad j<1 := by
  have h : 1 < (j:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  dsimp [rad]
  constructor
  · have := (div_lt_one (by positivity : 0 < (j:ℝ)+2)).mpr h
    linarith
  · have : 0<1/((j:ℝ)+2) := by positivity
    linarith

private theorem rad_tendsto : Tendsto rad atTop (𝓝 1) := by
  have e := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
  convert ((tendsto_const_nhds (x:=(1:ℝ))).sub e) using 1
  · funext j
    dsimp [rad,Function.comp_def]
    push_cast
    ring
  · simp

private def circleLaw := (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))

set_option maxHeartbeats 400000 in
private theorem radial_log_centre {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {M : ℝ}
    (hM : ∀ w ∈ ball (0:ℂ) 1, ‖f w‖ ≤ M) (fb : ℝ → ℂ)
    (hl : ∀ᵐ θ ∂circleLaw, Tendsto (fun j => f (circleMap 0 (rad j) θ)) atTop (𝓝 (fb θ)))
    {k : ℝ} (hk : 0≤k) :
    2*Real.pi*Real.log (1+k*‖f 0‖) ≤ ∫ θ, Real.log (1+k*‖fb θ‖) ∂circleLaw := by
  let L := fun j θ => Real.log (1+k*‖f (circleMap 0 (rad j) θ)‖)
  let B := Real.log (1+k*M)
  have M0 := (norm_nonneg _).trans (hM 0 (by simp))
  have inner (j : ℕ) : closedBall (0:ℂ) |rad j| ⊆ ball 0 1 :=
    closedBall_subset_ball (by simpa [abs_of_pos (rad_mem j).1] using (rad_mem j).2)
  have circ (j : ℕ) (θ : ℝ) : circleMap 0 (rad j) θ ∈ ball (0:ℂ) 1 :=
    inner j (sphere_subset_closedBall (circleMap_mem_sphere' _ _ _))
  have logC : Continuous (fun z : ℂ => Real.log (1+k*‖z‖)) := by
    apply Continuous.log (by fun_prop)
    intro z
    positivity
  have lc (j : ℕ) : Continuous (L j) := logC.comp
    (hf.continuousOn.comp_continuous (continuous_circleMap _ _) (circ j))
  have bound (j : ℕ) (θ : ℝ) : ‖L j θ‖ ≤ B := by
    have nn := mul_nonneg hk (norm_nonneg (f (circleMap 0 (rad j) θ)))
    change ‖Real.log _‖ ≤ Real.log _
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    exact Real.log_le_log (by linarith) (by linarith [mul_le_mul_of_nonneg_left (hM _ (circ j θ)) hk])
  let : IsFiniteMeasure circleLaw := by dsimp [circleLaw]; infer_instance
  have cv : Tendsto (fun j => ∫ θ, L j θ ∂circleLaw) atTop (𝓝 (∫ θ, Real.log (1+k*‖fb θ‖) ∂circleLaw)) :=
    tendsto_integral_of_dominated_convergence (fun _ : ℝ => B) (fun j => (lc j).aestronglyMeasurable)
      (integrable_const _) (fun j => Eventually.of_forall (bound j))
      (hl.mono fun θ hh => logC.continuousAt.tendsto.comp hh)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds cv
  intro j
  have jn := log_one_add_submean (rad_mem j).1 hk ((hf.analyticOnNhd isOpen_ball).mono (inner j))
  rw [circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le Real.two_pi_pos.le] at jn
  have pp := Real.two_pi_pos
  simpa [circleLaw,L] using (le_inv_mul_iff₀ pp).mp jn

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.HarmonicMeasure

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.Poisson
open ProbabilityTheory
open scoped NNReal

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.HarmonicMeasure

/-- The regularized boundary maximum principle on the actual right half-plane, with
its actual Cauchy harmonic measure. The singular point at infinity is a null set. -/
theorem half_log {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F openHalf)
    (hc : ContinuousOn F closedHalf) {M : ℝ} (hM : ∀ z ∈ openHalf, ‖F z‖ ≤ M)
    (a : ℝ≥0) (t : ℝ) {k : ℝ} (hk : 0≤k) :
    Real.log (1+k*‖F (timePoint a t)‖) ≤
      ∫ u, Real.log (1+k*‖F (timePoint 0 u)‖) ∂(cauchyMeasure t a) := by
  by_cases ha : a=0
  · subst a
    rw [cauchyMeasure_zero_scale,integral_dirac]; simp
  let φ := fun w : ℂ => fromDisk a w + (t:ℂ)*Complex.I
  have hap : 0<(a:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
  have imopen (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : φ w ∈ openHalf := by
    have hh := fromDisk_half hap hw
    change 0<(fromDisk a w).re at hh
    change 0<(fromDisk a w+(t:ℂ)*Complex.I).re
    simpa using hh
  have hφ : DifferentiableOn ℂ φ (ball (0:ℂ) 1) :=
    (differentiableOn_fromDisk a).add (differentiableOn_const _)
  let fb := fun θ : ℝ => F (φ (circleMap 0 1 θ))
  have edge (u : ℝ) : let w := circleMap 0 1 (angle t a u)
      1-w ≠ 0 ∧ φ w = timePoint 0 u := by
    have ec := circle_cayley ((u-t)/a)
    rcases ec with ⟨ne,ev⟩
    refine ⟨ne,?_⟩
    simp only [φ,fromDisk,angle,ev,timePoint,Complex.ofReal_zero,zero_add]
    push_cast
    have aa : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hap.ne'
    field_simp [aa]
    ring
  have lim : ∀ᵐ θ ∂circleLaw, Tendsto (fun j => (F ∘ φ) (circleMap 0 (rad j) θ))
      atTop (𝓝 (fb θ)) := by
    rw [circleLaw,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=2*Real.pi))] with θ hθ
    obtain ⟨u,rfl⟩ := (angle_range t hap).symm ▸ hθ
    let θ := angle t a u
    let w := circleMap 0 1 θ
    have hh := edge u
    have cw : ContinuousAt φ w := by
      unfold φ fromDisk
      fun_prop (disch := exact hh.1)
    have rr : Continuous (fun r : ℝ => circleMap 0 r θ) := by unfold circleMap; fun_prop
    have lw : Tendsto (fun j => φ (circleMap 0 (rad j) θ)) atTop (𝓝 (φ w)) :=
      cw.tendsto.comp (rr.continuousAt.tendsto.comp rad_tendsto)
    have hcl : φ w ∈ closedHalf := by rw [show φ w=timePoint 0 u from hh.2]; simp [closedHalf]
    apply (hc (φ w) hcl).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨lw,Eventually.of_forall fun j => ?_⟩
    change 0 ≤ (φ (circleMap 0 (rad j) θ)).re
    exact (show 0 < (φ (circleMap 0 (rad j) θ)).re from imopen _ (by simpa [abs_of_pos (rad_mem j).1] using (rad_mem j).2)).le
  have b := radial_log_centre (hF.comp hφ imopen) (fun w hw => hM _ (imopen w hw)) fb lim hk
  have tr := angle_integral t a ha (fun θ => Real.log (1+k*‖fb θ‖))
  have eqb (u : ℝ) : fb (angle t a u) = F (timePoint 0 u) := congrArg F (edge u).2
  simp_rw [eqb] at tr
  rw [← tr]
  apply (le_inv_mul_iff₀ Real.two_pi_pos).mpr
  simpa only [Function.comp_apply,φ,fromDisk,sub_zero,add_zero,div_one,mul_one,timePoint,circleLaw] using b

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.HarmonicMeasure
