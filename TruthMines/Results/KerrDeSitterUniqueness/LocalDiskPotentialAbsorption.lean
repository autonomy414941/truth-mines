/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSuperharmonic
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Local Green absorption for the actual planar Schrödinger equation

The logarithmic Green kernel has a scale-linear L² norm. The usual
nested-radius absorption is implemented by maximizing
`(R - dist x c)^2 * |u x|` on the outer disk and applying the Green
estimate at half the remaining radius. This proves a uniform interior
bound from the L¹ norm when the actual L² potential is small; neither a
uniform bound on the outer solution nor a sign of the solution is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem diskLog_sq_le_rpow {r : ℝ} (hr : 0 < r) {x : Plane}
    (hx : x∈ball 0 r) :
    (diskLog r x)^2 ≤ 4*r*‖x‖^(-(1:ℝ)) := by
  by_cases hz : x=0
  · simp [diskLog,hz]
  have hn := norm_pos_iff.mpr hz
  have ht : 0 < r/‖x‖ := div_pos hr hn
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht)
  rw [Real.log_sqrt ht.le] at hl
  have hle : diskLog r x ≤ 2*Real.sqrt (r/‖x‖) := by unfold diskLog; linarith
  calc
    _ ≤ (2*Real.sqrt (r/‖x‖))^2 :=
      pow_le_pow_left₀ (diskLog_nonneg hr hx) hle _
    _ = 4*r*‖x‖^(-(1:ℝ)) := by
      rw [mul_pow,Real.sq_sqrt ht.le,Real.rpow_neg hn.le,Real.rpow_one]
      ring

theorem diskLog_sq_integrableOn {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x => (diskLog r x)^2) (ball 0 r) := by
  apply ((integrableOn_norm_rpow hr (p:=1) (by norm_num)).const_mul (4*r)).mono'
  · exact ((Real.measurable_log.comp (measurable_const.div continuous_norm.measurable)).pow_const _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (diskLog r x))] using diskLog_sq_le_rpow hr hx

theorem diskLog_sq_integral_le {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0:Plane) r, (diskLog r x)^2) ≤ 4*surfaceMass*r^2 := by
  calc
    _ ≤ ∫ x in ball (0:Plane) r, 4*r*‖x‖^(-(1:ℝ)) :=
      setIntegral_mono_on (diskLog_sq_integrableOn hr)
        ((integrableOn_norm_rpow hr (p:=1) (by norm_num)).const_mul _) measurableSet_ball
        (fun x hx => diskLog_sq_le_rpow hr hx)
    _ = _ := by
      rw [integral_const_mul, integral_norm_rpow hr (p:=1) (by norm_num)]
      norm_num
      ring

/-- Actual Cauchy--Schwarz control of the logarithmic potential. -/
theorem diskLog_L2_pairing_bound {V : Plane → ℝ} (hV : Continuous V)
    {c x : Plane} {r R : ℝ} (hr : 0 < r) (hsub : ball x r ⊆ ball c R) :
    (∫ y in ball x r, |V y| * diskLog r (y-x)) ≤
      2*Real.sqrt surfaceMass*r * Real.sqrt (∫ y in ball c R, V y^2) := by
  let μ := (volume:Measure Plane).restrict (ball x r)
  have hm₁ : MemLp (fun y => |V y|) 2 μ := by
    apply (memLp_two_iff_integrable_sq hV.abs.aestronglyMeasurable).2
    exact continuous_integrableOn_ball (hV.abs.pow 2) x r
  have hlogme : Measurable (fun y => diskLog r (y-x)) :=
    Real.measurable_log.comp (measurable_const.div
      (continuous_norm.comp (continuous_id.sub continuous_const)).measurable)
  have hm₂ : MemLp (fun y => diskLog r (y-x)) 2 μ :=
    (memLp_two_iff_integrable_sq hlogme.aestronglyMeasurable).2
      (integrableOn_ball_translate (z:=x) (diskLog_sq_integrableOn hr))
  have hc : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hc
    (Filter.Eventually.of_forall fun y => abs_nonneg (V y))
    (by filter_upwards [ae_restrict_mem (μ:=(volume:Measure Plane)) measurableSet_ball] with y hy
        exact diskLog_nonneg hr (by simpa [mem_ball,dist_eq_norm] using hy))
    (by simpa using hm₁) (by simpa using hm₂)
  simp only [Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] at he
  have h₁ : (∫ y in ball x r, V y^2) ≤ ∫ y in ball c R, V y^2 :=
    setIntegral_mono_set (continuous_integrableOn_ball (hV.pow 2) c R)
      (Filter.Eventually.of_forall fun y => sq_nonneg (V y)) (Filter.Eventually.of_forall hsub)
  have h₂ : (∫ y in ball x r, (diskLog r (y-x))^2) ≤ 4*surfaceMass*r^2 := by
    rw [integral_ball_sub_translate (fun y => (diskLog r y)^2)]
    exact diskLog_sq_integral_le hr
  change (∫ y in ball x r, |V y| * diskLog r (y-x)) ≤
    Real.sqrt (∫ y in ball x r, V y^2)*Real.sqrt (∫ y in ball x r, (diskLog r (y-x))^2) at he
  refine he.trans ((mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul (mul_nonneg (by norm_num) surfaceMass_pos.le), Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)),
    Real.sqrt_sq_eq_abs,abs_of_pos hr,show Real.sqrt 4 = 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  ring

/-- Interior L∞ bound, with an explicit L²-smallness criterion for the
genuine potential V; the equation is the actual signed Laplacian equation. -/
theorem small_potential_interior_bound_global {u V : Plane → ℝ}
    (hu : ContDiff ℝ ∞ u) (hV : Continuous V) {R : ℝ} (hR : 0 < R) (c : Plane)
    (hEq : ∀ y ∈ ball c R, Laplacian.laplacian u y = -(V y*u y))
    (hsmall : 8*Real.sqrt surfaceMass*R*Real.sqrt (∫ y in ball c R, V y^2) ≤ surfaceMass) :
    ∀ x ∈ closedBall c (R/2), |u x| ≤
      64 / (surfaceMass*R^2) * ∫ y in ball c R, |u y| := by
  let G (x : Plane) := (R-dist x c)^2 * |u x|
  have hG : Continuous G :=
    ((continuous_const.sub (continuous_id.dist continuous_const)).pow 2).mul hu.continuous.abs
  obtain ⟨p,hp,hmax⟩ := (isCompact_closedBall c R).exists_isMaxOn
    ⟨c,mem_closedBall_self hR.le⟩ hG.continuousOn
  let M := G p
  let L := ∫ y in ball c R, |u y|
  let E := Real.sqrt (∫ y in ball c R, V y^2)
  have hLn : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  have hEn : 0 ≤ E := Real.sqrt_nonneg _
  have hMn : 0 ≤ M := by dsimp [M,G]; positivity
  have hMbound : M ≤ 16/surfaceMass*L := by
    by_cases hM : M=0
    · rw [hM]; exact mul_nonneg (div_nonneg (by norm_num) surfaceMass_pos.le) hLn
    let d := R-dist p c
    have hd : 0 < d := by
      have hdp : 0 ≤ d := sub_nonneg.mpr (mem_closedBall.mp hp)
      by_contra! hn
      have hz : d=0 := le_antisymm hn hdp
      exact hM (by dsimp [M,G]; change d^2*|u p|=0; rw [hz]; ring)
    let r := d/2
    have hr : 0 < r := by dsimp [r]; positivity
    have hrR : r ≤ R/2 := by dsimp [r,d]; linarith [dist_nonneg (x:=p) (y:=c)]
    have hsub : ball p r ⊆ ball c R := by
      intro y hy
      rw [mem_ball] at *
      dsimp [r,d] at *
      linarith [dist_triangle y p c]
    have hloc (y : Plane) (hy : y∈ball p r) : |u y| ≤ 4*M/d^2 := by
      have h₁ : d/2 ≤ R-dist y c := by
        have h := mem_ball.mp hy
        dsimp [r,d] at *
        linarith [dist_triangle y p c]
      have h₂ : (d/2)^2*|u y| ≤ G y := by
        unfold G
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ _) (abs_nonneg _)
      have h₃ := h₂.trans (hmax (ball_subset_closedBall (hsub hy)))
      apply (le_div_iff₀ (sq_pos_of_pos hd)).2
      dsimp [M] at *
      nlinarith only [h₃]
    have hg := green_abs_mean_bound hr (by linarith : r<R) hu.contDiffOn (z:=p)
    have hmean : (∫ y in ball p r, |u y|) ≤ L :=
      setIntegral_mono_set (continuous_integrableOn_ball hu.continuous.abs c R)
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall hsub)
    have hsrc : (∫ y in ball p r, |Laplacian.laplacian u y| * diskLog r (y-p)) ≤
        (4*M/d^2) * (∫ y in ball p r, |V y| *diskLog r (y-p)) := by
      rw [← integral_const_mul]
      apply setIntegral_mono_on (diskLog_translate_mul_integrable (laplacian_continuous hu).abs hr)
        ((diskLog_translate_mul_integrable hV.abs hr).const_mul _) measurableSet_ball
      intro y hy
      change |Laplacian.laplacian u y| * diskLog r (y-p) ≤ _
      rw [hEq y (hsub hy),abs_neg,abs_mul]
      have hlog := diskLog_nonneg hr (show y-p ∈ ball (0:Plane) r by simpa [mem_ball,dist_eq_norm] using hy)
      calc
        _ ≤ |V y| * (4*M/d^2) * diskLog r (y-p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hloc y hy) (abs_nonneg _)) hlog
        _ = _ := by ring
    have hpair := diskLog_L2_pairing_bound hV hr hsub
    have hsrc' := hsrc.trans (mul_le_mul_of_nonneg_left hpair (by positivity : 0 ≤ 4*M/d^2))
    have hGle := hg.trans (add_le_add (mul_le_mul_of_nonneg_left hmean (by positivity)) hsrc')
    have hmul := mul_le_mul_of_nonneg_left hGle (sq_nonneg d)
    have hMident : M = d^2*|u p| := rfl
    have hscale : d^2*(2/r^2*L + 4*M/d^2*(2*Real.sqrt surfaceMass*r*E)) =
        8*L+(8*Real.sqrt surfaceMass*r*E)*M := by
      dsimp [r]
      field_simp [hd.ne']
      ring
    have hweighted : surfaceMass*M ≤ 8*L+(8*Real.sqrt surfaceMass*r*E)*M := by
      rw [hMident]
      convert hmul using 1
      · ring
      · exact hscale.symm
    have hcoef : 8*Real.sqrt surfaceMass*r*E ≤ surfaceMass/2 := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrR (by positivity : 0 ≤ 8*Real.sqrt surfaceMass)) hEn
      dsimp [E] at *
      linarith only [h,hsmall]
    have h := hweighted.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hcoef hMn))
    have hh : M ≤ 16/surfaceMass*L := by
      rw [show 16/surfaceMass*L = 16*L/surfaceMass by ring]
      apply (le_div_iff₀ surfaceMass_pos).2
      linarith only [h]
    exact hh
  intro x hx
  have hx' : x ∈ closedBall c R := closedBall_subset_closedBall (by linarith) hx
  have hdist : R/2 ≤ R-dist x c := by linarith [mem_closedBall.mp hx]
  have hweighted : (R/2)^2*|u x| ≤ M :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdist _) (abs_nonneg _)).trans (hmax hx')
  have hh := hweighted.trans hMbound
  have hh' := (le_div_iff₀ (show 0 < (R/2)^2 by positivity)).2
    (show |u x| *(R/2)^2 ≤ 16/surfaceMass*L by simpa [mul_comm] using hh)
  convert hh' using 1
  dsimp [L]
  field_simp [surfaceMass_pos.ne',hR.ne']
  ring

/-- Local version, with no extension required as a premise. -/
theorem small_potential_interior_bound {u V : Plane → ℝ}
    {R S : ℝ} (hR : 0 < R) (hRS : R < S) (c : Plane)
    (hu : ContDiffOn ℝ ∞ u (ball c S)) (hV : ContDiffOn ℝ ∞ V (ball c S))
    (hEq : ∀ y ∈ ball c R, Laplacian.laplacian u y = -(V y*u y))
    (hsmall : 8*Real.sqrt surfaceMass*R*Real.sqrt (∫ y in ball c R, V y^2) ≤ surfaceMass) :
    ∀ x ∈ closedBall c (R/2), |u x| ≤
      64 / (surfaceMass*R^2) * ∫ y in ball c R, |u y| := by
  obtain ⟨u',hu',heu,hlap⟩ := exists_smooth_disk_extension hR hRS hu
  obtain ⟨V',hV',heV,_⟩ := exists_smooth_disk_extension hR hRS hV
  have heq : ∀ y ∈ ball c R, Laplacian.laplacian u' y = -(V' y*u' y) := by
    intro y hy
    rw [hlap hy,heu (ball_subset_closedBall hy),heV (ball_subset_closedBall hy)]
    exact hEq y hy
  have hiV : (∫ y in ball c R, V' y^2) = ∫ y in ball c R, V y^2 := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    exact congrArg (fun t : ℝ => t^2) (heV (ball_subset_closedBall hy))
  have hiu : (∫ y in ball c R, |u' y|) = ∫ y in ball c R, |u y| := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    exact congrArg abs (heu (ball_subset_closedBall hy))
  have h := small_potential_interior_bound_global hu' hV'.continuous hR c heq (by rwa [hiV])
  intro x hx
  have hh := h x hx
  rw [heu (closedBall_subset_closedBall (by linarith) hx),hiu] at hh
  exact hh

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
