module

public import TruthMines.Results.PlanarSlicing.LineTest
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# An analytic angular field in a horizontal strip

The boundary imaginary part is controlled uniformly in the plane
density, location and regularization scale. This lets us take
exponentials of the field before averaging in the direction.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

variable {h : ℝ} {g : ℂ → ℝ} {z : ℂ}

open scoped ComplexConjugate
open Topology

private def slopeDerivative (h : ℝ) (a z : ℂ) :=
  (conj a * factor h a z - z * conj a *
    (((2:ℂ) * (z * conj a) * conj a) / ((2 * shift h a : ℝ) : ℂ))) /
    (factor h a z)^2 / (radius h a : ℂ)

private lemma derivative_slope (hh : 0 < h) (a : ℂ) (hz : ‖z‖ ≤ 1) :
    HasDerivAt (analyticSlope h a) (slopeDerivative h a z) z := by
  have H : HasDerivAt (fun w : ℂ => w * conj a) (conj a) z := by
    simpa using (hasDerivAt_id' z).mul_const (conj a)
  have hf : HasDerivAt (factor h a)
      ((2 * (z * conj a) * conj a) / ((2 * shift h a : ℝ) : ℂ)) z := by
    unfold factor
    simpa using (((H.pow 2).const_add ((shift h a : ℂ)^2)).div_const
      ((2 * shift h a : ℝ) : ℂ))
  exact (H.div hf (factor_ne hh a hz)).div_const _

def complexField (h : ℝ) (g : ℂ → ℝ) (x z : ℂ) :=
  ∫ y, (g y : ℂ) * analyticSlope h (x-y) z ∂patch

private lemma joint_bound {F : ℂ → ℂ → ℂ}
    (hc : ContinuousOn (Function.uncurry F) (closedBall 0 1 ×ˢ (closedBall 0 5))) :
    ∃ B : ℝ, ∀ᵐ y ∂patch, ∀ z ∈ closedBall (0:ℂ) 1, ‖F z y‖ ≤ B := by
  obtain ⟨B,hB⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).bddAbove_image
    hc.norm
  refine ⟨B, ?_⟩
  filter_upwards [patch_ae] with y hy
  intro z hz
  exact hB (mem_image_of_mem _ (show (z,y) ∈ closedBall (0:ℂ) 1 ×ˢ closedBall (0:ℂ) 5 from
    ⟨hz,by simpa [mem_closedBall] using hy⟩))

lemma integrable_complex (hh : 0 < h) (hg : Bounded g) (x : ℂ) (hz : ‖z‖ ≤ 1) :
    Integrable (fun y => (g y : ℂ) * analyticSlope h (x-y) z) patch := by
  have hc := hg.continuous
  apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hf : Continuous (fun y => factor h (x-y) z) := by
    unfold factor shift radius
    fun_prop (disch := intros; exact Complex.ofReal_ne_zero.mpr (by positivity))
  have hr : Continuous (radius h) := by unfold radius; fun_prop
  unfold analyticSlope
  apply Continuous.continuousOn
  fun_prop (disch := first | exact fun _ => factor_ne hh _ hz |
    exact fun _ => Complex.ofReal_ne_zero.mpr (radius_pos hh _).ne' |
    exact factor_ne hh _ hz | exact Complex.ofReal_ne_zero.mpr (radius_pos hh _).ne')

lemma complexField_zero (h : ℝ) (g : ℂ → ℝ) (x : ℂ) : complexField h g x 0 = 0 := by
  simp [complexField, analyticSlope]

lemma complexField_re (hh : 0 < h) (hg : Bounded g) (x : ℂ) (hz : ‖z‖ = 1) :
    (complexField h g x z).re = field h g z ⟪x,z⟫ := by
  have H := integral_re (integrable_complex hh hg x hz.le)
  change (∫ y, ((g y : ℂ) * analyticSlope h (x-y) z).re ∂patch) =
    (complexField h g x z).re at H
  rw [← H]
  simp [field, Complex.mul_re, slope_re hh _ hz, inner_sub_left]

lemma complexField_im (hh : 0 < h) (hg : Bounded g) (x : ℂ) (hz : ‖z‖ = 1) :
    |(complexField h g x z).im| ≤ 2 * (π * 10) := by
  have H := integral_im (integrable_complex hh hg x hz.le)
  change (∫ y, ((g y : ℂ) * analyticSlope h (x-y) z).im ∂patch) =
    (complexField h g x z).im at H
  rw [← H]
  simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, slope_im hh _ hz] using partner_bound hh hg hz x

lemma complexField_regular (hh : 0 < h) (hg : Bounded g) (x : ℂ) :
    DiffContOnCl ℂ (complexField h g x) (ball 0 1) := by
  let F (z y : ℂ) := (g y : ℂ) * analyticSlope h (x-y) z
  let D (z y : ℂ) := (g y : ℂ) * slopeDerivative h (x-y) z
  let K := closedBall (0:ℂ) 1 ×ˢ closedBall (0:ℂ) 5
  have hc := hg.continuous
  have hr : Continuous (radius h) := by unfold radius; fun_prop
  have hs : Continuous (shift h) := by unfold shift; fun_prop
  have hn : ∀ p : ℂ × ℂ, ((2 * shift h (x-p.2) : ℝ) : ℂ) ≠ 0 :=
    fun p => Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) (shift_pos hh _)).ne'
  have ht : ∀ p : ℂ × ℂ, (radius h (x-p.2) : ℂ) ≠ 0 :=
    fun p => Complex.ofReal_ne_zero.mpr (radius_pos hh _).ne'
  have hq : Continuous (fun p : ℂ × ℂ => factor h (x-p.2) p.1) := by
    unfold factor
    fun_prop (disch := exact hn)
  have he : ∀ p ∈ K, factor h (x-p.2) p.1 ≠ 0 :=
    fun p hp => factor_ne hh _ (by simpa [mem_closedBall] using hp.1)
  have hf : ContinuousOn (Function.uncurry F) K := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have H := hq.continuousAt (x := p)
    unfold F Function.uncurry analyticSlope
    fun_prop (disch := first | exact he p hp | exact ht p)
  have hd : ContinuousOn (Function.uncurry D) K := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have H := hq.continuousAt (x := p)
    unfold D Function.uncurry slopeDerivative
    fun_prop (disch := first | exact pow_ne_zero 2 (he p hp) | exact ht p | exact hn p)
  have hm (z : ℂ) : AEStronglyMeasurable (F z) patch := by
    apply Measurable.aestronglyMeasurable
    unfold F analyticSlope factor
    fun_prop
  obtain ⟨B,hB⟩ := joint_bound hf
  obtain ⟨C,hC⟩ := joint_bound hd
  constructor
  · intro z hz
    have hu : closedBall (0:ℂ) 1 ∈ 𝓝 z := Filter.mem_of_superset (isOpen_ball.mem_nhds hz)
      ball_subset_closedBall
    have hv : AEStronglyMeasurable (D z) patch := by
      apply Measurable.aestronglyMeasurable
      unfold D slopeDerivative factor
      fun_prop
    have hi : Integrable (F z) patch :=
      integrable_complex hh hg x (by simpa [mem_ball] using (show dist z 0 ≤ 1 from
        le_of_lt (mem_ball.mp hz)))
    have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
      hu (Filter.Eventually.of_forall hm) hi hv hC (integrable_const C)
      (ae_of_all _ fun y w hw => (derivative_slope hh (x-y)
        (by simpa [mem_closedBall] using hw)).const_mul (g y : ℂ))
    exact H.2.differentiableAt.differentiableWithinAt
  · apply ContinuousOn.mono _ closure_ball_subset_closedBall
    apply continuousOn_of_dominated (F := F) (fun z _ => hm z)
      (fun z hz => hB.mono fun _ hy => hy z hz) (integrable_const B)
    refine ae_of_all _ fun y => ?_
    exact continuousOn_const.mul ((slope_analytic hh (x-y)).continuousOn.mono
      (by simp))

end TruthMines.Results.PlanarSlicing
