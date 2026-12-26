module
public import TruthMines.Results.WilsonAdjointEdge.Dirichlet
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Tactic.Linarith

/-! A compactly supported probability convolution contracts every average. -/

open MeasureTheory Filter Metric
open scoped ENNReal Topology ContDiff

namespace TruthMines.Results.WilsonAdjointEdge

@[expose] public section
noncomputable section

def smooth (k f : X → ℝ) (x : X) := ∫ y, k y * f (x-y)

variable {k f : X → ℝ}

private theorem weight_int (h : Continuous k) (h' : HasCompactSupport k)
    {g : X → ℝ} (hg : Continuous g) : Integrable (fun y => k y * g y) :=
  (h.mul hg).integrable_of_hasCompactSupport (h'.mul_right (f' := g))

theorem weight_jensen (h : Continuous k) (h' : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) (ho : ∫ x, k x = 1) {g : X → ℝ} (hg : Continuous g) :
    ENNReal.ofReal ((∫ x, k x * g x)^2) ≤
      ∫⁻ x, ENNReal.ofReal (k x) * ENNReal.ofReal (g x^2) := by
  let m := ∫ x, k x * g x
  have h1 := weight_int h h' hg
  have h2 : Integrable (fun x => k x * g x ^ 2) := weight_int h h' (hg.pow 2)
  have hi := h.integrable_of_hasCompactSupport h' (μ := volume)
  have bound : (∫ x, (2*m) * (k x * g x) - m^2 * k x) ≤ ∫ x, k x * g x^2 := by
    apply integral_mono ((h1.const_mul _).sub (hi.const_mul _)) h2
    intro x
    change (2*m) * (k x * g x) - m^2 * k x ≤ k x * g x^2
    nlinarith [mul_nonneg (hn x) (sq_nonneg (g x - m))]
  rw [integral_sub (h1.const_mul _) (hi.const_mul _), integral_const_mul,
      integral_const_mul, ho] at bound
  simp_rw [← ENNReal.ofReal_mul (hn _)]
  rw [← ofReal_integral_eq_lintegral_ofReal h2
    (Eventually.of_forall fun x => mul_nonneg (hn x) (sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  unfold m at bound
  linarith

theorem average_smooth (h : Continuous k) (h' : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) (ho : ∫ x, k x = 1) (hf : Continuous f) (c : ℝ) :
    average (smooth k f) c ≤ average f c := by
  let μ : Measure X := volume.restrict (closedBall (0:X) 1)
  let ν := (volume : Measure X).prod μ
  let G : X × X → X → ℝ≥0∞ := fun z a =>
    ENNReal.ofReal (k a) * quotient f c (z.1 - a, z.2)
  have hG : Measurable (Function.uncurry G) := by
    unfold G Function.uncurry
    exact (h.measurable.comp measurable_snd).ennreal_ofReal.mul
      ((quotient_meas hf c).comp (by fun_prop))
  have hb (z : X × X) : quotient (smooth k f) c z ≤ ∫⁻ a, G z a := by
    let g : X → ℝ := fun a => c * (f (z.1-a+c⁻¹ • z.2) - f (z.1-a))
    have he : (∫ a, k a * g a) = c * (smooth k f (z.1+c⁻¹ • z.2) - smooth k f z.1) := by
      have hm (x : X) : Integrable (fun a => k a * f (x-a)) :=
        weight_int h h' (g := fun a => f (x-a)) (by fun_prop)
      unfold smooth
      rw [← integral_sub (hm _) (hm _), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      dsimp [g]
      rw [show z.1 - a + c⁻¹ • z.2 = z.1 + c⁻¹ • z.2 - a by abel]
      ring
    have hj := weight_jensen h h' hn ho (g := g) (by unfold g; fun_prop)
    rw [he] at hj
    exact hj
  apply le_trans (lintegral_mono (μ := ν) hb)
  rw [lintegral_lintegral_swap (f := G) hG.aemeasurable]
  have he (a : X) : (∫⁻ z, G z a ∂ν) = ENNReal.ofReal (k a) * average f c := by
    unfold G
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact congrArg (_ * ·) (((measurePreserving_sub_right (volume : Measure X) a).prod
      (MeasurePreserving.id μ)).lintegral_comp (quotient_meas hf c))
  simp_rw [he]
  rw [lintegral_mul_const _ h.measurable.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal
    (h.integrable_of_hasCompactSupport h') (Eventually.of_forall hn), ho,
    ENNReal.ofReal_one, one_mul]

open scoped Convolution
open ContinuousLinearMap

theorem smooth_approx (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ (∀ c, average g c ≤ average f c) ∧
      ∀ a δ, (∀ x ∈ ball a ε, dist (f x) (f a) ≤ δ) → dist (g a) (f a) ≤ δ := by
  let φ : ContDiffBump (0:X) := ⟨ε/2, ε, half_pos he, half_lt_self he⟩
  refine ⟨(φ.normed volume ⋆[lsmul ℝ ℝ, volume] f), ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      (hf.locallyIntegrable (μ := volume))
  · exact average_smooth (φ.contDiff_normed (n := 1)).continuous φ.hasCompactSupport_normed
      φ.nonneg_normed φ.integral_normed hf
  · exact fun _ _ => φ.dist_normed_convolution_le hf.aestronglyMeasurable

end
end
end TruthMines.Results.WilsonAdjointEdge
