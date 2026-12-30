/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.VonMisesFisherPoincare.RadialEnergy
public import TruthMines.Core.MeasureTheory.CompactKernelDerivative
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Polar separation of the Poincare estimate

Split a smooth polar test into its angular mean and its zero-angular-mean
part. The radial part is controlled by the differentiated radial
ground-state comparison. The angular part's ground-state inequality
is integrated in the angular variable before the polar variable, so
that the only boundary term is the smooth flux times its conditional
variance. The angular Poincare hypothesis is supplied at the previous
sphere dimension (or by the sharp circle inequality).
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Probability.VonMisesFisher

open Real Set Filter _root_.MeasureTheory
open scoped Topology

noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

/-- Angular average of a polar family. -/
def polarAverage (F : ℝ × Y → ℝ) (θ : ℝ) : ℝ :=
  ∫ y, F (θ,y) ∂μ

omit [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] in
private theorem continuous_slice {F : ℝ × Y → ℝ} (hF : Continuous F) (θ : ℝ) :
    Continuous (fun y => F (θ,y)) :=
  hF.comp (continuous_const.prodMk continuous_id)

private theorem integrable_slice {F : ℝ × Y → ℝ} (hF : Continuous F) (θ : ℝ) :
    Integrable (fun y => F (θ,y)) μ :=
  (continuous_slice hF θ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_polarAverage {F : ℝ × Y → ℝ} (hF : Continuous F) :
    Continuous (polarAverage μ F) := by
  rw [continuous_iff_continuousAt]
  intro θ
  change Tendsto (fun t => ∫ y, F (t,y) ∂μ) (𝓝 θ) (𝓝 (∫ y, F (θ,y) ∂μ))
  obtain ⟨C,hC⟩ :=
    ((isCompact_Icc (a := θ - 1) (b := θ + 1)).prod (isCompact_univ (X := Y))).exists_bound_of_continuousOn hF.continuousOn
  apply _root_.MeasureTheory.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C)
  · exact Eventually.of_forall fun t => (integrable_slice μ hF t).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (show θ - 1 < θ by linarith)
      (show θ < θ + 1 by linarith)] with t ht
    exact ae_of_all _ fun y => hC (t,y) ⟨ht,mem_univ y⟩
  · exact integrable_const C
  · exact ae_of_all _ fun y =>
      (hF.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto

theorem hasDerivAt_polarAverage {F F' : ℝ × Y → ℝ}
    (hF : Continuous F) (hF' : Continuous F')
    (hd : ∀ θ y, HasDerivAt (fun t => F (t,y)) (F' (θ,y)) θ) (θ : ℝ) :
    HasDerivAt (polarAverage μ F) (polarAverage μ F' θ) θ := by
  change HasDerivAt (fun t => ∫ y, F (t,y) ∂μ) (∫ y, F' (θ,y) ∂μ) θ
  simpa only [one_mul] using
    (TruthMines.Core.MeasureTheory.integral_weightedKernel_hasDerivAt
      (μ := μ) (w := fun _ : Y => (1 : ℝ)) (integrable_const _) F F' hF hF' hd θ)

/-- Variance decomposition on a probability space. The function is
continuous on a compact angular domain, so all its moments exist. -/
private theorem integral_square_sub_decomposition {g : Y → ℝ} (hg : Continuous g) (m : ℝ) :
    (∫ y, (g y - m) ^ 2 ∂μ) =
      (∫ y, (g y - (∫ z, g z ∂μ)) ^ 2 ∂μ) + ((∫ z, g z ∂μ) - m) ^ 2 := by
  let a := ∫ z, g z ∂μ
  have hi : Integrable (fun y => g y - a) μ :=
    (hg.sub continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun y => (g y - a) ^ 2) μ :=
    ((hg.sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcen : (∫ y, g y - a ∂μ) = 0 := by
    rw [integral_sub ((hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _),integral_const]
    simp [a]
  calc
    _ = ∫ y, ((g y - a) ^ 2 + (2 * (a-m)) * (g y - a)) + (a-m)^2 ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by ring
    _ = _ := by
      have hi3 : Integrable (fun y => (2 * (a-m)) * (g y-a)) μ := hi.const_mul _
      have hi23 : Integrable (fun y => (g y-a)^2 + (2*(a-m))*(g y-a)) μ := hi2.add hi3
      rw [integral_add hi23 (integrable_const _), integral_add hi2 hi3,
        integral_const_mul, hcen, integral_const]
      simp [a]

/-- Reassemble radial and angular estimates for the true polar energy.
For this generic step the scaled angular energy G is already
continuous at the poles; the inequality supplied by the lower sphere
is written after multiplication by sin²θ. -/
theorem polar_product_poincare (d : ℕ) (κ : ℝ) (hd : 0 < d)
    {F F' G : ℝ × Y → ℝ} (hF : Continuous F) (hF' : Continuous F') (hG : Continuous G)
    (hderiv : ∀ θ y, HasDerivAt (fun t => F (t,y)) (F' (θ,y)) θ)
    (hleft : ∀ y z : Y, F (0,y) = F (0,z))
    (hright : ∀ y z : Y, F (Real.pi,y) = F (Real.pi,z))
    (hang : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      (d : ℝ) * polarAverage μ (fun p => (F p - polarAverage μ F p.1) ^ 2) θ ≤
        Real.sin θ ^ 2 * polarAverage μ G θ)
    {m : ℝ}
    (hmean : ∫ θ in 0..Real.pi,
      polarWeight d κ θ * (polarAverage μ F θ - m) = 0) :
    ((d : ℝ) + 1) *
        (∫ θ in 0..Real.pi, polarWeight d κ θ *
          polarAverage μ (fun p => (F p - m) ^ 2) θ) ≤
      ∫ θ in 0..Real.pi, polarWeight d κ θ *
        (polarAverage μ (fun p => F' p ^ 2) θ + polarAverage μ G θ) := by
  let a := polarAverage μ F
  let b := polarAverage μ F'
  let H : ℝ × Y → ℝ := fun p => F p - a p.1
  let H' : ℝ × Y → ℝ := fun p => F' p - b p.1
  let V := polarAverage μ (fun p => H p ^ 2)
  let V' := polarAverage μ (fun p => 2 * H p * H' p)
  let K := polarAverage μ (fun p => H' p ^ 2)
  let J := polarAverage μ G
  let w := polarWeight d κ
  let c : ℝ := 1 / ((d : ℝ) + 3)
  let gap : ℝ := (d : ℝ) + 1
  have ha := continuous_polarAverage μ hF
  have hb := continuous_polarAverage μ hF'
  have ha' : ∀ θ, HasDerivAt a (b θ) θ :=
    hasDerivAt_polarAverage μ hF hF' hderiv
  have haC : ContDiff ℝ 1 a := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun θ => (ha' θ).differentiableAt,?_⟩
    have he : deriv a = b := funext fun θ => (ha' θ).deriv
    rw [he]
    exact hb
  have hH : Continuous H := hF.sub (ha.comp continuous_fst)
  have hH' : Continuous H' := hF'.sub (hb.comp continuous_fst)
  have hdH : ∀ θ y, HasDerivAt (fun t => H (t,y)) (H' (θ,y)) θ :=
    fun θ y => (hderiv θ y).sub (ha' θ)
  have hH2 : Continuous (fun p => H p ^ 2) := hH.pow 2
  have hHD2 : Continuous (fun p => H' p ^ 2) := hH'.pow 2
  have hCross : Continuous (fun p => 2 * H p * H' p) := (continuous_const.mul hH).mul hH'
  have hV : Continuous V := continuous_polarAverage μ hH2
  have hV' : Continuous V' := continuous_polarAverage μ hCross
  have hK : Continuous K := continuous_polarAverage μ hHD2
  have hJ : Continuous J := continuous_polarAverage μ hG
  have hVderiv : ∀ θ, HasDerivAt V (V' θ) θ := by
    apply hasDerivAt_polarAverage μ hH2 hCross
    intro θ y
    convert (hdH θ y).pow 2 using 1
    ring
  have hVzero : V 0 = 0 := by
    unfold V polarAverage H
    have hfun : ∀ y, a 0 = F (0,y) := by
      intro y
      unfold a polarAverage
      rw [show (fun z => F (0,z)) = fun _ : Y => F (0,y) by
        funext z; exact hleft z y, integral_const]
      simp
    simp [← hfun]
  have hVpi : V Real.pi = 0 := by
    unfold V polarAverage H
    have hfun : ∀ y, a Real.pi = F (Real.pi,y) := by
      intro y
      unfold a polarAverage
      rw [show (fun z => F (Real.pi,z)) = fun _ : Y => F (Real.pi,y) by
        funext z; exact hright z y, integral_const]
      simp
    simp [← hfun]
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 := by
    dsimp [c]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
  have hc : ((d : ℝ) + 3) * c = (0 : ℝ) + 1 := by dsimp [c]; field_simp; norm_num
  let Q := polarBartaFlux d c κ
  have hQ := (polarBartaFlux_contDiff d c κ).continuous
  have hQ' := (polarBartaFlux_contDiff d c κ).continuous_deriv (by simp)
  have hw := (polarWeight_contDiff d κ).continuous
  have hpt : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      gap * w θ * V θ + (deriv Q θ * V θ + Q θ * V' θ) ≤
        w θ * (K θ + J θ) := by
    intro θ hθ
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have halg : gap * w θ * V θ + (deriv Q θ * V θ + Q θ * V' θ) ≤
        w θ * (K θ + (d : ℝ) / Real.sin θ ^ 2 * V θ) := by
      have heq (y : Y) :
          gap * w θ * H (θ,y) ^ 2 +
            (deriv Q θ * H (θ,y) ^ 2 +
              Q θ * (2 * H (θ,y) * H' (θ,y))) ≤
          w θ * (H' (θ,y) ^ 2 + (d : ℝ) / Real.sin θ ^ 2 * H (θ,y) ^ 2) := by
        simpa [gap,w,Q] using polarBarta_energy_pointwise d 0 c κ hd hc₀ hc₁ hc
          (θ := θ) (u := H (θ,y)) (u' := H' (θ,y)) hθ
      have iH2 := integrable_slice μ hH2 θ
      have iHD2 := integrable_slice μ hHD2 θ
      have iCross := integrable_slice μ hCross θ
      have iA : Integrable (fun y => gap * w θ * H (θ,y)^2) μ := iH2.const_mul _
      have iB : Integrable (fun y => deriv Q θ * H (θ,y)^2) μ := iH2.const_mul _
      have iC : Integrable (fun y => Q θ * (2 * H (θ,y) * H' (θ,y))) μ := iCross.const_mul _
      have iBC : Integrable (fun y => deriv Q θ * H (θ,y)^2 +
          Q θ * (2 * H (θ,y) * H' (θ,y))) μ := iB.add iC
      have iD : Integrable (fun y => (d : ℝ) / Real.sin θ^2 * H (θ,y)^2) μ := iH2.const_mul _
      have iKD : Integrable (fun y => H' (θ,y)^2 +
          (d : ℝ) / Real.sin θ^2 * H (θ,y)^2) μ := iHD2.add iD
      have hi₁ : Integrable (fun y => gap * w θ * H (θ,y)^2 +
          (deriv Q θ * H (θ,y)^2 + Q θ * (2 * H (θ,y) * H' (θ,y)))) μ := iA.add iBC
      have hi₂ : Integrable (fun y => w θ *
          (H' (θ,y)^2 + (d : ℝ) / Real.sin θ^2 * H (θ,y)^2)) μ := iKD.const_mul _
      have hi := integral_mono hi₁ hi₂ heq
      rw [integral_add iA iBC, integral_add iB iC,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_add iHD2 iD, integral_const_mul] at hi
      exact hi
    have hv : (d : ℝ) / Real.sin θ ^ 2 * V θ ≤ J θ := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (sq_pos_of_ne_zero hs.ne')).2 (by
        simpa only [V,H,a,J,mul_comm] using hang θ hθ)
    exact halg.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl (K θ)) hv) (polarWeight_pos d κ hθ).le)
  have hflux : (∫ θ in 0..Real.pi, deriv Q θ * V θ + Q θ * V' θ) = 0 := by
    have hder : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => Q t * V t) (deriv Q θ * V θ + Q θ * V' θ) θ := by
      intro θ _
      exact ((polarBartaFlux_contDiff d c κ).differentiable (by simp)).differentiableAt.hasDerivAt.mul (hVderiv θ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (((hQ'.mul hV).add (hQ.mul hV')).intervalIntegrable _ _),hVzero,hVpi,mul_zero,mul_zero,sub_self]
  have hvInt : gap * (∫ θ in 0..Real.pi, w θ * V θ) ≤
      (∫ θ in 0..Real.pi, w θ * K θ) + (∫ θ in 0..Real.pi, w θ * J θ) := by
    have hiV : IntervalIntegrable (fun θ => w θ * V θ) volume 0 Real.pi :=
      (hw.mul hV).intervalIntegrable _ _
    have hiFlux : IntervalIntegrable (fun θ => deriv Q θ * V θ + Q θ * V' θ) volume 0 Real.pi :=
      ((hQ'.mul hV).add (hQ.mul hV')).intervalIntegrable _ _
    have hiGap : IntervalIntegrable (fun θ => gap * (w θ * V θ)) volume 0 Real.pi :=
      hiV.const_mul gap
    have hiL : IntervalIntegrable
        (fun θ => gap * (w θ * V θ) + (deriv Q θ * V θ + Q θ * V' θ)) volume 0 Real.pi :=
      hiGap.add hiFlux
    have hiR : IntervalIntegrable (fun θ => w θ * (K θ + J θ)) volume 0 Real.pi :=
      (hw.mul (hK.add hJ)).intervalIntegrable _ _
    have iK : IntervalIntegrable (fun θ => w θ * K θ) volume 0 Real.pi :=
      (hw.mul hK).intervalIntegrable _ _
    have iJ : IntervalIntegrable (fun θ => w θ * J θ) volume 0 Real.pi :=
      (hw.mul hJ).intervalIntegrable _ _
    have h := intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le hiL hiR
      (fun θ hθ => by simpa only [mul_assoc] using hpt θ hθ)
    rwa [intervalIntegral.integral_add hiGap hiFlux,
      intervalIntegral.integral_const_mul,hflux,add_zero,
      show (fun θ => w θ * (K θ + J θ)) =
        (fun θ => w θ * K θ + w θ * J θ) by funext θ; ring,
      intervalIntegral.integral_add iK iJ] at h
  have hrad := polar_radial_poincare d κ hd (haC.sub contDiff_const) (f := fun θ => a θ - m)
    (by exact hmean)
  have hader : ∀ θ, deriv (fun t => a t - m) θ = b θ :=
    fun θ => ((ha' θ).sub_const m).deriv
  simp only [hader] at hrad
  have hsplit₁ : ∀ θ, polarAverage μ (fun p => (F p - m) ^ 2) θ =
      V θ + (a θ - m) ^ 2 :=
    fun θ => integral_square_sub_decomposition μ (continuous_slice hF θ) m
  have hsplit₂ : ∀ θ, polarAverage μ (fun p => F' p ^ 2) θ = K θ + b θ ^ 2 := by
    intro θ
    simpa [K,H',b,polarAverage] using
      (integral_square_sub_decomposition μ (continuous_slice hF' θ) 0)
  have hlhs :
      (∫ θ in 0..Real.pi, w θ * polarAverage μ (fun p => (F p - m) ^ 2) θ) =
        (∫ θ in 0..Real.pi,w θ*V θ) + (∫ θ in 0..Real.pi,w θ*(a θ-m)^2) := by
    simp_rw [hsplit₁,mul_add]
    exact intervalIntegral.integral_add ((hw.mul hV).intervalIntegrable _ _)
      ((hw.mul ((ha.sub continuous_const).pow 2)).intervalIntegrable _ _)
  have hrhs :
      (∫ θ in 0..Real.pi, w θ * (polarAverage μ (fun p => F' p ^ 2) θ + J θ)) =
        (∫ θ in 0..Real.pi,w θ*K θ) + (∫ θ in 0..Real.pi,w θ*b θ^2) +
          (∫ θ in 0..Real.pi,w θ*J θ) := by
    simp_rw [hsplit₂,mul_add]
    have iK : IntervalIntegrable (fun θ => w θ * K θ) volume 0 Real.pi :=
      (hw.mul hK).intervalIntegrable _ _
    have iB : IntervalIntegrable (fun θ => w θ * b θ^2) volume 0 Real.pi :=
      (hw.mul (hb.pow 2)).intervalIntegrable _ _
    have iJ : IntervalIntegrable (fun θ => w θ * J θ) volume 0 Real.pi :=
      (hw.mul hJ).intervalIntegrable _ _
    have iKB : IntervalIntegrable (fun θ => w θ * K θ + w θ * b θ^2) volume 0 Real.pi := iK.add iB
    rw [intervalIntegral.integral_add iKB iJ, intervalIntegral.integral_add iK iB]
  change gap * (∫ θ in 0..Real.pi, w θ * polarAverage μ (fun p => (F p - m) ^ 2) θ) ≤
    ∫ θ in 0..Real.pi, w θ * (polarAverage μ (fun p => F' p ^ 2) θ + J θ)
  rw [hlhs,hrhs,mul_add]
  exact (add_le_add hvInt hrad).trans_eq (by ring)

end
end TruthMines.Core.Probability.VonMisesFisher
