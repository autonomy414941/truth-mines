import TruthMines.BoussinesqPlaneBlowup.Definitions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A gradient bound from an `L²` bound and a Lipschitz derivative
-/

set_option autoImplicit false

open MeasureTheory Set Metric

namespace TruthMines.BoussinesqPlaneBlowup

/-- If `g ∈ L²(ℝ²)` has a `K`-Lipschitz derivative, then `|∇g(x₀)|⁶ ≤ 1366 K⁴ ∫ g²`. -/
theorem norm_fderiv_pow_six_le {g : Plane → ℝ} (hg : Differentiable ℝ g) {K : ℝ} (hK : 0 < K)
    (hLip : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ K * ‖x - y‖)
    (hint : Integrable (fun x => g x ^ 2)) (x₀ : Plane) :
    ‖fderiv ℝ g x₀‖ ^ 6 ≤ 1366 * K ^ 4 * ∫ x, g x ^ 2 := by
  have hI : 0 ≤ ∫ x, g x ^ 2 := integral_nonneg fun x => sq_nonneg _
  set a := ‖fderiv ℝ g x₀‖ with ha
  rcases (norm_nonneg (fderiv ℝ g x₀)).eq_or_lt with h0 | hapos
  · rw [ha, ← h0]
    have : 0 ≤ 1366 * K ^ 4 * ∫ x, g x ^ 2 := by positivity
    simpa using this
  rw [← ha] at hapos
  -- a unit vector in the gradient direction
  set v : Plane := (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ g x₀) with hv
  have hvn : ‖v‖ = a := by simp [hv, ha]
  have hvv : fderiv ℝ g x₀ v = a ^ 2 := by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := v) (y := fderiv ℝ g x₀)
    rw [← h, ← hv, real_inner_self_eq_norm_sq, hvn]
  set r := a / (2 * K) with hr
  have hrpos : 0 < r := by positivity
  have hKr : K * r = a / 2 := by rw [hr]; field_simp
  set d : Plane := (r / 2 / a) • v with hd
  have hdn : ‖d‖ = r / 2 := by
    rw [hd, norm_smul, hvn, Real.norm_of_nonneg (by positivity)]; field_simp
  have hDd : fderiv ℝ g x₀ d = r / 2 * a := by
    rw [hd, map_smul, hvv, smul_eq_mul]; field_simp
  -- the increment of `g` along `d` is bounded below on a small ball
  have hinc : ∀ x ∈ ball x₀ (r / 2), r * a / 4 ≤ g (x + d) - g x := by
    intro x hx
    have hx' : ‖x - x₀‖ < r / 2 := by simpa [dist_eq_norm] using hx
    have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => g (x + s • d)) (fderiv ℝ g (x + s • d) d) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => x + s • d) d s := by
        simpa using ((hasDerivAt_id s).smul_const d).const_add x
      exact (hg _).hasFDerivAt.comp_hasDerivAt s h1
    obtain ⟨s, hs, hs'⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => g (x + s • d))
      (fun s => fderiv ℝ g (x + s • d) d) (zero_lt_one' ℝ)
      (fun s _ => (hder s).continuousAt.continuousWithinAt) (fun s _ => hder s)
    simp only [one_smul, zero_smul, add_zero, sub_zero, div_one] at hs'
    rw [← hs']
    have hz : ‖x + s • d - x₀‖ ≤ r := by
      calc ‖x + s • d - x₀‖ = ‖(x - x₀) + s • d‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖s • d‖ := norm_add_le _ _
        _ ≤ r / 2 + r / 2 := by
            gcongr
            rw [norm_smul, hdn, Real.norm_of_nonneg hs.1.le]
            nlinarith [hs.2]
        _ = r := by ring
    have h2 : ‖(fderiv ℝ g (x + s • d) - fderiv ℝ g x₀) d‖ ≤ a / 2 * (r / 2) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [hdn]
      gcongr
      exact (hLip _ _).trans (by rw [← hKr]; gcongr)
    rw [sub_apply, hDd, Real.norm_eq_abs] at h2
    have h3 := (abs_le.mp h2).1
    nlinarith [h3]
  -- integrate the square of the increment
  have hshift : Integrable (fun x => g (x + d) ^ 2) := hint.comp_add_right d
  have hle : ∀ x ∈ ball x₀ (r / 2), (r * a / 4) ^ 2 ≤ 2 * g (x + d) ^ 2 + 2 * g x ^ 2 := by
    intro x hx
    have h1 := hinc x hx
    have h2 : (r * a / 4) ^ 2 ≤ (g (x + d) - g x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [sq_nonneg (g (x + d) + g x)]
  have hvol : volume.real (ball x₀ (r / 2)) = (r / 2) ^ 2 * Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal Real.pi_pos.le]
  have hmain : (r * a / 4) ^ 2 * ((r / 2) ^ 2 * Real.pi) ≤ 4 * ∫ x, g x ^ 2 := by
    have hsum : Integrable (fun x => 2 * g (x + d) ^ 2 + 2 * g x ^ 2) :=
      (hshift.const_mul 2).add (hint.const_mul 2)
    calc (r * a / 4) ^ 2 * ((r / 2) ^ 2 * Real.pi)
        = ∫ _x in ball x₀ (r / 2), (r * a / 4) ^ 2 := by
          rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in ball x₀ (r / 2), (2 * g (x + d) ^ 2 + 2 * g x ^ 2) :=
          setIntegral_mono_on (integrableOn_const (by simp [EuclideanSpace.volume_ball_fin_two,
            ENNReal.mul_eq_top])) hsum.integrableOn measurableSet_ball hle
      _ ≤ ∫ x, (2 * g (x + d) ^ 2 + 2 * g x ^ 2) :=
          setIntegral_le_integral hsum (Filter.Eventually.of_forall fun x => by positivity)
      _ = 4 * ∫ x, g x ^ 2 := by
          rw [integral_add (hshift.const_mul 2) (hint.const_mul 2), integral_const_mul,
            integral_const_mul, integral_add_right_eq_self (fun x => g x ^ 2) d]
          ring
  have hr4 : r ^ 4 * (16 * K ^ 4) = a ^ 4 := by rw [hr]; field_simp; ring
  have hpi := Real.pi_gt_three
  have h5 : a ^ 6 * Real.pi ≤ 4096 * K ^ 4 * ∫ x, g x ^ 2 := by
    have h6 : a ^ 6 * Real.pi = (r * a / 4) ^ 2 * ((r / 2) ^ 2 * Real.pi) * (1024 * K ^ 4) := by
      have : a ^ 6 = a ^ 2 * a ^ 4 := by ring
      rw [this, ← hr4]; ring
    rw [h6]
    calc _ ≤ (4 * ∫ x, g x ^ 2) * (1024 * K ^ 4) := by gcongr
      _ = _ := by ring
  have h7 : a ^ 6 * 3 ≤ a ^ 6 * Real.pi := by gcongr
  have h8 : 0 ≤ K ^ 4 * ∫ x, g x ^ 2 := by positivity
  nlinarith [h5, h7, h8]

end TruthMines.BoussinesqPlaneBlowup
