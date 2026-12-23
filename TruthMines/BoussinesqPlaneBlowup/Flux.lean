import TruthMines.BoussinesqPlaneBlowup.BallPoincare
import TruthMines.BoussinesqPlaneBlowup.DivergenceFree
import TruthMines.BoussinesqPlaneBlowup.Cutoff

/-!
# Convective and pressure flux through a dyadic annulus
-/

set_option autoImplicit false

open MeasureTheory Set Metric

namespace TruthMines.BoussinesqPlaneBlowup

theorem divergence_sub {w z : Plane → Plane} (hw : Differentiable ℝ w) (hz : Differentiable ℝ z)
    (x : Plane) : divergence (fun y => w y - z y) x = divergence w x - divergence z x := by
  have h : HasFDerivAt (fun y => w y - z y) (fderiv ℝ w x - fderiv ℝ z x) x :=
    (hw x).hasFDerivAt.sub (hz x).hasFDerivAt
  simp [divergence, h.fderiv, Finset.sum_sub_distrib]

/-- The ball Poincaré inequality for Bochner integrals. -/
theorem exists_const_setIntegral_sub_sq_le {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    (hfi : Integrable fun x => ‖fderiv ℝ f x‖ ^ 2) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, ∫ x in ball (0 : Plane) r, (f x - c) ^ 2 ≤
      16 * r ^ 2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2 := by
  obtain ⟨c, hc⟩ := exists_const_lintegral_sub_sq_le hf hr
  refine ⟨c, ?_⟩
  have h0 : 0 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hm : AEStronglyMeasurable (fun x => (f x - c) ^ 2) (volume.restrict (ball (0 : Plane) r)) :=
    ((hf.continuous.sub continuous_const).pow 2).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg _) hm]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hc.trans ?_)
  rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 16 * r ^ 2 by positivity),
    ofReal_integral_eq_lintegral_ofReal hfi
    (Filter.Eventually.of_forall fun x => by positivity)]
  exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

variable {C₀ R : ℝ}

/-- The pressure term, localized at scale `R`, is controlled by the pressure gradient and by the
mass of `w` on one annulus. No decay of the pressure itself is needed. -/
theorem pressure_flux_le {π : Plane → ℝ} (hπ : ContDiff ℝ 1 π)
    (hπi : Integrable fun x => ‖fderiv ℝ π x‖ ^ 2) {w : Plane → Plane} (hw : ContDiff ℝ 1 w)
    (hdiv : ∀ x, divergence w x = 0) (hC₀ : 0 < C₀)
    (hcut : ∀ R : ℝ, 0 < R → ∀ x, ‖fderiv ℝ (cutoff R) x‖ ≤ C₀ / R) (hR : 0 < R)
    {l : ℝ} (hl : 0 < l) :
    |∫ x, cutoff R x * fderiv ℝ π x (w x)| ≤
      C₀ * (64 * l * (∫ x, ‖fderiv ℝ π x‖ ^ 2) + l⁻¹ * ∫ x in annulus R, ‖w x‖ ^ 2) := by
  obtain ⟨c, hc⟩ := exists_const_setIntegral_sub_sq_le hπ hπi (r := 2 * R) (by positivity)
  have hF : ContDiff ℝ 1 fun x => π x - c := hπ.sub contDiff_const
  have hDF : ∀ x, fderiv ℝ (fun y => π y - c) x = fderiv ℝ π x := fun x => by
    rw [fderiv_sub_const]
  have ibp := integral_cutoff_mul_fderiv (contDiff_cutoff R) (hasCompactSupport_cutoff hR) hF hw
    hdiv
  simp only [hDF] at ibp
  rw [ibp, abs_neg]
  have hann : annulus R ⊆ ball (0 : Plane) (2 * R) := fun x hx => by simpa using hx.2
  have hc1 : Continuous fun x => (π x - c) ^ 2 := hF.continuous.pow 2
  have hc2 : Continuous fun x => ‖w x‖ ^ 2 := hw.continuous.norm.pow 2
  have hi : ∀ g : Plane → ℝ, Continuous g → IntegrableOn g (ball (0 : Plane) (2 * R)) :=
    fun g hg => (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * R))).mono_set
      ball_subset_closedBall
  have hi1 := (hi _ hc1).mono_set hann
  have hi2 := (hi _ hc2).mono_set hann
  have hgi : IntegrableOn (fun x => C₀ * (l / R ^ 2 * (π x - c) ^ 2 + l⁻¹ * ‖w x‖ ^ 2))
      (annulus R) := ((hi1.const_mul _).add (hi2.const_mul _)).const_mul _
  have hbound : ∀ x, ‖(π x - c) * fderiv ℝ (cutoff R) x (w x)‖ ≤
      (annulus R).indicator (fun x => C₀ * (l / R ^ 2 * (π x - c) ^ 2 + l⁻¹ * ‖w x‖ ^ 2)) x := by
    intro x
    by_cases hx : x ∈ annulus R
    · rw [indicator_of_mem hx, norm_mul]
      have h1 : ‖fderiv ℝ (cutoff R) x (w x)‖ ≤ C₀ / R * ‖w x‖ :=
        ((fderiv ℝ (cutoff R) x).le_opNorm (w x)).trans (by gcongr; exact hcut R hR x)
      have h2 : l⁻¹ * (l * (‖π x - c‖ / R) - ‖w x‖) ^ 2 =
          l * (‖π x - c‖ / R) ^ 2 - 2 * (‖π x - c‖ / R) * ‖w x‖ + l⁻¹ * ‖w x‖ ^ 2 := by
        field_simp; ring
      have h3 : 0 ≤ l⁻¹ * (l * (‖π x - c‖ / R) - ‖w x‖) ^ 2 := by positivity
      have h4 : 0 ≤ ‖π x - c‖ / R * ‖w x‖ := by positivity
      have h5 : l * (‖π x - c‖ / R) ^ 2 = l / R ^ 2 * (π x - c) ^ 2 := by
        rw [div_pow, Real.norm_eq_abs, sq_abs]; ring
      calc ‖π x - c‖ * ‖fderiv ℝ (cutoff R) x (w x)‖ ≤ ‖π x - c‖ * (C₀ / R * ‖w x‖) := by gcongr
        _ = C₀ * (‖π x - c‖ / R * ‖w x‖) := by ring
        _ ≤ C₀ * (l / R ^ 2 * (π x - c) ^ 2 + l⁻¹ * ‖w x‖ ^ 2) := by
            gcongr; rw [← h5]; linarith
    · rw [indicator_of_notMem hx, fderiv_cutoff_eq_zero hR hx]; simp
  have hmain := norm_integral_le_of_norm_le (hgi.integrable_indicator (measurableSet_annulus R))
    (Filter.Eventually.of_forall hbound)
  rw [Real.norm_eq_abs, integral_indicator (measurableSet_annulus R), integral_const_mul,
    integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
    integral_const_mul] at hmain
  refine hmain.trans ?_
  have h6 : ∫ x in annulus R, (π x - c) ^ 2 ≤ 16 * (2 * R) ^ 2 * ∫ x, ‖fderiv ℝ π x‖ ^ 2 :=
    (setIntegral_mono_set (hi _ hc1) (Filter.Eventually.of_forall fun x => sq_nonneg _)
      hann.eventuallyLE).trans hc
  have h7 : l / R ^ 2 * ∫ x in annulus R, (π x - c) ^ 2 ≤
      64 * l * ∫ x, ‖fderiv ℝ π x‖ ^ 2 := by
    calc _ ≤ l / R ^ 2 * (16 * (2 * R) ^ 2 * ∫ x, ‖fderiv ℝ π x‖ ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  gcongr

/-- Energy carried through the annulus by a bounded velocity is `O(1/R)`. -/
theorem convective_flux_le {e : Plane → ℝ} (he : Integrable e) (he0 : ∀ x, 0 ≤ e x)
    {u : Plane → Plane} {U : ℝ} (hU : ∀ x, ‖u x‖ ≤ U) (hC₀ : 0 < C₀)
    (hcut : ∀ R : ℝ, 0 < R → ∀ x, ‖fderiv ℝ (cutoff R) x‖ ≤ C₀ / R) (hR : 0 < R) :
    |∫ x, e x * fderiv ℝ (cutoff R) x (u x)| ≤ C₀ * U / R * ∫ x, e x := by
  have hb : ∀ x, ‖e x * fderiv ℝ (cutoff R) x (u x)‖ ≤ C₀ * U / R * e x := by
    intro x
    have h1 : ‖fderiv ℝ (cutoff R) x (u x)‖ ≤ C₀ / R * U :=
      ((fderiv ℝ (cutoff R) x).le_opNorm (u x)).trans
        (mul_le_mul (hcut R hR x) (hU x) (norm_nonneg _) (by positivity))
    rw [norm_mul, Real.norm_of_nonneg (he0 x)]
    calc e x * ‖fderiv ℝ (cutoff R) x (u x)‖ ≤ e x * (C₀ / R * U) :=
          mul_le_mul_of_nonneg_left h1 (he0 x)
      _ = _ := by ring
  have h := norm_integral_le_of_norm_le (he.const_mul (C₀ * U / R))
    (Filter.Eventually.of_forall hb)
  rwa [integral_const_mul, Real.norm_eq_abs] at h

end TruthMines.BoussinesqPlaneBlowup
