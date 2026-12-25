module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.UnitaryDual
public import TruthMines.Core.MeasureTheory.GaugeTheory.SurfaceHolonomy

/-!
# The SU(2) Wilson surface amplitude

A single Wilson face with orientable handles and fixed boundary holonomy.
The coefficients are the native Wilson ratios, not heat-kernel Casimir
multipliers. There is no assertion about a four-dimensional continuum limit.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

open _root_.MeasureTheory CompactGraph CompactHarmonic SurfaceHolonomy

private theorem spin_inv_real (m : ℕ) (g : SUN 2) : spinCharacter m g⁻¹ = spinCharacter m g := by
  unfold spinCharacter halfTrace
  rw [re_trace_sun_inv]

private theorem spin_char_eq (m : ℕ) (g : SUN 2) :
    normalizedCharacter (spinDualEquiv m) g =
      (((m+1 : ℕ) : ℂ)⁻¹) * (spinCharacter m g : ℂ) := by
  rw [normalizedCharacter_apply, spinDualEquiv_dimension, spinDualEquiv_character, spin_inv_real]

private theorem integrate_spin (m n : ℕ) (b : SUN 2) :
    (∫ w : SUN 2, spinCharacter m (w*b) ∂law (sunHaar 2) n) =
      (((((m+1 : ℕ) : ℝ)⁻¹)^2)^n) * spinCharacter m b := by
  have h := frobenius_surface_character (sunHaar 2) (spinDualEquiv m) n b
  simp_rw [spin_char_eq, spinDualEquiv_dimension] at h
  rw [integral_const_mul, integral_complex_ofReal] at h
  have hn : ((m+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  have e : ((∫ w, spinCharacter m (w*b) ∂law (sunHaar 2) n : ℝ) : ℂ) =
      (((((m+1 : ℕ) : ℂ)⁻¹)^2)^n) * (spinCharacter m b : ℂ) := by
    apply mul_left_cancel₀ (inv_ne_zero hn)
    simpa only [mul_left_comm] using h
  apply Complex.ofReal_injective
  push_cast at e ⊢
  exact e

private def testLaw (n : ℕ) (b : SUN 2) : C(SUN 2, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ w, f (w*b) ∂law (sunHaar 2) n
      map_add' := by
        intro f h
        apply integral_add
        · exact (f.continuous.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · exact (h.continuous.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      map_smul' := by intro c f; exact integral_smul c _ }
    1 (by
      intro f
      change ‖∫ w, f (w*b) ∂law (sunHaar 2) n‖ ≤ 1 * ‖f‖
      simpa using norm_integral_le_of_norm_le_const (μ := law (sunHaar 2) n) (C := ‖f‖)
        (Filter.Eventually.of_forall (fun w : SUN 2 => f.norm_coe_le_norm (w*b))))

/-- The normalized one-face Wilson amplitude, evaluated on the unreduced
Haar product of the actual SU(2) handle variables. Valid even at genus zero
and for an arbitrary (not necessarily central) fixed boundary holonomy. -/
theorem wilson_surface_hasSum {β : ℝ} (hβ : 0 < β) (n : ℕ) (b : SUN 2) :
    HasSum (fun m : ℕ => (((m+1 : ℕ) : ℝ) *
      (modifiedBesselI (m+1) β / modifiedBesselI 1 β)) *
      ((((((m+1 : ℕ) : ℝ)⁻¹)^2)^n) * spinCharacter m b))
      (∫ h : Fin n → SUN 2 × SUN 2,
        wilsonPlaquetteKernel β (word n h * b) / wilsonCharacterCoeff 0 β
        ∂Measure.pi (fun _ : Fin n => (sunHaar 2).prod (sunHaar 2))) := by
  have hw := word_measurePreserving (sunHaar 2) n
  have hc : Continuous (fun w : SUN 2 => wilsonNormalizedKernelContinuous β (w*b)) :=
    (wilsonNormalizedKernelContinuous β).continuous.comp (continuous_id.mul continuous_const)
  have h := (testLaw n b).hasSum (hasSum_wilsonNormalizedCharacterExpansion_uniform hβ.le)
  have he : (∫ w, wilsonNormalizedKernelContinuous β (w*b) ∂law (sunHaar 2) n) =
      ∫ h : Fin n → SUN 2 × SUN 2,
        wilsonNormalizedKernelContinuous β (word n h*b)
        ∂Measure.pi (fun _ : Fin n => (sunHaar 2).prod (sunHaar 2)) := by
    rw [← hw.map_eq, integral_map hw.measurable.aemeasurable hc.aestronglyMeasurable]
  change HasSum _ (∫ w, wilsonNormalizedKernelContinuous β (w*b) ∂law (sunHaar 2) n) at h
  rw [he] at h
  convert h using 1
  · funext m
    change _ = ∫ w, (((m+1 : ℕ) : ℝ) * wilsonNormalizedCoeff m β) *
      spinCharacter m (w*b) ∂law (sunHaar 2) n
    rw [integral_const_mul, integrate_spin, wilsonNormalizedCoeff_eq_besselRatio m hβ]
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => div_eq_inv_mul _ _

end TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
