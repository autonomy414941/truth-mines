module

public import TruthMines.Results.WilsonElectricTail.Basic

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

open CompactGraph CompactHarmonic

/-- Taking the trace after a right translation of a central Fourier multiplier. -/
private theorem translated_trace (a : IrrepClass G) (f : C(G, ℂ)) (u : G) {z : ℂ}
    (hz : fourierIrrepBlock dg f a = z • 1) :
    (∫ g, f g * (euclideanIrrep a).character (g*u) ∂dg) =
      z * (euclideanIrrep a).character u := by
  let V := IrrepCarrier a
  let R := irrepActionCLM a u
  let T := (LinearMap.trace ℂ V) ∘ₗ
    (LinearMap.toContinuousLinearMap : _ ≃ₗ[ℂ] (V →L[ℂ] V)).symm.toLinearMap
  let L := T.toContinuousLinearMap.comp ((ContinuousLinearMap.compL ℂ V V V).flip R)
  have hi : Integrable (fun g => f g • irrepActionCLM a g) dg :=
    cInt (f.continuous.smul (continuous_irrepActionCLM a))
  calc
    _ = ∫ g, L (f g • irrepActionCLM a g) ∂dg := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun g => ?_
      dsimp only
      rw [map_smul]
      change f g * LinearMap.trace ℂ V (euclideanIrrep a (g*u)) =
        f g * LinearMap.trace ℂ V (euclideanIrrep a g * euclideanIrrep a u)
      rw [map_mul]
    _ = L (fourierIrrepBlock dg f a) := L.integral_comp_comm hi
    _ = _ := by
      rw [hz, map_smul]
      change z * T ((1 : V →L[ℂ] V) * R) = _
      rw [one_mul]
      rfl

/-- Haar convolution by a central real weight on a translated spin character. -/
theorem central_spin (f : G → ℝ) (hf : Continuous f)
    (hc : ∀ g x, f (g*x) = f (x*g)) (n : ℕ) (u : G) :
    (∫ g, f g * χ n (g*u) ∂dg) =
      ((∫ g, f g * χ n g ∂dg) / ((n : ℝ)+1)) * χ n u := by
  let F : C(G, ℂ) := ⟨fun g => (f g : ℂ), Complex.continuous_ofReal.comp hf⟩
  have hF : IsCentral F := by
    intro s
    apply ContinuousMap.ext
    intro g
    change (f (s*g*s⁻¹) : ℂ) = (f g : ℂ)
    rw [hc (s*g), ← mul_assoc, inv_mul_cancel, one_mul]
  let a := spinDualEquiv n
  obtain ⟨z,hz⟩ := fourierIrrepBlock_scalar_of_central dg hF a
  have ev (v : G) : ((∫ g, f g * χ n (g*v) ∂dg : ℝ) : ℂ) = z * (χ n v : ℂ) := by
    have h := translated_trace a F v hz
    simp_rw [euclideanIrrep_character, a, spinDualEquiv_character] at h
    rw [← integral_complex_ofReal]
    simp_rw [Complex.ofReal_mul]
    exact h
  have he := ev 1
  simp only [mul_one, χ_id] at he
  apply Complex.ofReal_injective
  rw [ev, Complex.ofReal_mul, Complex.ofReal_div, he]
  have hn : (((n : ℝ)+1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [mul_div_cancel_right₀ _ hn]

theorem spin_gram (n : ℕ) (x y : G) :
    (∫ z, χ n (x*z⁻¹) * χ n (y*z⁻¹) ∂dg) =
      χ n (x*y⁻¹) / ((n : ℝ)+1) := by
  rw [← integral_mul_right_eq_self _ x]
  simp_rw [χ_symm n x, χ_symm n y, mul_inv_cancel_right, mul_assoc]
  rw [central_spin _ (cχ n) (χ_swap n), integral_spinCharacter_mul]
  simp [div_eq_mul_inv, χ, mul_comm]

end TruthMines.Results.WilsonElectricTail
