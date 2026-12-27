module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.UnitaryDual
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2DirectionalPin

/-!
# Exact action of a Wilson link on an arbitrary translated spin

The central coefficient is the native ratio on the entire nonnegative
axis, including zero staple. We also allow the fixed field to have an
arbitrary pole.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

open _root_.MeasureTheory SU2WilsonBessel CompactGraph CompactHarmonic
open DirectionalPin
open scoped Matrix

theorem half_comm (x y : SUN 2) : halfTrace (x*y) = halfTrace (y*x) := by
  change (x.1*y.1).trace.re / 2 = (y.1*x.1).trace.re / 2
  rw [Matrix.trace_mul_comm]

theorem spin_comm (j : ℕ) (x y : SUN 2) : spinCharacter j (x*y) = spinCharacter j (y*x) := by
  simp only [spinCharacter,half_comm x y]

theorem spin_inv (j : ℕ) (x : SUN 2) : spinCharacter j x⁻¹ = spinCharacter j x := by
  rw [spinCharacter, spinCharacter, halfTrace, halfTrace, re_trace_sun_inv]

theorem spin_cont (j : ℕ) : Continuous (spinCharacter j) :=
  (Polynomial.Chebyshev.U ℝ (j : ℤ)).continuous.comp continuous_halfTrace

theorem kernel_cont (b : ℝ) : Continuous (wilsonPlaquetteKernel b) := by
  unfold wilsonPlaquetteKernel
  have := continuous_halfTrace
  fun_prop

private def kernel (b : ℝ) : C(SUN 2, ℂ) :=
  ⟨fun g => (wilsonPlaquetteKernel b g : ℂ), Complex.continuous_ofReal.comp (kernel_cont b)⟩

private theorem central (b : ℝ) : IsCentral (kernel b) := by
  intro s
  ext g
  change (wilsonPlaquetteKernel b (s*g*s⁻¹) : ℂ) = (wilsonPlaquetteKernel b g : ℂ)
  rw [wilsonPlaquetteKernel, wilsonPlaquetteKernel, half_comm, ← mul_assoc, inv_mul_cancel, one_mul]

private theorem action_mul (a : IrrepClass (SUN 2)) (g s : SUN 2) :
    irrepActionCLM a (g*s) = irrepActionCLM a g * irrepActionCLM a s := by
  apply ContinuousLinearMap.ext
  intro v
  change euclideanIrrep a (g*s) v = euclideanIrrep a g (euclideanIrrep a s v)
  rw [map_mul]
  rfl

private theorem translated_trace (f : C(SUN 2, ℂ)) (a : IrrepClass (SUN 2)) (z : ℂ)
    (hz : fourierIrrepBlock (sunHaar 2) f a = z • 1) (s : SUN 2) :
    (∫ g, f g * (euclideanIrrep a).character (g*s) ∂sunHaar 2) =
      z * (euclideanIrrep a).character s := by
  let V := IrrepCarrier a
  let L₀ := (LinearMap.trace ℂ V) ∘ₗ
    (LinearMap.toContinuousLinearMap : _ ≃ₗ[ℂ] (V →L[ℂ] V)).symm.toLinearMap
  let R : (V →L[ℂ] V) →ₗ[ℂ] (V →L[ℂ] V) :=
    { toFun := fun B => B * irrepActionCLM a s
      map_add' := fun _ _ => add_mul _ _ _
      map_smul' := fun _ _ => rfl }
  let L := (L₀.comp R).toContinuousLinearMap
  have hi : Integrable (fun g => f g • irrepActionCLM a g) (sunHaar 2) :=
    (f.continuous.smul (continuous_irrepActionCLM a)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ g, L (f g • irrepActionCLM a g) ∂sunHaar 2 := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun g => ?_
      dsimp only
      rw [map_smul]
      change f g * LinearMap.trace ℂ V (irrepActionCLM a (g*s)).toLinearMap = _
      rw [action_mul]
      rfl
    _ = L (fourierIrrepBlock (sunHaar 2) f a) := L.integral_comp_comm hi
    _ = _ := by
      rw [hz,map_smul]
      change z * LinearMap.trace ℂ V
        ((1 : V →L[ℂ] V) * irrepActionCLM a s).toLinearMap = _
      rw [one_mul]
      rfl

theorem spin_translate {b : ℝ} (hb : 0 ≤ b) (j : ℕ) (s : SUN 2) :
    (∫ g, wilsonPlaquetteKernel b g * spinCharacter j (g*s) ∂sunHaar 2) =
      (linkMass b * normalizedRatio j b) * spinCharacter j s := by
  let a := spinDualEquiv j
  obtain ⟨z,hz⟩ := fourierIrrepBlock_scalar_of_central (sunHaar 2) (central b) a
  have h := bochnerWeightedTrace_of_scalar (sunHaar 2) (kernel b) a z hz
  rw [bochnerWeightedTrace_eq_integral] at h
  simp only [a,euclideanIrrep_character,spinDualEquiv_character,spinDualEquiv_dimension] at h
  have hs := translated_trace (kernel b) a z hz s
  simp only [a,euclideanIrrep_character,spinDualEquiv_character] at hs
  have hk (g : SUN 2) : kernel b g = (wilsonPlaquetteKernel b g : ℂ) := rfl
  simp_rw [hk,← Complex.ofReal_mul,integral_complex_ofReal] at h hs
  have hd : ((j+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hmass := (linkMass_pos hb).ne'
  have hv : linkMass b * normalizedRatio j b = wilsonCharacterCoeff j b / ((j+1 : ℕ) : ℝ) := by
    rw [← wilsonNormalizedCoeff_eq_normalizedRatio _ hb, wilsonNormalizedCoeff, ← linkMass]
    field_simp
  have hz' : z = ((wilsonCharacterCoeff j b / ((j+1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    change _ * (wilsonCharacterCoeff j b : ℂ) = _ at h
    rw [Complex.ofReal_div, Complex.ofReal_natCast]
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    rw [← h]
    field_simp
  rw [hv]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, hs, hz']

theorem spin_pole {b : ℝ} (hb : 0 ≤ b) (j : ℕ) (p s : SUN 2) :
    (∫ g, wilsonPlaquetteKernel b (g*p⁻¹) * spinCharacter j (g*s) ∂sunHaar 2) =
      (linkMass b * normalizedRatio j b) * spinCharacter j (p*s) := by
  rw [← integral_mul_right_eq_self (f := fun g =>
      wilsonPlaquetteKernel b (g*p⁻¹) * spinCharacter j (g*s)) p]
  simp_rw [mul_inv_cancel_right, mul_assoc _ p s]
  exact spin_translate hb j _

end TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin
