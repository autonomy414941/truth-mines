module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinCap
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCornerHaar
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure

/-!
# Removing and restoring one face in the Wilson probability

The functional keeps the normalizing partition function of the original
law. The multiplier left after restoration is positive and explicit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

open _root_.MeasureTheory SU2WilsonBessel WilsonCorner

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

def erase (b : ℝ) (p : Plaquette4D L) : C(GaugeConfig 2 L, ℝ) :=
  ⟨fun U => Real.exp (-(b * u p U)),
    Real.continuous_exp.comp (continuous_const.mul (continuous_u p)).neg⟩

variable (b : ℝ) (p : Plaquette4D L)

theorem erase_integrable (f : Functions) : Integrable (fun U =>
    erase b p U * f (plaquetteHolonomy U p)) (wilsonMeasure 2 L b) :=
  ((erase b p).continuous.mul
    (f.continuous.comp (continuous_plaquetteHolonomy p))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

def deleted : Probe :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ U, erase b p U * f (plaquetteHolonomy U p) ∂wilsonMeasure 2 L b
      map_add' := by
        intro f h
        simp only [ContinuousMap.add_apply,mul_add]
        exact integral_add (erase_integrable _ _ f) (erase_integrable _ _ h)
      map_smul' := by
        intro r f
        simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
        simp_rw [mul_left_comm _ r]
        exact integral_const_mul _ _ }
    ‖erase b p‖ (by
      intro f
      have hv (U : GaugeConfig 2 L) :
          ‖erase b p U * f (plaquetteHolonomy U p)‖ ≤ ‖erase b p‖ * ‖f‖ := by
        rw [norm_mul]
        exact mul_le_mul ((erase b p).norm_coe_le_norm U)
          (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
      simpa using norm_integral_le_of_norm_le_const (μ := wilsonMeasure 2 L b)
        (Filter.Eventually.of_forall hv))

theorem deleted_apply (f : Functions) :
    deleted b p f = ∫ U, erase b p U * f (plaquetteHolonomy U p) ∂wilsonMeasure 2 L b := rfl

theorem deleted_pos : Positive (deleted b p) := by
  intro f hf
  rw [deleted_apply]
  exact integral_nonneg fun U => mul_nonneg (Real.exp_pos _).le (hf _)

theorem deleted_exp (j : ℕ) :
    deleted b p (character j) = wilsonExpectation 2 L b fun U =>
      Real.exp (-(b * u p U)) * spinCharacter j (plaquetteHolonomy U p) := by
  rw [deleted_apply,integral_wilsonMeasure]
  rfl

theorem face_mean (c : ℝ) :
    restore (deleted b p) b c =
      (Real.exp (-b) / wilsonCharacterCoeff 0 b) * (wilsonExpectation 2 L b (u p) - c) := by
  have he (U : GaugeConfig 2 L) :
      erase b p U * (shift c * wilsonNormalizedKernelContinuous b) (plaquetteHolonomy U p) =
      (Real.exp (-b) / wilsonCharacterCoeff 0 b) * (u p U - c) := by
    change Real.exp (-(b*u p U)) * ((u p U-c) *
      ((wilsonCharacterCoeff 0 b)⁻¹ * Real.exp (-b * (1-u p U)))) = _
    have h : Real.exp (-(b*u p U)) * Real.exp (-b * (1-u p U)) = Real.exp (-b) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← h]
    ring
  have hi : Integrable (u p) (wilsonMeasure 2 L b) :=
    (continuous_u p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [restore,deleted_apply]
  simp_rw [he]
  rw [integral_const_mul,integral_sub hi (integrable_const _),integral_wilsonMeasure]
  simp

theorem upper_mean {b c : ℝ} (hb : 0 < b) (hc : |c| ≤ 1) {k : ℕ}
    (hn : 2*b ≤ ((k+2+1 : ℕ) : ℝ)) (hs : score b c k ≤ 0)
    (hm : ∀ j, |deleted b p (character j)| ≤ momentCap b j * deleted b p (character 0)) :
    wilsonExpectation 2 L b (u p) ≤ c := by
  have h := restored_upper (deleted_pos b p) hb.le hc hn hs hm
  rw [face_mean] at h
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h
    (div_pos (Real.exp_pos _) (wilsonCharacterCoeff_pos 0 hb)))

theorem lower_mean {b : ℝ} (hb : 0 < b) (hq : normalizedRatio 1 b ≤ 1/2)
    (hc : b * normalizedRatio 1 b ≤ 2) (hp : ∀ j, 0 ≤ deleted b p (character j)) :
    normalizedRatio 1 b ≤ wilsonExpectation 2 L b (u p) := by
  have h := restored_lower _ hp hb.le hq hc
  rw [face_mean] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h
    (div_pos (Real.exp_pos _) (wilsonCharacterCoeff_pos 0 hb)))

end TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin
