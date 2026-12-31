/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombHalfMeasures
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.SiteDivergenceGaussian

/-!
# The actual restricted Coulomb Maxwell mass is finite and positive

This is a consequence of the genuine finite free Maxwell integral
and the exact independent divergence Gaussian. It legitimizes the
bounded residual test integrals in the regulator limit.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem freeMaxwell_lintegral_pos_finite (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) :
    0<(∫⁻ A in zeroModeDomain L e₀, ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ A)) ∧
      (∫⁻ A in zeroModeDomain L e₀, ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ A))<∞ := by
  obtain ⟨a,b,ha,hQ⟩ := meanZeroMaxwell_positive_modes (L := L) ξ hξ
  obtain ⟨C,hC,hCf,hformula⟩ := freeMaxwell_lintegral_modes e₀ ξ he a ha b hQ
  have (i : MeanZeroModeIndex L) : IsProbabilityMeasure (normalModeMeasure (a i)) :=
    positiveMode_isProbability _ (ha i)
  have h := hformula (fun _ ↦ 1) (fun _ ↦ 1) measurable_const (fun _ ↦ rfl)
  simp only [mul_one,lintegral_const,measure_univ] at h
  rw [h]
  exact ⟨hC,hCf⟩

theorem coulombMaxwell_lintegral_pos_finite (α : Fin 4) (M : ℕ) (e₀ ξ : ℝ)
    (he : 0<e₀) (hξ : 0<ξ) (μB : Measure (twoCutCoulomb (L := L) α M))
    [Measure.IsAddHaarMeasure μB] :
    0<(∫⁻ B in coulombDomain α M e₀, ENNReal.ofReal (Real.exp (-maxwellAction B.val)) ∂μB) ∧
      (∫⁻ B in coulombDomain α M e₀, ENNReal.ofReal (Real.exp (-maxwellAction B.val)) ∂μB)<∞ := by
  obtain ⟨c,hc,hformula⟩ := coulombDivergence_lintegral α M e₀ μB (divergenceHaar L)
  have h := hformula ξ (fun _ ↦ 1) (fun _ ↦ 1) measurable_const (fun _ ↦ rfl)
  simp only [mul_one] at h
  let A := ∫⁻ B in coulombDomain α M e₀, ENNReal.ofReal (Real.exp (-maxwellAction B.val)) ∂μB
  let D := ∫⁻ w, ENNReal.ofReal (divergenceWeight ξ w) ∂divergenceHaar L
  have hD : 0<D ∧ D<∞ := divergenceGaussianMass_pos_finite (L := L) ξ hξ
  have hF := freeMaxwell_lintegral_pos_finite (L := L) e₀ ξ he hξ
  rw [h] at hF
  change 0 < (c : ℝ≥0∞)*A*D ∧ (c : ℝ≥0∞)*A*D<∞ at hF
  change 0<A ∧ A<∞
  constructor
  · by_contra! hA
    have hz : A=0 := nonpos_iff_eq_zero.mp hA
    simp [hz] at hF
  · by_contra! hA
    have ht : A=∞ := top_le_iff.mp hA
    have hc' : (c : ℝ≥0∞)≠0 := by exact_mod_cast hc.ne'
    rw [ht,ENNReal.mul_top hc',ENNReal.top_mul hD.1.ne'] at hF
    exact (lt_irrefl _) hF.2

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
