/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.Statement
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# The actual finite-volume probability law and its infinite-lattice image

Mathlib's finite-measure normalization, applied to the nonnegative
Boltzmann density on the original noncompact zero-mode domain,
gives a genuine probability measure. Its pushforward along the
actual periodic plaquette map realizes the frozen integral ratios.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Filter
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

section Density

variable {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]

/-- The finite measure with the original nonnegative real density. -/
def boltzmannFiniteMeasure (μ : Measure Ω) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hi : Integrable w μ) : FiniteMeasure Ω :=
  ⟨μ.withDensity (fun x ↦ ENNReal.ofReal (w x)), ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hw)).mp hi.2⟩⟩

theorem boltzmannFiniteMeasure_mass (μ : Measure Ω) (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ) :
    ((boltzmannFiniteMeasure μ w hw hi : FiniteMeasure Ω) : Measure Ω).real Set.univ =
      ∫ x, w x ∂μ := by
  rw [Measure.real,integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hw) hi.1]
  change (μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) Set.univ).toReal = _
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]

/-- The genuine probability law is Mathlib's normalization of that
finite measure, with no change of the density or domain. -/
def boltzmannProbabilityMeasure (μ : Measure Ω) (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ) : ProbabilityMeasure Ω :=
  (boltzmannFiniteMeasure μ w hw hi).normalize

theorem integral_boltzmannProbabilityMeasure (μ : Measure Ω) (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hm : Measurable w) (hi : Integrable w μ)
    (hZ : 0 < ∫ x, w x ∂μ) (f : Ω → ℝ) :
    (∫ x, f x ∂(boltzmannProbabilityMeasure μ w hw hi : Measure Ω)) =
      (∫ x, w x * f x ∂μ) / (∫ x, w x ∂μ) := by
  let ν := boltzmannFiniteMeasure μ w hw hi
  have hn : ν ≠ 0 := by
    intro he
    have h := boltzmannFiniteMeasure_mass μ w hw hi
    change (ν : Measure Ω).real Set.univ = _ at h
    rw [he] at h
    have hzero : (∫ x, w x ∂μ) = 0 := by simpa using h.symm
    exact hZ.ne' hzero
  change (∫ x, f x ∂(ν.normalize : Measure Ω)) = _
  rw [← ν.average_eq_integral_normalize hn,average_eq]
  have hMass := boltzmannFiniteMeasure_mass μ w hw hi
  change (ν : Measure Ω).real Set.univ = _ at hMass
  rw [hMass]
  change (∫ x, w x ∂μ)⁻¹ * (∫ x, f x ∂μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw _),smul_eq_mul,div_eq_mul_inv]
  ring

end Density

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The frozen periodic embedding into the full, unbounded plaquette
configuration space is continuous in the product topology. -/
theorem continuous_torusPlaquetteConfigZ4 :
    Continuous (torusPlaquetteConfigZ4 (L := L)) := by
  apply continuous_pi
  intro x
  apply continuous_pi
  intro μ
  apply continuous_pi
  intro ν
  unfold torusPlaquetteConfigZ4 fieldStrength fwdDiff
  fun_prop

/-- The image of a finite-volume Boltzmann measure under the actual
periodic field-strength map. -/
def boltzmannPlaquetteLaw (e₀ : ℝ) (w : NoncompactGaugeConfig L → ℝ)
    (hw : ∀ A, 0 ≤ w A) (hi : IntegrableOn w (zeroModeDomain L e₀)) :
    ProbabilityMeasure PlaquetteConfigZ4 :=
  (boltzmannProbabilityMeasure (volume.restrict (zeroModeDomain L e₀)) w hw hi).map
    torusPlaquetteConfigZ4

theorem integral_boltzmannPlaquetteLaw (e₀ : ℝ) (w : NoncompactGaugeConfig L → ℝ)
    (hw : ∀ A, 0 ≤ w A) (hm : Measurable w) (hi : IntegrableOn w (zeroModeDomain L e₀))
    (hZ : 0 < ∫ A in zeroModeDomain L e₀, w A) (f : PlaquetteConfigZ4 → ℝ)
    (hf : Continuous f) :
    (∫ F, f F ∂(boltzmannPlaquetteLaw e₀ w hw hi : Measure PlaquetteConfigZ4)) =
      (∫ A in zeroModeDomain L e₀, w A * f (torusPlaquetteConfigZ4 A)) /
        (∫ A in zeroModeDomain L e₀, w A) := by
  rw [boltzmannPlaquetteLaw,ProbabilityMeasure.toMeasure_map,
    integral_map continuous_torusPlaquetteConfigZ4.measurable.aemeasurable
      hf.aestronglyMeasurable]
  exact integral_boltzmannProbabilityMeasure (volume.restrict (zeroModeDomain L e₀))
    w hw hm hi hZ _

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
