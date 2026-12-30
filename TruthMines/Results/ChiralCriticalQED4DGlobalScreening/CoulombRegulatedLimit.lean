/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombRegulatorTransport
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HarmonicRegulatorDominatedLimit
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.NormalizedBoxMass

/-!
# Remove the actual common harmonic Gaussian regulator

The physical regulated Maxwell weight is first split by the native
linear equivalence. Normalize by its strictly positive common
Gaussian mass, dilate the harmonic Gaussian to angular coordinates,
and pass to the compact angle average by the finite Fourier
dominated convergence theorem.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory Filter
open scoped ENNReal NNReal Topology
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem residualRegulatedMeasure_finite (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) (e₀ : ℝ)
    (he : 0<e₀) (n : ℕ) :
    IsFiniteMeasure (residualRegulatedMeasure α M hL hM c e₀ n) := by
  let μ := residualMaxwellMeasure α M hL hM c e₀
  have : IsFiniteMeasure μ := residualMaxwellMeasure_finite α M hL hM b c e₀ he
  refine ⟨?_⟩
  change μ.withDensity _ Set.univ<∞
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _z : CoulombResidualSpace α M hL hM, 1 ∂μ := by
      apply lintegral_mono
      intro z
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rawResidualSquare_nonneg α M hL hM z)) (by positivity)))
    _ < ∞ := by simp

/-- The exact normalized integral in the original unrestricted
transverse real mean coordinates converges to the actual compact
angular average in the same physical residual Maxwell measure. -/
theorem fullRawRegulatedMaxwell_tendsto (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    ∃ k : NNReal, 0<k ∧ ∀ (e₀ : ℝ), 0<e₀ →
      ∀ (f : CoulombResidualSpace α M hL hM → (TransverseDirection α→ℝ)→ℂ),
        Continuous (Function.uncurry f) →
        (∀ z, f z ∈ harmonicPolynomialSpace) →
        ∀ (C : ℝ), 0≤C → (∀ z θ, ‖f z θ‖≤C) →
        Tendsto (fun n : ℕ ↦
          (((k : ℝ)*commonHarmonicMass (L := L) α n : ℝ):ℂ)⁻¹ *
            ∫ d, f ((halfProductSplit α M hL hM d).2)
              (fun i ↦ e₀*(halfProductSplit α M hL hM d).1 i)
              ∂fullRawRegulatedMaxwellMeasure α M hL hM b c (((n+1:ℕ):ℝ)⁻¹) e₀)
          atTop (𝓝 (∫ z, ∫ θ, f z θ ∂fullAngleProduct (TransverseDirection α)
            ∂residualMaxwellMeasure α M hL hM c e₀)) := by
  obtain ⟨k,hk,hmap⟩ := fullRawRegulatedMaxwellMeasure_transport α M hL hM b c
  refine ⟨k,hk,?_⟩
  intro e₀ he f hf hpoly C hC0 hC
  let a := commonHarmonicQuadraticCoefficient (L := L) α
  let a' := fun i ↦ a i/e₀^2
  have ha := commonHarmonicQuadraticCoefficient_pos (L := L) α
  have ha' (i : TransverseDirection α) : 0<a' i := div_pos (ha i) (sq_pos_of_pos he)
  let μ := residualMaxwellMeasure α M hL hM c e₀
  have : IsFiniteMeasure μ := residualMaxwellMeasure_finite α M hL hM b c e₀ he
  let S := (halfProductSplitContinuousEquiv α M hL hM).toHomeomorph.toMeasurableEquiv
  have heq (n : ℕ) :
      (((k : ℝ)*commonHarmonicMass (L := L) α n : ℝ):ℂ)⁻¹ *
        (∫ d, f ((halfProductSplit α M hL hM d).2)
          (fun i ↦ e₀*(halfProductSplit α M hL hM d).1 i)
          ∂fullRawRegulatedMaxwellMeasure α M hL hM b c (((n+1:ℕ):ℝ)⁻¹) e₀) =
        ∫ z, (Real.exp (-rawResidualSquare α M hL hM z/((n+1:ℕ):ℝ)):ℂ)*
          (∫ θ, f z θ ∂spreadingModeMeasure a' n) ∂μ := by
    let ν := fullRawRegulatedMaxwellMeasure α M hL hM b c (((n+1:ℕ):ℝ)⁻¹) e₀
    let ρ := spreadingModeMeasure a n
    let R := residualRegulatedMeasure α M hL hM c e₀ n
    let G (z : CoulombSplitSpace α M hL hM) := f z.2 (fun i ↦ e₀*z.1 i)
    have : IsProbabilityMeasure ρ := spreadingModeMeasure_isProbability a ha n
    have : IsFiniteMeasure R := residualRegulatedMeasure_finite α M hL hM b c e₀ he n
    have hG : Continuous G := hf.comp (continuous_snd.prodMk (continuous_pi fun i ↦
      continuous_const.mul ((continuous_apply i).comp continuous_fst)))
    have hGi : Integrable G (ρ.prod R) :=
      Integrable.of_bound hG.aestronglyMeasurable C (Filter.Eventually.of_forall fun z ↦ hC _ _)
    change _ * (∫ d, G (S d) ∂ν)=_
    rw [← integral_map_equiv S G]
    change _ * (∫ w, G w ∂Measure.map (halfProductSplit α M hL hM) ν)=_
    rw [hmap e₀ n,integral_smul_measure,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (commonHarmonicMass_pos (L := L) α n).le,Complex.real_smul]
    have hz : (((k:ℝ)*commonHarmonicMass (L := L) α n : ℝ):ℂ)≠0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (NNReal.coe_ne_zero.mpr hk.ne') (commonHarmonicMass_pos α n).ne')
    simp only [ENNReal.coe_toReal]
    rw [← mul_assoc,inv_mul_cancel₀ hz,one_mul]
    change (∫ w, G w ∂ρ.prod R)=_
    rw [integral_prod_symm G hGi]
    have hin (z : CoulombResidualSpace α M hL hM) :
        (∫ x, G (x,z) ∂ρ)=∫ θ, f z θ ∂spreadingModeMeasure a' n := by
      change (∫ x, f z (fun i ↦ e₀*x i) ∂ρ)=_
      have hmap := spreadingModeMeasure_dilate a ha e₀ he n
      change Measure.map (fun x i ↦ e₀*x i) ρ = spreadingModeMeasure a' n at hmap
      rw [← hmap,integral_map]
      · exact (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).measurable.aemeasurable
      · exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    simp_rw [hin]
    unfold R residualRegulatedMeasure
    have hg : Measurable (fun z : CoulombResidualSpace α M hL hM ↦
          ENNReal.ofReal (Real.exp (-rawResidualSquare α M hL hM z/((n+1:ℕ):ℝ)))) :=
      (Real.continuous_exp.comp ((continuous_rawResidualSquare α M hL hM).neg.div_const _)).measurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hg
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z ↦ by
      change (ENNReal.ofReal (Real.exp (-rawResidualSquare α M hL hM z/((n+1:ℕ):ℝ)))).toReal •
        (∫ θ,f z θ ∂spreadingModeMeasure a' n) = _
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),Complex.real_smul]
  simp_rw [heq]
  exact harmonicRegulator_dominated_limit μ a' ha' (rawResidualSquare α M hL hM)
    (continuous_rawResidualSquare α M hL hM) (rawResidualSquare_nonneg α M hL hM)
    f hf hpoly C hC0 hC

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
