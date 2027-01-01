/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombRegulatorTransport
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FermionLinkRepresentation

/-!
# Factor the original complex gauge-invariant integral

The divergence Gaussian is a genuine independent positive finite
measure. The exact Coulomb change of variables factors an arbitrary
bounded continuous gauge-invariant complex observable, preserving
the common positive normalization for all reflected and shifted
fermion weights.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

def originalMaxwellMeasure (e₀ ξ : ℝ) : Measure (NoncompactGaugeConfig L) :=
  (volume.restrict (zeroModeDomain L e₀)).withDensity
    fun A ↦ ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ A)

def divergenceGaussianMeasure (ξ : ℝ) : Measure (SiteZeroMean L) :=
  (divergenceHaar L).withDensity fun w ↦ ENNReal.ofReal (divergenceWeight ξ w)

theorem divergenceGaussianMeasure_mass (ξ : ℝ) (hξ : 0<ξ) :
    0<divergenceGaussianMeasure (L := L) ξ Set.univ ∧
      divergenceGaussianMeasure (L := L) ξ Set.univ<∞ := by
  unfold divergenceGaussianMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact divergenceGaussianMass_pos_finite ξ hξ

theorem coulombMaxwellMeasure_finite (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) (e₀ : ℝ) (he : 0<e₀) :
    IsFiniteMeasure (coulombMaxwellMeasure α M hL hM b c e₀) := by
  refine ⟨?_⟩
  unfold coulombMaxwellMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (coulombMaxwell_lintegral_pos_finite α M e₀ 1 he one_pos
    (fullHalfCoulombHaar α M hL hM b c)).2

theorem originalMaxwellMeasure_coulombMap (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) (e₀ : ℝ) :
    ∃ k : NNReal, 0<k ∧ ∀ ξ,
      Measure.map (coulombDivergenceChart α M).symm (originalMaxwellMeasure (L := L) e₀ ξ) =
        k • (coulombMaxwellMeasure α M hL hM b c e₀).prod (divergenceGaussianMeasure ξ) := by
  let μB := fullHalfCoulombHaar α M hL hM b c
  let μD := divergenceHaar L
  obtain ⟨k,hk,hmap⟩ := coulombDivergence_restrictHaar α M e₀ μB μD
  refine ⟨k,hk,?_⟩
  intro ξ
  let T := (coulombDivergenceChart (L := L) α M).symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let μ := (volume : Measure (NoncompactGaugeConfig L)).restrict (zeroModeDomain L e₀)
  let f (B : twoCutCoulomb (L := L) α M) := ENNReal.ofReal (Real.exp (-maxwellAction B.val))
  let g (w : SiteZeroMean L) := ENNReal.ofReal (divergenceWeight ξ w)
  have hf : Measurable f := (Real.continuous_exp.comp ((continuous_maxwellAction (L := L)).comp
    continuous_subtype_val).neg).measurable.ennreal_ofReal
  have hg : Measurable g := by
    unfold g divergenceWeight
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    exact Real.continuous_exp.comp ((continuous_const.mul
      (continuous_finsetSum _ fun x _ ↦ ((continuous_apply x).comp continuous_subtype_val).pow 2)).neg)
  have hW (A : NoncompactGaugeConfig L) : ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ A) =
      f (T A).1*g (T A).2 := by
    have he := coulombDivergenceWeight_split α M ξ ((coulombDivergenceChart α M).symm A)
    rw [LinearEquiv.apply_symm_apply] at he
    rw [he,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rfl
  unfold originalMaxwellMeasure
  simp_rw [hW]
  have ht := map_restrict_withDensity_equiv T μ (Set.univ : Set (CoulombDivergenceSpace L α M))
    MeasurableSet.univ (fun z ↦ f z.1*g z.2)
  simp only [Set.preimage_univ,Measure.restrict_univ] at ht
  change Measure.map T (μ.withDensity ((fun z : CoulombDivergenceSpace L α M ↦ f z.1*g z.2)∘T)) = _
  rw [ht]
  change ((Measure.map (coulombDivergenceChart α M).symm μ).withDensity _)=_
  rw [hmap]
  change (((k : ℝ≥0∞) • (μB.restrict (coulombDomain α M e₀)).prod μD).withDensity
    (fun z ↦ f z.1*g z.2))=_
  rw [withDensity_smul_measure,← prod_withDensity hf hg]
  rfl

theorem originalMaxwellMeasure_coulombIntegral (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) :
    ∃ k : ℝ, 0<k ∧ ∀ (F : NoncompactGaugeConfig L→ℂ), Continuous F →
      ∀ (C : ℝ), (∀ A, ‖F A‖≤C) →
      (∀ A χ, F (A+gaugeGradient χ)=F A) →
      (∫ A, F A ∂originalMaxwellMeasure e₀ ξ) =
        (k:ℂ)*∫ B, F B.val ∂coulombMaxwellMeasure α M hL hM b c e₀ := by
  obtain ⟨k,hk,hmap⟩ := originalMaxwellMeasure_coulombMap α M hL hM b c e₀
  let μ := coulombMaxwellMeasure α M hL hM b c e₀
  let ν := divergenceGaussianMeasure (L := L) ξ
  have hν := divergenceGaussianMeasure_mass (L := L) ξ hξ
  have : IsFiniteMeasure μ := coulombMaxwellMeasure_finite α M hL hM b c e₀ he
  have : IsFiniteMeasure ν := ⟨hν.2⟩
  refine ⟨(k:ℝ)* (ν Set.univ).toReal,
    mul_pos (NNReal.coe_pos.mpr hk) (ENNReal.toReal_pos hν.1.ne' hν.2.ne),?_⟩
  intro F hF C hC hG
  let T := (coulombDivergenceChart (L := L) α M).symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let H (z : CoulombDivergenceSpace L α M) := F z.1.val
  have hH : Integrable H (μ.prod ν) :=
    Integrable.of_bound (hF.comp (continuous_subtype_val.comp continuous_fst)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z ↦ hC _)
  have heq (A : NoncompactGaugeConfig L) : F A=H (T A) := by
    have h := coulombDivergenceChart_apply α M ((coulombDivergenceChart α M).symm A)
    rw [LinearEquiv.apply_symm_apply] at h
    change F A=F ((coulombDivergenceChart α M).symm A).1.val
    calc
      _ = F (_+gaugeGradient _) := congrArg F h
      _ = _ := hG _ _
  have hFeq : (∫ A,F A ∂originalMaxwellMeasure e₀ ξ)=∫ z,H z ∂Measure.map T (originalMaxwellMeasure e₀ ξ) := by
    rw [integral_map_equiv T H]
    exact integral_congr_ae (Filter.Eventually.of_forall heq)
  rw [hFeq]
  change (∫ z, H z ∂Measure.map (coulombDivergenceChart α M).symm (originalMaxwellMeasure e₀ ξ))=_
  rw [hmap ξ]
  change (∫ z,H z ∂((k:ℝ≥0∞) • (μ.prod ν)))=_
  rw [integral_smul_measure,ENNReal.coe_toReal,Complex.real_smul,integral_prod H hH]
  simp only [H,integral_const,Complex.real_smul,Measure.real]
  rw [integral_const_mul]
  simp
  ring

omit [∀ μ, NeZero (L μ)] in
theorem periodicLinks_gradient (e₀ : ℝ) (A : NoncompactGaugeConfig L) (χ : Site4D L→ℝ) :
    periodicLinks e₀ (A+gaugeGradient χ) = sitePhaseLinks (siteGaugePhase e₀ χ) (periodicLinks e₀ A) := by
  funext p
  exact linkU1_add_gradient e₀ A χ p.1 p.2

theorem periodicWilson_det_gradient (κ e₀ : ℝ) (A : NoncompactGaugeConfig L) (χ : Site4D L→ℝ) :
    (wilsonLinkMatrix κ (periodicLinks e₀ (A+gaugeGradient χ))).det =
      (wilsonLinkMatrix κ (periodicLinks e₀ A)).det := by
  rw [periodicLinks_gradient,wilsonLinkMatrix_det_phase _ _ (siteGaugePhase_star_mul _ _)]

theorem periodicStaggered_det_gradient (m e₀ : ℝ) (A : NoncompactGaugeConfig L) (χ : Site4D L→ℝ) :
    (staggeredLinkMatrix m (periodicLinks e₀ (A+gaugeGradient χ))).det =
      (staggeredLinkMatrix m (periodicLinks e₀ A)).det := by
  rw [periodicLinks_gradient,staggeredLinkMatrix_det_phase _ _ (siteGaugePhase_star_mul _ _)]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
