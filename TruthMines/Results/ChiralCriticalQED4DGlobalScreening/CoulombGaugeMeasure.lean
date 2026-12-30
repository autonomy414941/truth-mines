/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombDivergenceCoordinates
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MaxwellGaussianChart
import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.GaussianModes
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genuine Coulomb gauge measure factorization

The Haar normalization is obtained by pushing the actual link
Lebesgue measure through the linear Coulomb/divergence chart. The
divergence integral factors exactly and has a positive finite
Gaussian mass, for every positive gauge-fixing parameter.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The normalized box on the actual Coulomb subspace is simply the
restriction of the original zero-mode domain. -/
def coulombDomain (α : Fin 4) (M : ℕ) (e₀ : ℝ) :
    Set (twoCutCoulomb (L := L) α M) :=
  { B | B.val ∈ zeroModeDomain L e₀ }

theorem zeroModeDomain_measurable (e₀ : ℝ) : MeasurableSet (zeroModeDomain L e₀) := by
  have h : zeroModeDomain L e₀ = harmonicMean L ⁻¹' harmonicBox L e₀ := by
    ext A
    simp [zeroModeDomain_iff_harmonicMean, harmonicBox]
  rw [h]
  exact (harmonicBox_measurable L e₀).preimage (harmonicMean L).continuous_of_finiteDimensional.measurable

theorem coulombDomain_measurable (α : Fin 4) (M : ℕ) (e₀ : ℝ) :
    MeasurableSet (coulombDomain (L := L) α M e₀) :=
  (zeroModeDomain_measurable e₀).preimage measurable_subtype_coe

/-- The original restricted link Lebesgue measure becomes a product
of actual Haar measures in the independent Coulomb and divergence
coordinates, up to a strictly positive finite scalar. -/
theorem coulombDivergence_restrictHaar (α : Fin 4) (M : ℕ) (e₀ : ℝ)
    (μB : Measure (twoCutCoulomb (L := L) α M)) (μD : Measure (SiteZeroMean L))
    [Measure.IsAddHaarMeasure μB] [Measure.IsAddHaarMeasure μD] :
    ∃ c : NNReal, 0 < c ∧
      Measure.map (coulombDivergenceChart α M).symm
        ((volume : Measure (NoncompactGaugeConfig L)).restrict (zeroModeDomain L e₀)) =
          c • (μB.restrict (coulombDomain α M e₀)).prod μD := by
  let T := (coulombDivergenceChart (L := L) α M).toContinuousLinearEquiv
  let μ := Measure.map T.symm (volume : Measure (NoncompactGaugeConfig L))
  let ν := μB.prod μD
  have : Measure.IsAddHaarMeasure μ :=
    T.symm.isAddHaarMeasure_map volume
  have : Measure.IsAddHaarMeasure ν := by dsimp [ν]; infer_instance
  let c : NNReal := Measure.addHaarScalarFactor μ ν
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  have hmap : μ = c • ν := Measure.isAddLeftInvariant_eq_smul μ ν
  let E : Set (CoulombDivergenceSpace L α M) := coulombDomain α M e₀ ×ˢ Set.univ
  have hE : MeasurableSet E := (coulombDomain_measurable α M e₀).prod MeasurableSet.univ
  have hD : zeroModeDomain L e₀ = T.symm ⁻¹' E := by
    ext A
    change A ∈ zeroModeDomain L e₀ ↔ (coulombDivergenceChart α M).symm A ∈ E
    have h := coulombDivergenceChart_zeroModeDomain α M e₀ ((coulombDivergenceChart α M).symm A)
    rw [LinearEquiv.apply_symm_apply] at h
    simpa [E,coulombDomain] using h
  refine ⟨c,hc,?_⟩
  change Measure.map T.symm (volume.restrict (zeroModeDomain L e₀)) =
    c • (μB.restrict (coulombDomain α M e₀)).prod μD
  -- Restriction to the product with the full divergence space.
  have hprod : (μB.restrict (coulombDomain α M e₀)).prod μD = ν.restrict E := by
    change (μB.restrict (coulombDomain α M e₀)).prod μD =
      (μB.prod μD).restrict (coulombDomain α M e₀ ×ˢ Set.univ)
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod]
  ext s hs
  rw [Measure.map_apply T.symm.continuous.measurable hs,
    Measure.restrict_apply (T.symm.continuous.measurable hs),
    hD, ← Set.preimage_inter, ← Measure.map_apply T.symm.continuous.measurable (hs.inter hE)]
  change μ (s ∩ E) = _
  rw [hmap, Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply hs]

/-- The independent divergence density. -/
def divergenceWeight (ξ : ℝ) (w : SiteZeroMean L) : ℝ :=
  Real.exp (-(ξ / 2 * ∑ x : Site4D L, w.val x ^ 2))

theorem coulombDivergenceWeight_split (α : Fin 4) (M : ℕ) (ξ : ℝ)
    (z : CoulombDivergenceSpace L α M) :
    freeMaxwellBoltzmannWeight L ξ (coulombDivergenceChart α M z) =
      Real.exp (-maxwellAction z.1.val) * divergenceWeight ξ z.2 := by
  rw [freeMaxwellBoltzmannWeight, coulombDivergenceChart_maxwellAction,
    coulombDivergenceChart_gaugeAction, divergenceWeight, ← Real.exp_add, neg_add]

/-- The actual nonnegative gauge-invariant weighted integral
factors into a Coulomb integral and an independent divergence
Gaussian factor. -/
theorem coulombDivergence_lintegral (α : Fin 4) (M : ℕ) (e₀ : ℝ)
    (μB : Measure (twoCutCoulomb (L := L) α M)) (μD : Measure (SiteZeroMean L))
    [Measure.IsAddHaarMeasure μB] [Measure.IsAddHaarMeasure μD] :
    ∃ c : NNReal, 0 < c ∧ ∀ (ξ : ℝ)
      (H : NoncompactGaugeConfig L → ℝ≥0∞) (Bf : twoCutCoulomb (L := L) α M → ℝ≥0∞),
      Measurable Bf → (∀ z, H (coulombDivergenceChart α M z) = Bf z.1) →
      (∫⁻ A in zeroModeDomain L e₀, ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ A) * H A) =
        (c : ℝ≥0∞) *
          (∫⁻ B in coulombDomain α M e₀, ENNReal.ofReal (Real.exp (-maxwellAction B.val)) * Bf B ∂μB) *
          (∫⁻ w, ENNReal.ofReal (divergenceWeight ξ w) ∂μD) := by
  obtain ⟨c,hc,hmap⟩ := coulombDivergence_restrictHaar α M e₀ μB μD
  refine ⟨c,hc,?_⟩
  intro ξ H Bf hBf hHB
  let T := (coulombDivergenceChart (L := L) α M).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let f : twoCutCoulomb (L := L) α M → ℝ≥0∞ := fun B ↦ ENNReal.ofReal (Real.exp (-maxwellAction B.val)) * Bf B
  let g : SiteZeroMean L → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (divergenceWeight ξ w)
  have hf : Measurable f := (Real.continuous_exp.comp
    ((continuous_maxwellAction (L := L)).comp continuous_subtype_val).neg).measurable.ennreal_ofReal.mul hBf
  have hg : Measurable g := by
    unfold g divergenceWeight
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    exact Real.continuous_exp.comp ((continuous_const.mul
      (continuous_finsetSum _ fun x _ ↦ ((continuous_apply x).comp continuous_subtype_val).pow 2)).neg)
  have he (z : CoulombDivergenceSpace L α M) :
      ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ (coulombDivergenceChart α M z)) *
        H (coulombDivergenceChart α M z) = f z.1 * g z.2 := by
    rw [coulombDivergenceWeight_split, ENNReal.ofReal_mul (Real.exp_nonneg _), hHB]
    unfold f g
    ac_rfl
  calc
    _ = ∫⁻ z, f z.1 * g z.2 ∂Measure.map T.symm (volume.restrict (zeroModeDomain L e₀)) := by
      rw [lintegral_map_equiv]
      apply lintegral_congr
      intro A
      have h := he ((coulombDivergenceChart α M).symm A)
      rwa [LinearEquiv.apply_symm_apply] at h
    _ = (c : ℝ≥0∞) * ∫⁻ z, f z.1 * g z.2 ∂(μB.restrict (coulombDomain α M e₀)).prod μD := by
      change (∫⁻ z, f z.1 * g z.2 ∂Measure.map (coulombDivergenceChart α M).symm _) = _
      rw [hmap, lintegral_smul_measure]
      rfl
    _ = _ := by
      rw [lintegral_prod_mul hf.aemeasurable hg.aemeasurable, mul_assoc]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
