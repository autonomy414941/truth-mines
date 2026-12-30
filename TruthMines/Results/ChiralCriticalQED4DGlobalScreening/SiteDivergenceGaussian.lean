/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombGaugeMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.GaussianModes
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive finite gauge-orbit normalizer

The actual divergence subspace has its Euclidean orthonormal
coordinate Lebesgue measure. Its Gaussian normalizer is the exact
finite product of positive one-dimensional Gaussian masses.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

abbrev SiteEuclidean (L : Fin 4 → ℕ) := EuclideanSpace ℝ (Site4D L)

def siteEuclideanZeroMean (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Submodule ℝ (SiteEuclidean L) :=
  ((siteSum L).comp (WithLp.linearEquiv 2 ℝ (Site4D L → ℝ)).toLinearMap).ker

def siteEuclideanZeroMeanEquiv :
    siteEuclideanZeroMean L ≃ₗ[ℝ] SiteZeroMean L where
  toFun x := ⟨WithLp.ofLp (x : SiteEuclidean L),x.property⟩
  invFun x := ⟨WithLp.toLp 2 x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev SiteDivergenceIndex (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :=
  Fin (Module.finrank ℝ (siteEuclideanZeroMean L))

/-- Genuine Euclidean orthonormal coordinates on the mean-zero
divergence subspace. -/
def divergenceGaussianChart (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    (SiteDivergenceIndex L → ℝ) ≃ₗ[ℝ] SiteZeroMean L :=
  ((WithLp.linearEquiv 2 ℝ (SiteDivergenceIndex L → ℝ)).symm.trans
    (stdOrthonormalBasis ℝ (siteEuclideanZeroMean L)).repr.symm.toLinearEquiv).trans
      siteEuclideanZeroMeanEquiv

theorem divergenceGaussianChart_norm_sq (y : SiteDivergenceIndex L → ℝ) :
    (∑ x : Site4D L, (divergenceGaussianChart L y).val x ^ 2) = ∑ i, y i ^ 2 := by
  let b := stdOrthonormalBasis ℝ (siteEuclideanZeroMean L)
  have h := (b.repr.symm.norm_map (WithLp.toLp 2 y))
  change ‖(b.repr.symm (WithLp.toLp 2 y) : SiteEuclidean L)‖ =
    ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (SiteDivergenceIndex L))‖ at h
  have hs := congrArg (fun r : ℝ ↦ r^2) h
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hs
  exact hs

/-- Haar measure associated with these actual divergence coordinates. -/
def divergenceHaar (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Measure (SiteZeroMean L) :=
  Measure.map (divergenceGaussianChart L) volume

instance divergenceHaar_isHaar :
    Measure.IsAddHaarMeasure (divergenceHaar L) :=
  Measure.MapLinearEquiv.isAddHaarMeasure _ (divergenceGaussianChart L)

theorem divergenceGaussianMass (ξ : ℝ) (hξ : 0 < ξ) :
    (∫⁻ w : SiteZeroMean L, ENNReal.ofReal (divergenceWeight ξ w) ∂divergenceHaar L) =
      ENNReal.ofReal (∏ _i : SiteDivergenceIndex L, normalModeMass (ξ / 2)) := by
  let T := (divergenceGaussianChart L).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  change (∫⁻ w : SiteZeroMean L, ENNReal.ofReal (divergenceWeight ξ w) ∂Measure.map T volume) = _
  rw [lintegral_map_equiv]
  have he (y : SiteDivergenceIndex L → ℝ) :
      ENNReal.ofReal (divergenceWeight ξ (T y)) =
        ENNReal.ofReal (Real.exp (-∑ i, (ξ / 2) * (y i)^2)) := by
    change ENNReal.ofReal (divergenceWeight ξ (divergenceGaussianChart L y)) = _
    rw [divergenceWeight, divergenceGaussianChart_norm_sq, Finset.mul_sum]
  simp_rw [he]
  have h := gaussian_lintegral_from_modes
    (MeasurableEquiv.refl (SiteDivergenceIndex L → ℝ)) (MeasurePreserving.id volume)
    (fun _ : SiteDivergenceIndex L ↦ ξ / 2) (fun _ ↦ by positivity)
    (fun y ↦ ∑ i, (ξ / 2) * (y i)^2) (fun _ ↦ rfl)
    Set.univ MeasurableSet.univ (fun _ ↦ 1) measurable_const
  have (i : SiteDivergenceIndex L) : IsProbabilityMeasure (normalModeMeasure (ξ/2)) := by
    rw [normalModeMeasure,dite_eq_left (by positivity : 0 < ξ/2)]
    infer_instance
  have : IsProbabilityMeasure (Measure.pi (fun _ : SiteDivergenceIndex L ↦ normalModeMeasure (ξ/2))) :=
    inferInstance
  simpa only [Set.preimage_univ, Measure.restrict_univ, MeasurableEquiv.refl_apply,
    mul_one, lintegral_const, measure_univ] using h

theorem divergenceGaussianMass_pos_finite (ξ : ℝ) (hξ : 0 < ξ) :
    0 < (∫⁻ w : SiteZeroMean L, ENNReal.ofReal (divergenceWeight ξ w) ∂divergenceHaar L) ∧
      (∫⁻ w : SiteZeroMean L, ENNReal.ofReal (divergenceWeight ξ w) ∂divergenceHaar L) < ∞ := by
  rw [divergenceGaussianMass ξ hξ]
  exact ⟨ENNReal.ofReal_pos.mpr (Finset.prod_pos fun _ _ ↦ normalModeMass_pos _), ENNReal.ofReal_lt_top⟩

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
