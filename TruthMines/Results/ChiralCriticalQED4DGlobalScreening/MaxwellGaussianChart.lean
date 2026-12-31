/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MaxwellGaussianModes
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Ring

/-!
# Linear Gaussian coordinates with the exact harmonic box

The finite Lebesgue measure is transported by the actual linear
coordinate isomorphism. Only a strictly positive Haar normalization
constant appears; the frozen zero-mode domain restricts precisely the
four harmonic variables.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix MeasureTheory
open scoped BigOperators Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The mean-zero subspaces in Euclidean and ordinary link
coordinates agree by the native `WithLp` isomorphism. -/
def meanZeroEuclideanEquiv :
    meanZeroLinkEuclidean L ≃ₗ[ℝ] (harmonicMean L).ker where
  toFun x := ⟨WithLp.ofLp (x : LinkEuclidean L), x.property⟩
  invFun x := ⟨WithLp.toLp 2 (x : NoncompactGaugeConfig L), x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev MeanZeroModeIndex (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :=
  Fin (Module.finrank ℝ (meanZeroLinkEuclidean L))

abbrev MaxwellChartSpace (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :=
  (Fin 4 → ℝ) × (MeanZeroModeIndex L → ℝ)

/-- The actual Euclidean eigenbasis, preceded by the four independent
harmonic coordinates. -/
def maxwellModeChart (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L)) :
    MaxwellChartSpace L ≃ₗ[ℝ] NoncompactGaugeConfig L :=
  (LinearEquiv.prodCongr (LinearEquiv.refl ℝ _) (
    ((WithLp.linearEquiv 2 ℝ (MeanZeroModeIndex L → ℝ)).symm.trans
      b.repr.symm.toLinearEquiv).trans meanZeroEuclideanEquiv)).trans (harmonicMeanEquiv L).symm

theorem maxwellModeChart_apply
    (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (z : MaxwellChartSpace L) :
    maxwellModeChart b z = harmonicEmbedding L z.1 +
      WithLp.ofLp (b.repr.symm (WithLp.toLp 2 z.2) : LinkEuclidean L) := rfl

theorem maxwellModeChart_mean
    (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (z : MaxwellChartSpace L) :
    harmonicMean L (maxwellModeChart b z) = z.1 := by
  rw [maxwellModeChart_apply, map_add, harmonicMean_embedding]
  exact add_eq_left.mpr (b.repr.symm (WithLp.toLp 2 z.2)).property

theorem maxwellModeChart_fieldStrength
    (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (z : MaxwellChartSpace L) (μ ν : Fin 4) (x : Site4D L) :
    fieldStrength (maxwellModeChart b z) μ ν x =
      fieldStrength (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 z.2) : LinkEuclidean L)) μ ν x := by
  rw [maxwellModeChart_apply, fieldStrength_add]
  rw [show fieldStrength (harmonicEmbedding L z.1) μ ν x = 0 from
    fieldStrength_harmonic z.1 μ ν x, zero_add]

theorem maxwellModeChart_divergence
    (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (z : MaxwellChartSpace L) (x : Site4D L) :
    gaugeDivergence (maxwellModeChart b z) x =
      gaugeDivergence (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 z.2) : LinkEuclidean L)) x := by
  rw [maxwellModeChart_apply, gaugeDivergence_add]
  rw [show gaugeDivergence (harmonicEmbedding L z.1) x = 0 from
    gaugeDivergence_harmonic z.1 x, zero_add]

theorem maxwellModeChart_action (ξ : ℝ)
    (a : MeanZeroModeIndex L → ℝ)
    (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (hQ : ∀ y, maxwellAction (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) +
        gaugeFixingAction ξ (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) =
          ∑ i, a i * (y i) ^ 2)
    (z : MaxwellChartSpace L) :
    maxwellAction (maxwellModeChart b z) + gaugeFixingAction ξ (maxwellModeChart b z) =
      ∑ i, a i * (z.2 i) ^ 2 := by
  rw [← hQ z.2]
  simp only [maxwellAction, gaugeFixingAction, maxwellModeChart_fieldStrength,
    maxwellModeChart_divergence]

/-- The four harmonic intervals that are singled out by the frozen
zero-mode domain. -/
def harmonicBox (L : Fin 4 → ℕ) (e₀ : ℝ) : Set (Fin 4 → ℝ) :=
  Set.pi Set.univ fun μ ↦ Set.Ico 0 (2 * Real.pi / (e₀ * (L μ : ℝ)))

theorem harmonicBox_measurable (L : Fin 4 → ℕ) (e₀ : ℝ) :
    MeasurableSet (harmonicBox L e₀) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ico

theorem maxwellModeChart_preimage (e₀ : ℝ)
    (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L)) :
    maxwellModeChart b ⁻¹' zeroModeDomain L e₀ = harmonicBox L e₀ ×ˢ Set.univ := by
  ext z
  simp only [Set.mem_preimage, zeroModeDomain_iff_harmonicMean, maxwellModeChart_mean,
    Set.mem_prod, Set.mem_univ, and_true, harmonicBox, Set.mem_pi, true_implies]

/-- The inverse harmonic/eigenmode chart pushes the genuine Lebesgue
measure to a positive, finite scalar multiple of Lebesgue measure. -/
theorem maxwellModeChart_volume
    (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L)) :
    ∃ c : NNReal, 0 < c ∧
      Measure.map (maxwellModeChart b).symm (volume : Measure (NoncompactGaugeConfig L)) =
        c • (volume : Measure (MaxwellChartSpace L)) := by
  let μ := Measure.map (maxwellModeChart b).symm (volume : Measure (NoncompactGaugeConfig L))
  let ν := (volume : Measure (MaxwellChartSpace L))
  have : Measure.IsAddHaarMeasure μ :=
    Measure.MapLinearEquiv.isAddHaarMeasure _ (maxwellModeChart b).symm
  have : Measure.IsAddHaarMeasure ν := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (Fin 4 → ℝ)).prod (volume : Measure (MeanZeroModeIndex L → ℝ)))
    infer_instance
  refine ⟨Measure.addHaarScalarFactor μ ν, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν, ?_⟩
  exact Measure.isAddLeftInvariant_eq_smul μ ν

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
