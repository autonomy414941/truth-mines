module

public import TruthMines.Results.Cobham.Statement
public import TruthMines.Results.Cobham.Affine
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.FixedTableApproximation
public import TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation.GeometricTail

/-!
# Precision from a long enough prefix

A common bound strictly below one on the contraction ratios gives
arbitrary exponential precision by taking a sufficiently large
constant multiple of the sampling length.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.Cobham

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables

open Filter Finset
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

variable {ρ D : ℝ}

namespace Affine

variable {K : Type} [Field K] [Algebra K ℂ] (u v : ℕ → K)

/-- Value of the infinite affine coding in the chosen embedding. -/
theorem term_bound (h₁ : ∀ i, ‖algebraMap K ℂ (u i)‖ ≤ ρ)
    (h₂ : ∀ i, ‖algebraMap K ℂ (v i)‖ ≤ D) (i : ℕ) :
    ‖algebraMap K ℂ (term u v i)‖ ≤ ρ ^ i * D := by
  have hp : 0 ≤ ρ := (norm_nonneg _).trans (h₁ 0)
  rw [term,map_mul,map_prod,norm_mul,norm_prod]
  apply mul_le_mul _ (h₂ i) (norm_nonneg _) (by positivity)
  simpa only [prod_const,card_range] using prod_le_prod₀ (s := range i)
    (fun j _ => norm_nonneg (algebraMap K ℂ (u j))) (fun j _ => h₁ j)

theorem summable (hr : ρ < 1) (h₁ : ∀ i, ‖algebraMap K ℂ (u i)‖ ≤ ρ)
    (h₂ : ∀ i, ‖algebraMap K ℂ (v i)‖ ≤ D) :
    Summable fun i => algebraMap K ℂ (term u v i) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one ((norm_nonneg _).trans (h₁ 0)) hr).mul_right D)
    (term_bound u v h₁ h₂)

theorem long_prefix [Sampling] (hr : ρ < 1) (h₁ : ∀ i, ‖algebraMap K ℂ (u i)‖ ≤ ρ)
    (h₂ : ∀ i, ‖algebraMap K ℂ (v i)‖ ≤ D) (w : ℝ) :
    ∃ L : ℕ, ∀ m : ℕ → ℕ, (∀ᶠ n in along, L*n ≤ m n) →
      (embed (fun n => ∑ i ∈ range (m n), term u v i) - fun _ => series u v) ∈ growth (-w) := by
  obtain ⟨L,hL⟩ := precision_length ((norm_nonneg _).trans (h₁ 0)) hr
    ((norm_nonneg _).trans (h₂ 0)) (term_bound u v h₁ h₂) w
  refine ⟨L,fun m hm => ?_⟩
  unfold embed
  simpa only [series,map_sum] using hL m hm

end Affine

end TruthMines.Cobham
