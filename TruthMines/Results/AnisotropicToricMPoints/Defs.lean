module

public import TruthMines.Results.AnisotropicToricMPoints.Statement

open Finset

@[expose] public noncomputable section

namespace TruthMines.Results.AnisotropicToricMPoints

private lemma fanLogAnticanonical_cone_sum_eq {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (x : M →+ ℝ)
    {τ₁ τ₂ : Finset R} (hτ₁ : τ₁ ∈ fan.maxCones) (hτ₂ : τ₂ ∈ fan.maxCones)
    (hx₁ : ∀ i ∈ τ₁, 0 ≤ x (fan.dualChar τ₁ hτ₁ i))
    (hx₂ : ∀ j ∈ τ₂, 0 ≤ x (fan.dualChar τ₂ hτ₂ j)) :
    ∑ i ∈ τ₁, (1 / (m i : ℝ)) * x (fan.dualChar τ₁ hτ₁ i) =
      ∑ j ∈ τ₂, (1 / (m j : ℝ)) * x (fan.dualChar τ₂ hτ₂ j) := by
  have hleft :
      ∑ i ∈ τ₁ ∩ τ₂, (1 / (m i : ℝ)) * x (fan.dualChar τ₁ hτ₁ i) =
        ∑ i ∈ τ₁, (1 / (m i : ℝ)) * x (fan.dualChar τ₁ hτ₁ i) := by
    refine sum_subset inter_subset_left fun i hi₁ hnot => ?_
    have hi₂ : i ∉ τ₂ := fun h => hnot (mem_inter.mpr ⟨hi₁, h⟩)
    have hx0 : x (fan.dualChar τ₁ hτ₁ i) = 0 := by
      by_contra hne
      have hpos : 0 < x (fan.dualChar τ₁ hτ₁ i) := lt_of_le_of_ne (hx₁ i hi₁) (Ne.symm hne)
      exact hi₂ (fan.fan_cone_inter x hτ₁ hτ₂ hx₁ hx₂ i hi₁ hpos).1
    simp [hx0]
  have hright :
      ∑ j ∈ τ₁ ∩ τ₂, (1 / (m j : ℝ)) * x (fan.dualChar τ₂ hτ₂ j) =
        ∑ j ∈ τ₂, (1 / (m j : ℝ)) * x (fan.dualChar τ₂ hτ₂ j) := by
    refine sum_subset inter_subset_right fun j hj₂ hnot => ?_
    have hj₁ : j ∉ τ₁ := fun h => hnot (mem_inter.mpr ⟨h, hj₂⟩)
    have hx0 : x (fan.dualChar τ₂ hτ₂ j) = 0 := by
      by_contra hne
      have hpos : 0 < x (fan.dualChar τ₂ hτ₂ j) := lt_of_le_of_ne (hx₂ j hj₂) (Ne.symm hne)
      exact hj₁ (fan.fan_cone_inter x hτ₂ hτ₁ hx₂ hx₁ j hj₂ hpos).1
    simp [hx0]
  have hmid :
      ∑ i ∈ τ₁ ∩ τ₂, (1 / (m i : ℝ)) * x (fan.dualChar τ₁ hτ₁ i) =
        ∑ i ∈ τ₁ ∩ τ₂, (1 / (m i : ℝ)) * x (fan.dualChar τ₂ hτ₂ i) := by
    refine sum_congr rfl fun i hi => ?_
    rcases mem_inter.mp hi with ⟨hi₁, hi₂⟩
    by_cases hpos₁ : 0 < x (fan.dualChar τ₁ hτ₁ i)
    · rw [(fan.fan_cone_inter x hτ₁ hτ₂ hx₁ hx₂ i hi₁ hpos₁).2]
    · have hx0₁ : x (fan.dualChar τ₁ hτ₁ i) = 0 := le_antisymm (not_lt.mp hpos₁) (hx₁ i hi₁)
      have hx0₂ : x (fan.dualChar τ₂ hτ₂ i) = 0 := by
        by_contra hne₂
        have hpos₂ : 0 < x (fan.dualChar τ₂ hτ₂ i) := lt_of_le_of_ne (hx₂ i hi₂) (Ne.symm hne₂)
        have heq := (fan.fan_cone_inter x hτ₂ hτ₁ hx₂ hx₁ i hi₂ hpos₂).2
        linarith
      rw [hx0₁, hx0₂]
  rw [← hleft, hmid, hright]

lemma fanLogAnticanonical_eq_of_mem_cone {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (x : M →+ ℝ)
    {τ : Finset R} (hτ : τ ∈ fan.maxCones)
    (hx : ∀ i ∈ τ, 0 ≤ x (fan.dualChar τ hτ i)) :
    fanLogAnticanonical fan m x = ∑ i ∈ τ, (1 / (m i : ℝ)) * x (fan.dualChar τ hτ i) :=
  fanLogAnticanonical_cone_sum_eq fan m x
    (fan.fan_complete x).choose_spec.choose hτ
    (fan.fan_complete x).choose_spec.choose_spec hx


end TruthMines.Results.AnisotropicToricMPoints
