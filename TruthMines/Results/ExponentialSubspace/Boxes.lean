module

public import TruthMines.Results.ExponentialSubspace.Lift
public import TruthMines.Core.NumberTheory.Transcendence.Shared.DiscreteLinearForms

/-! # Weighted subspace theorem over the field of exponential sums -/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Matrix Module Finset Filter
open TruthMines.Core.NumberTheory.Transcendence.Shared (DiscreteBoxes)

variable {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ} {b : ι → ℕ} {B : ℕ}

theorem discrete_boxes (hM : LinearIndependent ℂ M.row)
    (hE : ∀ i j, M i j ∈ exponentialField) : DiscreteBoxes M := by
  intro b B hb
  obtain ⟨a, s, u, _, hu⟩ := columns M hM hE
  obtain ⟨D, hD⟩ := exists_grid s hb
  let t := grid s (D+1)
  let r := grid s D
  let e := finBasis ℚ (space t)
  let f := liftedRows (grid_add s D) u e
  obtain ⟨K, hK⟩ := Finite.bddAbove_range (fun j => ‖(e j).val Complex.exp / a‖)
  obtain ⟨R, hR, W, hW, h⟩ := weighted_boxes (f := f) (system_split ι r)
    (system_detects ι r) (lift_cost ι b hD) (le_max_left 0 K)
  refine ⟨R, hR, W, hW, ?_⟩
  filter_upwards [h] with n hn
  intro x hx
  let y := M *ᵥ fun i => (x i : ℂ)
  apply hn x (liftedValues e a y)
  · exact represents_lifted (grid_add s D) u e (hu (fun i => x i))
  intro j
  have he : liftedValues e a y j = (e j.2).val Complex.exp / a * y j.1 := by
    unfold liftedValues
    ring
  have hk : ‖(e j.2).val Complex.exp / a‖ ≤ max 0 K :=
    (hK (Set.mem_range_self _)).trans (le_max_right _ _)
  rw [he, norm_mul, mul_left_comm]
  exact mul_le_mul hk (hx j.1) (by positivity) (le_max_left _ _)

/-- All sufficiently large real dilations of the same box give a single
exceptional rational subspace. -/
theorem real_boxes (hM : LinearIndependent ℂ M.row)
    (hE : ∀ i j, M i j ∈ exponentialField)
    (hb : ∑ l, (b l + 1) < B * Fintype.card ι) :
    ∃ W : Submodule ℚ (ι → ℚ), W ≠ ⊤ ∧
      ∀ᶠ q : ℝ in atTop, ∀ x : ι → ℤ,
        (∀ l, q^B * ‖(M *ᵥ fun i => x i) l‖ ≤ q^(b l)) →
        (fun i => (x i : ℚ)) ∈ W :=
  (discrete_boxes hM hE).real_boxes hb

variable {A : ℕ}

/-- The subspaces can be fixed simultaneously for all boxes, at all
sufficiently large scales. -/
theorem product_boxes (A : ℕ) (hM : LinearIndependent ℂ M.row)
    (hE : ∀ i j, M i j ∈ exponentialField) :
    ∃ W : Finset (Submodule ℚ (ι → ℚ)), (∀ w ∈ W, w ≠ ⊤) ∧
      ∀ᶠ q : ℝ in atTop, ∀ x : ι → ℤ,
        (∀ l, ‖(M *ᵥ fun i => x i) l‖ ≤ q^A) →
        q^(2 * Fintype.card ι) * (∏ i, ‖(M *ᵥ fun j => x j) i‖) < 1 →
        ∃ w ∈ W, (fun i => (x i : ℚ)) ∈ w :=
  (discrete_boxes hM hE).product_boxes A

end TruthMines.ExponentialSubspace
