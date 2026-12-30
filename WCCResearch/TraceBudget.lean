module
public import WCCResearch.DataBaire

/-!
# Scalar part of the expansion estimate

The variables in the pointwise inequality are u = θ/(3α), v = √(αt).
The two moments are V and M, and C is the mass of the model weight.
The geometric comparison of fluxes is a paper input.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Flow

theorem defect (u v : ℝ) :
    (1 + u^3) * (1 + v^3)^2 - (1 + u * v^2)^3 =
      (u - v)^2 * (2 * u * v^3 + u + v^4 + 2 * v) := by ring

theorem weight_bound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1 + u * v^2)^3 / (1 + v^3)^2 ≤ 1 + u^3 := by
  rw [div_le_iff₀ (by positivity), ← sub_nonneg, defect]
  positivity

theorem weight_strict {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hne : u ≠ v) :
    (1 + u * v^2)^3 / (1 + v^3)^2 < 1 + u^3 := by
  rw [div_lt_iff₀ (by positivity), ← sub_pos, defect]
  refine mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) ?_
  rcases hu.eq_or_lt with h|h
  · have : 0 < v := hv.lt_of_ne (by rintro rfl; exact hne h.symm)
    positivity
  · positivity

theorem weight_max {u : ℝ} (hu : 0 ≤ u) :
    IsGreatest ((fun v : ℝ => (1 + u * v^2)^3 / (1 + v^3)^2) '' Ici 0) (1 + u^3) := by
  constructor
  · refine ⟨u,hu,?_⟩
    dsimp
    rw [div_eq_iff (by positivity)]
    ring
  · rintro _ ⟨v,hv,rfl⟩
    exact weight_bound hu hv

/-- A test at 2CA/(3V) gives the cubed form of the critical obstruction,
even at M = 0. No extraction of a cube root is needed. -/
theorem critical {C A V M : ℝ} (hC : 0 < C) (hA : 0 < A) (hV : 0 < V)
    (hb : ∀ α : ℝ, 0 < α → C * A ≤ α * V + M / (27 * α^2)) :
    4 * (C * A)^3 ≤ M * V^2 := by
  have h := hb (2*C*A/(3*V)) (by positivity)
  field_simp at h
  linarith

theorem critical_strict {C A V M : ℝ} (hC : 0 < C) (hA : 0 < A) (hV : 0 < V)
    (hb : ∀ α : ℝ, 0 < α → C * A < α * V + M / (27 * α^2)) :
    4 * (C * A)^3 < M * V^2 := by
  have h := hb (2*C*A/(3*V)) (by positivity)
  field_simp at h
  linarith

/-- The scalar bound is sharp for the two moments alone. -/
theorem moment_suffices {B V M : ℝ} (hV : 0 < V) (hB : 0 < B)
    (hm : 4 * B^3 ≤ M * V^2) (α : ℝ) (hα : 0 < α) :
    B ≤ α * V + M / (27 * α^2) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  have he : M * V^2 - (B - α * V) * (27 * α^2) * V^2 =
      (M * V^2 - 4*B^3) + (3 * α * V - 2 * B)^2 * (3 * α * V + B) := by ring
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hV)
  rw [← sub_nonneg, he]
  exact add_nonneg (sub_nonneg.mpr hm) (by positivity)

/-- Explicit slack at the test used for finite superlevels. -/
theorem trial_slack {B M ε : ℝ} (hB : 0 < B) (hm : M ≤ 4 * B^3 * (1 - ε)) :
    2 * B / 3 + M / (27 * (2 * B / 3)^2) ≤ B * (1 - ε / 3) := by
  field_simp
  linarith

end TruthMines.Results.WeakCosmicCensorship.Weighted.Flow
