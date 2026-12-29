module

public import TruthMines.Results.FewDistances.ThreeDistance64.PlanarCrossing
public import TruthMines.Results.FewDistances.ThreeDistance64.TiltCertificate

/-! # Exact affine determinant and norm change along an admissible tilt -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64


/-- The base-plane coordinates after projection along the chosen tilt. -/
def tiltedVector (q x : ℝ × ℝ) (z : ℝ) : ℝ × ℝ :=
  (x.1-z*q.1, x.2-z*q.2)

/-- The ordered area of two lifted directions after projection. -/
def tiltedTurn (q x y : ℝ × ℝ) (z z' : ℝ) : ℝ :=
  projectedArea (tiltedVector q x z) (tiltedVector q y z')

theorem tiltedTurn_affine_scale (q x y : ℝ × ℝ) (z z' θ : ℝ) :
    tiltedTurn (θ*q.1, θ*q.2) x y z z' =
      (1-θ) * projectedArea x y + θ * tiltedTurn q x y z z' := by
  unfold tiltedTurn tiltedVector projectedArea
  dsimp only
  ring

/-- Orientation cannot reverse when a strictly nondegenerate projecting
chart is taken continuously to a weakly admissible boundary. -/
theorem tiltedTurn_nonneg_at_boundary (q x y : ℝ × ℝ) (z z' : ℝ)
    (hzero : 0 < projectedArea x y)
    (hstrict : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → tiltedTurn (θ*q.1,θ*q.2) x y z z' ≠ 0) :
    0 ≤ tiltedTurn q x y z z' := by
  apply affine_endpoint_nonneg_of_nonzero_before_one hzero
  intro θ hθ hθ'
  rw [← tiltedTurn_affine_scale q x y z z' θ]
  exact hstrict θ hθ hθ'

/-- Weak determinant signs at the two opposite tilts bound the height
difference by the change of the side parameter. -/
theorem abs_height_change_le_of_opposite_tilts {κ δ r r' z z' : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ)
    (h₁ : 0 ≤ κ*((r'-r)-δ*(z'-z))) (h₂ : 0 ≤ κ*((r'-r)+δ*(z'-z))) :
    0 ≤ r'-r ∧ |z'-z| ≤ (r'-r)/δ := by
  have h₁' : 0 ≤ (r'-r)-δ*(z'-z) := by
    by_contra! h
    exact (not_lt_of_ge h₁) (mul_neg_of_pos_of_neg hκ h)
  have h₂' : 0 ≤ (r'-r)+δ*(z'-z) := by
    by_contra! h
    exact (not_lt_of_ge h₂) (mul_neg_of_pos_of_neg hκ h)
  have hA : |δ*(z'-z)| ≤ r'-r := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hδ, mul_comm δ] at hA
  exact ⟨by linarith, (le_div_iff₀ hδ).2 hA⟩

end TruthMines.FewDistances.ThreeDistance64
