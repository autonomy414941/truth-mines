module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.FiniteRate

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

theorem balance_light_cone {η χ R q N P q₀ F : ℝ}
    (hη : 0 < η) (hχ : 0 < χ) (hR : 0 < R) (hq : 0 ≤ q) (hN : 0 ≤ N)
    (hsmall : F ≤ 2 * N)
    (hsplit : ∀ r : ℝ, 0 < r → 2 * r < R →
      F ≤ N * (P * Real.exp (-η * (r - q)) + q₀ * Real.exp (-(R - 2 * r) / χ))) :
    F ≤ max 2 (P + q₀) * N * Real.exp (-(R - 2 * q) / (χ + 2 / η)) := by
  let D := χ + 2 / η
  have hD : 0 < D := by dsimp only [D]; positivity
  let E := Real.exp (-(R - 2 * q) / D)
  rcases le_or_gt R (2 * q) with hnear | hfar
  · have hE : 1 ≤ E :=
      Real.one_le_exp_iff.2 (div_nonneg (neg_nonneg.2 (sub_nonpos.2 hnear)) hD.le)
    have hM : 0 ≤ max 2 (P + q₀) := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
    calc
      F ≤ 2 * N := hsmall
      _ ≤ max 2 (P + q₀) * N := mul_le_mul_of_nonneg_right (le_max_left _ _) hN
      _ ≤ max 2 (P + q₀) * N * E := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (mul_nonneg hM hN)
  · let v := R / η + χ * q
    let r := v / D
    have hv : 0 < v := add_pos_of_pos_of_nonneg (div_pos hR hη) (mul_nonneg hχ.le hq)
    have hr : 0 < r := div_pos hv hD
    have hw : 2 * r < R := by
      dsimp only [r]
      rw [← mul_div_assoc, div_lt_iff₀ hD]
      have hp : 0 < χ * (R - 2 * q) := mul_pos hχ (sub_pos.2 hfar)
      have heq : R * D - 2 * v = χ * (R - 2 * q) := by dsimp only [D, v]; ring
      linarith only [heq, hp]
    have hleft : -η * (r - q) = -(R - 2 * q) / D := by
      dsimp only [r, v]
      field_simp [hη.ne', hD.ne']
      dsimp only [D]
      field_simp [hη.ne']; ring
    have hright : -(R - 2 * r) / χ = -(R - 2 * q) / D := by
      dsimp only [r, v]
      field_simp [hη.ne', hD.ne', hχ.ne']
      dsimp only [D]
      field_simp [hη.ne']; ring
    have h := hsplit r hr hw
    rw [hleft, hright] at h
    calc
      F ≤ N * (P * E + q₀ * E) := h
      _ = (P + q₀) * N * E := by ring
      _ ≤ max 2 (P + q₀) * N * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hN)
          (Real.exp_pos _).le

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone
