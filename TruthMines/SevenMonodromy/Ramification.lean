module

public import TruthMines.SevenMonodromy.Clifford
public import TruthMines.SevenMonodromy.Division
public import Mathlib.Tactic.NormNum.Prime

/-!
# The two division factors at seven

Three is a nonsquare modulo seven and −3 has a square root in the
local field. This gives both central characters. Each factor has the
quaternion division algebra (3, 7) as its coefficient algebra.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Spin

theorem nonresidue : ¬ IsSquare (3 : ZMod 7) := by
  rintro ⟨x, hx⟩
  revert hx
  revert x
  decide

theorem norm_seven : ‖(7 : ℚ_[7])‖ = (7 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 7))

theorem parameter :
    ∃ t : ℚ_[7], t ≠ 0 ∧ 3 * (7 : ℚ_[7]) * t^2 = -(7 : ℚ_[7]) := by
  have h : ‖1 - (-3 / 4 : ℚ_[7])‖ < 1 := by
    rw [show (1 - -3 / 4 : ℚ_[7]) = 7 / 2^2 by norm_num, norm_div, norm_seven,
      norm_pow, Local.norm_two_seven]
    norm_num
  obtain ⟨y, e⟩ := Local.square_of_near_one Local.norm_two_seven h
  have hy : y ≠ 0 := by
    intro h₀
    rw [h₀] at e
    norm_num at e
  refine ⟨2 * y / 3, by exact div_ne_zero (mul_ne_zero (by norm_num) hy) (by norm_num), ?_⟩
  rw [div_pow, mul_pow, e]
  norm_num

/-- The rank-six normal form over the local field, with exactly this
choice of signed auxiliaries. -/
abbrev sevenModel := six (7 : ℚ_[7]) (-(7 : ℚ_[7]))

abbrev factor := Block (7 : ℚ_[7])

theorem ramified :
    Nonempty (CliffordAlgebra.even sevenModel ≃ₐ[ℚ_[7]] factor × factor) ∧
    (∀ x : D (7 : ℚ_[7]), x ≠ 0 → IsUnit x) := by
  obtain ⟨t, ht, e⟩ := parameter
  exact ⟨⟨splitCentre e (by norm_num) ht⟩, Local.quaternion_division nonresidue (by simpa using norm_seven)⟩

end Spin

end

end TruthMines.SevenMonodromy
