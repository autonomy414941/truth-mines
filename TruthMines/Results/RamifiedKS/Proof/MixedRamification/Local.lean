module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Division
public import Mathlib.Tactic.NormNum.Prime

/-!
# Two nonsquare tests and three square roots

Both local quaternion factors use two as the unramified parameter.
The square roots provide the two central characters of each algebra
and isotropic four-spaces in the ambient form.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Local

theorem residue_three : ¬ IsSquare (2 : ZMod 3) := by
  rintro ⟨x, hx⟩
  revert hx
  revert x
  decide

theorem residue_five : ¬ IsSquare (2 : ZMod 5) := by
  rintro ⟨x, hx⟩
  revert hx
  revert x
  decide

theorem unit_three : ‖(2 : ℚ_[3])‖ = 1 := by
  have he : PadicInt.toZMod (2 : ℤ_[3]) ≠ 0 := by rw [map_ofNat]; decide
  rw [← coe_two, norm_one_of_residue he]

theorem unit_five : ‖(2 : ℚ_[5])‖ = 1 := by
  have he : PadicInt.toZMod (2 : ℤ_[5]) ≠ 0 := by rw [map_ofNat]; decide
  rw [← coe_two, norm_one_of_residue he]

theorem norm_three : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 3))

theorem norm_six : ‖(6 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
  rw [show (6 : ℚ_[3]) = 2*3 by norm_num, norm_mul, unit_three, norm_three, one_mul]

theorem norm_five : ‖(5 : ℚ_[5])‖ = (5 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 5))

theorem minus_five : ∃ t : ℚ_[3], t^2 = -5 := by
  apply square_of_near_one unit_three
  rw [show (1 - -5 : ℚ_[3]) = 6 by norm_num, norm_six]
  norm_num

theorem minus_two : ∃ t : ℚ_[3], t^2 = -2 := by
  apply square_of_near_one unit_three
  rw [show (1 - -2 : ℚ_[3]) = 3 by norm_num, norm_three]
  norm_num

theorem minus_one : ∃ t : ℚ_[5], t^2 = -1 := by
  have h : ‖1 - (-1 / 4 : ℚ_[5])‖ < 1 := by
    rw [show (1 - -1 / 4 : ℚ_[5]) = 5 / 2^2 by norm_num, norm_div, norm_five,
      norm_pow, unit_five]
    norm_num
  obtain ⟨y, e⟩ := square_of_near_one unit_five h
  exact ⟨2*y, by rw [mul_pow, e]; norm_num⟩

end Local

end

end TruthMines.MixedRamification
