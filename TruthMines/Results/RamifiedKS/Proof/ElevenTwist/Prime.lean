module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.TraceForms
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Witt

/-!
# A division algebra in both components at eleven

The congruence in TraceForms is applied over the local field.
In the resulting normal form the central character uses the square
root of −95, which exists over the eleven-adic field.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification TruthMines.MixedRamification.KS
open scoped TensorProduct
open Matrix
open scoped Matrix



open Local

scoped instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem two_nonsquare : ¬IsSquare (2 : ZMod 11) := by
  rintro ⟨x,h⟩
  revert h
  revert x
  decide

theorem norm_eleven : ‖(11 : ℚ_[11])‖ = (11 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 11))

theorem norm_factor : ‖(418 : ℚ_[11])‖ = (11 : ℝ)⁻¹ := by
  have h : PadicInt.toZMod (38 : ℤ_[11]) ≠ 0 := by rw [map_ofNat]; decide
  have hu : ‖(38 : ℚ_[11])‖ = 1 := by
    have he : ((38 : ℤ_[11]) : ℚ_[11]) = 38 := by
      simpa only [Nat.cast_ofNat] using PadicInt.coe_natCast (p := 11) 38
    rw [← he,norm_one_of_residue h]
  rw [show (418 : ℚ_[11]) = 38*11 by norm_num,norm_mul,hu,norm_eleven,one_mul]

theorem central_character : ∃ t : ℚ_[11], t^2 = -95 := by
  have he : PadicInt.toZMod (2 : ℤ_[11]) ≠ 0 := by rw [map_ofNat]; decide
  have h₂ : ‖(2 : ℚ_[11])‖ = 1 := by rw [← coe_two,norm_one_of_residue he]
  have hn : PadicInt.toZMod (9 : ℤ_[11]) ≠ 0 := by rw [map_ofNat]; decide
  have h₉ : ‖(9 : ℚ_[11])‖ = 1 := by
    have e : ((9 : ℤ_[11]) : ℚ_[11]) = 9 := by
      simpa only [Nat.cast_ofNat] using PadicInt.coe_natCast (p := 11) 9
    rw [← e,norm_one_of_residue hn]
  have h : ‖1 - (-95 / 4 : ℚ_[11])‖ < 1 := by
    rw [show (1 - -95 / 4 : ℚ_[11]) = 9*11 / 2^2 by norm_num,norm_div,norm_mul,
      norm_eleven,norm_pow,h₂,h₉]
    norm_num
  obtain ⟨y,e⟩ := square_of_near_one h₂ h
  exact ⟨2*y,by rw [mul_pow,e];norm_num⟩

theorem ramified_eleven : Spin.Ramified 11 418 initial := by
  obtain ⟨t,e⟩ := central_character
  have ht : t/38 ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    intro h
    rw [h] at e
    norm_num at e
  apply Spin.ramified_of_normal (diagonalize _) two_nonsquare _ _ ht
  · rw [div_pow,e]
    norm_num
  · simpa using norm_factor
  · norm_num

end

end TruthMines.ElevenTwist
