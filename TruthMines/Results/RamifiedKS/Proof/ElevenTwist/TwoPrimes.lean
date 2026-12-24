module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Section
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Prime

/-!
# Local obstructions at two odd primes and a common splitting polarization

Both primes give a split centre and matrix algebras over a division
quaternion algebra. The new trace form contains a rational isotropic plane.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


open Local

private theorem obstruction {p : ℕ} [Fact p.Prime] (h₂ : ¬ IsSquare (2 : ZMod p))
    (h : ‖(66 : ℚ_[p])‖ = (p : ℝ)⁻¹)
    (he : ∃ t : ℚ_[p], t^2 = -95) : Spin.Ramified p 66 resonant := by
  obtain ⟨t,e⟩ := he
  have ht : t/2 ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    intro h
    rw [h] at e
    norm_num at e
  apply Spin.ramified_of_normal (diagonalize _) h₂ _ _ ht
  · rw [div_pow,e]
    norm_num
  · simpa using h
  · norm_num

private theorem unit {p n : ℕ} [Fact p.Prime] (h : (n : ZMod p) ≠ 0) :
    ‖(n : ℚ_[p])‖ = 1 := by
  rw [← PadicInt.coe_natCast, norm_one_of_residue]
  rwa [map_natCast]

theorem atThree : Spin.Ramified 3 66 resonant := by
  apply obstruction residue_three
  · have hu := unit (p := 3) (n := 22) (by decide)
    norm_num only [Nat.cast_ofNat] at hu
    rw [show (66 : ℚ_[3]) = 22*3 by norm_num,norm_mul,hu,norm_three,one_mul]
    norm_num
  · apply square_of_near_one unit_three
    rw [show (1 - -95 : ℚ_[3]) = 2^5*3 by norm_num,norm_mul,norm_pow,unit_three,norm_three]
    norm_num

theorem atEleven : Spin.Ramified 11 66 resonant := by
  refine obstruction two_nonsquare ?_ central_character
  have hu := unit (p := 11) (n := 6) (by decide)
  norm_num only [Nat.cast_ofNat] at hu
  rw [show (66 : ℚ_[11]) = 6*11 by norm_num,norm_mul,hu,norm_eleven,one_mul]
  norm_num

private def isoCols : Rect 6 2 := Entries.read 6 2
  [[133, -7],
   [-3, -1],
   [-8, -32],
   [2, 52],
   [-1, -120],
   [-19, 30]]

private theorem isotropic : isoColsᵀ * cleared * isoCols = 0 := by
  apply Entries.ext
  rw [Entries.product_eval,Entries.product_eval]
  decide +kernel

theorem witt_plane : ∃ f : (Fin 2 → ℚ) →ₗ[ℚ] Six, Function.Injective f ∧
    ∀ z, form ℚ cleared (f z) = 0 := by
  let L := isoCols.map (Int.castRingHom ℚ)
  refine ⟨L.mulVecLin,?_,fun z => ?_⟩
  · intro x y h
    have h₀ : L 1 0 = -3 := by change ((-3 : ℤ) : ℚ) = _; norm_num
    have h₁ : L 1 1 = -1 := by change ((-1 : ℤ) : ℚ) = _; norm_num
    have h₂ : L 4 0 = -1 := by change ((-1 : ℤ) : ℚ) = _; norm_num
    have h₃ : L 4 1 = -120 := by change ((-120 : ℤ) : ℚ) = _; norm_num
    have e := congrFun h 1
    have e' := congrFun h 4
    simp only [mulVecLin_apply,mulVec,dotProduct,Fin.sum_univ_two,h₀,h₁,h₂,h₃] at e e'
    funext i
    fin_cases i <;> norm_num at * <;> linarith
  · have hi : Lᵀ * scalar ℚ cleared * L = 0 := by
      have e := congrArg (fun A : Sq 2 => A.map (Int.castRingHom ℚ)) isotropic
      rw [Matrix.map_mul,Matrix.map_mul] at e
      refine e.trans ?_
      ext i j
      simp
    rw [mulVecLin_apply,form_apply]
    calc
      _ = (z ᵥ* Lᵀ) ⬝ᵥ scalar ℚ cleared *ᵥ (L *ᵥ z) := by rw [vecMul_transpose]
      _ = 0 := by rw [← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
        hi,zero_mulVec,dotProduct_zero]

end Bend

end

end TruthMines.ElevenTwist
