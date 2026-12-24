module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.TraceForms

/-!
# A rational totally isotropic plane after the norm-eleven twist
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification TruthMines.MixedRamification.KS
open scoped TensorProduct
open Matrix
open scoped Matrix



private def isoCols : Rect 6 2 := Entries.read 6 2
  [[7,-6],[1,6],[13,7],[-6,-6],[0,-15],[-11,-6]]

private theorem isotropic : isoColsᵀ * target * isoCols = 0 := by
  apply Entries.ext
  rw [Entries.product_eval,Entries.product_eval]
  decide +kernel

theorem witt_plane : ∃ f : (Fin 2 → ℚ) →ₗ[ℚ] Six, Function.Injective f ∧
    ∀ z, form ℚ target (f z) = 0 := by
  let L := isoCols.map (Int.castRingHom ℚ)
  refine ⟨L.mulVecLin,?_,fun z => ?_⟩
  · intro x y h
    have h₀ : L 1 0 = 1 := by change ((1 : ℤ) : ℚ) = _;norm_num
    have h₁ : L 1 1 = 6 := by change ((6 : ℤ) : ℚ) = _;norm_num
    have h₂ : L 4 0 = 0 := by change ((0 : ℤ) : ℚ) = _;norm_num
    have h₃ : L 4 1 = -15 := by change ((-15 : ℤ) : ℚ) = _;norm_num
    have e := congrFun h 1
    have e' := congrFun h 4
    simp only [mulVecLin_apply,mulVec,dotProduct,Fin.sum_univ_two,h₀,h₁,h₂,h₃] at e e'
    funext i
    fin_cases i <;> norm_num at * <;> linarith
  · have hi : Lᵀ * scalar ℚ target * L = 0 := by
      have e := congrArg (fun A : Sq 2 => A.map (Int.castRingHom ℚ)) isotropic
      rw [Matrix.map_mul,Matrix.map_mul] at e
      refine e.trans ?_
      ext i j
      simp
    rw [mulVecLin_apply,form_apply]
    calc
      _ = (z ᵥ* Lᵀ) ⬝ᵥ scalar ℚ target *ᵥ (L *ᵥ z) := by rw [vecMul_transpose]
      _ = 0 := by rw [← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
        hi,zero_mulVec,dotProduct_zero]

end

end TruthMines.ElevenTwist
