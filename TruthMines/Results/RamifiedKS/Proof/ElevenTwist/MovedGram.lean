module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Moving

/-!
# Integral realizations inside both of the marked eight-spaces

Each polynomial coefficient is checked by evaluation in ℤ.
The identities include the mixed terms of the two moving axes.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

private theorem eight_left : Moves eight origin leftOne leftTwo A middle := by
  constructor <;> apply Entries.ext <;> simp only [add_eval,product_eval] <;> decide +kernel

private theorem eight_right : Moves eight variation rightOne rightTwo B B := by
  constructor <;> apply Entries.ext <;> simp only [add_eval,product_eval] <;> decide +kernel

private theorem eight_together : Together eight := by
  constructor <;> apply Entries.ext <;> simp only [add_eval,product_eval] <;> decide +kernel

theorem eight_gram (t n : ℕ) : (moving t n)ᵀ * eight * moving t n =
    Q (height t) (n^2 * height t) := by
  exact moving_gram (by apply Entries.ext; decide +kernel)
    eight_left eight_right eight_together t n


private theorem scaled_left : Moves scaled origin leftOne leftTwo C middleTwist := by
  constructor <;> apply Entries.ext <;> simp only [add_eval,product_eval] <;> decide +kernel

private theorem scaled_right : Moves scaled variation rightOne rightTwo D D := by
  constructor <;> apply Entries.ext <;> simp only [add_eval,product_eval] <;> decide +kernel

private theorem scaled_together : Together scaled := by
  constructor <;> apply Entries.ext <;> simp only [add_eval,product_eval] <;> decide +kernel

theorem scaled_gram (t n : ℕ) : (moving t n)ᵀ * scaled * moving t n =
    R (height t) (n^2 * height t) := by
  exact moving_gram (by apply Entries.ext; decide +kernel)
    scaled_left scaled_right scaled_together t n

theorem commutes (t n : ℕ) : squareRoot * moving t n = moving t n * root := by
  simp only [moving,leftPart,rightPart,poly,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul]
  have h₀ : squareRoot * origin = origin * root := by
    apply Entries.ext;rw [product_eval,product_eval];decide +kernel
  have h₁ : squareRoot * leftOne = leftOne * root := by
    apply Entries.ext;rw [product_eval,product_eval];decide +kernel
  have h₂ : squareRoot * leftTwo = leftTwo * root := by
    apply Entries.ext;rw [product_eval,product_eval];decide +kernel
  have h₃ : squareRoot * variation = variation * root := by
    apply Entries.ext;rw [product_eval,product_eval];decide +kernel
  have h₄ : squareRoot * rightOne = rightOne * root := by
    apply Entries.ext;rw [product_eval,product_eval];decide +kernel
  have h₅ : squareRoot * rightTwo = rightTwo * root := by
    apply Entries.ext;rw [product_eval,product_eval];decide +kernel
  rw [h₀,h₁,h₂,h₃,h₄,h₅]

end Pencil

end Bend

end

end TruthMines.ElevenTwist
