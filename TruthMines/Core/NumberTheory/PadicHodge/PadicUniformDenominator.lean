module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Uniform denominators on compact adic-valued images

A single power of the coefficient prime brings the image of any
continuous function from a compact space into the integral unit ball.
This scalar fact is shared by the rank-one Tate lattice and arbitrary
finite free adic lattices.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open scoped Padic

set_option autoImplicit false

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem padicUniformPower {D : Type} [TopologicalSpace D] [CompactSpace D]
    (f : D → ℚ_[ℓ]) (hf : Continuous f) :
    ∃ n : ℕ, ∀ g, ‖(ℓ : ℚ_[ℓ])^n * f g‖ ≤ 1 := by
  obtain ⟨C,hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  let B := max C 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hB)
    (Padic.norm_p_lt_one (p := ℓ))
  refine ⟨n,fun g => ?_⟩
  rw [norm_mul, norm_pow]
  have hbound : ‖f g‖ ≤ B := (hC _ ⟨g,rfl⟩).trans (le_max_left _ _)
  calc
    ‖(ℓ : ℚ_[ℓ])‖^n * ‖f g‖ ≤ ‖(ℓ : ℚ_[ℓ])‖^n * B :=
      mul_le_mul_of_nonneg_left hbound (pow_nonneg (norm_nonneg _) _)
    _ ≤ 1 := (lt_div_iff₀ hB).1 hn |>.le

end TruthMines.Core.NumberTheory.PadicHodge
