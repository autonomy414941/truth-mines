module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Ring

/-! # Iteration of augmentation-matched cyclic transfers

The rank-step exponent formula used by the existing elementary-abelian and
cyclic-power transfer proofs. The recurrence law requires p ≥ 2.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.GroupTheory

/-- Closed exponent formula, satisfying the recurrence E ↦ p E + 2 when p ≥ 2. -/
def augmentationTransferExponent (p e m : ℕ) : ℕ :=
  p ^ m * e + 2 * ((p ^ m - 1) / (p - 1))

theorem augmentationTransferExponent_zero (p e₂ : ℕ) :
    augmentationTransferExponent p e₂ 0 = e₂ := by
  simp [augmentationTransferExponent]

/-- One additional cyclic transfer step multiplies the previous exponent by p and adds two. -/
theorem augmentationTransferExponent_succ {p : ℕ} (hp : 2 ≤ p) (e m : ℕ) :
    augmentationTransferExponent p e (m + 1) =
      p * augmentationTransferExponent p e m + 2 := by
  unfold augmentationTransferExponent
  rw [← Nat.geomSum_eq hp (m + 1), ← Nat.geomSum_eq hp m, Finset.sum_range_succ']
  simp_rw [pow_succ', pow_zero, ← Finset.mul_sum]
  ring

end TruthMines.Core.GroupTheory
