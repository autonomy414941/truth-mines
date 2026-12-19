import Mathlib

/-! Arithmetic of the final two-exterior triangle in the depth path.
    The geometric depth-path reduction is not formalized here. -/

namespace WeakExteriorTriangle

/-- The fixed exterior degree sums preclude adjacency of the two
anchor edges on an alternating nonzero depth path. -/
theorem anchors_not_adjacent {K : Type*} [Field K] [CharZero K]
    (p q cross : K) (hp : p + cross = 0) (hq : q + cross = 0)
    (hc : cross ≠ 0) : p + q ≠ 0 := by
  intro hb
  apply hc
  have e : (2 : K) * cross = 0 := by linear_combination hp + hq - hb
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

/-- At the projected mass depth, an earlier exterior label occurs
on two consecutive edges of the selected path. Equal projected
depth sums and one shared coordinate imply equality in both
columns. Ultrametric lower bounds on the third side contradict
its upper bound when it has no projected contribution from that mass. -/
theorem third_side_exceeds_maximum {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G]
    (a₁ a₂ a₃ b₁ b₂ b₃ S mass : G)
    (hm : 0 < mass)
    (h₁ : a₁ + b₁ = S + (mass + mass))
    (h₂ : a₂ + b₂ = S + (mass + mass))
    (hshared : a₁ = a₂ ∨ b₁ = b₂)
    (ha : min a₁ a₂ ≤ a₃) (hb : min b₁ b₂ ≤ b₃) : S < a₃ + b₃ := by
  have hs : a₁ + b₁ = a₂ + b₂ := h₁.trans h₂.symm
  have both : a₁ = a₂ ∧ b₁ = b₂ := by
    rcases hshared with z | w
    · exact ⟨z, add_left_cancel (by simpa only [z] using hs)⟩
    · exact ⟨add_right_cancel (by simpa only [w] using hs), w⟩
  have az : a₁ ≤ a₃ := by simpa only [both.1, min_self] using ha
  have bz : b₁ ≤ b₃ := by simpa only [both.2, min_self] using hb
  have hpos : 0 < mass + mass := add_pos hm hm
  have hlt : S < a₁ + b₁ := by rw [h₁]; exact lt_add_of_pos_right _ hpos
  exact hlt.trans_le (add_le_add az bz)

/-- The half-weight in the exterior gradient rules out a single
selected auxiliary edge once every path coefficient is ±1. -/
theorem no_half_weight (ordinarySum aux : ℤ)
    (ha : aux = 1 ∨ aux = -1) : 2 * ordinarySum ≠ aux := by
  rcases ha with h | h <;> omega

end WeakExteriorTriangle
