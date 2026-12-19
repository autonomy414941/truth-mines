import Mathlib

/-! Algebraic anchor-elimination and graph partition checks. This
does not formalize the physical coordinate setup or the Dixon lemma. -/

namespace CollisionGraphEndgame

theorem anchor_cubic {ι : Type*} [Fintype ι] (d m k : ℝ)
    (w del : ι → ℝ) (hd : d ≠ 0)
    (h : m * d * (1 / d^3 - k) +
      (∑ i, w i * ((d^2 + del i) / (2*d))) = 0) :
    ((∑ i, w i) - 2*m*k) * d^3 +
      (∑ i, w i * del i) * d + 2*m = 0 := by
  have hi : ∀ i, w i * ((d^2 + del i) / (2*d)) =
      ((d^2*w i) + w i * del i) / (2*d) := by
    intro i
    ring
  simp_rw [hi] at h
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  field_simp [hd] at h
  linear_combination h


end CollisionGraphEndgame
