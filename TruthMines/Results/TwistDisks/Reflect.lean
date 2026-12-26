module

public import TruthMines.Results.TwistDisks.Dual

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Reflect the entire sum in each parity

A cross multiplication of the functional equations keeps the phase of
the gamma quotient common to all characters in the block. It also avoids
dividing by a completed value at a zero.
-/

open scoped ComplexConjugate

variable {F : Family 3} {q : ℕ} {b : Bool}

private theorem common (h : spectral F) {x y : Twist} (hx : x ∈ block q b)
    (hy : y ∈ block q b) (z : ℂ) : ordinaryFactor F x z = ordinaryFactor F y z := by
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have hp : x.χ.Even ↔ y.χ.Even := by simpa using hx'.trans hy'.symm
  obtain ⟨h₁,h₂⟩ := h x y ((mem_level.mp hx).trans (mem_level.mp hy).symm) hp
  rw [ordinaryFactor,ordinaryFactor,h₁,h₂]

private theorem cross (hf : F.Admissible) (ha : ∀ x, x ∈ F.twists) (h : spectral F)
    {x y : Twist} (hx : x ∈ block q b) (hy : y ∈ block q b) (m : ℕ) (z : ℂ) :
    x.χ m * F.L x z * (F.root y * conj (F.L y (1-conj z))) =
      dual F m (1-conj z) x * F.L y z := by
  simp only [dual,familyL_eq,Pi.mul_apply,map_mul,common h hx hy]
  rw [hf.reflection x (ha x) z,hf.reflection y (ha y) z]
  ring

theorem reflect_block (hf : F.Admissible) (ha : ∀ x, x ∈ F.twists) (h : spectral F)
    {R : ℝ} (hR : 0 < R) (hr : reflects F R (1/2)) (q : ℕ) (b : Bool)
    (m : ℕ) (z : ℂ) (hz : -1 ≤ z.re) (hz' : z.re ≤ 0) :
    ‖∑ x ∈ block q b, x.χ m * F.L x z‖ ≤
      R * ((q:ℝ) * (1+|z.im|)) ^ (3 * (1/2-z.re)) *
        ‖∑ x ∈ block q b, dual F m (1-conj z) x‖ := by
  by_cases h₀ : ∀ x ∈ block q b, F.L x (1-conj z) = 0
  · rw [sum_eq_zero,norm_zero]
    · positivity
    intro x hx
    have he := hr x (ha x) z hz (by linarith)
    rw [h₀ x hx,norm_zero,mul_zero] at he
    rw [norm_le_zero_iff.mp he,mul_zero]
  push Not at h₀
  obtain ⟨y,hy,hy'⟩ := h₀
  have he : (∑ x ∈ block q b, x.χ m * F.L x z) * (F.root y * conj (F.L y (1-conj z))) =
      (∑ x ∈ block q b, dual F m (1-conj z) x) * F.L y z := by
    rw [sum_mul,sum_mul]
    exact sum_congr rfl fun x hx => cross hf ha h hx hy m z
  have hs := congrArg norm he
  rw [norm_mul,norm_mul,norm_conj,hf.unit y (ha y),one_mul,norm_mul] at hs
  have hu := hr y (ha y) z hz (by linarith)
  rw [mem_level.mp (mem_filter.mp hy).1,show ((3:ℕ):ℝ) = 3 by norm_num] at hu
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hy')
  rw [hs,mul_right_comm _ (‖∑ x ∈ block q b, dual F m (1-conj z) x‖),mul_comm]
  exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

end TruthMines.Results.TwistDisks
