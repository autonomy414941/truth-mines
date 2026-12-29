module

public import TruthMines.Results.UniformSquarefree.Product

/-! # A lower bound for the Euler product uniform in the coefficients -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

/-- No fixed prime power gives positive density with a subpolynomial reciprocal. -/
theorem density_lower (d : ℕ) {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (f : ℤ[X]) (H : ℝ), f.natDegree ≤ d →
      (f.map (algebraMap ℤ ℚ)).Separable → Bounded f H → 1 ≤ H → Admissible f k →
      c ≤ H^ε * density f k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨L,A,hA,h⟩ := uniform_witness d (show 0 < r by omega) he
  obtain ⟨b,hb,hb'⟩ := baseline d
  let R := (cut d).factorial
  have hR : 0 < R := Nat.factorial_pos _
  have hx : 0 < A * 2^L * (R : ℝ) := by positivity
  obtain ⟨B,hB,hu⟩ := SmallCost.height (prime_cost (cost_ge d (r+1))) hx L he
  refine ⟨b/B,div_pos hb hB,?_⟩
  intro f H hd hf hbd hH ha
  have hi : Input f d 1 (2 * H) :=
    ⟨hd,hf.squarefree,fun i => (hbd i).trans (by linarith),Nat.one_pos,
      by rw [Nat.cast_one]; linarith⟩
  obtain ⟨D,hD,hs,ht,_⟩ := h hi
  have hd' : ((D*R : ℕ) : ℝ) ≤ A * 2^L * R * H^L := by
    rw [Nat.cast_mul]
    rw [mul_pow] at hs
    exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
  have hf' : Simple f := hf
  have hn := (density_pos_iff (frequencies hf' hk)).mpr ha
  rw [div_le_iff₀ hB,mul_comm _ B,← mul_assoc]
  exact (compare_product hf' hd hk ha hD ht hb').trans
    (mul_le_mul_of_nonneg_right (hu hH (Nat.mul_pos hD hR) hd') hn.le)

end UniformSquarefree
