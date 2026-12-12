import TruthMines.HadamardMaximalDeterminant.RationalFrame

/-!
# A Gram obstruction for Type I near-Hadamard designs

Lin and Phoa (2016), equations (3.2) and the definition following it, give
the Type I Gram pattern in order 4t + 2. Split the rows of each of the two
large blocks by parity, putting the even positions before the odd ones.
The resulting four classes of size t have Gram matrix 4t I + P ⊗ J,
where P is `pattern` below. Only one of the two border rows is needed.

The two alternating directions have twice the ordinary eigenvalue. Mixing
them by a rational matrix with orthogonal rows of squared length 1/2
removes this discrepancy. Projecting the border row off the core then gives
4t + 1 rational orthogonal vectors with common squared length 4t. This
forces t to be a sum of two squares without any commutation hypothesis.
-/

set_option autoImplicit false

namespace TruthMines.HadamardMaximalDeterminant.TypeI

open Matrix RationalFrame

variable {t : ℕ}

def pattern : Matrix (Fin 4) (Fin 4) ℚ :=
  !![2, -2, 0, 0; -2, 2, 0, 0; 0, 0, 2, -2; 0, 0, -2, 2]

/-- Row inner products in the two large blocks, after the parity permutation. -/
def CoreGram (X : Fin 4 × Fin t → Columns t → ℚ) : Prop :=
  ∀ i j k l, X (i, k) ⬝ᵥ X (j, l) =
    (if i = j then (if k = l then 4 * (t : ℚ) else 0) else 0) + pattern i j

/-- Rational representability of the Type I pattern with one border row deleted.
The remaining border can have either sign of its nonzero correlations. -/
def PartialGram (t : ℕ) : Prop :=
  ∃ (X : Fin 4 × Fin t → Columns t → ℚ) (z : Columns t → ℚ) (c : ℚ),
    CoreGram X ∧ z ⬝ᵥ z = 4 * (t : ℚ) + 2 ∧ c ^ 2 = 4 ∧
    ∀ i k, z ⬝ᵥ X (i, k) = ![c, c, 0, 0] i

private def weights : Matrix (Fin 4) (Fin 4) ℚ :=
  !![-1, 1, 1, -1; 1, -1, -1, 1; -1, 1, -1, 1; 1, -1, 1, -1]

private theorem weights_pattern (i j : Fin 4) :
    ∑ a, weights i a * ((if a = j then 4 else 0) + pattern a j) = 8 * weights i j := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_four, weights, pattern]

private theorem weights_dot (i j : Fin 4) :
    ∑ a, weights j a * (2 * weights i a) = 4 * pattern i j := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_four, weights, pattern]

private theorem weights_symm (i j : Fin 4) :
    pattern i j + 2 * weights i j + 2 * weights j i + pattern i j = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [weights, pattern]

private def total (X : Fin 4 × Fin t → Columns t → ℚ) (i : Fin 4) : Columns t → ℚ :=
  ∑ k, X (i, k)

private theorem total_dot {X : Fin 4 × Fin t → Columns t → ℚ} (hg : CoreGram X)
    (i j : Fin 4) (l : Fin t) :
    total X i ⬝ᵥ X (j, l) = (t : ℚ) * ((if i = j then 4 else 0) + pattern i j) := by
  unfold total
  unfold CoreGram at hg
  rw [sum_dotProduct]
  by_cases h : i = j <;> simp [hg, Finset.sum_add_distrib, h]
  ring

private def correction (X : Fin 4 × Fin t → Columns t → ℚ) (i : Fin 4) : Columns t → ℚ :=
  (4 * (t : ℚ))⁻¹ • ∑ a, weights i a • total X a

private theorem correction_dot {X : Fin 4 × Fin t → Columns t → ℚ}
    (ht : (t : ℚ) ≠ 0) (hg : CoreGram X) (i j : Fin 4) (l : Fin t) :
    correction X i ⬝ᵥ X (j, l) = 2 * weights i j := by
  simp only [correction, smul_dotProduct, sum_dotProduct, smul_eq_mul, total_dot hg]
  simp_rw [mul_left_comm (weights i _) (t : ℚ)]
  rw [← Finset.mul_sum, weights_pattern]
  field_simp
  ring

private theorem correction_pair {X : Fin 4 × Fin t → Columns t → ℚ}
    (ht : (t : ℚ) ≠ 0) (hg : CoreGram X) (i j : Fin 4) :
    correction X i ⬝ᵥ correction X j = pattern i j := by
  conv_lhs => rhs; unfold correction
  simp only [dotProduct_smul, dotProduct_sum, smul_eq_mul, total, correction_dot ht hg,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [mul_left_comm (weights j _) (t : ℚ)]
  rw [← Finset.mul_sum, weights_dot]
  field_simp

private theorem corrected_gram {X : Fin 4 × Fin t → Columns t → ℚ}
    (ht : (t : ℚ) ≠ 0) (hg : CoreGram X) (i j : Fin 4) (k l : Fin t) :
    (X (i,k) + correction X i) ⬝ᵥ (X (j,l) + correction X j) =
      if (i,k) = (j,l) then 4 * (t : ℚ) else 0 := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, hg, dotProduct_comm (X (i,k)),
    correction_dot ht hg, correction_dot ht hg, correction_pair ht hg]
  have hw := weights_symm i j
  simp only [Prod.mk.injEq, ite_and]
  linarith

/-- Type I forces the sum-of-two-squares condition already at the level of
a rational Gram factorization of all but one row. -/
theorem sum_two_squares (ht : 0 < t) (h : PartialGram t) :
    ∃ a b : ℕ, t = a ^ 2 + b ^ 2 := by
  obtain ⟨X, z, c, hg, hz, hc, hb⟩ := h
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  let r := z - (c / (4 * (t : ℚ))) • (total X 0 + total X 1)
  have hr (j : Fin 4) (k : Fin t) : r ⬝ᵥ X (j,k) = 0 := by
    simp only [r, sub_dotProduct, smul_dotProduct, add_dotProduct, smul_eq_mul,
      hb, total_dot hg]
    fin_cases j <;> norm_num [pattern] <;> field_simp <;> ring
  have hs (j : Fin 4) : r ⬝ᵥ total X j = 0 := by
    simp [total, dotProduct_sum, hr]
  have hrz : r ⬝ᵥ z = 4 * (t : ℚ) := by
    rw [dotProduct_comm]
    simp only [r, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_add, hz, total,
      dotProduct_sum, hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    field_simp
    nlinarith
  have hrr : r ⬝ᵥ r = 4 * (t : ℚ) := by
    conv_lhs => rhs; unfold r
    rw [dotProduct_sub, hrz, dotProduct_smul, dotProduct_add, hs, hs]
    simp
  apply RationalFrame.sum_two_squares ht
    (fun p => (1/2 : ℚ) • (X p + correction X p.1)) ((1/2 : ℚ) • r)
  · rintro ⟨i,k⟩ ⟨j,l⟩
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, corrected_gram ht' hg]
    split <;> ring
  · rw [smul_dotProduct, dotProduct_smul, hrr, smul_eq_mul, smul_eq_mul]
    ring
  · rintro ⟨i,k⟩
    rw [dotProduct_comm]
    simp [smul_dotProduct, dotProduct_smul, dotProduct_add, hr, correction, dotProduct_sum, hs]

/-- Full Lin–Phoa Type I row Gram pattern in order 4t + 2. Negating
either border row if needed normalizes its nonzero correlations to +2. -/
def HasGram (X : Fin 4 × Fin t → Columns t → ℚ) (z w : Columns t → ℚ) : Prop :=
  CoreGram X ∧ z ⬝ᵥ z = 4 * (t : ℚ) + 2 ∧ w ⬝ᵥ w = 4 * (t : ℚ) + 2 ∧ z ⬝ᵥ w = 0 ∧
  (∀ i k, z ⬝ᵥ X (i,k) = ![2, 2, 0, 0] i) ∧ (∀ i k, w ⬝ᵥ X (i,k) = ![0, 0, 2, 2] i)

theorem HasGram.partial {X : Fin 4 × Fin t → Columns t → ℚ} {z w : Columns t → ℚ}
    (h : HasGram X z w) : PartialGram t :=
  ⟨X, z, 2, h.1, h.2.1, by norm_num, h.2.2.2.2.1⟩

end TruthMines.HadamardMaximalDeterminant.TypeI
