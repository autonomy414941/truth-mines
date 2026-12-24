module

public import TruthMines.Core.Complexity.ArithmeticCircuit.MatrixPolynomial.Powers
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Exact coefficient grouping for blocked Horner evaluation

The top block may be incomplete. Missing degree positions are literal zeros,
not inputs. The usual row-major Fin product equivalence identifies the padded
blocks with the original monomial order.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.PatersonStockmeyer

open scoped BigOperators

/-- Supply the original coefficient at a present position, and otherwise a
literal zero. -/
def coefficientAtom (n i : ℕ) : Fin n ⊕ ℝ :=
  if h : i < n then .inl ⟨i, h⟩ else .inr 0

/-- Formal value of the padded coefficient port. -/
noncomputable def coefficient (n i : ℕ) : MvPolynomial (Inputs n) ℝ :=
  Sum.elim (fun j => MvPolynomial.X (some j)) MvPolynomial.C (coefficientAtom n i)

lemma coefficient_of_lt {n i : ℕ} (h : i < n) :
    coefficient n i = MvPolynomial.X (some ⟨i, h⟩) := by
  simp [coefficient, coefficientAtom, h]

lemma coefficient_of_ge {n i : ℕ} (h : n ≤ i) :
    coefficient n i = 0 := by
  simp [coefficient, coefficientAtom, Nat.not_lt.mpr h]

/-- A block of at most k consecutive actual coefficients, in powers of X
starting at zero. -/
noncomputable def block (n k j : ℕ) : MvPolynomial (Inputs n) ℝ :=
  ∑ r : Fin k, coefficient n (j * k + r) * matrixX n ^ (r : ℕ)

/-- Evaluate b+1 blocks beginning at j, by the ordinary Horner recurrence
with base X^k. -/
noncomputable def nested (n k : ℕ) : ℕ → ℕ → MvPolynomial (Inputs n) ℝ
  | 0, j => block n k j
  | b + 1, j => nested n k b (j + 1) * matrixX n ^ k + block n k j

private theorem nested_sum (n k b j : ℕ) :
    nested n k b j =
      ∑ i : Fin (b + 1), block n k (j + i) * (matrixX n ^ k) ^ (i : ℕ) := by
  induction b generalizing j with
  | zero => simp [nested]
  | succ b ih =>
    rw [nested, ih, Finset.sum_mul]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_zero, pow_zero, mul_one, Fin.val_succ]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, ← pow_succ]
    congr 2
    omega

private theorem nested_reindex (n k b : ℕ) :
    nested n k b 0 =
      ∑ i : Fin ((b + 1) * k), coefficient n i * matrixX n ^ (i : ℕ) := by
  rw [nested_sum]
  simp only [Nat.zero_add, block, Finset.sum_mul]
  rw [← Fintype.sum_prod_type (fun z : Fin (b + 1) × Fin k =>
    coefficient n (z.1.val * k + z.2.val) * matrixX n ^ z.2.val *
      (matrixX n ^ k) ^ z.1.val)]
  apply Fintype.sum_equiv finProdFinEquiv
  rintro ⟨j, r⟩
  change coefficient n (j.val * k + r.val) * matrixX n ^ r.val *
    (matrixX n ^ k) ^ j.val = coefficient n (r.val + k * j.val) *
    matrixX n ^ (r.val + k * j.val)
  rw [show j.val * k + r.val = r.val + k * j.val by ac_rfl,
    mul_assoc, ← pow_mul, ← pow_add]

private theorem sum_padded {n N : ℕ} (h : n ≤ N) :
    (∑ i : Fin N, coefficient n i * matrixX n ^ (i : ℕ)) =
      ∑ i : Fin n, MvPolynomial.X (some i) * matrixX n ^ (i : ℕ) := by
  calc
    _ = ∑ j ∈ Finset.range N, coefficient n j * matrixX n ^ j := by
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j hj
      simp [Finset.mem_range.mp hj]
    _ = ∑ j ∈ Finset.range n, coefficient n j * matrixX n ^ j := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr h)
      intro j _ hj
      have hj' : n ≤ j := Nat.le_of_not_gt (by simpa using hj)
      simp [coefficient_of_ge hj']
    _ = _ := by
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j hj
      have h' := Finset.mem_range.mp hj
      simp [h', coefficient_of_lt h']

/-- All padded Horner blocks agree with the supplied dense coefficient
polynomial, also when the final block has fewer than k coefficients. -/
theorem nested_complete (d k : ℕ) (hk : 0 < k) :
    nested (d + 1) k (d / k) 0 =
      ∑ i : Fin (d + 1), MvPolynomial.X (some i) * matrixX (d + 1) ^ (i : ℕ) := by
  rw [nested_reindex]
  exact sum_padded (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)))

end TruthMines.Core.Complexity.DivisionFree.PatersonStockmeyer
