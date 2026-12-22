module

public import TruthMines.Core.Complexity.ArithmeticCircuit.MatrixPolynomial.Horner
public import Mathlib.Data.Nat.Sqrt

/-!
# Paterson–Stockmeyer blocked Horner evaluation at a supplied real matrix

Algorithm B of Paterson and Stockmeyer (1973), §3.2, in its matrix
interpretation. There is one arithmetic DAG per degree bound and block
width, independent of the matrix size and supplied data.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.PatersonStockmeyer

open scoped BigOperators

/-- The actual DAG extension of the shared power chain by the block
and Horner gates. -/
noncomputable def build (d k : ℕ) :
    Added (powers (d + 1) k).dag (nested (d + 1) k (d / k) 0)
      (2 * k * (d / k + 1) + 2 * (d / k)) (d / k) :=
  let P := powers (d + 1) k
  appendHorner P.dag P.outs P.value (d / k) 0

/-- Unit-gate representation operates directly on the supplied matrix and
supplied scalar coefficient ports. -/
noncomputable def circuit (d k : ℕ) : ArithmeticCircuit ℝ (Inputs (d + 1)) :=
  let H := build d k
  ⟨H.toDagExt.size, H.toDagExt.dag, H.out⟩

/-- All numerical gates, including the cheap coefficient scales and sums,
are counted. -/
theorem size_circuit (d k : ℕ) :
    (circuit d k).size ≤ (k - 1) + 2 * k * (d / k + 1) + 2 * (d / k) := by
  have h := (build d k).work_le
  have h' := h.trans (Nat.add_le_add_right (powers (d + 1) k).work_eq.le
    (2 * k * (d / k + 1) + 2 * (d / k)))
  simpa only [circuit, Nat.add_assoc] using h'

/-- True matrix multiplication gates: at most k−1 for the shared lowercase
powers (including the giant-step base) and ⌊d/k⌋ for the Horner stages. -/
theorem matrixProducts_circuit (d k : ℕ) :
    matrixProducts (circuit d k).dag ≤ (k - 1) + d / k :=
  (build d k).prod_le.trans
    (Nat.add_le_add_right (powers (d + 1) k).product_le (d / k))

/-- Exact output polynomial on the actual gate array, independent of all
numerical inputs. -/
theorem circuit_polynomial (d k : ℕ) (hk : 0 < k) :
    (circuit d k).eval =
      ∑ i : Fin (d + 1), MvPolynomial.X (some i) * matrixX (d + 1) ^ (i : ℕ) :=
  (build d k).value.trans (nested_complete d k hk)

/-- Execute the same physical circuit on each given real coefficient vector
and each supplied real square matrix. -/
theorem evaluate_supplied (d k : ℕ) (hk : 0 < k)
    {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (coeff : Fin (d + 1) → ℝ) :
    suppliedValue A coeff (circuit d k) =
      Polynomial.aeval A
        (∑ i : Fin (d + 1), Polynomial.C (coeff i) * Polynomial.X ^ (i : ℕ)) := by
  change Polynomial.aeval A (specialize coeff (circuit d k).eval) = _
  rw [circuit_polynomial d k hk]
  congr 1
  simp [matrixX]

/-- Paterson–Stockmeyer Algorithm B, with the explicit count at every
positive block width, including incomplete final blocks. -/
theorem supplied : SuppliedMatrixPolynomial := by
  intro d k hk
  exact ⟨circuit d k, matrixProducts_circuit d k, size_circuit d k,
    fun _ _ _ A coeff => evaluate_supplied d k hk A coeff⟩

/-- The same arithmetic graph, using ordinary Mathlib polynomial
coefficients and native evaluation at the supplied matrix. -/
theorem evaluate_polynomial (p : Polynomial ℝ) (k : ℕ) (hk : 0 < k)
    {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) :
    suppliedValue A (fun i => p.coeff i.val) (circuit p.natDegree k) =
      Polynomial.aeval A p := by
  rw [evaluate_supplied p.natDegree k hk]
  congr 1
  symm
  refine p.as_sum_range_C_mul_X_pow.trans ?_
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

/-- The classical square-root budget holds for all degrees, including the
constant case, with no hypotheses on coefficient values. -/
theorem matrixProducts_sqrt (d : ℕ) :
    matrixProducts (circuit d (Nat.sqrt d + 1)).dag ≤ 2 * Nat.sqrt d := by
  have h : d / (Nat.sqrt d + 1) < Nat.sqrt d + 1 :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (Nat.lt_succ_sqrt _)
  have hb := matrixProducts_circuit d (Nat.sqrt d + 1)
  omega

/-- Linear total gate count at the same width as the square-root product
bound. No scalar multiplication or matrix addition is omitted here. -/
theorem size_sqrt (d : ℕ) :
    (circuit d (Nat.sqrt d + 1)).size ≤ 2 * d + 5 * Nat.sqrt d + 2 := by
  let k := Nat.sqrt d + 1
  have hlt : d / k < k :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (Nat.lt_succ_sqrt _)
  have hd : k * (d / k) ≤ d := by simpa [Nat.mul_comm] using Nat.div_mul_le_self d k
  have hb := size_circuit d k
  rw [Nat.mul_succ, Nat.mul_assoc 2 k (d / k)] at hb
  change (circuit d k).size ≤ 2 * d + 5 * Nat.sqrt d + 2
  omega

end TruthMines.Core.Complexity.DivisionFree.PatersonStockmeyer
