module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.Orthogonality
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # Weyl's dimension formula without a singular evaluation

At the identity the true characteristic polynomial is (X−1)^N.
Taylor translation makes the monic remainder coefficient matrix the
binomial evaluation matrix through a unit triangular change of basis.
The existing descending Pochhammer polynomials give its Vandermonde
determinant, yielding the positive dimension formula.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix Polynomial
open Finset Matrix Polynomial
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open SUNWeylIntegration
variable {N : ℕ}

private def remainderAtOne (N k : ℕ) : ℂ[X] :=
  (characterRemainder N k).map (virtualEval (1 : SUN N))

private theorem remainderAtOne_degree (N k : ℕ) :
    (remainderAtOne N k).degree < N := degree_map_le.trans_lt (characterRemainder_degree N k)

private theorem remainderAtOne_eq (N k : ℕ) :
    remainderAtOne N k = X^k %ₘ (X-1)^N := by
  rw [remainderAtOne,characterRemainder_map]
  simp [Matrix.charpoly_one]

private theorem taylor_remainder_coeff (k : ℕ) (i : Fin N) :
    (Polynomial.taylor 1 (remainderAtOne N k)).coeff i.val = (k.choose i.val:ℂ) := by
  rw [remainderAtOne_eq]
  have he := congrArg (fun p : ℂ[X] => Polynomial.taylor 1 p)
    (modByMonic_add_div (X^k : ℂ[X]) ((X-1)^N))
  have ht : (Polynomial.taylor 1 (X-1 : ℂ[X]))^N = X^N := by
    simp only [map_sub,taylor_X,taylor_one,C_1,add_sub_cancel_right]
  simp only [map_add,taylor_mul] at he
  rw [taylor_pow,ht,taylor_X_pow,C_1] at he
  have hc := congrArg (fun p : ℂ[X] => p.coeff i.val) he
  rw [coeff_add,coeff_X_pow_mul',ite_eq_right (not_le_of_gt i.is_lt),add_zero,
    coeff_X_add_one_pow] at hc
  exact hc

private def shiftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i j => (j.val.choose i.val : ℂ))

private theorem shiftMatrix_det (N : ℕ) : (shiftMatrix N).det = 1 := by
  have hu : (shiftMatrix N).IsUpperTriangular := by
    intro i j hij
    change (j.val.choose i.val:ℂ) = 0
    change j.val < i.val at hij
    exact_mod_cast Nat.choose_eq_zero_of_lt hij
  rw [det_of_isUpperTriangular hu]
  simp [shiftMatrix]

private def binomialMatrix (k : Fin N → ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i j => (k j).choose i.val)

private def remainderMatrix (k : Fin N → ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i j => (remainderAtOne N (k j)).coeff i.val)

private theorem shiftMatrix_mul_remainder (hN : 0<N) (k : Fin N → ℕ) :
    shiftMatrix N * remainderMatrix k = binomialMatrix k := by
  ext i j
  let p := remainderAtOne N (k j)
  have hn : p.natDegree < N := by
    by_cases he : p=0
    · simpa [he] using hN
    · exact (natDegree_lt_iff_degree_lt he).mpr (remainderAtOne_degree _ _)
  have hsum : p = ∑ a : Fin N, C (p.coeff a.val) * X^a.val := by
    calc
      p = ∑ a ∈ range N, C (p.coeff a) * X^a := p.as_sum_range_C_mul_X_pow' hn
      _ = _ := (Fin.sum_univ_eq_sum_range (fun a : ℕ => C (p.coeff a) * X^a) N).symm
  have he : (Polynomial.taylor 1 p).coeff i.val = ∑ a : Fin N, p.coeff a.val * (a.val.choose i.val:ℂ) := by
    conv_lhs => rw [hsum]
    simp only [map_sum,taylor_mul,taylor_C,taylor_X_pow,C_1,finsetSum_coeff,coeff_C_mul,
      coeff_X_add_one_pow]
  change (∑ a : Fin N, (a.val.choose i.val : ℂ)*p.coeff a.val) = (k j).choose i.val
  simp_rw [mul_comm (_:ℂ) (p.coeff _)]
  rw [← he]
  exact taylor_remainder_coeff (k j) i

/-- The identity value is the determinant of the binomial coefficients,
with no repeated-eigenvalue division. -/
private theorem schurCharacter_one_binomial_det (hN : 0<N) (k : Fin N → ℕ) :
    schurCharacter k 1 = (binomialMatrix k).det := by
  rw [schurCharacter_apply,← shiftMatrix_mul_remainder hN,det_mul,shiftMatrix_det,one_mul]
  congr 1
  ext i j
  change virtualEval (1 : SUN N) ((characterRemainder N (k j)).coeff i.val) =
    ((characterRemainder N (k j)).map (virtualEval (1 : SUN N))).coeff i.val
  exact (coeff_map (virtualEval (1 : SUN N)) i.val).symm

private def fallCoeffMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i j => (descPochhammer ℂ i.val).coeff j.val)

private theorem fallCoeffMatrix_det (N : ℕ) : (fallCoeffMatrix N).det = 1 := by
  have hl : (fallCoeffMatrix N).IsLowerTriangular := by
    intro i j hij
    change (descPochhammer ℂ i.val).coeff j.val = 0
    change i.val < j.val at hij
    exact coeff_eq_zero_of_natDegree_lt (by simpa only [descPochhammer_natDegree] using hij)
  rw [det_of_isLowerTriangular _ hl]
  have he (i : Fin N) : fallCoeffMatrix N i i = 1 := by
    have h := (monic_descPochhammer ℂ i.val).coeff_natDegree
    simpa [fallCoeffMatrix,descPochhammer_natDegree] using h
  simp [he]

private theorem fallCoeff_mul_vandermonde (k : Fin N → ℕ) :
    fallCoeffMatrix N * (Matrix.vandermonde (fun i => (k i : ℂ)))ᵀ =
      Matrix.of (fun i j : Fin N => (descPochhammer ℂ i.val).eval (k j:ℂ)) := by
  ext i j
  change (∑ a : Fin N, (descPochhammer ℂ i.val).coeff a.val*(k j:ℂ)^a.val) =
    (descPochhammer ℂ i.val).eval (k j:ℂ)
  rw [eval_eq_sum_range' (by simpa only [descPochhammer_natDegree] using i.is_lt),
    ← Fin.sum_univ_eq_sum_range]

private theorem factorial_mul_binomial (k : Fin N → ℕ) :
    Matrix.diagonal (fun i : Fin N => (i.val.factorial : ℂ)) * binomialMatrix k =
      Matrix.of (fun i j : Fin N => (descPochhammer ℂ i.val).eval (k j:ℂ)) := by
  ext i j
  rw [Matrix.diagonal_mul]
  change (i.val.factorial:ℂ)*(k j).choose i.val =
    (descPochhammer ℂ i.val).eval (k j:ℂ)
  rw [Nat.cast_choose_eq_descPochhammer_div]
  have hn : (i.val.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i.val
  field_simp

/-- **Weyl dimension formula for the normalized SU(N) alternant.**
The identity value, obtained through the actual monic remainder,
is the Vandermonde of the ordered exponents divided by the
Vandermonde of the staircase. -/
theorem schurCharacter_dimension (hN : 0<N) (k : AlternantIndex N) :
    schurCharacter k.exp 1 =
      (∏ i : Fin N, ∏ j ∈ Ioi i, ((k.exp j : ℂ)-(k.exp i : ℂ))) /
        ∏ i : Fin N, (i.val.factorial:ℂ) := by
  rw [schurCharacter_one_binomial_det hN]
  have he := congrArg Matrix.det ((factorial_mul_binomial k.exp).trans
    (fallCoeff_mul_vandermonde k.exp).symm)
  rw [det_mul,det_diagonal,det_mul,fallCoeffMatrix_det,one_mul,det_transpose,det_vandermonde] at he
  have hn : (∏ i : Fin N, (i.val.factorial:ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Nat.factorial_ne_zero i.val
  exact (eq_div_iff hn).2 (by simpa only [mul_comm] using he)

theorem schurCharacter_dimension_pos (hN : 0<N) (k : AlternantIndex N) :
    0 < (schurCharacter k.exp 1).re := by
  rw [schurCharacter_dimension hN]
  simp only [← Complex.ofReal_natCast,← Complex.ofReal_sub,← Complex.ofReal_prod,
    ← Complex.ofReal_div,Complex.ofReal_re]
  exact div_pos (Finset.prod_pos fun i _ =>
    Finset.prod_pos fun j hj => sub_pos.mpr (by exact_mod_cast k.strict (Finset.mem_Ioi.mp hj)))
    (Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos i.val)

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
