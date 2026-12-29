module

public import TruthMines.Results.GeometricFractions.Sections

/-!
# Relations at the next scale

A vanishing relation gives q relations at the next scale. Their gradients
are obtained by taking the corresponding classes of the original gradient.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

variable {K I : Type} [Field K] {q r : ℕ}

theorem read_zero (y : I → K⟦X⟧) (hy : ∀ i, PowerSeries.constantCoeff (y i) = 0)
    (P : Form I K) :
    PowerSeries.constantCoeff (read y P) = (P.coeff 0).coeff 0 := by
  rw [← constantCoeff_eq,← Polynomial.constantCoeff_coe]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,Polynomial.coe_add,hp,hq]
  | mul_X p i _ => simp [hy]

variable [Fintype I] (hq : 0 < q) (y : I → K⟦X⟧)

theorem weight_pos {s : I →₀ ℕ} (h : s ≠ 0) : 0 < weight s := by
  by_contra! hle
  exact h (Finsupp.ext fun i => sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)
    |>.mp (Nat.eq_zero_of_le_zero hle) i (mem_univ i))

theorem split_read (hr : r < q) (P : Form I K) (hp : read (dilate hq y) P = 0) :
    read y (pieces q r true P) = 0 := by
  have hc : (P.coeff 0).coeff 0 = 0 := by
    rw [← read_zero (dilate hq y) (by simp [dilate]),hp,map_zero]
  have hz (s : I →₀ ℕ) :
      Polynomial.X * (P.coeff s * Polynomial.X ^ weight s).divX =
        P.coeff s * Polynomial.X ^ weight s := by
    have hh := Polynomial.X_mul_divX_add (P.coeff s * Polynomial.X ^ weight s)
    by_cases h : s = 0
    · simpa [h,weight,hc] using hh
    · simpa [Polynomial.coeff_zero_eq_eval_zero,zero_pow (weight_pos h).ne'] using hh
  ext k
  rw [read_pieces hq hr,map_zero]
  conv_rhs => rw [← map_zero (PowerSeries.coeff (R := K) (q*k+r+1)),← hp,
    read_dilate,map_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [ite_true]
  rw [← PowerSeries.coeff_succ_X_mul, mul_left_comm,← Polynomial.coe_X,← Polynomial.coe_mul,
    hz]

theorem split_partial (hr : r < q) (P : Form I K) (i : I) (k : ℕ) :
    PowerSeries.coeff k (read y (pderiv i (pieces q r true P))) =
      PowerSeries.coeff (q*k+r) (read (dilate hq y) (pderiv i P)) := by
  rw [partial_pieces hq,read_pieces hq hr,read_dilate,map_sum]
  rfl

end TruthMines.GeometricFractions
