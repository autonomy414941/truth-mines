module

public import TruthMines.Results.PeriodReconstruction.Statement

/-! An elementary relation for the cofactors of a polynomial matrix. -/

public section

namespace TruthMines.Results.PeriodReconstruction

open MvPolynomial Matrix Finset

variable {σ K : Type*} [Field K]

variable {R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
theorem natUnit [CharZero K] {n : ℕ} (hn : 0 < n) : IsUnit (n : MvPolynomial σ K) := by
  rw [← C_eq_coe_nat]
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')).map C

private theorem diff_relation (u : σ → MvPolynomial σ K)
    (h : ∑ i, u i * X i = 0) (k : σ) :
    ∑ i, X i * pderiv k (u i) = - u k := by
  have hz := congrArg (pderiv k) h
  simp only [map_sum, pderiv_mul, pderiv_X, sum_add_distrib, map_zero] at hz
  simp [Pi.single_apply] at hz
  simpa only [mul_comm] using eq_neg_of_add_eq_zero_left hz

private theorem relation_homogeneous [CharZero K] (f : MvPolynomial σ K →+* R)
    (c : σ → R) (hc : ∀ i j, f (X j) * c i = f (X i) * c j)
    (n : ℕ) (u : σ → MvPolynomial σ K) (hu : ∀ i, (u i).IsHomogeneous n)
    (h : ∑ i, u i * X i = 0) : ∑ i, f (u i) * c i = 0 := by
  let w := ∑ i, f (u i) * c i
  have hw : n • w = -w := by
    calc
      n • w = ∑ i, f (n • u i) * c i := by
        simp only [w, Finset.smul_sum, map_nsmul, smul_mul_assoc]
      _ = ∑ i, ∑ j, f (X j * pderiv j (u i)) * c i := by
        apply sum_congr rfl
        intro i _
        rw [← (hu i).sum_X_mul_pderiv, map_sum, Finset.sum_mul]
      _ = ∑ i, ∑ j, f (X i * pderiv j (u i)) * c j := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [map_mul, map_mul, mul_right_comm, hc i j, mul_right_comm]
      _ = -w := by
        rw [sum_comm]
        simp only [w, ← Finset.sum_mul, ← map_sum, diff_relation u h,
          map_neg, neg_mul, Finset.sum_neg_distrib]
  have hz : f ((n + 1 : ℕ) : MvPolynomial σ K) * w = f ((n + 1 : ℕ) : MvPolynomial σ K) * 0 := by
    rw [map_natCast, ← nsmul_eq_mul, succ_nsmul, hw, neg_add_cancel, mul_zero]
  exact ((natUnit (σ := σ) (K := K) (Nat.succ_pos n)).map f).mul_left_cancel hz

omit [Fintype σ] [DecidableEq σ] in
private theorem hc_mul_X (p : MvPolynomial σ K) (i : σ) (n : ℕ) :
    homogeneousComponent (n+1) (p * X i) = homogeneousComponent n p * X i := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    have hu := isHomogeneous_monomial (d := u) a rfl
    rw [homogeneousComponent_of_mem (hu.mul (isHomogeneous_X K i)),
      homogeneousComponent_of_mem hu]
    simp [ite_mul]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]

/-- A vector c satisfying the two-term Koszul relations annihilates
every relation among the coordinate variables. We prove this directly
by differentiating in each homogeneous degree. -/
theorem relation [CharZero K] (f : MvPolynomial σ K →+* R)
    (c : σ → R) (hc : ∀ i j, f (X j) * c i = f (X i) * c j)
    (u : σ → MvPolynomial σ K) (h : ∑ i, u i * X i = 0) :
    ∑ i, f (u i) * c i = 0 := by
  let L := univ.sup fun i => (u i).totalDegree
  have hd (i : σ) : ∑ n ∈ Finset.range (L+1), homogeneousComponent n (u i) = u i := by
    refine Eq.trans ?_ (sum_homogeneousComponent (u i))
    symm
    refine Finset.sum_subset (range_mono (Nat.succ_le_succ ?_)) ?_
    · exact Finset.le_sup (f := fun j => (u j).totalDegree) (mem_univ i)
    · intro n _ hn
      exact homogeneousComponent_eq_zero _ _ (by simp at hn; omega)
  have hz (n : ℕ) : ∑ i, homogeneousComponent n (u i) * X i = 0 := by
    have h' := congrArg (homogeneousComponent (n+1)) h
    simpa only [map_sum, map_zero, hc_mul_X] using h'
  calc
    _ = ∑ i, ∑ n ∈ Finset.range (L+1), f (homogeneousComponent n (u i)) * c i := by
      simp_rw [← Finset.sum_mul, ← map_sum, hd]
    _ = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun n _ => relation_homogeneous f c hc n _
        (fun i => homogeneousComponent_isHomogeneous _ _) (hz n)

end TruthMines.Results.PeriodReconstruction
