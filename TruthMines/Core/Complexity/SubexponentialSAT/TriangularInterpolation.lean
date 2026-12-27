module

public import TruthMines.Core.Complexity.SubexponentialSAT.HasseRecovery
public import Mathlib.Data.List.GetD

/-! A finite triangular arithmetic solver for the local quotient in
Hasse interpolation. It uses exactly one row for each requested
coefficient and finite earlier-row sums, rather than evaluating an
infinite formal power series. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial
open Finset Polynomial

variable {K : Type*} [Field K]

/-- Coefficients of the first J rows of division by a series with
nonzero constant term. -/
def triangularSolve (a d : ℕ → K) : ℕ → List K
  | 0 => []
  | n+1 =>
    let b := triangularSolve a d n
    b ++ [((a 0)⁻¹ * (d n - ∑ i ∈ range n, a (n-i) * b.getD i 0))]

theorem triangularSolve_succ (a d : ℕ → K) (n : ℕ) :
    triangularSolve a d (n+1) = triangularSolve a d n ++
      [(a 0)⁻¹ * (d n - ∑ i ∈ range n, a (n-i) * (triangularSolve a d n).getD i 0)] := rfl

@[simp] theorem triangularSolve_length (a d : ℕ → K) (J : ℕ) :
    (triangularSolve a d J).length = J := by
  induction J with
  | zero => rfl
  | succ J ih => simp [triangularSolve, ih]

theorem triangularSolve_row (a d : ℕ → K) (ha : a 0 ≠ 0) (J : ℕ) :
    ∀ j < J, (∑ i ∈ range (j+1),
      a (j-i) * (triangularSolve a d J).getD i 0) = d j := by
  induction J with
  | zero => omega
  | succ J ih =>
      intro j hj
      by_cases he : j = J
      · subst j
        rw [sum_range_succ]
        have hh :
            (∑ i ∈ range J, a (J-i) * (triangularSolve a d (J+1)).getD i 0) =
              ∑ i ∈ range J, a (J-i) * (triangularSolve a d J).getD i 0 := by
          apply sum_congr rfl
          intro i hi
          rw [triangularSolve_succ]
          rw [List.getD_append _ _ _ _ (by simpa using mem_range.mp hi)]
        rw [hh, Nat.sub_self]
        have hb : (triangularSolve a d (J+1)).getD J 0 =
            (a 0)⁻¹ * (d J - ∑ i ∈ range J, a (J-i) * (triangularSolve a d J).getD i 0) := by
          rw [triangularSolve_succ]
          rw [List.getD_append_right _ _ _ _ (by simp)]
          simp
        rw [hb, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
        ring
      · have hj' : j < J := by omega
        rw [← ih j hj']
        apply sum_congr rfl
        intro i hi
        rw [triangularSolve_succ]
        rw [List.getD_append _ _ _ _ (by simp; have := mem_range.mp hi; omega)]

theorem jetPolynomial_natDegree_lt (J : ℕ) (hJ : 0 < J) (d : Fin J → K) :
    (jetPolynomial J d).natDegree < J := by
  unfold jetPolynomial
  refine (Polynomial.natDegree_sum_le_of_forall_le _ _ ?_).trans_lt (show J-1 < J by omega)
  intro i hi
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (by simp; omega)

theorem triangularSolve_product_coeff (P : Polynomial K) (hP : P.coeff 0 ≠ 0)
    (d : ℕ → K) (J : ℕ) (j : Fin J) :
    (P * jetPolynomial J (fun i => (triangularSolve P.coeff d J).getD i.val 0)).coeff j.val =
      d j.val := by
  rw [mul_comm, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← triangularSolve_row P.coeff d hP J j.val j.isLt]
  apply sum_congr rfl
  intro i hi
  have hiJ : i < J := by have := mem_range.mp hi; omega
  rw [show (jetPolynomial J (fun i => (triangularSolve P.coeff d J).getD i.val 0)).coeff i =
      (triangularSolve P.coeff d J).getD i 0 from jetPolynomial_coeff _ ⟨i, hiJ⟩, mul_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The local Hasse interpolation piece, replacing the infinite inverse
series by finite row-by-row arithmetic. -/
noncomputable def finiteNodePiece (x : ι → K) (J : ℕ) (i : ι) (d : Fin J → K) : Polynomial K :=
  let P := Polynomial.taylor (x i) (otherNodes x J i)
  let b := triangularSolve P.coeff (fun n => if h : n < J then d ⟨n,h⟩ else 0) J
  otherNodes x J i * Polynomial.taylor (-x i) (jetPolynomial J (fun j => b.getD j.val 0))

theorem finiteNodePiece_jet_self (x : ι → K) (hx : Function.Injective x) {J : ℕ}
    (i : ι) (d : Fin J → K) (j : Fin J) :
    (Polynomial.taylor (x i) (finiteNodePiece x J i d)).coeff j.val = d j := by
  unfold finiteNodePiece
  rw [Polynomial.taylor_mul, Polynomial.taylor_taylor, add_neg_cancel, Polynomial.taylor_zero]
  have hP : (Polynomial.taylor (x i) (otherNodes x J i)).coeff 0 ≠ 0 := by
    rw [Polynomial.taylor_coeff_zero]
    exact otherNodes_eval_nonzero x hx J i
  rw [triangularSolve_product_coeff _ hP _ _ j]
  simp [j.isLt]

theorem finiteNodePiece_jet_other (x : ι → K) {J : ℕ} (i k : ι) (hik : i ≠ k)
    (d : Fin J → K) (j : Fin J) :
    (Polynomial.taylor (x k) (finiteNodePiece x J i d)).coeff j.val = 0 := by
  have hh : (X - C (x k)) ^ J ∣ otherNodes x J i :=
    dvd_prod_of_mem _ (mem_erase.mpr ⟨hik.symm, mem_univ _⟩)
  have hd : (X - C (x k)) ^ J ∣ finiteNodePiece x J i d :=
    dvd_mul_of_dvd_left hh _
  obtain ⟨q,hq⟩ := hd
  apply Polynomial.X_pow_dvd_iff.mp _ j.val j.isLt
  rw [hq, Polynomial.taylor_mul, Polynomial.taylor_pow]
  simp [Polynomial.taylor_X, Polynomial.taylor_C]

theorem finiteNodePiece_natDegree (x : ι → K) {J : ℕ} (hJ : 0 < J)
    (i : ι) (d : Fin J → K) :
    (finiteNodePiece x J i d).natDegree < Fintype.card ι * J := by
  unfold finiteNodePiece
  refine Polynomial.natDegree_mul_le.trans_lt ?_
  rw [Polynomial.natDegree_taylor]
  have hd := jetPolynomial_natDegree_lt J hJ
    (fun j : Fin J => (triangularSolve
      (Polynomial.taylor (x i) (otherNodes x J i)).coeff
      (fun n => if h : n < J then d ⟨n,h⟩ else 0) J).getD j.val 0)
  have hn := otherNodes_natDegree x J i
  have hc : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have he : Fintype.card ι * J = (Fintype.card ι - 1) * J + J := by
    calc _ = (Fintype.card ι - 1 + 1) * J := by congr 1; omega
         _ = _ := by rw [Nat.add_mul, one_mul]
  omega

/-- The finite row solver gives exactly the original interpolation
polynomial, for distinct nodes in any characteristic. -/
theorem finiteNodePiece_eq (x : ι → K) (hx : Function.Injective x) {J : ℕ} (hJ : 0 < J)
    (i : ι) (d : Fin J → K) : finiteNodePiece x J i d = nodePiece x J i d := by
  apply sub_eq_zero.mp
  apply eq_zero_of_hasse_jets x hx J
  · exact (Polynomial.natDegree_sub_le _ _).trans_lt
      (max_lt (finiteNodePiece_natDegree x hJ i d) (nodePiece_natDegree x hJ i d))
  · intro k n hn
    rw [map_sub, Polynomial.coeff_sub]
    let j : Fin J := ⟨n,hn⟩
    change (Polynomial.taylor (x k) (finiteNodePiece x J i d)).coeff j.val -
      (Polynomial.taylor (x k) (nodePiece x J i d)).coeff j.val = 0
    by_cases he : i = k
    · subst k
      rw [finiteNodePiece_jet_self x hx, nodePiece_jet_self x hx, sub_self]
    · rw [finiteNodePiece_jet_other x i k he, nodePiece_jet_other x i k he, sub_self]

end TruthMines.Core.Complexity.SubexponentialSAT

