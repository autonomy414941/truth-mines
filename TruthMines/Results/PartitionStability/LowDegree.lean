module

public import TruthMines.Results.PartitionStability.Factors

@[expose] public section

/-! Full mixed derivatives annihilate every polynomial of lower degree. -/

open Finset MvPolynomial TruthMines.Core.Algebra.PartitionRank

namespace TruthMines.Results.PartitionStability

noncomputable section

variable {V K : Type} [Field K] {n : ℕ}

theorem derivative_degree (j : V) (P : MvPolynomial V K) :
    (pderiv j P).totalDegree ≤ P.totalDegree - 1 := by
  refine Finset.sup_le fun m hm => ?_
  have h : m + Finsupp.single j 1 ∈ P.support := by
    rw [mem_support_iff,coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have he : (m + Finsupp.single j 1).degree ≤ P.totalDegree := le_totalDegree h
  rw [map_add,Finsupp.degree_single] at he
  change m.degree ≤ _
  omega

theorem diff_degree (x : Fin n → V) (l : List (Fin n)) (P : MvPolynomial V K)
    (h : P.totalDegree < l.length) : diff x l P = 0 := by
  induction l generalizing P with
  | nil => simp at h
  | cons i l ih =>
    rw [List.length_cons] at h
    rw [diff]
    by_cases hz : P.totalDegree = 0
    · rw [totalDegree_eq_zero_iff_eq_C.mp hz,pderiv_C]
      simpa using diff_factor x l (0 : MvPolynomial V K) 0 (by simp)
    exact ih _ ((derivative_degree _ _).trans_lt (by omega))

theorem vanish (x : Fin n → V) (j : V) (P : MvPolynomial V K) (hp : P.totalDegree < n+1) :
    diff x univ.toList (pderiv j P) = 0 := by
  by_cases hn : n = 0
  · have hh : P.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C.mp hh,pderiv_C]
    simpa using diff_factor x univ.toList (0 : MvPolynomial V K) 0 (by simp)
  apply diff_degree
  rw [length_toList,card_univ,Fintype.card_fin]
  exact (derivative_degree _ _).trans_lt (by omega)

def center (P : MvPolynomial V K) := P - C (eval 0 P)

theorem centered (x : Fin n → V) (j : V) (P Q : MvPolynomial V K)
    (hq : Q.totalDegree < n+1) :
    diff x univ.toList (center P * pderiv j Q) = diff x univ.toList (P * pderiv j Q) := by
  have he : P * pderiv j Q = center P * pderiv j Q + C (eval 0 P) * pderiv j Q := by
    rw [← add_mul,center,sub_add_cancel]
  rw [he,diff_add,diff_factor _ _ (C _) _ (by simp),vanish _ _ _ hq,mul_zero,add_zero]

end
end TruthMines.Results.PartitionStability
