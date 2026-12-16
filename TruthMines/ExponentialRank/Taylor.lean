import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots

/-! A multiplicity bound in one variable and coefficient extraction after
translating the first variable. -/

namespace TruthMines.ExponentialRank
open Finset Polynomial
noncomputable section

variable {F σ : Type} [Field F]

theorem low_taylor [Fintype F] {p : F[X]} (hp : p ≠ 0) :
    ∃ (c : F) (i : ℕ), Fintype.card F * i ≤ p.natDegree ∧
      (taylor c p).coeff i ≠ 0 := by
  classical
  by_contra! h
  have hh : ∀ c : F, p.natDegree / Fintype.card F + 1 ≤ rootMultiplicity c p := by
    intro c
    let m := p.natDegree / Fintype.card F + 1
    have hd : X ^ m ∣ taylor c p := by
      rw [X_pow_dvd_iff]
      intro i hi
      apply h c i
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le Fintype.card_pos).mp (Nat.le_of_lt_succ hi)
    have ht := map_dvd (taylorAlgHom (-c)) hd
    rw [le_rootMultiplicity_iff hp]
    simpa [taylor_taylor, taylor_X, sub_eq_add_neg, m] using ht
  have hc : Fintype.card F * (p.natDegree / Fintype.card F + 1) ≤ p.natDegree := by
    have hc := sum_le_sum (s := univ) (fun c _ => hh c)
    simp only [← count_roots, sum_const, card_univ, smul_eq_mul] at hc
    rw [Multiset.sum_count_eq_card (fun _ _ => mem_univ _)] at hc
    exact hc.trans p.card_roots'
  rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le Fintype.card_pos] at hc
  omega

def project (p : (MvPolynomial σ F)[X]) (m : σ →₀ ℕ) : F[X] :=
  ∑ i ∈ range (p.natDegree+1), C ((p.coeff i).coeff m) * X^i

theorem project_coeff (p : (MvPolynomial σ F)[X]) (m : σ →₀ ℕ) (i : ℕ) :
    (project p m).coeff i = (p.coeff i).coeff m := by
  by_cases hi : i ≤ p.natDegree
  · simp [project, finsetSum_coeff, coeff_C_mul, coeff_X_pow, hi]
  · have hh := coeff_eq_zero_of_natDegree_lt (not_le.mp hi)
    simp [project, finsetSum_coeff, coeff_C_mul, coeff_X_pow, hi, hh]

theorem degree_project (p : (MvPolynomial σ F)[X]) (m : σ →₀ ℕ) :
    (project p m).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [project_coeff, coeff_eq_zero_of_natDegree_lt hi, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

theorem project_taylor (p : (MvPolynomial σ F)[X]) (m : σ →₀ ℕ) (c : F) (i : ℕ) :
    (taylor c (project p m)).coeff i =
      ((taylor (MvPolynomial.C c) p).coeff i).coeff m := by
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [project, map_sum, finsetSum_coeff, MvPolynomial.coeff_sum,
    taylor_mul, taylor_C, taylor_X_pow, coeff_C_mul]
  apply sum_congr rfl
  intro j _
  have he : ((X + C (MvPolynomial.C (σ := σ) c)) ^ j).coeff i =
      MvPolynomial.C (((X + C c) ^ j).coeff i) := by
    rw [← coeff_map]
    simp
  rw [he, mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul, mul_comm]

end
end TruthMines.ExponentialRank
