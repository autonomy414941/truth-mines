module

public import TruthMines.Results.SparseMahler.Orthogonality

/-!
# Height forced by a sparse relation

Pair a relation with the column indexed by a coefficient of maximum
absolute value. If the height were too small, the resulting matrix would
be strictly diagonally dominant, ruling out the relation. This argument
allows arbitrary sizes of the nonzero integer coefficients.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Polynomial Finset Core.NumberTheory.MahlerMeasure.LogKernel SparseLehmer Real
open Core.NumberTheory.MahlerMeasure.SeriesFilter (overC overC_ne_zero)
open scoped Classical ComplexConjugate

variable {s : Finset O} {φ : O →+* ℂ} {P : ℤ[X]} {k : ℕ}

private lemma pairing_zero (h : ∀ x ∈ s, (overC P).IsRoot (φ x)) (j : ℕ) :
    ∑ i ∈ P.support, (P.coeff i : ℂ) * pairing s φ P.natDegree i j = 0 := by
  simp only [pairing,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun x hx ↦ ?_
  have he := h x hx
  rw [IsRoot,eval_overC] at he
  simp only [← mul_assoc,← mul_div_assoc,← sum_mul,← sum_div,he,zero_div,zero_mul]

private lemma isolate (h : ∀ x ∈ s, (overC P).IsRoot (φ x)) {j : ℕ} (hj : j ∈ P.support) :
    ∑ i ∈ P.support, (P.coeff i : ℂ) *
      ((if i = j then (#s : ℂ) else 0) - pairing s φ P.natDegree i j) =
        (P.coeff j : ℂ) * #s := by
  simp only [mul_sub,sum_sub_distrib,pairing_zero h,sub_zero,mul_ite,mul_zero,
    sum_ite_eq', ite_eq_left hj]

/-- Every nontorsion orbit of unit roots of a k-term polynomial of degree d
has mean logarithmic height at least 1/(10^20 (10k)^16 d). -/
theorem relation_height (hs : Orbit s) (hφ : Function.Injective φ)
    (hH : 0 < logMass s φ) (hp : P ≠ 0) (hk : #P.support ≤ k)
    (h : ∀ x ∈ s, (overC P).IsRoot (φ x)) :
    (#s : ℝ) ≤ heightFactor (10 * k) * (P.natDegree * logMass s φ) := by
  let m := 10 * (k : ℝ)
  have hk1 := (card_pos.mpr (support_nonempty.mpr hp)).trans_le hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hm : 1 ≤ m := by unfold m; linarith
  by_contra! hsmall
  obtain ⟨j,hj,hmax⟩ := P.support.exists_max_image (fun i ↦ ‖(P.coeff i : ℂ)‖)
    (support_nonempty.mpr hp)
  let A := ‖(P.coeff j : ℂ)‖
  have ha : 0 < A := norm_pos_iff.mpr (Int.cast_ne_zero.mpr (mem_support_iff.mp hj))
  have hd : 0 < (#s : ℝ) := by exact_mod_cast card_pos.mpr hs.inhabited
  let v (i : ℕ) := (if i = j then (#s : ℂ) else 0) - pairing s φ P.natDegree i j
  have hu (i : ℕ) (hi : i ∈ P.support) :
      m * ‖(P.coeff i : ℂ) * v i‖ ≤ A * (9 * #s) := by
    rw [norm_mul, mul_left_comm]
    have hδ := pairing_delta hs hφ hm hH hsmall.le
      (le_natDegree_of_ne_zero (mem_support_iff.mp hi)) (le_natDegree_of_ne_zero (mem_support_iff.mp hj))
    exact mul_le_mul (hmax _ hi) hδ (mul_nonneg (by linarith) (norm_nonneg _)) ha.le
  have hh : m * (A * #s) ≤ (k : ℝ) * (A * (9 * #s)) := by
    have hu' := sum_le_sum hu
    rw [← mul_sum, sum_const, nsmul_eq_mul] at hu'
    have hnorm := norm_sum_le P.support (fun i ↦ (P.coeff i : ℂ) * v i)
    rw [show ∑ i ∈ P.support, (P.coeff i : ℂ) * v i = _ from isolate h hj,
      norm_mul, Complex.norm_natCast] at hnorm
    exact (mul_le_mul_of_nonneg_left hnorm (by linarith : 0 ≤ m)).trans
      (hu'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)))
  unfold m at hh
  have hk0 : 0 < (k : ℝ) := by linarith
  linarith [show 0 < (k : ℝ) * (A * #s) by positivity]

end TruthMines.Results.SparseMahler
