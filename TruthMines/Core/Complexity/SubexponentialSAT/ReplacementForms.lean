module

public import TruthMines.Core.Complexity.SubexponentialSAT.SpectralReplacement
public import TruthMines.Core.Probability.ProbabilisticPolynomials
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp

/-! Polynomial deformation of a finite paired-label array. The exceptional
directions are counted using the existing uniform product Hoeffding inequality, not by assuming that
a low-rank interpolation already exists. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial
open Finset Polynomial

section Spectrum

variable {α : Type} [Fintype α] [LinearOrder α]

/-- The number of local antisymmetric modes. -/
def negativeModeCount (α : Type*) [Fintype α] [LinearOrder α] : ℕ :=
  ((univ : Finset (α × α)).filter fun a => a.2 < a.1).card

/-- The count of negative local modes in a product mode. -/
def negativeCount {Q : ℕ} (a : ArrayLabel (Fin Q) α) : ℕ :=
  (univ.filter fun t => (a t).2 < (a t).1).card

omit [Fintype α] in
lemma swapSum_eq {Q : ℕ} (a : ArrayLabel (Fin Q) α) :
    swapSum a = (Q : ℚ) - 2 * negativeCount a := by
  classical
  have h (t : Fin Q) : modeSign (a t) = 1 - 2 * (if (a t).2 < (a t).1 then 1 else 0) := by
    unfold modeSign
    by_cases h : (a t).2 < (a t).1
    · norm_num [h, not_le_of_gt h]
    · simp [h, le_of_not_gt h]
  simp_rw [swapSum, h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  simp [negativeCount]

omit [Fintype α] in
lemma swapProduct_eq {Q : ℕ} (a : ArrayLabel (Fin Q) α) :
    swapProduct a = (-1 : ℚ) ^ negativeCount a := by
  classical
  have h (t : Fin Q) : modeSign (a t) = (if (a t).2 < (a t).1 then -1 else 1) := by
    unfold modeSign
    by_cases h : (a t).2 < (a t).1
    · simp [h, not_le_of_gt h]
    · simp [h, le_of_not_gt h]
  simp_rw [swapProduct, h]
  rw [← Finset.prod_filter]
  simp [negativeCount]

/-- Uniform mean of the local indicator of a negative eigenvalue. -/
def negativeMean (α : Type*) [Fintype α] [LinearOrder α] : ℚ :=
  (negativeModeCount α : ℚ) / Fintype.card (α × α)

lemma negativeMean_nonneg : 0 ≤ negativeMean α := by
  unfold negativeMean
  positivity

/-- The actual zero-one indicator of a negative local mode. -/
def negIndicator (a : α × α) : ℝ := if a.2 < a.1 then 1 else 0

lemma negIndicator_sum : ∑ a : α × α, negIndicator a = negativeModeCount α := by
  classical
  unfold negIndicator negativeModeCount
  rw [← Finset.sum_filter]
  simp

omit [Fintype α] in
lemma negIndicator_arraySum {Q : ℕ} (a : ArrayLabel (Fin Q) α) :
    (∑ i, negIndicator (a i)) = negativeCount a := by
  classical
  unfold negIndicator negativeCount
  rw [← Finset.sum_filter]
  simp

omit [Fintype α] in
lemma negIndicator_bounds (a : α × α) : 0 ≤ negIndicator a ∧ negIndicator a ≤ 1 := by
  unfold negIndicator
  split <;> norm_num

lemma negIndicator_mean : (∑ a : α × α, negIndicator a) / Fintype.card (α × α) =
    (negativeMean α : ℝ) := by
  simp [negIndicator_sum, negativeMean]

/-- The lower and upper interpolation indices have a band of integer
eigenvalues centered at the actual mean. -/
def bandCenter (α : Type*) [Fintype α] [LinearOrder α] (Q : ℕ) : ℕ :=
  ⌊(Q : ℚ) * negativeMean α⌋₊

/-- Interpolate the parity of the negative count over a symmetric band. -/
noncomputable def bandPolynomial (α : Type*) [Fintype α] [LinearOrder α] (Q R : ℕ) :
    Polynomial ℚ :=
  Lagrange.interpolate (Icc (bandCenter α Q - R) (bandCenter α Q + R))
    (fun j : ℕ => (Q : ℚ) - 2 * j) (fun j => (-1 : ℚ) ^ j)

private lemma band_nodes_inj (Q : ℕ) :
    Function.Injective (fun j : ℕ => (Q : ℚ) - 2 * j) := by
  intro i j h
  have hc : (i : ℚ) = j := by linarith
  exact_mod_cast hc

lemma bandPolynomial_natDegree (Q R : ℕ) :
    (bandPolynomial α Q R).natDegree ≤ 2 * R := by
  unfold bandPolynomial
  have hinj := (band_nodes_inj Q).injOn
    (s := ↑(Icc (bandCenter α Q - R) (bandCenter α Q + R)))
  have hdeg := Lagrange.degree_interpolate_le (r := fun j => (-1 : ℚ) ^ j) hinj
  have hcard : (Icc (bandCenter α Q - R) (bandCenter α Q + R)).card ≤ 2 * R + 1 := by
    rw [Nat.card_Icc]
    omega
  exact (Polynomial.natDegree_le_of_degree_le hdeg).trans (by omega)

lemma bandPolynomial_eval {Q R j : ℕ}
    (hj : j ∈ Icc (bandCenter α Q - R) (bandCenter α Q + R)) :
    (bandPolynomial α Q R).eval ((Q : ℚ) - 2 * j) = (-1 : ℚ) ^ j := by
  exact Lagrange.eval_interpolate_at_node (fun j => (-1 : ℚ) ^ j)
    (band_nodes_inj Q).injOn hj

/-- The exceptional modes are exactly those for which the interpolated
swap sum fails to repair the simultaneous swap. -/
noncomputable def exceptionalModes (α : Type*) [Fintype α] [LinearOrder α] (Q R : ℕ) :
    Finset (ArrayLabel (Fin Q) α) :=
  univ.filter fun a => swapProduct a * (bandPolynomial α Q R).eval (swapSum a) ≠ 1

lemma exceptionalModes_outside {Q R : ℕ} {a : ArrayLabel (Fin Q) α}
    (ha : a ∈ exceptionalModes α Q R) :
    negativeCount a ∉ Icc (bandCenter α Q - R) (bandCenter α Q + R) := by
  intro hj
  have hh := (mem_filter.mp ha).2
  apply hh
  rw [swapSum_eq, swapProduct_eq, bandPolynomial_eval hj, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma outside_band_tail {Q R j : ℕ} (hR : 2 ≤ R)
    (hj : j ∉ Icc (bandCenter α Q - R) (bandCenter α Q + R)) :
    (R : ℚ) / 2 ≤ |(j : ℚ) - Q * negativeMean α| := by
  have hm : 0 ≤ (Q : ℚ) * negativeMean α :=
    mul_nonneg (by positivity) (negativeMean_nonneg (α := α))
  have hlo : (bandCenter α Q : ℚ) ≤ (Q : ℚ) * negativeMean α :=
    Nat.floor_le hm
  have hhi : (Q : ℚ) * negativeMean α < (bandCenter α Q : ℚ) + 1 :=
    Nat.lt_floor_add_one _
  simp only [mem_Icc, not_and_or, not_le] at hj
  rcases hj with h | h
  · have hz : j + R ≤ bandCenter α Q := by omega
    have hz' : (j : ℚ) + R ≤ bandCenter α Q := by exact_mod_cast hz
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hz' : (bandCenter α Q : ℚ) + R < j := by exact_mod_cast h
    have hr' : (2 : ℚ) ≤ R := by exact_mod_cast hR
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Quantitative estimate for the number of genuinely exceptional integer
measurement directions. Both tails use the existing finite uniform
product concentration theorem. -/
theorem exceptionalModes_count [Nonempty α] (Q R : ℕ) (hQ : 0 < Q) (hR : 2 ≤ R) :
    ((exceptionalModes α Q R).card : ℝ) ≤
      2 * (Fintype.card (α × α) : ℝ) ^ Q *
        Real.exp (-2 * ((R : ℝ) / 2) ^ 2 / Q) := by
  classical
  let _ : DecidableEq (Fin Q) := Classical.decEq _
  let U : Finset (ArrayLabel (Fin Q) α) := univ.filter
    (fun a => (Q : ℝ) * (negativeMean α : ℝ) + (R : ℝ) / 2 ≤ negativeCount a)
  let L : Finset (ArrayLabel (Fin Q) α) := univ.filter
    (fun a => (negativeCount a : ℝ) + (R : ℝ) / 2 ≤ (Q : ℝ) * (negativeMean α : ℝ))
  have hsub : exceptionalModes α Q R ⊆ U ∪ L := by
    intro a ha
    have h := outside_band_tail hR (exceptionalModes_outside ha)
    have hh : (R : ℝ) / 2 ≤ |(negativeCount a : ℝ) - Q * (negativeMean α : ℝ)| := by
      have h' : ((R : ℚ) / 2 : ℚ) ≤ |(negativeCount a : ℚ) - Q * negativeMean α| := h
      have h'' : (((R : ℚ) / 2 : ℚ) : ℝ) ≤ ((|(negativeCount a : ℚ) - Q * negativeMean α| : ℚ) : ℝ) := by exact_mod_cast h'
      push_cast at h''
      exact h''
    rcases le_abs.mp hh with h | h
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, by linarith⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, by linarith⟩))
  have hQU : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hW : ∑ _ : Fin Q, (1 : ℝ) ^ 2 ≤ (Q : ℝ) := by simp
  have hU := TruthMines.Core.ProbabilisticPolynomials.hoeffding_count
    (J := Fin Q) (A := fun _ => α × α) (fun _ => negIndicator) (fun _ => 1)
      (fun _ a => negIndicator_bounds a) ((R : ℝ) / 2) Q (by positivity) hQU hW
  have hL := TruthMines.Core.ProbabilisticPolynomials.hoeffding_count
    (J := Fin Q) (A := fun _ => α × α) (fun _ a => 1 - negIndicator a) (fun _ => 1)
      (fun _ a => by have h := negIndicator_bounds a; constructor <;> linarith)
      ((R : ℝ) / 2) Q (by positivity) hQU hW
  have hmean : (∑ a : α × α, (1 - negIndicator a)) / Fintype.card (α × α) =
      1 - (negativeMean α : ℝ) := by
    rw [Finset.sum_sub_distrib, sub_div, negIndicator_mean]
    simp
  have hU' : (U.card : ℝ) ≤ (Fintype.card (α × α) : ℝ) ^ Q *
      Real.exp (-2 * ((R : ℝ) / 2) ^ 2 / Q) := by
    simp_rw [negIndicator_mean, negIndicator_arraySum] at hU
    simpa [U] using hU
  have hsum (a : ArrayLabel (Fin Q) α) :
      (∑ i : Fin Q, (1 - negIndicator (a i))) = (Q : ℝ) - negativeCount a := by
    rw [Finset.sum_sub_distrib, negIndicator_arraySum]
    simp
  simp_rw [hmean, hsum] at hL
  have hL' : (L.card : ℝ) ≤ (Fintype.card (α × α) : ℝ) ^ Q *
      Real.exp (-2 * ((R : ℝ) / 2) ^ 2 / Q) := by
    have heq : L = (univ : Finset (ArrayLabel (Fin Q) α)).filter
        (fun a => (Q : ℝ) - (Q : ℝ) * (negativeMean α : ℝ) + (R : ℝ) / 2 ≤
          (Q : ℝ) - negativeCount a) := by
      ext a
      simp only [L, mem_filter, mem_univ, true_and]
      constructor <;> intro h <;> linarith
    rw [heq]
    simpa using hL
  calc
    _ ≤ ((U ∪ L).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ (U.card : ℝ) + L.card := by exact_mod_cast card_union_le U L
    _ ≤ _ := by linarith

end Spectrum

section Deformation

variable {α : Type} [Fintype α] [LinearOrder α] {Q : ℕ}

/-- The polynomial which removes precisely the disagreeing nodes of two
array positions, while keeping the value at zero unchanged. -/
noncomputable def mismatchPolynomial (x y : ArrayLabel (Fin Q) α) : Polynomial ℚ :=
  ∏ t ∈ univ.filter (fun i => (y i).1 ≠ (x i).2),
    (1 - C (1 / ((t.val : ℚ) + 1)) * X)

omit [Fintype α] in
lemma mismatchPolynomial_eval_zero (x y : ArrayLabel (Fin Q) α) :
    (mismatchPolynomial x y).eval 0 = 1 := by
  classical
  simp [mismatchPolynomial, Polynomial.eval_prod]

omit [Fintype α] in
lemma mismatchPolynomial_eval_eq_zero (x y : ArrayLabel (Fin Q) α) (i : Fin Q)
    (h : (y i).1 ≠ (x i).2) :
    (mismatchPolynomial x y).eval ((i.val : ℚ) + 1) = 0 := by
  classical
  rw [mismatchPolynomial, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (mem_filter.mpr ⟨mem_univ i, h⟩)
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  have hn : (i.val : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  norm_num

omit [Fintype α] in
lemma mismatchPolynomial_natDegree (x y : ArrayLabel (Fin Q) α) :
    (mismatchPolynomial x y).natDegree ≤ mismatches x y := by
  classical
  unfold mismatchPolynomial mismatches
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ univ.filter (fun i => (y i).1 ≠ (x i).2), 1 := by
      apply Finset.sum_le_sum
      intro i hi
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp)
          (Polynomial.natDegree_mul_le.trans (by simp)))
    _ = _ := by simp

/-- Coefficient of an exceptional measurement in a row of the deformation. -/
noncomputable def exceptionalCoeff (R : ℕ) (x a : ArrayLabel (Fin Q) α) : ℚ :=
  arrayWeight a * arrayMode a x *
    (1 - swapProduct a * (bandPolynomial α Q R).eval (swapSum a))

/-- Each coefficient is polynomial in the interpolation parameter and
linear in the Boolean data. The first term fixes group mismatches; the
second keeps the exceptional directions exactly, at every node. -/
noncomputable def deformationCoeff (R : ℕ) (x y : ArrayLabel (Fin Q) α) : Polynomial ℚ :=
  C (replacementKernel (bandPolynomial α Q R) x y) * mismatchPolynomial x y +
    C (∑ a ∈ exceptionalModes α Q R, exceptionalCoeff R x a * arrayMode a y)

theorem deformationCoeff_eval_zero (R : ℕ) (x y : ArrayLabel (Fin Q) α) :
    (deformationCoeff R x y).eval 0 = if x = y then 1 else 0 := by
  classical
  unfold deformationCoeff
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    mismatchPolynomial_eval_zero, mul_one]
  have h := replacementKernel_complement (bandPolynomial α Q R) x y
  have he : (∑ a ∈ exceptionalModes α Q R, exceptionalCoeff R x a * arrayMode a y) =
      (if x = y then 1 else 0) - replacementKernel (bandPolynomial α Q R) x y := by
    rw [h]
    unfold exceptionalModes exceptionalCoeff
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [he]
  ring

theorem deformationCoeff_natDegree (R : ℕ) (x y : ArrayLabel (Fin Q) α) :
    (deformationCoeff R x y).natDegree ≤ 2 * R := by
  unfold deformationCoeff
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  swap
  · exact (show (C (∑ a ∈ exceptionalModes α Q R,
      exceptionalCoeff R x a * arrayMode a y)).natDegree ≤ 2 * R by
        rw [Polynomial.natDegree_C]; omega)
  by_cases h : mismatches x y ≤ 2 * R
  · exact Polynomial.natDegree_mul_le.trans
      (by simp; exact (mismatchPolynomial_natDegree x y).trans h)
  · rw [replacementKernel_zero_of_mismatches _ _ _
        (lt_of_le_of_lt (bandPolynomial_natDegree Q R) (lt_of_not_ge h))]
    simp

theorem deformationCoeff_eval_mismatch (R : ℕ) (x y : ArrayLabel (Fin Q) α) (i : Fin Q)
    (h : (y i).1 ≠ (x i).2) :
    (deformationCoeff R x y).eval ((i.val : ℚ) + 1) =
      ∑ a ∈ exceptionalModes α Q R, exceptionalCoeff R x a * arrayMode a y := by
  unfold deformationCoeff
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    mismatchPolynomial_eval_eq_zero x y i h, mul_zero, zero_add]

end Deformation

end TruthMines.Core.Complexity.SubexponentialSAT
