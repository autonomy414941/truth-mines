module

public import TruthMines.TotallyPadic.Basic
public import TruthMines.TotallyPadic.Frobenius

/-!
# A local estimate on the relative conjugates

Scale the vector of powers before applying Frobenius. The same estimate
then covers roots inside and outside the unit ball.
-/

@[expose] public noncomputable section

namespace TruthMines.TotallyPadic

open Polynomial Finset Core.NumberTheory.Arith
open scoped Classical
attribute [local instance] primes_fact

section

variable {p : ℕ} [Fact p.Prime]

private lemma coeff_le {ι : Type*} (s : Finset ι) (f : ι → PadicAlgCl p) (j : ℕ) :
    ‖(∏ i ∈ s, (X - C (f i))).coeff j‖ ≤ ∏ i ∈ s, max 1 ‖f i‖ := by
  induction s using Finset.induction_on generalizing j with
  | empty => simp [coeff_one]; split <;> simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, mul_comm, mul_comm (max _ _)]
    let P := ∏ i ∈ s, (X - C (f i))
    let B := ∏ i ∈ s, max 1 ‖f i‖
    have hB : 0 ≤ B := prod_nonneg fun i _ ↦ by positivity
    have hr (m : ℕ) : ‖P.coeff m * f a‖ ≤ B * max 1 ‖f a‖ := by
      rw [norm_mul]
      exact mul_le_mul (ih m) (le_max_right ..) (norm_nonneg _) hB
    cases j with
    | zero =>
      rw [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, zero_sub, norm_neg]
      exact hr 0
    | succ j =>
      rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine ((PadicAlgCl.isNonarchimedean p) _ _).trans (max_le ?_ ?_)
      · exact (ih j).trans (le_mul_of_one_le_right hB (le_max_left ..))
      · rw [norm_neg]
        exact hr _

private lemma scale_powers (z : PadicAlgCl p) (n : ℕ) :
    ∃ t : PadicAlgCl p, ‖t‖ = (max 1 ‖z‖ ^ n)⁻¹ ∧ ∀ i ≤ n, ‖z ^ i * t‖ ≤ 1 := by
  rcases le_total ‖z‖ 1 with h|h
  · refine ⟨1,by simp [max_eq_left h], fun i _ ↦ ?_⟩
    rw [mul_one, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) h
  · refine ⟨(z^n)⁻¹,by rw [max_eq_right h, norm_inv, norm_pow], fun i hi ↦ ?_⟩
    rw [norm_mul, norm_inv, norm_pow, norm_pow, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (pow_le_pow_right₀ h hi) (by positivity)

private lemma eval_bound (k : ℕ) (P : (PadicAlgCl p)[X]) (z : PadicAlgCl p) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i, P.coeff i ∈ (algebraMap ℚ_[p] (PadicAlgCl p)).fieldRange)
    (hb : ∀ i, ‖P.coeff i‖ ≤ B) (hz : P.eval z = 0) :
    ‖P.eval (z^(p^k))‖ ≤ B * (1 / (p : ℝ)) * (max 1 ‖z‖ ^ P.natDegree)^(p^k) := by
  obtain ⟨t,ht,ht'⟩ := scale_powers z P.natDegree
  rw [eval_eq_sum_range] at hz ⊢
  have H := linear_iterate k (s := range (P.natDegree+1)) P.coeff (fun i ↦ z ^ i * t) hB
    (fun i _ ↦ hc i) (fun i _ ↦ hb i)
    (fun i hi ↦ ht' i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (by simp_rw [← mul_assoc]; rw [← sum_mul, hz, zero_mul])
  simp_rw [mul_pow, pow_right_comm z _ (p^k), ← mul_assoc] at H
  rw [← sum_mul, norm_mul, norm_pow, ht, inv_pow, ← div_eq_mul_inv] at H
  exact (div_le_iff₀ (by positivity)).mp H

end

/-- The projective p-adic gain for x raised to any iterated Frobenius power. -/
theorem local_gain_iterate (k : ℕ) (p : Nat.Primes) (σ : A →+* PadicAlgCl p.val) (x : A) :
    ‖σ (∏ y ∈ conjugates p x, (x ^ (p.val^k) - y))‖ ≤
      (∏ y ∈ conjugates p x, max 1 ‖σ y‖) * (1 / (p.val : ℝ)) *
      (max 1 ‖σ x‖ ^ relativeDegree p x)^(p.val^k) := by
  let f := σ.comp (algebraMap (totallyPadic p) A)
  let P := (minpoly (totallyPadic p) x).map f
  have he : P = ∏ y ∈ conjugates p x, (X - C (σ y)) := by
    unfold P f
    rw [← Polynomial.map_map, factorization,
      Polynomial.map_prod]
    simp
  have hd : P.natDegree = relativeDegree p x := natDegree_map f
  have hx : x ∈ conjugates p x := mem_conjugates.mpr IsConjRoot.refl
  have hz : P.eval (σ x) = 0 := by
    rw [he]
    simp only [eval_prod, eval_sub, eval_X, eval_C]
    exact prod_eq_zero hx (sub_self _)
  have hc (i : ℕ) :
      P.coeff i ∈ (algebraMap ℚ_[p.val] (PadicAlgCl p.val)).fieldRange := by
    unfold P
    rw [coeff_map]
    exact mem_totallyPadic.mp (Subtype.property _) σ
  have H := eval_bound k P _ (B := ∏ y ∈ conjugates p x, max 1 ‖σ y‖)
    (prod_nonneg fun _ _ ↦ by positivity) hc (fun i ↦ he ▸ coeff_le _ σ i) hz
  rw [hd, he] at H
  simpa only [map_prod, map_sub, map_pow, eval_prod, eval_sub, eval_X, eval_C] using H

theorem local_gain (p : Nat.Primes) (σ : A →+* PadicAlgCl p.val) (x : A) :
    ‖σ (∏ y ∈ conjugates p x, (x ^ p.val - y))‖ ≤
      (∏ y ∈ conjugates p x, max 1 ‖σ y‖) * (1 / (p.val : ℝ)) *
      (max 1 ‖σ x‖ ^ relativeDegree p x)^p.val := by
  simpa only [pow_one] using local_gain_iterate 1 p σ x

end TruthMines.TotallyPadic
