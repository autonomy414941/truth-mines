module

public import TruthMines.Results.CrossPolytopePacking.Test

/-!
# Monic polynomials and a finite band of degrees

A quadratic weight vanishing at both ends of a band is an approximate
positive eigenvector for the three-term recurrence. The two boundary terms
left by shifting degrees have nonnegative coefficients.
-/

@[expose] public noncomputable section

open Finset Polynomial
open scoped Classical

namespace TruthMines.Results.CrossPolytopePacking

def poly (n : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | k + 2 => X * poly n (k + 1) - C (beta n (k + 1)) * poly n k

lemma poly_deg (n k : ℕ) : (poly n k).natDegree ≤ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [poly]
  | one => simp [poly]
  | more k h₀ h₁ =>
    rw [poly]
    refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X]
      omega
    · exact (natDegree_C_mul_le ..).trans (by omega)

lemma poly_val {ι : Type} [Fintype ι] {x y : ι → ℝ} (hx : inner x x = 1)
    (hy : inner y y = 1) (k : ℕ) :
    (poly (Fintype.card ι) k).eval (inner x y) = (zonal ι k).val x y := by
  induction k using Nat.twoStepInduction with
  | zero => simp [poly, zonal_zero]
  | one => simp [poly, zonal_one]
  | more k h₀ h₁ =>
    rw [poly, eval_sub, eval_mul, eval_mul, eval_X, eval_C, h₁, h₀, zonal_succ hx hy]

lemma beta_quarter {n : ℕ} (hn : 5 ≤ n) (k : ℕ) : beta n k ≤ 1 / 4 := by
  have a := axis_gt hn k
  have hn' : 5 ≤ (n : ℝ) := by exact_mod_cast hn
  unfold beta
  rw [div_le_iff₀ (mul_pos (by linarith : 0 < axis n k - 2) (by linarith : 0 < axis n k))]
  unfold axis
  nlinarith only [mul_nonneg (by linarith : 0 ≤ (n : ℝ) - 4)
    (by linarith : 0 ≤ (n : ℝ) - 2)]

lemma poly_one_pos {n : ℕ} (hn : 5 ≤ n) (k : ℕ) : 0 < (poly n k).eval 1 := by
  suffices 0 < (poly n k).eval 1 ∧ (poly n k).eval 1 ≤ 2 * (poly n (k+1)).eval 1 from this.1
  induction k with
  | zero => norm_num [poly]
  | succ k ih =>
    rw [poly.eq_3 n k, eval_sub, eval_mul, eval_mul, eval_X, eval_C]
    have h := mul_le_mul_of_nonneg_right (beta_quarter hn (k+1)) ih.1.le
    constructor <;> linarith [ih.1, ih.2]

variable {r t : ℝ} {n L m : ℕ}

/-- The two zeros of the quadratic are at 0 and L+2. -/
def weight (r : ℝ) (L i : ℕ) : ℝ := i * ((L : ℝ) + 2 - i) * (r⁻¹)^i

lemma weight_nonneg (hr : 0 < r) {i : ℕ} (hi : i ≤ L+2) : 0 ≤ weight r L i := by
  have h : (i : ℝ) ≤ L + 2 := by exact_mod_cast hi
  unfold weight
  exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h)) (by positivity)

lemma weight_one_pos (hr : 0 < r) (L : ℕ) : 0 < weight r L 1 := by
  unfold weight
  push_cast
  have h : 0 < (L : ℝ) + 2 - 1 := by linarith [(Nat.cast_nonneg (α := ℝ) L)]
  positivity

lemma weight_step (hr : 0 < r) (ht : t * ((L : ℝ) + 1) ≤ 2 * r * L)
    {i : ℕ} (hi : i ≤ L) {b : ℝ} (hb : r^2 ≤ b) :
    0 ≤ weight r L i + b * weight r L (i+2) - t * weight r L (i+1) := by
  have h₀ : (i : ℝ) ≤ L := by exact_mod_cast hi
  have h₁ : t ≤ 2*r := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) L)]
  have h₂ : (L : ℝ) + 1 ≤ (i+1 : ℝ) * (L+1-i : ℝ) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr h₀)]
  have h₃ : 0 ≤ (2*r - t) * ((i+1 : ℝ)*(L+1-i : ℝ)) - 2*r := by
    linarith only [ht, mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₁)]
  refine le_trans (b := weight r L i + r^2 * weight r L (i+2) - t * weight r L (i+1)) ?_ ?_
  · refine (mul_nonneg h₃ (by positivity : 0 ≤ (r⁻¹)^(i+1))).trans_eq ?_
    unfold weight
    push_cast
    rw [pow_succ, pow_add _ i 2]
    field_simp
    ring
  · gcongr
    exact weight_nonneg hr (by omega)

def band (n m L : ℕ) (r : ℝ) : ℝ[X] :=
  ∑ i ∈ range (L+1), C (weight r L (i+1)) * poly n (m+i+1)

lemma band_deg (n m L : ℕ) (r : ℝ) : (band n m L r).natDegree ≤ m + L + 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le ..).trans ?_
  exact (poly_deg n (m+i+1)).trans (by have := mem_range.mp hi; omega)

lemma band_val (n m L : ℕ) (r u : ℝ) :
    (band n m L r).eval u =
      ∑ i ∈ range (L+1), weight r L (i+1) * (poly n (m+i+1)).eval u := by
  simp only [band, eval_finsetSum, eval_mul, eval_C]

lemma band_one_pos (hn : 5 ≤ n) (hr : 0 < r) (m L : ℕ) :
    0 < (band n m L r).eval 1 := by
  rw [band_val]
  apply sum_pos'
  · intro i hi
    have := mem_range.mp hi
    exact mul_nonneg (weight_nonneg hr (by omega)) (poly_one_pos hn _).le
  · exact ⟨0, by simp, mul_pos (weight_one_pos hr L) (poly_one_pos hn _)⟩

end TruthMines.Results.CrossPolytopePacking
