module

public import TruthMines.Results.SpinTransport.Statement
public import TruthMines.Core.LinearAlgebra.Unitary

/-!
# Infinite-temperature scalar product on finite quantum systems

We use the real part of the normalized Hilbert–Schmidt product, including on
non-self-adjoint words. The normalization is independent of the number of sites.
-/

open Matrix Finset ComplexConjugate TruthMines.Core
open TruthMines.Core.LinearAlgebra
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]


def size (A : Op ι) := Real.sqrt (pair A A)

omit [Nonempty ι] in
@[simp] theorem pair_zero_l (A : Op ι) : pair 0 A = 0 := by simp [pair, hsInner]
omit [Nonempty ι] in
@[simp] theorem pair_zero_r (A : Op ι) : pair A 0 = 0 := by simp [pair, hsInner]

omit [DecidableEq ι] [Nonempty ι] in
theorem pair_swap (A B : Op ι) : pair A B = pair B A := by
  simp only [pair, ← hsInner_conj_symm A B, Complex.star_def, Complex.conj_re]

omit [Nonempty ι] in
theorem pair_add_l (A B C : Op ι) : pair (A+B) C = pair A C + pair B C := by
  simp [pair, hsInner_add_left, add_div]
omit [Nonempty ι] in
theorem pair_add_r (A B C : Op ι) : pair A (B+C) = pair A B + pair A C := by
  simp [pair, hsInner_add_right, add_div]
omit [DecidableEq ι] [Nonempty ι] in
theorem pair_sub_l (A B C : Op ι) : pair (A-B) C = pair A C - pair B C := by
  simp [pair, hsInner, sub_mul, sub_div]
omit [DecidableEq ι] [Nonempty ι] in
theorem pair_sub_r (A B C : Op ι) : pair A (B-C) = pair A B - pair A C := by
  simp [pair, hsInner, mul_sub, sub_div]
omit [Nonempty ι] in
theorem pair_smul_l (c : ℝ) (A B : Op ι) : pair (c • A) B = c * pair A B := by
  rw [← Complex.coe_smul, pair, pair, hsInner_smul_left]
  simp [mul_div_assoc]
omit [Nonempty ι] in
theorem pair_smul_r (c : ℝ) (A B : Op ι) : pair A (c • B) = c * pair A B := by
  rw [pair_swap, pair_smul_l, pair_swap]

omit [Nonempty ι] in
theorem pair_sum_l {α : Type*} (s : Finset α) (f : α → Op ι) (B : Op ι) :
    pair (∑ i ∈ s, f i) B = ∑ i ∈ s, pair (f i) B := by
  simp only [pair, hsInner_sum_left, Complex.re_sum, sum_div]
omit [Nonempty ι] in
theorem pair_sum_r {α : Type*} (s : Finset α) (A : Op ι) (f : α → Op ι) :
    pair A (∑ i ∈ s, f i) = ∑ i ∈ s, pair A (f i) := by
  simp only [pair, hsInner_sum_right, Complex.re_sum, sum_div]

omit [DecidableEq ι] in
theorem pair_nn (A : Op ι) : 0 ≤ pair A A := by
  rw [pair, hsInner_self_eq_hsNormSq, Complex.ofReal_re]
  exact div_nonneg (hsNormSq_nonneg _) (by positivity)

omit [DecidableEq ι] [Nonempty ι] in
theorem size_nn (A : Op ι) : 0 ≤ size A := Real.sqrt_nonneg _
omit [DecidableEq ι] in
theorem size_sq (A : Op ι) : size A ^ 2 = pair A A := Real.sq_sqrt (pair_nn A)
theorem pair_one : pair (1 : Op ι) 1 = 1 := by
  simp [pair, hsInner, Fintype.card_ne_zero]

omit [DecidableEq ι] [Nonempty ι] in
theorem pair_left (A B C : Op ι) : pair (A*B) C = pair B (Aᴴ*C) := by
  simp [pair, hsInner, Matrix.mul_assoc]
omit [DecidableEq ι] [Nonempty ι] in
theorem pair_right (A B C : Op ι) : pair (A*B) C = pair A (C*Bᴴ) := by
  unfold pair hsInner
  rw [conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm Bᴴ, Matrix.mul_assoc]

theorem pair_le (A B : Op ι) : |pair A B| ≤ size A * size B := by
  have ha := size_nn A
  have hb := size_nn B
  by_cases h : size A = 0
  · have hp := size_sq A
    rw [h, pow_two, zero_mul] at hp
    have hz : A = 0 := by
      rw [pair, hsInner_self_eq_hsNormSq, Complex.ofReal_re] at hp
      exact (hsNormSq_eq_zero_iff A).mp ((div_eq_zero_iff.mp hp.symm).resolve_right
        (by positivity))
    simp [hz, size]
  have hn := pair_nn (pair A A • B - pair A B • A)
  simp only [pair_sub_l, pair_sub_r, pair_smul_l, pair_smul_r, pair_swap B A] at hn
  have hh : pair A B ^ 2 ≤ pair A A * pair B B := by
    apply (mul_le_mul_iff_right₀ (show 0 < pair A A by rw [← size_sq]; positivity)).mp
    linarith
  rw [← size_sq, ← size_sq, ← mul_pow] at hh
  exact le_of_sq_le_sq (by rwa [sq_abs]) (mul_nonneg ha hb)

omit [Nonempty ι] in
@[simp] theorem size_zero : size (0 : Op ι) = 0 := by simp [size]
theorem size_add (A B : Op ι) : size (A+B) ≤ size A + size B := by
  apply le_of_sq_le_sq _ (add_nonneg (size_nn _) (size_nn _))
  rw [size_sq, pair_add_l, pair_add_r, pair_add_r, pair_swap B A, add_sq, size_sq, size_sq]
  linarith [(le_abs_self _).trans (pair_le A B)]

theorem size_smul (c : ℝ) (A : Op ι) : size (c • A) = |c| * size A := by
  apply (sq_eq_sq₀ (size_nn _) (mul_nonneg (abs_nonneg _) (size_nn _))).mp
  rw [size_sq, pair_smul_l, pair_smul_r, mul_pow, sq_abs, size_sq]
  ring

@[simp] theorem size_neg (A : Op ι) : size (-A) = size A := by
  simpa using size_smul (-1) A
theorem size_sub (A B : Op ι) : size (A-B) ≤ size A + size B := by
  simpa [sub_eq_add_neg] using size_add A (-B)

theorem size_sum {α : Type*} (s : Finset α) (f : α → Op ι) :
    size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (size_add _ _).trans (add_le_add_right ih _)

theorem size_sum_le {α : Type*} (s : Finset α) (f : α → Op ι) {c : ℝ}
    (h : ∀ i ∈ s, size (f i) ≤ c) : size (∑ i ∈ s, f i) ≤ s.card*c := by
  simpa using (size_sum s f).trans (sum_le_sum h)

theorem size_orthogonal {α : Type*} (s : Finset α) (f : α → Op ι)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → pair (f i) (f j) = 0) :
    size (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, size (f i)^2 := by
  rw [size_sq, pair_sum_l]
  refine sum_congr rfl fun i hi => ?_
  rw [pair_sum_r, sum_eq_single_of_mem i hi (fun j hj hji => h i hi j hj (Ne.symm hji)),
    size_sq]

omit [DecidableEq ι] [Nonempty ι] in
theorem size_adj (A : Op ι) : size Aᴴ = size A := by
  simp [size, pair, hsInner_self_eq_hsNormSq, hsNormSq_conjTranspose]

theorem size_unit {A : Op ι} (h : Aᴴ * A = 1) : size A = 1 := by
  have hp : pair A A = pair (1 : Op ι) 1 := by simp [pair, hsInner, h]
  rw [size, hp, pair_one, Real.sqrt_one]

omit [Nonempty ι] in
theorem size_unit_left {U : Op ι} (h : Uᴴ * U = 1) (A : Op ι) : size (U*A) = size A := by
  simp only [size, pair_left U A, ← Matrix.mul_assoc Uᴴ U, h, one_mul]

end TruthMines.Results.SpinTransport
