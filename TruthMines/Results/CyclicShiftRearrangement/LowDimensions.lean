module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TruthMines.Results.CyclicShiftRearrangement.NumericalRange

/-!
# Existence of a Least Numerical Range Rearrangement for `n ≤ 5`

For every dimension `n ≤ 5` and every weight vector `w : Fin n → ℝ`, the weighted cyclic shift
`S(w)` admits a rearrangement minimizing the numerical range `W(S(w ∘ σ))` under set inclusion:

- `n = 0`: vacuous (`W(A) = ∅` for every `0 × 0` matrix).
- `n = 1, 2, 3`: every permutation of `Fin n` is dihedral (`IsDihedralPerm`), so all
  rearrangements have identical numerical range.
- `n = 4, 5`: the characteristic polynomial of the doubled Hermitian part `H_θ(S(w))` is
  `det(x I - H_θ(w)) = x^n - x^{n-2} ∑ w_j^2 + x^{n-4} M_2(w) - 2 (∏ w_j) cos(n θ)`.
  Choosing a permutation `σ` maximizing the cyclic degree-2 matching sum `M_2(w ∘ σ)` minimizes
  `λ_θ(w ∘ σ)` simultaneously for every `θ ∈ ℝ`, including zero and repeated weights.

This formalizes the positive half of the classification, recovering existence in orders `n = 4, 5`
(already established by Chien–Kirkland–Li–Nakazato, LAA 2023, Theorems 4.4 and 5.3); the short
matching-polynomial proof formalized here holds uniformly for all real weight vectors `w : Fin n → ℝ`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.Results.CyclicShiftRearrangement

/-! ### Dihedral surjectivity for `n ≤ 3` -/

lemma isDihedralPerm_fin1 (P : Equiv.Perm (Fin 1)) : IsDihedralPerm P := by
  refine ⟨0, Or.inl fun i ↦ ?_⟩
  fin_cases i
  simp

lemma isDihedralPerm_fin2 (P : Equiv.Perm (Fin 2)) : IsDihedralPerm P := by
  have hne : (P 0).val ≠ (P 1).val := fun h ↦ by
    have := P.injective (Fin.ext h)
    exact absurd this (by decide)
  have h0 : (P 0).val < 2 := (P 0).isLt
  have h1 : (P 1).val < 2 := (P 1).isLt
  refine ⟨(P 0).val, Or.inl fun i ↦ ?_⟩
  fin_cases i
  · change (P 0).val = (0 + (P 0).val) % 2; omega
  · change (P 1).val = (1 + (P 0).val) % 2; omega

lemma isDihedralPerm_fin3 (P : Equiv.Perm (Fin 3)) : IsDihedralPerm P := by
  have h01 : (P 0).val ≠ (P 1).val := fun h ↦ absurd (P.injective (Fin.ext h)) (by decide)
  have h02 : (P 0).val ≠ (P 2).val := fun h ↦ absurd (P.injective (Fin.ext h)) (by decide)
  have h12 : (P 1).val ≠ (P 2).val := fun h ↦ absurd (P.injective (Fin.ext h)) (by decide)
  have h0 : (P 0).val < 3 := (P 0).isLt
  have h1 : (P 1).val < 3 := (P 1).isLt
  have h2 : (P 2).val < 3 := (P 2).isLt
  by_cases hstep : (P 1).val = ((P 0).val + 1) % 3
  · refine ⟨(P 0).val, Or.inl fun i ↦ ?_⟩
    fin_cases i
    · change (P 0).val = (0 + (P 0).val) % 3; omega
    · change (P 1).val = (1 + (P 0).val) % 3; omega
    · change (P 2).val = (2 + (P 0).val) % 3; omega
  · refine ⟨(P 0).val + 1, Or.inr fun i ↦ ?_⟩
    fin_cases i
    · change (P 0).val = ((P 0).val + 1 + (3 - 1 - 0)) % 3; omega
    · change (P 1).val = ((P 0).val + 1 + (3 - 1 - 1)) % 3; omega
    · change (P 2).val = ((P 0).val + 1 + (3 - 1 - 2)) % 3; omega

lemma hasLeastRearrangement_fin0 (w : Fin 0 → ℝ) : HasLeastRearrangement w := by
  refine ⟨1, fun τ z hz ↦ ?_⟩
  rcases hz with ⟨x, hx, _⟩
  have hx0 : x = 0 := Subsingleton.elim x 0
  rw [hx0, norm_zero] at hx
  exact absurd hx (by norm_num)

lemma hasLeastRearrangement_of_all_dihedral {n : ℕ}
    (hall : ∀ P : Equiv.Perm (Fin n), IsDihedralPerm P) (w : Fin n → ℝ) :
    HasLeastRearrangement w := by
  refine ⟨1, fun τ ↦ ?_⟩
  have h1 : w ∘ (1 : Equiv.Perm (Fin n)) = w := rfl
  rw [h1, numericalRange_dihedral w (hall τ)]

/-! ### Trace zero and nonnegativity of `shiftSupport` for `n ≥ 2` -/

lemma trace_shiftHermitian {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) (w : Fin n → ℝ) :
    (shiftHermitian θ w).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : (i.val + 1) % n ≠ i.val := by
    have hi : i.val < n := i.isLt
    by_cases hlast : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlast]; omega
    · have heq : i.val + 1 = n := by omega
      rw [heq, Nat.mod_self]; omega
  simp [shiftHermitian, hermitianPart, weightedCyclicShift, Matrix.conjTranspose_apply, hne]

lemma shiftSupport_nonneg {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) (w : Fin n → ℝ) :
    0 ≤ shiftSupport θ w := by
  have hn0 : 0 < n := by omega
  have hH := isHermitian_hermitianPart θ (weightedCyclicShift w)
  have htr := hH.trace_eq_sum_eigenvalues
  rw [trace_shiftHermitian hn θ w] at htr
  have hsum0 : ∑ i : Fin n, hH.eigenvalues i = 0 := by
    have hre := congrArg Complex.re htr
    simp only [Complex.zero_re, Complex.re_sum] at hre
    simpa using hre.symm
  have hle : ∑ i : Fin n, hH.eigenvalues i ≤ ∑ _i : Fin n, shiftSupport θ w := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [shiftSupport, supportMax_eq_sup_eigenvalues hn0 θ (weightedCyclicShift w)]
    exact Finset.le_sup' (f := hH.eigenvalues) (Finset.mem_univ i)
  rw [hsum0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  nlinarith

/-! ### Exact characteristic polynomial formulas for `n = 4` and `n = 5` -/

/-- Degree-2 cyclic matching polynomial `M_2(w) = w_0^2 w_2^2 + w_1^2 w_3^2` for `n = 4`. -/
def matchingTwoFinFour (w : Fin 4 → ℝ) : ℝ :=
  (w 0) ^ 2 * (w 2) ^ 2 + (w 1) ^ 2 * (w 3) ^ 2

/-- Degree-2 cyclic matching polynomial
`M_2(w) = w_0^2 w_2^2 + w_1^2 w_3^2 + w_2^2 w_4^2 + w_3^2 w_0^2 + w_4^2 w_1^2` for `n = 5`. -/
def matchingTwoFinFive (w : Fin 5 → ℝ) : ℝ :=
  (w 0) ^ 2 * (w 2) ^ 2 + (w 1) ^ 2 * (w 3) ^ 2 + (w 2) ^ 2 * (w 4) ^ 2 +
    (w 3) ^ 2 * (w 0) ^ 2 + (w 4) ^ 2 * (w 1) ^ 2

private lemma exp_mul_exp_neg (z : ℂ) : Complex.exp z * Complex.exp (-z) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma exp_pow_add_exp_neg_pow (m : ℕ) (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) ^ m + Complex.exp (-((θ : ℂ) * Complex.I)) ^ m =
      (2 * Real.cos ((m : ℝ) * θ) : ℂ) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h1 : (m : ℂ) * ((θ : ℂ) * Complex.I) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (m : ℂ) * -((θ : ℂ) * Complex.I) = (((-((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma det_fin4_expand (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det = ∑ j : Fin 4, (-1 : ℂ) ^ j.val * M 0 j * (M.submatrix Fin.succ j.succAbove).det := by
  exact Matrix.det_succ_row_zero M

private lemma shiftHermitian_entry_fin4 (θ : ℝ) (w : Fin 4 → ℝ) (i j : Fin 4) :
    shiftHermitian θ w i j =
      (if (i.val + 1) % 4 = j.val then Complex.exp ((θ : ℂ) * Complex.I) * (w i : ℂ) else 0) +
      (if (j.val + 1) % 4 = i.val then Complex.exp (-((θ : ℂ) * Complex.I)) * (w j : ℂ) else 0) := by
  simp only [shiftHermitian, hermitianPart, weightedCyclicShift, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, smul_eq_mul,
    apply_ite star, star_zero, Complex.star_def, Complex.conj_ofReal, mul_ite, mul_zero]

private lemma shiftHermitian_entry_fin5 (θ : ℝ) (w : Fin 5 → ℝ) (i j : Fin 5) :
    shiftHermitian θ w i j =
      (if (i.val + 1) % 5 = j.val then Complex.exp ((θ : ℂ) * Complex.I) * (w i : ℂ) else 0) +
      (if (j.val + 1) % 5 = i.val then Complex.exp (-((θ : ℂ) * Complex.I)) * (w j : ℂ) else 0) := by
  simp only [shiftHermitian, hermitianPart, weightedCyclicShift, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, smul_eq_mul,
    apply_ite star, star_zero, Complex.star_def, Complex.conj_ofReal, mul_ite, mul_zero]

lemma det_sub_shiftHermitian_fin4 (θ : ℝ) (w : Fin 4 → ℝ) (x : ℝ) :
    ((x : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - shiftHermitian θ w).det =
      ((x ^ 4 - x ^ 2 * (∑ i : Fin 4, (w i) ^ 2) + matchingTwoFinFour w -
        2 * (∏ i : Fin 4, w i) * Real.cos (4 * θ) : ℝ) : ℂ) := by
  set α : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set β : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
  have hαβ : α * β = 1 := exp_mul_exp_neg _
  have hcos4 : α ^ 4 + β ^ 4 = (2 * Real.cos (4 * θ) : ℂ) := by
    simpa using exp_pow_add_exp_neg_pow 4 θ
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.det_fin_three, shiftHermitian_entry_fin4, matchingTwoFinFour,
    Fin.prod_univ_four]
  norm_num [Fin.succAbove]
  push_cast at hcos4 ⊢
  linear_combination
    (-(x : ℂ) ^ 2 * ((w 0 : ℂ) ^ 2 + (w 1 : ℂ) ^ 2 + (w 2 : ℂ) ^ 2 + (w 3 : ℂ) ^ 2) +
      ((w 0 : ℂ) ^ 2 * (w 2 : ℂ) ^ 2 + (w 1 : ℂ) ^ 2 * (w 3 : ℂ) ^ 2) * (α * β + 1)) * hαβ +
    (-(w 0 : ℂ) * (w 1 : ℂ) * (w 2 : ℂ) * (w 3 : ℂ)) * hcos4

lemma det_sub_shiftHermitian_fin5 (θ : ℝ) (w : Fin 5 → ℝ) (x : ℝ) :
    ((x : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ) - shiftHermitian θ w).det =
      ((x ^ 5 - x ^ 3 * (∑ i : Fin 5, (w i) ^ 2) + x * matchingTwoFinFive w -
        2 * (∏ i : Fin 5, w i) * Real.cos (5 * θ) : ℝ) : ℂ) := by
  set α : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set β : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
  have hαβ : α * β = 1 := exp_mul_exp_neg _
  have hcos5 : α ^ 5 + β ^ 5 = (2 * Real.cos (5 * θ) : ℂ) := by
    simpa using exp_pow_add_exp_neg_pow 5 θ
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [det_fin4_expand, Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.submatrix_apply, shiftHermitian_entry_fin5, matchingTwoFinFive, Fin.prod_univ_five,
    Fin.sum_univ_five]
  norm_num [Fin.succAbove]
  push_cast at hcos5 ⊢
  linear_combination
    (-(x : ℂ) ^ 3 * ((w 0 : ℂ) ^ 2 + (w 1 : ℂ) ^ 2 + (w 2 : ℂ) ^ 2 + (w 3 : ℂ) ^ 2 + (w 4 : ℂ) ^ 2) +
      (x : ℂ) * ((w 0 : ℂ) ^ 2 * (w 2 : ℂ) ^ 2 + (w 1 : ℂ) ^ 2 * (w 3 : ℂ) ^ 2 +
        (w 2 : ℂ) ^ 2 * (w 4 : ℂ) ^ 2 + (w 3 : ℂ) ^ 2 * (w 0 : ℂ) ^ 2 +
        (w 4 : ℂ) ^ 2 * (w 1 : ℂ) ^ 2) * (α * β + 1)) * hαβ +
    (-(w 0 : ℂ) * (w 1 : ℂ) * (w 2 : ℂ) * (w 3 : ℂ) * (w 4 : ℂ)) * hcos5

/-! ### Simultaneous support minimization via maximizing `M_2` -/

private lemma shiftSupport_le_of_det_ge {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) (u v : Fin n → ℝ)
    (hdet : ∀ x : ℝ, 0 < x →
      (((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - shiftHermitian θ v).det).re ≤
        (((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - shiftHermitian θ u).det).re) :
    shiftSupport θ u ≤ shiftSupport θ v := by
  by_contra hlt
  push Not at hlt
  have hn0 : 0 < n := by omega
  have hv_nonneg : 0 ≤ shiftSupport θ v := shiftSupport_nonneg hn θ v
  set x₀ : ℝ := shiftSupport θ u
  have hx0_pos : 0 < x₀ := lt_of_le_of_lt hv_nonneg hlt
  have hHu := isHermitian_hermitianPart θ (weightedCyclicShift u)
  have hHv := isHermitian_hermitianPart θ (weightedCyclicShift v)
  -- `x₀` is an eigenvalue of `H_θ(u)`, so `det(x₀ I - H_θ(u)) = 0`
  have hdet_u : (((x₀ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - shiftHermitian θ u).det).re = 0 := by
    rw [det_sub_hermitian_eq_prod_eigenvalues hHu x₀]
    have hre : (∏ i : Fin n, ((x₀ - hHu.eigenvalues i : ℝ) : ℂ)).re =
        ∏ i : Fin n, (x₀ - hHu.eigenvalues i) := by
      rw [← Complex.ofReal_prod, Complex.ofReal_re]
    rw [hre]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne hHu.eigenvalues
    have hx0_eq : x₀ = hHu.eigenvalues i₀ := by
      change shiftSupport θ u = _
      rw [shiftSupport, supportMax_eq_sup_eigenvalues hn0 θ (weightedCyclicShift u)]
      exact hi₀
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by linarith)
  -- Every eigenvalue of `H_θ(v)` is strictly less than `x₀`, so `det(x₀ I - H_θ(v)) > 0`
  have hdet_v : 0 < (((x₀ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - shiftHermitian θ v).det).re := by
    rw [det_sub_hermitian_eq_prod_eigenvalues hHv x₀]
    have hre : (∏ i : Fin n, ((x₀ - hHv.eigenvalues i : ℝ) : ℂ)).re =
        ∏ i : Fin n, (x₀ - hHv.eigenvalues i) := by
      rw [← Complex.ofReal_prod, Complex.ofReal_re]
    rw [hre]
    refine Finset.prod_pos fun i _ ↦ ?_
    have hi_le : hHv.eigenvalues i ≤ shiftSupport θ v := by
      rw [shiftSupport, supportMax_eq_sup_eigenvalues hn0 θ (weightedCyclicShift v)]
      exact Finset.le_sup' (f := hHv.eigenvalues) (Finset.mem_univ i)
    linarith
  have hcmp := hdet x₀ hx0_pos
  linarith

lemma hasLeastRearrangement_fin4 (w : Fin 4 → ℝ) : HasLeastRearrangement w := by
  obtain ⟨σ, _, hσ_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin 4)))
    (fun τ : Equiv.Perm (Fin 4) ↦ matchingTwoFinFour (w ∘ τ)) ⟨1, Finset.mem_univ _⟩
  refine ⟨σ, fun τ ↦ ?_⟩
  rw [numericalRange_subset_iff_supportMax_le (by omega : 0 < 4)]
  intro θ
  apply shiftSupport_le_of_det_ge (by omega : 2 ≤ 4) θ (w ∘ σ) (w ∘ τ)
  intro x _
  rw [det_sub_shiftHermitian_fin4, det_sub_shiftHermitian_fin4, Complex.ofReal_re, Complex.ofReal_re]
  have hsum : ∑ i : Fin 4, ((w ∘ σ) i) ^ 2 = ∑ i : Fin 4, ((w ∘ τ) i) ^ 2 := by
    change ∑ i : Fin 4, (w (σ i)) ^ 2 = ∑ i : Fin 4, (w (τ i)) ^ 2
    rw [Equiv.sum_comp σ (fun j ↦ (w j) ^ 2), Equiv.sum_comp τ (fun j ↦ (w j) ^ 2)]
  have hprod : ∏ i : Fin 4, (w ∘ σ) i = ∏ i : Fin 4, (w ∘ τ) i := by
    change ∏ i : Fin 4, w (σ i) = ∏ i : Fin 4, w (τ i)
    rw [Equiv.prod_comp σ w, Equiv.prod_comp τ w]
  have hm2 : matchingTwoFinFour (w ∘ τ) ≤ matchingTwoFinFour (w ∘ σ) :=
    hσ_max τ (Finset.mem_univ τ)
  rw [hsum, hprod]
  linarith

lemma hasLeastRearrangement_fin5 (w : Fin 5 → ℝ) : HasLeastRearrangement w := by
  obtain ⟨σ, _, hσ_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin 5)))
    (fun τ : Equiv.Perm (Fin 5) ↦ matchingTwoFinFive (w ∘ τ)) ⟨1, Finset.mem_univ _⟩
  refine ⟨σ, fun τ ↦ ?_⟩
  rw [numericalRange_subset_iff_supportMax_le (by omega : 0 < 5)]
  intro θ
  apply shiftSupport_le_of_det_ge (by omega : 2 ≤ 5) θ (w ∘ σ) (w ∘ τ)
  intro x hx
  rw [det_sub_shiftHermitian_fin5, det_sub_shiftHermitian_fin5, Complex.ofReal_re, Complex.ofReal_re]
  have hsum : ∑ i : Fin 5, ((w ∘ σ) i) ^ 2 = ∑ i : Fin 5, ((w ∘ τ) i) ^ 2 := by
    change ∑ i : Fin 5, (w (σ i)) ^ 2 = ∑ i : Fin 5, (w (τ i)) ^ 2
    rw [Equiv.sum_comp σ (fun j ↦ (w j) ^ 2), Equiv.sum_comp τ (fun j ↦ (w j) ^ 2)]
  have hprod : ∏ i : Fin 5, (w ∘ σ) i = ∏ i : Fin 5, (w ∘ τ) i := by
    change ∏ i : Fin 5, w (σ i) = ∏ i : Fin 5, w (τ i)
    rw [Equiv.prod_comp σ w, Equiv.prod_comp τ w]
  have hm2 : matchingTwoFinFive (w ∘ τ) ≤ matchingTwoFinFive (w ∘ σ) :=
    hσ_max τ (Finset.mem_univ τ)
  rw [hsum, hprod]
  nlinarith

/-- Complete positive half: for every `n ≤ 5` and every real (in particular, nonnegative) weight
vector `w : Fin n → ℝ`, `S(w)` admits a least numerical range rearrangement. -/
theorem hasLeastRearrangement_of_le_five {n : ℕ} (hn : n ≤ 5) (w : Fin n → ℝ) :
    HasLeastRearrangement w := by
  interval_cases n
  · exact hasLeastRearrangement_fin0 w
  · exact hasLeastRearrangement_of_all_dihedral isDihedralPerm_fin1 w
  · exact hasLeastRearrangement_of_all_dihedral isDihedralPerm_fin2 w
  · exact hasLeastRearrangement_of_all_dihedral isDihedralPerm_fin3 w
  · exact hasLeastRearrangement_fin4 w
  · exact hasLeastRearrangement_fin5 w

end TruthMines.Results.CyclicShiftRearrangement
