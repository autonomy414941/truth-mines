module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TruthMines.Results.TorusPolynomialBounds.Defs

/-!
# Polynomial Characterization of `nullspace(M̂(n, d)) ∩ ℤ^{n+1}`

Establishes the exact isomorphism between Krishan and Vishwanathan's integer binomial nullspace
`InSymNullspace n d ψ` (`ψ : Fin (n + 1) → ℤ`) and integer polynomials `Q ∈ ℤ[X]` of degree at
most `n` divisible by `(1 - X)^(d + 1)` (equivalently `(X - 1)^(d + 1)`), together with
shift-invariance and submultiplicativity of the polynomial `ℓ₁`-norm.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.TorusPolynomialBounds

open Polynomial

/-- Polynomial in `ℤ[X]` of degree at most `n` associated to `ψ : Fin (n + 1) → ℤ`. -/
noncomputable def polyOfVec {n : ℕ} (ψ : Fin (n + 1) → ℤ) : Polynomial ℤ :=
  ∑ i : Fin (n + 1), monomial i.1 (ψ i)

/-- Coefficient vector in `ℤ^{n+1}` truncated to degree `≤ n` associated to `Q ∈ ℤ[X]`. -/
noncomputable def vecOfPoly (n : ℕ) (Q : Polynomial ℤ) : Fin (n + 1) → ℤ :=
  fun i => Q.coeff i.1

/-- `ℓ₁`-norm `∑_{m ∈ Q.support} |Q.coeff m|` of an integer polynomial `Q ∈ ℤ[X]`. -/
noncomputable def polyL1Norm (Q : Polynomial ℤ) : ℤ :=
  ∑ m ∈ Q.support, |Q.coeff m|

lemma coeff_polyOfVec {n : ℕ} (ψ : Fin (n + 1) → ℤ) (k : ℕ) :
    (polyOfVec ψ).coeff k = if hk : k < n + 1 then ψ ⟨k, hk⟩ else 0 := by
  unfold polyOfVec
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hk : k < n + 1
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hne
      have hval : i.1 ≠ k := fun h => hne (Fin.ext h)
      simp [hval]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hval : i.1 ≠ k := by omega
    simp [hval]

lemma coeff_polyOfVec_gt {n : ℕ} (ψ : Fin (n + 1) → ℤ) {k : ℕ} (hk : n < k) :
    (polyOfVec ψ).coeff k = 0 := by
  have hnot : ¬ (k < n + 1) := by omega
  simp [coeff_polyOfVec, hnot]

lemma vecOfPoly_polyOfVec {n : ℕ} (ψ : Fin (n + 1) → ℤ) :
    vecOfPoly n (polyOfVec ψ) = ψ := by
  funext i
  simp [vecOfPoly, coeff_polyOfVec, i.2]

lemma polyOfVec_vecOfPoly {n : ℕ} (Q : Polynomial ℤ) (hdeg : ∀ k > n, Q.coeff k = 0) :
    polyOfVec (vecOfPoly n Q) = Q := by
  ext k
  rw [coeff_polyOfVec]
  by_cases hk : k < n + 1
  · simp [hk, vecOfPoly]
  · simp [hk, hdeg k (by omega)]

lemma polyOfVec_eq_zero_iff {n : ℕ} (ψ : Fin (n + 1) → ℤ) :
    polyOfVec ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h
    rw [← vecOfPoly_polyOfVec ψ, h]
    funext i; simp [vecOfPoly]
  · rintro rfl
    ext k; simp [coeff_polyOfVec]

lemma polyL1Norm_eq_sum_range (Q : Polynomial ℤ) (M : ℕ) (hM : ∀ k ≥ M, Q.coeff k = 0) :
    polyL1Norm Q = ∑ k ∈ Finset.range M, |Q.coeff k| := by
  unfold polyL1Norm
  have hsub : Q.support ⊆ Finset.range M := by
    intro k hk
    rw [mem_support_iff] at hk
    rw [Finset.mem_range]
    by_contra hge
    exact hk (hM k (by omega))
  exact Finset.sum_subset hsub (fun k _ hk => by rw [notMem_support_iff.mp hk, abs_zero])

lemma l1Norm_vecOfPoly {n : ℕ} (Q : Polynomial ℤ) (hdeg : ∀ k > n, Q.coeff k = 0) :
    l1Norm (vecOfPoly n Q) = polyL1Norm Q := by
  rw [polyL1Norm_eq_sum_range Q (n + 1) (fun k hk => hdeg k (by omega))]
  unfold l1Norm vecOfPoly
  rw [← Fin.sum_univ_eq_sum_range (fun k => |Q.coeff k|) (n + 1)]

lemma polyL1Norm_polyOfVec {n : ℕ} (ψ : Fin (n + 1) → ℤ) :
    polyL1Norm (polyOfVec ψ) = l1Norm ψ := by
  rw [← l1Norm_vecOfPoly (polyOfVec ψ) (fun _ hk => coeff_polyOfVec_gt ψ hk),
    vecOfPoly_polyOfVec]

lemma polyL1Norm_nonneg (Q : Polynomial ℤ) : 0 ≤ polyL1Norm Q :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma polyL1Norm_neg (Q : Polynomial ℤ) : polyL1Norm (-Q) = polyL1Norm Q := by
  unfold polyL1Norm
  rw [support_neg]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp

lemma polyL1Norm_one : polyL1Norm 1 = 1 := by
  rw [polyL1Norm_eq_sum_range 1 1 (fun k hk => by
    have hne : k ≠ 0 := by omega
    simp [coeff_one, hne])]
  simp

lemma polyL1Norm_mul_X_pow (Q : Polynomial ℤ) (s : ℕ) :
    polyL1Norm (Q * X ^ s) = polyL1Norm Q := by
  let M := Q.natDegree + 1
  have hQ : ∀ k ≥ M, Q.coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hQXs : ∀ k ≥ M + s, (Q * X ^ s).coeff k = 0 := by
    intro k hk
    rw [mul_comm, coeff_X_pow_mul']
    split_ifs with hsk
    · exact hQ (k - s) (by omega)
    · rfl
  rw [polyL1Norm_eq_sum_range (Q * X ^ s) (M + s) hQXs,
      polyL1Norm_eq_sum_range Q M hQ,
      add_comm M s, Finset.sum_range_add]
  have hfirst : (∑ k ∈ Finset.range s, |(Q * X ^ s).coeff k|) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    have hnot : ¬ (s ≤ k) := Nat.not_le_of_lt hk
    rw [mul_comm, coeff_X_pow_mul']
    simp [hnot]
  rw [hfirst, zero_add]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [mul_comm, coeff_X_pow_mul']
  have hle : s ≤ s + m := Nat.le_add_right s m
  simp [hle]

lemma polyL1Norm_mul_le (A B : Polynomial ℤ) :
    polyL1Norm (A * B) ≤ polyL1Norm A * polyL1Norm B := by
  let a := A.natDegree
  let b := B.natDegree
  have hA : ∀ i ≥ a + 1, A.coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hB : ∀ j ≥ b + 1, B.coeff j = 0 := fun j hj =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hAB : ∀ k ≥ a + b + 1, (A * B).coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le (p := A) (q := B)).trans_lt (by omega))
  rw [polyL1Norm_eq_sum_range (A * B) (a + b + 1) hAB,
      polyL1Norm_eq_sum_range A (a + 1) hA,
      polyL1Norm_eq_sum_range B (b + 1) hB]
  let Pset : Finset (ℕ × ℕ) := Finset.range (a + 1) ×ˢ Finset.range (b + 1)
  have hcoeff : ∀ k : ℕ,
      (A * B).coeff k =
        ∑ p ∈ Pset.filter (fun p => p.1 + p.2 = k), A.coeff p.1 * B.coeff p.2 := by
    intro k
    rw [coeff_mul]
    have hsub : Pset.filter (fun p => p.1 + p.2 = k) ⊆ Finset.antidiagonal k := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact Finset.mem_antidiagonal.mpr hp.2
    refine (Finset.sum_subset hsub ?_).symm
    intro p hp hnot
    rw [Finset.mem_antidiagonal] at hp
    simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_range, hp, and_true,
      not_and_or] at hnot
    rcases hnot with ha | hb
    · rw [hA p.1 (by omega), zero_mul]
    · rw [hB p.2 (by omega), mul_zero]
  calc
    (∑ k ∈ Finset.range (a + b + 1), |(A * B).coeff k|)
      ≤ ∑ k ∈ Finset.range (a + b + 1),
          ∑ p ∈ Pset.filter (fun p => p.1 + p.2 = k), |A.coeff p.1| * |B.coeff p.2| := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [hcoeff k]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum (fun p _ => ?_)
        rw [abs_mul]
    _ = ∑ p ∈ Pset, |A.coeff p.1| * |B.coeff p.2| := by
        refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
        simp only [Pset, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
    _ = (∑ i ∈ Finset.range (a + 1), |A.coeff i|) *
          (∑ j ∈ Finset.range (b + 1), |B.coeff j|) := by
        simp only [Pset]
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]

lemma polyL1Norm_pow_le (A : Polynomial ℤ) (r : ℕ) :
    polyL1Norm (A ^ r) ≤ (polyL1Norm A) ^ r := by
  induction r with
  | zero => simp [polyL1Norm_one]
  | succ r ih =>
    rw [pow_succ, pow_succ]
    exact (polyL1Norm_mul_le (A ^ r) A).trans
      (mul_le_mul_of_nonneg_right ih (polyL1Norm_nonneg A))

/-! ## Taylor shift at `1` and exact divisibility characterization -/

lemma coeff_X_add_one_pow (i j : ℕ) :
    ((X + 1 : Polynomial ℤ) ^ i).coeff j = (Nat.choose i j : ℤ) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp [coeff_one, Nat.choose_zero_succ]
  | succ i ih =>
    rw [pow_succ, mul_add, mul_one, coeff_add]
    cases j with
    | zero =>
      have h0 : ((X + 1 : Polynomial ℤ) ^ i * X).coeff 0 = 0 := by
        simp
      rw [h0, zero_add, ih 0]
      simp
    | succ j =>
      rw [coeff_mul_X, ih j, ih (j + 1), Nat.choose_succ_succ]
      push_cast
      ring

lemma coeff_polyOfVec_comp_X_add_one {n : ℕ} (ψ : Fin (n + 1) → ℤ) (j : ℕ) :
    ((polyOfVec ψ).comp (X + 1)).coeff j =
      ∑ i : Fin (n + 1), (Nat.choose i.1 j : ℤ) * ψ i := by
  unfold polyOfVec
  have hmon :
      (∑ i : Fin (n + 1), monomial i.1 (ψ i)) =
        ∑ i : Fin (n + 1), C (ψ i) * X ^ i.1 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [C_mul_X_pow_eq_monomial]
  rw [hmon, sum_comp, finsetSum_coeff]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, coeff_X_add_one_pow, mul_comm]

lemma X_pow_dvd_iff (m : ℕ) (R : Polynomial ℤ) :
    (X : Polynomial ℤ) ^ m ∣ R ↔ ∀ j < m, R.coeff j = 0 := by
  constructor
  · rintro ⟨S, rfl⟩ j hj
    rw [coeff_X_pow_mul']
    have hnot : ¬ (m ≤ j) := Nat.not_le_of_lt hj
    simp [hnot]
  · intro hzero
    let S : Polynomial ℤ :=
      ∑ k ∈ Finset.range (R.natDegree + 1), monomial k (R.coeff (k + m))
    refine ⟨S, ?_⟩
    ext t
    rw [coeff_X_pow_mul']
    by_cases hmt : m ≤ t
    · simp only [hmt, ↓reduceIte, S, finsetSum_coeff, coeff_monomial]
      by_cases hlt : t - m < R.natDegree + 1
      · rw [Finset.sum_eq_single (t - m)]
        · simp [Nat.sub_add_cancel hmt]
        · intro k _ hne
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hlt) hnot
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
        · intro k hk
          rw [Finset.mem_range] at hk
          have hne : k ≠ t - m := by omega
          simp [hne]
    · simp only [hmt, ↓reduceIte]
      exact hzero t (Nat.lt_of_not_ge hmt)

lemma X_sub_one_pow_dvd_iff (m : ℕ) (Q : Polynomial ℤ) :
    (X - 1 : Polynomial ℤ) ^ m ∣ Q ↔ (X : Polynomial ℤ) ^ m ∣ Q.comp (X + 1) := by
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨S.comp (X + 1), ?_⟩
    rw [mul_comp, pow_comp, sub_comp, X_comp, one_comp, add_sub_cancel_right]
  · rintro ⟨T, hT⟩
    refine ⟨T.comp (X - 1), ?_⟩
    have hcomp := congrArg (fun P : Polynomial ℤ => P.comp (X - 1)) hT
    have hL : (Q.comp (X + 1)).comp (X - 1) = Q := by
      rw [comp_assoc, add_comp, X_comp, one_comp, sub_add_cancel, comp_X]
    have hR : ((X : Polynomial ℤ) ^ m * T).comp (X - 1) =
        (X - 1 : Polynomial ℤ) ^ m * T.comp (X - 1) := by
      rw [mul_comp, pow_comp, X_comp]
    rwa [hL, hR] at hcomp

lemma one_sub_X_pow_eq (m : ℕ) :
    (1 - X : Polynomial ℤ) ^ m = (-1 : Polynomial ℤ) ^ m * (X - 1 : Polynomial ℤ) ^ m := by
  rw [← mul_pow]
  congr 1
  ring

lemma one_sub_X_pow_dvd_iff_X_sub_one_pow_dvd (m : ℕ) (Q : Polynomial ℤ) :
    (1 - X : Polynomial ℤ) ^ m ∣ Q ↔ (X - 1 : Polynomial ℤ) ^ m ∣ Q := by
  have hinv : (-1 : Polynomial ℤ) ^ m * (-1 : Polynomial ℤ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨(-1 : Polynomial ℤ) ^ m * S, ?_⟩
    rw [one_sub_X_pow_eq]
    ring
  · rintro ⟨S, rfl⟩
    refine ⟨(-1 : Polynomial ℤ) ^ m * S, ?_⟩
    calc
      (X - 1 : Polynomial ℤ) ^ m * S
        = ((-1 : Polynomial ℤ) ^ m * (-1 : Polynomial ℤ) ^ m) *
            (X - 1 : Polynomial ℤ) ^ m * S := by rw [hinv, one_mul]
      _ = ((-1 : Polynomial ℤ) ^ m * (X - 1 : Polynomial ℤ) ^ m) *
            ((-1 : Polynomial ℤ) ^ m * S) := by ring
      _ = (1 - X : Polynomial ℤ) ^ m * ((-1 : Polynomial ℤ) ^ m * S) := by
            rw [← one_sub_X_pow_eq]

/-- Exact polynomial characterization of `InSymNullspace n d ψ`. -/
theorem inSymNullspace_iff_one_sub_X_pow_dvd {n d : ℕ} (ψ : Fin (n + 1) → ℤ) :
    InSymNullspace n d ψ ↔ (1 - X : Polynomial ℤ) ^ (d + 1) ∣ polyOfVec ψ := by
  rw [one_sub_X_pow_dvd_iff_X_sub_one_pow_dvd, X_sub_one_pow_dvd_iff, X_pow_dvd_iff]
  unfold InSymNullspace
  constructor
  · intro h j hj
    rw [coeff_polyOfVec_comp_X_add_one]
    exact h ⟨j, hj⟩
  · intro h j
    rw [← coeff_polyOfVec_comp_X_add_one]
    exact h j.1 j.2

theorem inSymNullspace_vecOfPoly_of_dvd {n d : ℕ} {Q : Polynomial ℤ}
    (hdvd : (1 - X : Polynomial ℤ) ^ (d + 1) ∣ Q) (hdeg : ∀ k > n, Q.coeff k = 0) :
    InSymNullspace n d (vecOfPoly n Q) := by
  rw [inSymNullspace_iff_one_sub_X_pow_dvd, polyOfVec_vecOfPoly Q hdeg]
  exact hdvd

/-! ## Degree and top-coefficient properties of `(1 - X)^N * P` -/

lemma coeff_one_sub_X_pow_top_and_gt (N : ℕ) :
    ((1 - X : Polynomial ℤ) ^ N).coeff N = (-1 : ℤ) ^ N ∧
      ∀ k > N, ((1 - X : Polynomial ℤ) ^ N).coeff k = 0 := by
  induction N with
  | zero =>
    refine ⟨by simp, fun k hk => ?_⟩
    have hne : k ≠ 0 := by omega
    simp [coeff_one, hne]
  | succ N ih =>
    have hstep : (1 - X : Polynomial ℤ) ^ (N + 1) =
        (1 - X : Polynomial ℤ) ^ N - (1 - X : Polynomial ℤ) ^ N * X := by
      rw [pow_succ]
      ring
    refine ⟨?_, fun k hk => ?_⟩
    · rw [hstep, coeff_sub, coeff_mul_X, ih.2 (N + 1) (Nat.lt_succ_self N), ih.1, pow_succ]
      ring
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hstep, coeff_sub, coeff_mul_X, ih.2 (m + 1) (by omega), ih.2 m (by omega), sub_zero]

lemma coeff_one_sub_X_pow_top (N : ℕ) :
    ((1 - X : Polynomial ℤ) ^ N).coeff N = (-1 : ℤ) ^ N :=
  (coeff_one_sub_X_pow_top_and_gt N).1

lemma coeff_one_sub_X_pow_gt (N : ℕ) {k : ℕ} (hk : N < k) :
    ((1 - X : Polynomial ℤ) ^ N).coeff k = 0 :=
  (coeff_one_sub_X_pow_top_and_gt N).2 k hk

lemma coeff_one_sub_X_pow_mul_top (N m : ℕ) {P : Polynomial ℤ}
    (hP : ∀ k > m, P.coeff k = 0) :
    ((1 - X : Polynomial ℤ) ^ N * P).coeff (N + m) = (-1 : ℤ) ^ N * P.coeff m := by
  have hmem : (N, m) ∈ Finset.antidiagonal (N + m) := Finset.mem_antidiagonal.mpr rfl
  rw [coeff_mul, Finset.sum_eq_single (N, m)]
  · rw [coeff_one_sub_X_pow_top]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : N < p.1
    · rw [coeff_one_sub_X_pow_gt N h1, zero_mul]
    · have h2 : m < p.2 := by
        have hne1 : p.1 ≠ N := fun h1eq => hne (Prod.ext h1eq (by omega))
        omega
      rw [hP p.2 h2, mul_zero]
  · intro hnot
    exact absurd hmem hnot

lemma coeff_one_sub_X_pow_mul_gt (N m : ℕ) {P : Polynomial ℤ}
    (hP : ∀ k > m, P.coeff k = 0) {k : ℕ} (hk : N + m < k) :
    ((1 - X : Polynomial ℤ) ^ N * P).coeff k = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero (fun p hp => ?_)
  rw [Finset.mem_antidiagonal] at hp
  by_cases h1 : N < p.1
  · rw [coeff_one_sub_X_pow_gt N h1, zero_mul]
  · have h2 : m < p.2 := by omega
    rw [hP p.2 h2, mul_zero]

lemma quotient_coeff_gt_zero_of_one_sub_X_pow_mul {n d : ℕ} (hd : d < n)
    {P : Polynomial ℤ} {ψ : Fin (n + 1) → ℤ}
    (hEq : (1 - X : Polynomial ℤ) ^ (d + 1) * P = polyOfVec ψ) :
    ∀ k > n - (d + 1), P.coeff k = 0 := by
  by_cases hP0 : P = 0
  · intro k _; simp [hP0]
  · intro k hk
    by_contra hck
    have hdeg_ge : n - (d + 1) < P.natDegree :=
      lt_of_lt_of_le hk (le_natDegree_of_ne_zero hck)
    have htop := coeff_one_sub_X_pow_mul_top (d + 1) P.natDegree
      (fun j hj => coeff_eq_zero_of_natDegree_lt hj)
    have hgt : n < (d + 1) + P.natDegree := by omega
    rw [hEq, coeff_polyOfVec_gt ψ hgt] at htop
    have hlc : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    have hpow : ((-1 : ℤ) ^ (d + 1)) ≠ 0 := pow_ne_zero _ (by decide)
    exact mul_ne_zero hpow hlc htop.symm

end TruthMines.Results.TorusPolynomialBounds
