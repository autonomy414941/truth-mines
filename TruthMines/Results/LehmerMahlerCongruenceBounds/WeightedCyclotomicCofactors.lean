module

public import TruthMines.Results.LehmerMahlerCongruenceBounds.MahlerMeasureAndResultantDivisibility
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weighted Cyclotomic Cofactors, Half-Angle Factorization, and Universal Quadratic Elimination

This module establishes the general pure-algebraic machinery underlying our sharpenings of
congruence-constrained Mahler measure bounds:

1. **Pure-Algebraic Unit-Circle Half-Angle Factorization (`exists_unit_sq_of_norm_eq_one`)**:
   Every `z ∈ ℂ` with `‖z‖ = 1` admits a representation `z = (a + b I)^2` with `a^2 + b^2 = 1`,
   giving `‖1 + z‖ = 2 |a|` and `‖1 - z‖ = 2 |b|` without trigonometric functions.
2. **Bernoulli-Weighted Binomial Torus Inequality (`weighted_binomial_unitCircle_bound`)** and
   **Master Weighted Cyclotomic Cofactor Resultant Theorem (`weighted_cyclotomic_cofactor_pow_bound`)**:
   Via Bernoulli's inequality `one_add_mul_le_pow`, `((m + 1)^(m + 1)) t^m (1 - t) ≤ m^m` on `[0, 1]`,
   which pairs any `m^d`-divisible cyclotomic resultant `(1 + s₁ X^k)(1 - s₂ X^r)` (`s₁², s₂² = 1`)
   with its complementary cofactor `(1 - s₁ X^k)(1 + s₂ X^r)` to cancel `m^(m d)` identically and
   upgrade the base ratio from `m / 4` to `(m + 1) / 4`.
3. **Real-Root IVT Lower Bounds and Universal Quadratic Elimination
   (`quadratic_lehmerCandidate_mahlerMeasure_ge`)**:
   Every quadratic `IsLehmerCandidate P` (`deg P = 2`) satisfies `|P.coeff 1| ≥ 3` and
   `intMahlerMeasure P ≥ |P.coeff 1| - 1 ≥ 2`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.LehmerMahlerCongruenceBounds

open Polynomial

/-! ## Divisibility and geometric-sum decomposition of integer polynomials -/

/-- If `m` divides every coefficient of `F : ℤ[X]`, then `F = C m * Q` for some `Q : ℤ[X]`. -/
lemma exists_eq_C_mul_of_forall_coeff_dvd (F : ℤ[X]) (m : ℤ)
    (hdvd : ∀ i : ℕ, m ∣ F.coeff i) : ∃ Q : ℤ[X], F = C m * Q := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨0, ?_⟩
    ext i
    simpa using zero_dvd_iff.mp (hdvd i)
  · refine ⟨∑ i ∈ F.support, monomial i (F.coeff i / m), ?_⟩
    ext j
    rw [coeff_C_mul, Polynomial.finsetSum_coeff]
    simp only [coeff_monomial]
    by_cases hj : j ∈ F.support
    · rw [Finset.sum_eq_single j (fun b _ hne ↦ by simp [hne]) (fun hnot ↦ (hnot hj).elim)]
      simp only [↓reduceIte]
      exact (Int.mul_ediv_cancel' (hdvd j)).symm
    · have hzero : (∑ x ∈ F.support, if x = j then F.coeff x / m else 0) = 0 := by
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hne : b ≠ j := fun hbj ↦ hj (hbj ▸ hb)
        simp [hne]
      rw [hzero, mul_zero]
      exact notMem_support_iff.mp hj

/-- Interior geometric sum `X + X^2 + ⋯ + X^(d - 1)`. -/
noncomputable def interiorGeomSum (d : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.Ico 1 d, X ^ j

lemma one_sub_X_mul_interiorGeomSum :
    ∀ {d : ℕ}, 1 ≤ d → (1 - X : ℤ[X]) * interiorGeomSum d = X - X ^ d := by
  intro d hd
  rcases d with _ | n
  · omega
  · clear hd
    induction n with
    | zero =>
      simp [interiorGeomSum]
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hsplit : Finset.Ico 1 (k + 1 + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Ico 1 (k + 1) := by simp
      rw [interiorGeomSum, hsplit, Finset.sum_insert hnotmem, mul_add]
      change (1 - X : ℤ[X]) * X ^ (k + 1) + (1 - X) * interiorGeomSum (k + 1) = X - X ^ (k + 1 + 1)
      rw [ih, pow_succ (X : ℤ[X]) (k + 1)]
      ring

/-- Every `P ∈ InSingleResidueClass m r` decomposes as `X^d + C r * interiorGeomSum d + 1 + C m * S`. -/
lemma single_residue_class_poly_decomp {P : ℤ[X]} {m r : ℤ}
    (hP : InSingleResidueClass m r P) :
    ∃ S : ℤ[X], P = X ^ P.natDegree + C r * interiorGeomSum P.natDegree + 1 + C m * S := by
  set d : ℕ := P.natDegree
  have hd2 : 2 ≤ d := hP.1.twoLeDeg
  obtain ⟨S, hS⟩ := exists_eq_C_mul_of_forall_coeff_dvd
    (P - (X ^ d + C r * interiorGeomSum d + 1)) m (by
      intro i
      have hgeom : (interiorGeomSum d).coeff i = if 1 ≤ i ∧ i < d then 1 else 0 := by
        rw [interiorGeomSum, Polynomial.finsetSum_coeff]
        simp only [coeff_X_pow]
        by_cases hi : 1 ≤ i ∧ i < d
        · have hmem : i ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr hi
          rw [Finset.sum_eq_single i (fun b _ hne ↦ by simp [hne.symm]) (fun hnot ↦ (hnot hmem).elim)]
          simp [hi]
        · simp only [hi, ↓reduceIte]
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hbIco := Finset.mem_Ico.mp hb
          have hne : i ≠ b := fun hib ↦ hi (hib ▸ hbIco)
          simp [hne]
      rw [coeff_sub, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, hgeom, coeff_one]
      by_cases hi0 : i = 0
      · subst hi0
        have h0d : ¬ ((0 : ℕ) = d) := by omega
        simp [h0d, hP.1.coeff_zero_eq_one]
      · by_cases hid_lt : i < d
        · have hid : ¬ (i = d) := by omega
          have hiI : 1 ≤ i ∧ i < d := ⟨by omega, hid_lt⟩
          simp [hi0, hid, hiI]
          exact hP.2 i (by omega) hid_lt
        · by_cases hid_eq : i = d
          · subst hid_eq
            have hPd : P.coeff d = 1 := by simpa [d] using hP.1.monic.leadingCoeff
            simp [hi0, hPd]
          · have hPi : P.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
            have hiI : ¬ (1 ≤ i ∧ i < d) := by omega
            simp [hi0, hid_eq, hiI, hPi])
  refine ⟨S, ?_⟩
  calc
    P = (X ^ d + C r * interiorGeomSum d + 1) + (P - (X ^ d + C r * interiorGeomSum d + 1)) := by
      ring
    _ = X ^ d + C r * interiorGeomSum d + 1 + C m * S := by rw [hS]

/-! ## Pure-algebraic unit-circle half-angle square-root factorization -/

/-- Every `z : ℂ` on the unit circle `‖z‖ = 1` is the square `(a + b I)^2` of a unit complex number
with `a^2 + b^2 = 1`, proved algebraically without trigonometric functions. -/
theorem exists_unit_sq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ z = ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2 := by
  by_cases hneg : z = -1
  · refine ⟨0, 1, by norm_num, ?_⟩
    simp [hneg]
  · have hadd_ne : 1 + z ≠ 0 := by
      intro h0
      apply hneg
      calc
        z = (1 + z) - 1 := by ring
        _ = -1 := by rw [h0]; ring
    set r : ℝ := ‖1 + z‖
    have hrpos : 0 < r := norm_pos_iff.mpr hadd_ne
    have hrneC : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
    set ζ : ℂ := (1 + z) / (r : ℂ)
    have hζnorm : ‖ζ‖ = 1 := by
      simp only [ζ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
      exact div_self hrpos.ne'
    have hab : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      have hns : Complex.normSq ζ = 1 := by
        rw [Complex.normSq_eq_norm_sq, hζnorm, one_pow]
      simpa [Complex.normSq_apply, sq] using hns
    have hzconj : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
    have hrsq : ((r : ℂ) ^ 2) = (1 + z) * (1 + starRingEnd ℂ z) := by
      have hmul : (1 + z) * starRingEnd ℂ (1 + z) = ((r ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simpa [map_add, map_one, Complex.ofReal_pow] using hmul.symm
    have hζsq : ζ ^ 2 = z := by
      dsimp [ζ]
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hrneC), hrsq]
      calc
        (1 + z) ^ 2 = (1 + z) * (z + 1) := by ring
        _ = (1 + z) * (z + z * starRingEnd ℂ z) := by rw [hzconj]
        _ = z * ((1 + z) * (1 + starRingEnd ℂ z)) := by ring
    refine ⟨ζ.re, ζ.im, hab, ?_⟩
    rw [Complex.re_add_im ζ, hζsq]

lemma norm_unit_complex_eq_one {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ = 1 := by
  have hns : Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I) = 1 := by
    have hre : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
    have him : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
    rw [Complex.normSq_apply, hre, him]
    nlinarith
  have hsq : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, hns]
  nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * Complex.I)]

lemma norm_one_add_unit_sq {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖(1 : ℂ) + ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2‖ = 2 * |a| := by
  have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  have hζnorm : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ = 1 := norm_unit_complex_eq_one hab
  have hfac : (1 : ℂ) + ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2 =
      ((2 * a : ℝ) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) := by
    calc
      (1 : ℂ) + ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2
          = ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) +
              ((a : ℂ) ^ 2 + 2 * (a : ℂ) * (b : ℂ) * Complex.I +
                (b : ℂ) ^ 2 * Complex.I ^ 2) := by
            rw [habC]; ring
      _ = ((2 * a : ℝ) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) := by
            rw [Complex.I_sq]; push_cast; ring
  rw [hfac, norm_mul, hζnorm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma norm_one_sub_unit_sq {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖(1 : ℂ) - ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2‖ = 2 * |b| := by
  have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  have hba : b ^ 2 + (-a) ^ 2 = 1 := by nlinarith
  have hζnorm : ‖(b : ℂ) + ((-a : ℝ) : ℂ) * Complex.I‖ = 1 := norm_unit_complex_eq_one hba
  have hfac : (1 : ℂ) - ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2 =
      ((2 * b : ℝ) : ℂ) * ((b : ℂ) + ((-a : ℝ) : ℂ) * Complex.I) := by
    calc
      (1 : ℂ) - ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2
          = ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) -
              ((a : ℂ) ^ 2 + 2 * (a : ℂ) * (b : ℂ) * Complex.I +
                (b : ℂ) ^ 2 * Complex.I ^ 2) := by
            rw [habC]; ring
      _ = ((2 * b : ℝ) : ℂ) * ((b : ℂ) + ((-a : ℝ) : ℂ) * Complex.I) := by
            rw [Complex.I_sq]; push_cast; ring
  rw [hfac, norm_mul, hζnorm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-! ## Bernoulli-powered weighted binomial torus inequality -/

/-- Pure-algebraic weighted AM-GM inequality via Bernoulli's inequality: for every `m ≥ 1` and
`0 ≤ t ≤ 1`, `(m + 1)^(m + 1) * t^m * (1 - t) ≤ m^m`. -/
theorem pow_mul_one_sub_le_bernoulli {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht_nonneg : 0 ≤ t) (ht_le : t ≤ 1) :
    ((m : ℝ) + 1) ^ (m + 1) * t ^ m * (1 - t) ≤ (m : ℝ) ^ m := by
  rcases eq_or_lt_of_le ht_nonneg with rfl | htpos
  · rw [zero_pow (Nat.pos_of_ne_zero (by omega)).ne', mul_zero, zero_mul]
    positivity
  · have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hden_pos : 0 < ((m : ℝ) + 1) * t := mul_pos hm1pos htpos
    set x : ℝ := (m : ℝ) / (((m : ℝ) + 1) * t) - 1
    have hx_gt : -1 < x := by
      dsimp [x]
      have : 0 < (m : ℝ) / (((m : ℝ) + 1) * t) := div_pos hmpos hden_pos
      linarith
    have hbern : 1 + (m : ℝ) * x ≤ (1 + x) ^ m :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) m
    have hquad : ((m : ℝ) + 1) * (1 - t) ≤ 1 + (m : ℝ) * x := by
      dsimp [x]
      rw [← sub_nonneg]
      have hident :
          (1 + (m : ℝ) * ((m : ℝ) / (((m : ℝ) + 1) * t) - 1)) - ((m : ℝ) + 1) * (1 - t) =
            (((m : ℝ) + 1) * t - (m : ℝ)) ^ 2 / (((m : ℝ) + 1) * t) := by
        field_simp [hden_pos.ne']
        ring
      rw [hident]
      exact div_nonneg (sq_nonneg _) hden_pos.le
    have h1x : 1 + x = (m : ℝ) / (((m : ℝ) + 1) * t) := by
      dsimp [x]; ring
    have hstep : ((m : ℝ) + 1) * (1 - t) ≤ ((m : ℝ) / (((m : ℝ) + 1) * t)) ^ m :=
      hquad.trans (h1x ▸ hbern)
    rw [div_pow, le_div_iff₀ (pow_pos hden_pos m)] at hstep
    calc
      ((m : ℝ) + 1) ^ (m + 1) * t ^ m * (1 - t)
          = ((m : ℝ) + 1) * (1 - t) * (((m : ℝ) + 1) * t) ^ m := by
            rw [pow_succ, mul_pow]; ring
      _ ≤ (m : ℝ) ^ m := hstep

lemma single_weighted_binomial_norm_sq_le {m : ℕ} (hm : 1 ≤ m) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖(1 + u) ^ m * (1 - u)‖ ^ 2 ≤
      4 ^ (m + 1) * (m : ℝ) ^ m / ((m : ℝ) + 1) ^ (m + 1) := by
  obtain ⟨a, b, hab, rfl⟩ := exists_unit_sq_of_norm_eq_one hu
  rw [norm_mul, norm_pow, norm_one_add_unit_sq hab, norm_one_sub_unit_sq hab]
  have ha_nonneg : 0 ≤ a ^ 2 := sq_nonneg a
  have ha_le : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
  have hb_eq : b ^ 2 = 1 - a ^ 2 := by linarith
  have hm1_pos : 0 < ((m : ℝ) + 1) ^ (m + 1) := by positivity
  rw [le_div_iff₀ hm1_pos]
  have habs_a : |a| ^ 2 = a ^ 2 := sq_abs a
  have habs_b : |b| ^ 2 = 1 - a ^ 2 := by rw [sq_abs, hb_eq]
  have h4pow : ((2 : ℝ) ^ m) ^ 2 * 2 ^ 2 = (4 : ℝ) ^ (m + 1) := by
    have h22 : ((2 : ℝ) ^ 2) = 4 := by norm_num
    rw [← pow_mul, mul_comm m 2, pow_mul, h22, ← pow_succ]
  have hlhs :
      (((2 * |a|) ^ m * (2 * |b|)) ^ 2) * ((m : ℝ) + 1) ^ (m + 1) =
        4 ^ (m + 1) * (((m : ℝ) + 1) ^ (m + 1) * (a ^ 2) ^ m * (1 - a ^ 2)) := by
    rw [mul_pow (2 : ℝ) |a| m, mul_pow, mul_pow, mul_pow, ← pow_mul |a| m 2,
      mul_comm m 2, pow_mul |a| 2 m, habs_a, habs_b]
    calc
      ((2 : ℝ) ^ m) ^ 2 * (a ^ 2) ^ m * (2 ^ 2 * (1 - a ^ 2)) * ((m : ℝ) + 1) ^ (m + 1)
          = (((2 : ℝ) ^ m) ^ 2 * 2 ^ 2) *
              (((m : ℝ) + 1) ^ (m + 1) * (a ^ 2) ^ m * (1 - a ^ 2)) := by ring
      _ = 4 ^ (m + 1) * (((m : ℝ) + 1) ^ (m + 1) * (a ^ 2) ^ m * (1 - a ^ 2)) := by rw [h4pow]
  rw [hlhs]
  exact mul_le_mul_of_nonneg_left (pow_mul_one_sub_le_bernoulli hm ha_nonneg ha_le) (by positivity)

/-- **Weighted Binomial Torus Inequality**: for `m ≥ 1` and `‖u‖ = ‖w‖ = 1`,
`‖(1 + u)^m (1 - u) (1 - w)^m (1 + w)‖ ≤ 4^(m + 1) m^m / (m + 1)^(m + 1)`. -/
theorem weighted_binomial_unitCircle_bound {m : ℕ} (hm : 1 ≤ m) {u w : ℂ}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ‖((1 + u) ^ m * (1 - u)) * ((1 - w) ^ m * (1 + w))‖ ≤
      4 ^ (m + 1) * (m : ℝ) ^ m / ((m : ℝ) + 1) ^ (m + 1) := by
  set B : ℝ := 4 ^ (m + 1) * (m : ℝ) ^ m / ((m : ℝ) + 1) ^ (m + 1)
  have hB_nonneg : 0 ≤ B := by positivity
  have hu_sq : ‖(1 + u) ^ m * (1 - u)‖ ^ 2 ≤ B :=
    single_weighted_binomial_norm_sq_le hm hu
  have hw_neg : ‖-w‖ = 1 := by simp [hw]
  have hw_sq : ‖(1 - w) ^ m * (1 + w)‖ ^ 2 ≤ B := by
    simpa [sub_eq_add_neg] using single_weighted_binomial_norm_sq_le hm hw_neg
  have hprod_sq :
      ‖((1 + u) ^ m * (1 - u)) * ((1 - w) ^ m * (1 + w))‖ ^ 2 ≤ B ^ 2 := by
    rw [norm_mul, mul_pow, sq B]
    exact mul_le_mul hu_sq hw_sq (sq_nonneg _) hB_nonneg
  nlinarith [norm_nonneg (((1 + u) ^ m * (1 - u)) * ((1 - w) ^ m * (1 + w)))]

/-! ## Master weighted cyclotomic cofactor resultant theorem -/

lemma cyclotomic_binomial_natDegree_le (s : ℤ) (k : ℕ) :
    (1 + C s * X ^ k : ℤ[X]).natDegree ≤ k := by
  refine (natDegree_add_le _ _).trans ?_
  simp only [natDegree_one, zero_le, max_eq_right]
  exact (natDegree_C_mul_le s (X ^ k)).trans (by simp)

lemma cyclotomic_binomial_sub_natDegree_le (s : ℤ) (k : ℕ) :
    (1 - C s * X ^ k : ℤ[X]).natDegree ≤ k := by
  have heq : (1 - C s * X ^ k : ℤ[X]) = 1 + C (-s) * X ^ k := by
    simp [sub_eq_add_neg]
  rw [heq]
  exact cyclotomic_binomial_natDegree_le (-s) k

lemma roots_of_cyclotomic_binomial_pair {s₁ s₂ : ℤ} {k r : ℕ}
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ∀ z : ℂ, (((1 + C s₁ * X ^ k) * (1 - C s₂ * X ^ r) : ℤ[X]).map (Int.castRingHom ℂ)).eval z = 0 →
      ∃ N : ℕ, 0 < N ∧ z ^ N = 1 := by
  intro z hz
  have hev : (((1 + C s₁ * X ^ k) * (1 - C s₂ * X ^ r) : ℤ[X]).map (Int.castRingHom ℂ)).eval z =
      (1 + (s₁ : ℂ) * z ^ k) * (1 - (s₂ : ℂ) * z ^ r) := by
    simp
  rw [hev, mul_eq_zero] at hz
  have hs₁C : ((s₁ : ℂ) ^ 2) = 1 := by exact_mod_cast hs₁
  have hs₂C : ((s₂ : ℂ) ^ 2) = 1 := by exact_mod_cast hs₂
  rcases hz with hz1 | hz2
  · refine ⟨2 * k, by omega, ?_⟩
    have hzk : (s₁ : ℂ) * z ^ k = -1 := by
      calc
        (s₁ : ℂ) * z ^ k = (1 + (s₁ : ℂ) * z ^ k) - 1 := by ring
        _ = -1 := by rw [hz1]; ring
    calc
      z ^ (2 * k) = 1 * (z ^ k) ^ 2 := by rw [pow_mul]; ring
      _ = (s₁ : ℂ) ^ 2 * (z ^ k) ^ 2 := by rw [hs₁C]
      _ = ((s₁ : ℂ) * z ^ k) ^ 2 := by ring
      _ = 1 := by rw [hzk]; ring
  · refine ⟨2 * r, by omega, ?_⟩
    have hzr : (s₂ : ℂ) * z ^ r = 1 := by
      calc
        (s₂ : ℂ) * z ^ r = 1 - (1 - (s₂ : ℂ) * z ^ r) := by ring
        _ = 1 := by rw [hz2]; ring
    calc
      z ^ (2 * r) = 1 * (z ^ r) ^ 2 := by rw [pow_mul]; ring
      _ = (s₂ : ℂ) ^ 2 * (z ^ r) ^ 2 := by rw [hs₂C]
      _ = ((s₂ : ℂ) * z ^ r) ^ 2 := by ring
      _ = 1 := by rw [hzr]; ring

/-- **Master Weighted Cyclotomic Cofactor Resultant Theorem**: if `P` is a Lehmer candidate of
degree `d` and `(1 + s₁ X^k)(1 - s₂ X^r) ≡ M * P (mod m)` with `deg M + d ≤ r + k` (`s₁², s₂² = 1`),
then `((m + 1) / 4)^d ≤ M(P)^(r + k)`. -/
theorem weighted_cyclotomic_cofactor_pow_bound {P M Q : ℤ[X]} {m k r : ℕ} {s₁ s₂ : ℤ}
    (hP : IsLehmerCandidate P) (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (hMdeg : M.natDegree + P.natDegree ≤ r + k)
    (hmod : (1 + C s₁ * X ^ k) * (1 - C s₂ * X ^ r) = C (m : ℤ) * Q + P * M) :
    (((m : ℝ) + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (r + k) := by
  set Hmain : ℤ[X] := (1 + C s₁ * X ^ k) * (1 - C s₂ * X ^ r)
  set Hcomp : ℤ[X] := (1 - C s₁ * X ^ k) * (1 + C s₂ * X ^ r)
  set W : ℤ[X] := Hmain ^ m * Hcomp
  have hdeg_main : Hmain.natDegree ≤ r + k := by
    refine natDegree_mul_le.trans ?_
    have h1 := cyclotomic_binomial_natDegree_le s₁ k
    have h2 := cyclotomic_binomial_sub_natDegree_le s₂ r
    omega
  have hdeg_comp : Hcomp.natDegree ≤ r + k := by
    refine natDegree_mul_le.trans ?_
    have h1 := cyclotomic_binomial_sub_natDegree_le s₁ k
    have h2 := cyclotomic_binomial_natDegree_le s₂ r
    omega
  have hdeg_W : W.natDegree ≤ (m + 1) * (r + k) := by
    dsimp [W]
    refine natDegree_mul_le.trans ?_
    have hpow : (Hmain ^ m).natDegree ≤ m * (r + k) :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left m hdeg_main)
    calc
      (Hmain ^ m).natDegree + Hcomp.natDegree ≤ m * (r + k) + (r + k) :=
        Nat.add_le_add hpow hdeg_comp
      _ = (m + 1) * (r + k) := by ring
  have hres_main_ne : P.resultant Hmain P.natDegree (r + k) ≠ 0 :=
    resultant_ne_zero_of_cyclotomic_roots hP hdeg_main
      (roots_of_cyclotomic_binomial_pair hs₁ hs₂ hk hr)
  have hres_comp_ne : P.resultant Hcomp P.natDegree (r + k) ≠ 0 := by
    have hcomp_eq : Hcomp = (1 + C (-s₁) * X ^ k) * (1 - C (-s₂) * X ^ r) := by
      dsimp [Hcomp]; simp [sub_eq_add_neg]
    rw [hcomp_eq]
    refine resultant_ne_zero_of_cyclotomic_roots hP (hcomp_eq ▸ hdeg_comp) ?_
    exact roots_of_cyclotomic_binomial_pair (by simpa using hs₁) (by simpa using hs₂) hk hr
  have hdvd_main : (m : ℤ) ^ P.natDegree ∣ P.resultant Hmain P.natDegree (r + k) :=
    pow_dvd_resultant_of_mod_mul P Hmain M Q (m : ℤ) (r + k) hMdeg hmod
  have hmain_ge : (m : ℝ) ^ P.natDegree ≤ |(P.resultant Hmain P.natDegree (r + k) : ℝ)| :=
    pow_le_abs_resultant_of_dvd (by exact_mod_cast (show 0 < m by omega)) hdvd_main hres_main_ne
  have hcomp_ge : (1 : ℝ) ≤ |(P.resultant Hcomp P.natDegree (r + k) : ℝ)| := by
    have : (1 : ℤ) ≤ |P.resultant Hcomp P.natDegree (r + k)| := Int.one_le_abs hres_comp_ne
    exact_mod_cast this
  have hres_W_eq :
      |(P.resultant W P.natDegree ((m + 1) * (r + k)) : ℝ)| =
        |(P.resultant Hmain P.natDegree (r + k) : ℝ)| ^ m *
          |(P.resultant Hcomp P.natDegree (r + k) : ℝ)| := by
    have hC : ((P.resultant W P.natDegree ((m + 1) * (r + k)) : ℤ) : ℂ) =
        ((P.resultant Hmain P.natDegree (r + k) : ℤ) : ℂ) ^ m *
          ((P.resultant Hcomp P.natDegree (r + k) : ℤ) : ℂ) := by
      rw [complex_resultant_eq_prod_eval_of_monic P W ((m + 1) * (r + k)) hP.monic hdeg_W,
        complex_resultant_eq_prod_eval_of_monic P Hmain (r + k) hP.monic hdeg_main,
        complex_resultant_eq_prod_eval_of_monic P Hcomp (r + k) hP.monic hdeg_comp,
        ← Multiset.prod_map_pow, ← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun α _ ↦ ?_
      simp [W, Polynomial.map_mul, Polynomial.map_pow]
    have hZ : P.resultant W P.natDegree ((m + 1) * (r + k)) =
        (P.resultant Hmain P.natDegree (r + k)) ^ m * P.resultant Hcomp P.natDegree (r + k) := by
      exact_mod_cast hC
    rw [hZ, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow]
  have hW_lower : ((m : ℝ) ^ m) ^ P.natDegree ≤
      |(P.resultant W P.natDegree ((m + 1) * (r + k)) : ℝ)| := by
    rw [hres_W_eq, ← pow_mul, mul_comm m P.natDegree, pow_mul]
    calc
      ((m : ℝ) ^ P.natDegree) ^ m
          = ((m : ℝ) ^ P.natDegree) ^ m * 1 := by ring
      _ ≤ |(P.resultant Hmain P.natDegree (r + k) : ℝ)| ^ m *
            |(P.resultant Hcomp P.natDegree (r + k) : ℝ)| := by
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) hmain_ge m) hcomp_ge zero_le_one
              (pow_nonneg (abs_nonneg _) m)
  set B : ℝ := 4 ^ (m + 1) * (m : ℝ) ^ m / ((m : ℝ) + 1) ^ (m + 1)
  have hW_sup : ∀ z : ℂ, ‖z‖ = 1 → ‖(W.map (Int.castRingHom ℂ)).eval z‖ ≤ B := by
    intro z hz
    set u : ℂ := (s₁ : ℂ) * z ^ k
    set w : ℂ := (s₂ : ℂ) * z ^ r
    have hs₁_norm : ‖(s₁ : ℂ)‖ = 1 := by
      have : ‖(s₁ : ℂ)‖ ^ 2 = 1 := by
        rw [← norm_pow]
        have hs₁C : ((s₁ : ℂ) ^ 2) = 1 := by exact_mod_cast hs₁
        rw [hs₁C, norm_one]
      nlinarith [norm_nonneg (s₁ : ℂ)]
    have hs₂_norm : ‖(s₂ : ℂ)‖ = 1 := by
      have : ‖(s₂ : ℂ)‖ ^ 2 = 1 := by
        rw [← norm_pow]
        have hs₂C : ((s₂ : ℂ) ^ 2) = 1 := by exact_mod_cast hs₂
        rw [hs₂C, norm_one]
      nlinarith [norm_nonneg (s₂ : ℂ)]
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_mul, norm_pow, hs₁_norm, hz, one_pow, mul_one]
    have hw : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_mul, norm_pow, hs₂_norm, hz, one_pow, mul_one]
    have heval_main : (Hmain.map (Int.castRingHom ℂ)).eval z = (1 + u) * (1 - w) := by
      dsimp [Hmain, u, w]
      simp
    have heval_comp : (Hcomp.map (Int.castRingHom ℂ)).eval z = (1 - u) * (1 + w) := by
      dsimp [Hcomp, u, w]
      simp
    have heval : (W.map (Int.castRingHom ℂ)).eval z =
        ((1 + u) ^ m * (1 - u)) * ((1 - w) ^ m * (1 + w)) := by
      dsimp [W]
      rw [Polynomial.map_mul, Polynomial.map_pow, eval_mul, eval_pow, heval_main, heval_comp,
        mul_pow]
      ring
    rw [heval]
    exact weighted_binomial_unitCircle_bound hm hu hw
  have hW_upper : |(P.resultant W P.natDegree ((m + 1) * (r + k)) : ℝ)| ≤
      B ^ P.natDegree * (intMahlerMeasure P) ^ ((m + 1) * (r + k)) :=
    abs_resultant_le_sup_pow_mul_intMahlerMeasure_pow P W ((m + 1) * (r + k))
      hP.monic hdeg_W (by positivity) hW_sup
  have hcomb : ((m : ℝ) ^ m) ^ P.natDegree ≤
      B ^ P.natDegree * (intMahlerMeasure P) ^ ((m + 1) * (r + k)) :=
    hW_lower.trans hW_upper
  have hm_pow_pos : (0 : ℝ) < ((m : ℝ) ^ m) ^ P.natDegree := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    positivity
  have hm1_pow_pos : (0 : ℝ) < (((m : ℝ) + 1) ^ (m + 1)) ^ P.natDegree := by positivity
  have hmul_den := mul_le_mul_of_nonneg_left hcomb hm1_pow_pos.le
  have hB_clear : (((m : ℝ) + 1) ^ (m + 1)) ^ P.natDegree *
      (B ^ P.natDegree * (intMahlerMeasure P) ^ ((m + 1) * (r + k))) =
      ((m : ℝ) ^ m) ^ P.natDegree *
        ((4 ^ (m + 1)) ^ P.natDegree * (intMahlerMeasure P) ^ ((m + 1) * (r + k))) := by
    dsimp [B]
    rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ hm1_pow_pos.ne', mul_pow]
    ring
  rw [hB_clear, mul_comm ((((m : ℝ) + 1) ^ (m + 1)) ^ P.natDegree)] at hmul_den
  have hcancelled : (((m : ℝ) + 1) ^ (m + 1)) ^ P.natDegree ≤
      (4 ^ (m + 1)) ^ P.natDegree * (intMahlerMeasure P) ^ ((m + 1) * (r + k)) :=
    le_of_mul_le_mul_left hmul_den hm_pow_pos
  have h4_pos : (0 : ℝ) < ((4 : ℝ) ^ (m + 1)) ^ P.natDegree := by positivity
  have hdiv_pow : ((((m : ℝ) + 1) / 4) ^ P.natDegree) ^ (m + 1) ≤
      ((intMahlerMeasure P) ^ (r + k)) ^ (m + 1) := by
    rw [← pow_mul, mul_comm P.natDegree (m + 1), div_pow, pow_mul ((4 : ℝ)) (m + 1) P.natDegree,
      div_le_iff₀ h4_pos, ← pow_mul (intMahlerMeasure P) (r + k) (m + 1), mul_comm (r + k) (m + 1),
      pow_mul ((m : ℝ) + 1) (m + 1) P.natDegree, mul_comm]
    exact hcancelled
  exact le_of_pow_le_pow_left₀ (by omega) (pow_nonneg hP.intMahlerMeasure_pos.le _) hdiv_pow

/-! ## Real-root lower bound and universal quadratic elimination -/

private lemma le_multiset_prod_of_mem_of_one_le {s : Multiset ℝ} {x : ℝ}
    (hone : ∀ y ∈ s, 1 ≤ y) (hx : x ∈ s) : x ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp at hx
  | cons a t ih =>
    have ha : 1 ≤ a := hone a (Multiset.mem_cons_self a t)
    have ht : ∀ y ∈ t, 1 ≤ y := fun y hy ↦ hone y (Multiset.mem_cons_of_mem hy)
    have ht_one : 1 ≤ t.prod := Multiset.one_le_prod ht
    simp only [Multiset.prod_cons]
    rcases Multiset.mem_cons.mp hx with rfl | hxt
    · exact le_mul_of_one_le_right (zero_le_one.trans ha) ht_one
    · calc
        x ≤ t.prod := ih ht hxt
        _ = 1 * t.prod := (one_mul _).symm
        _ ≤ a * t.prod := mul_le_mul_of_nonneg_right ha (zero_le_one.trans ht_one)

/-- Any real root `x` of a monic integer polynomial `P` satisfies `|x| ≤ intMahlerMeasure P`. -/
theorem abs_le_intMahlerMeasure_of_real_eval_eq_zero {P : ℤ[X]} (hP : P.Monic) {x : ℝ}
    (hx : (P.map (Int.castRingHom ℝ)).eval x = 0) :
    |x| ≤ intMahlerMeasure P := by
  let φC := Int.castRingHom ℂ
  have hxC : (P.map φC).eval (x : ℂ) = 0 := by
    have hcast : (((P.map (Int.castRingHom ℝ)).eval x : ℝ) : ℂ) = (P.map φC).eval (x : ℂ) := by
      rw [eval_eq_sum_range, eval_eq_sum_range, natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int,
        natDegree_map_eq_of_injective φC.injective_int]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [φC]
    rw [← hcast, hx, Complex.ofReal_zero]
  have hmem : (x : ℂ) ∈ (P.map φC).roots :=
    (mem_roots (hP.map φC).ne_zero).mpr hxC
  rw [intMahlerMeasure_eq_prod_roots_of_monic hP]
  have hmax_mem : max 1 ‖(x : ℂ)‖ ∈ ((P.map φC).roots).map (fun z : ℂ ↦ max 1 ‖z‖) :=
    Multiset.mem_map.mpr ⟨(x : ℂ), hmem, rfl⟩
  have hprod_ge : max 1 ‖(x : ℂ)‖ ≤ (((P.map φC).roots).map (fun z : ℂ ↦ max 1 ‖z‖)).prod :=
    le_multiset_prod_of_mem_of_one_le
      (by intro y hy; rcases Multiset.mem_map.mp hy with ⟨z, _, rfl⟩; exact le_max_left 1 ‖z‖)
      hmax_mem
  have hle_norm : |x| ≤ max 1 ‖(x : ℂ)‖ := by
    have hnorm_x : |x| = ‖(x : ℂ)‖ := by simp [Real.norm_eq_abs]
    rw [hnorm_x]
    exact le_max_right 1 ‖(x : ℂ)‖
  exact hle_norm.trans hprod_ge

/-- Intermediate-value real-root existence for integer polynomials on `[u, v]`. -/
theorem exists_real_root_Icc_of_sign_change (P : ℤ[X]) {u v : ℝ} (huv : u ≤ v)
    (hu : (P.map (Int.castRingHom ℝ)).eval u ≤ 0)
    (hv : 0 ≤ (P.map (Int.castRingHom ℝ)).eval v) :
    ∃ x ∈ Set.Icc u v, (P.map (Int.castRingHom ℝ)).eval x = 0 := by
  let f := P.map (Int.castRingHom ℝ)
  have h0 : (0 : ℝ) ∈ Set.Icc (f.eval u) (f.eval v) := ⟨hu, hv⟩
  exact intermediate_value_Icc huv f.continuous.continuousOn h0

/-- Symmetric sign-change version (`0 ≤ P(u)` and `P(v) ≤ 0`). -/
theorem exists_real_root_Icc_of_sign_change_rev (P : ℤ[X]) {u v : ℝ} (huv : u ≤ v)
    (hu : 0 ≤ (P.map (Int.castRingHom ℝ)).eval u)
    (hv : (P.map (Int.castRingHom ℝ)).eval v ≤ 0) :
    ∃ x ∈ Set.Icc u v, (P.map (Int.castRingHom ℝ)).eval x = 0 := by
  let f := P.map (Int.castRingHom ℝ)
  have h0 : (0 : ℝ) ∈ Set.Icc (f.eval v) (f.eval u) := ⟨hv, hu⟩
  exact intermediate_value_Icc' huv f.continuous.continuousOn h0

private lemma quadratic_lehmerCandidate_eq {P : ℤ[X]} (hP : IsLehmerCandidate P)
    (hdeg : P.natDegree = 1 + 1) :
    P = X ^ 2 + C (P.coeff 1) * X + 1 := by
  ext i
  rcases i with _ | _ | _ | i
  · simp [hP.coeff_zero_eq_one]
  · simp [coeff_one]
  · have hlead : P.coeff 2 = 1 := by
      have : P.coeff P.natDegree = 1 := hP.monic.leadingCoeff
      simpa [hdeg] using this
    rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
    simp [hlead]
  · have hlt : P.natDegree < i + 3 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt]
    have hlt2 : (X ^ 2 + C (P.coeff 1) * X + 1 : ℤ[X]).natDegree < i + 3 := by
      have hle : (X ^ 2 + C (P.coeff 1) * X + 1 : ℤ[X]).natDegree ≤ 2 := by
        refine (natDegree_add_le _ _).trans ?_
        simp only [natDegree_one, zero_le, max_eq_left]
        refine (natDegree_add_le _ _).trans ?_
        refine max_le (by simp) ?_
        exact (natDegree_C_mul_le _ _).trans (by simp)
      omega
    exact (coeff_eq_zero_of_natDegree_lt hlt2).symm

lemma not_isUnit_X_add_C_int (c : ℤ) : ¬ IsUnit (X + C c : ℤ[X]) := by
  intro hu
  have hdeg0 : (X + C c : ℤ[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_X_add_C] at hdeg0
  exact one_ne_zero hdeg0

lemma intMahlerMeasure_eq_one_of_dvd_X_pow_sub_one {P : ℤ[X]} (hP : P.Monic)
    {N : ℕ} (hN : 0 < N) (hdvd : P ∣ (X ^ N - 1 : ℤ[X])) :
    intMahlerMeasure P = 1 := by
  let φC := Int.castRingHom ℂ
  rcases hdvd with ⟨Q, hQ⟩
  rw [intMahlerMeasure_eq_prod_roots_of_monic hP]
  refine Multiset.prod_eq_one ?_
  intro y hy
  rcases Multiset.mem_map.mp hy with ⟨z, hzroot, rfl⟩
  have hPz : (P.map φC).eval z = 0 := (mem_roots (hP.map φC).ne_zero).mp hzroot
  have hzN : z ^ N = 1 := by
    have hQC := congrArg (fun F : ℤ[X] ↦ (F.map φC).eval z) hQ
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_mul, eval_sub, eval_pow, eval_X, eval_one, eval_mul, hPz, zero_mul] at hQC
    exact sub_eq_zero.mp hQC
  have hnormN : ‖z‖ ^ N = 1 := by rw [← norm_pow, hzN, norm_one]
  have hnorm1 : ‖z‖ = 1 := by
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have hpowlt : ‖z‖ ^ N < 1 ^ N := pow_lt_pow_left₀ hlt (norm_nonneg z) hN.ne'
      rw [one_pow, hnormN] at hpowlt
      exact lt_irrefl _ hpowlt
    · have hpowgt : 1 ^ N < ‖z‖ ^ N := pow_lt_pow_left₀ hgt zero_le_one hN.ne'
      rw [one_pow, hnormN] at hpowgt
      exact lt_irrefl _ hpowgt
  simp [hnorm1]

/-- **Universal Quadratic Elimination**: every degree-2 Lehmer candidate `P = X^2 + a X + 1`
satisfies `|a| ≥ 3` and `intMahlerMeasure P ≥ |a| - 1 ≥ 2`. -/
theorem quadratic_lehmerCandidate_mahlerMeasure_ge {P : ℤ[X]} (hP : IsLehmerCandidate P)
    (hdeg : P.natDegree = 1 + 1) :
    3 ≤ |P.coeff 1| ∧ (|P.coeff 1| : ℝ) - 1 ≤ intMahlerMeasure P := by
  set a : ℤ := P.coeff 1
  have hPeq : P = X ^ 2 + C a * X + 1 := quadratic_lehmerCandidate_eq hP hdeg
  have habs3 : 3 ≤ |a| := by
    by_contra hnot
    have hlt : |a| < 3 := lt_of_not_ge hnot
    have hbounds : -2 ≤ a ∧ a ≤ 2 := by
      rw [abs_lt] at hlt
      omega
    have hcases : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases hcases with ha | ha | ha | ha | ha
    · have hfac : P = (X + C (-1)) * (X + C (-1)) := by rw [hPeq, ha]; simp; ring
      rcases hP.irreducible.isUnit_or_isUnit hfac with hu | hu <;>
        exact not_isUnit_X_add_C_int (-1) hu
    · have hdvd : P ∣ (X ^ 6 - 1 : ℤ[X]) := by
        refine ⟨X ^ 4 + X ^ 3 - X - 1, ?_⟩
        rw [hPeq, ha]; simp; ring
      exact (ne_of_gt hP.one_lt_intMahlerMeasure)
        (intMahlerMeasure_eq_one_of_dvd_X_pow_sub_one hP.monic (by decide) hdvd)
    · have hdvd : P ∣ (X ^ 4 - 1 : ℤ[X]) := by
        refine ⟨X ^ 2 - 1, ?_⟩
        rw [hPeq, ha]; simp; ring
      exact (ne_of_gt hP.one_lt_intMahlerMeasure)
        (intMahlerMeasure_eq_one_of_dvd_X_pow_sub_one hP.monic (by decide) hdvd)
    · have hdvd : P ∣ (X ^ 3 - 1 : ℤ[X]) := by
        refine ⟨X - 1, ?_⟩
        rw [hPeq, ha]; simp; ring
      exact (ne_of_gt hP.one_lt_intMahlerMeasure)
        (intMahlerMeasure_eq_one_of_dvd_X_pow_sub_one hP.monic (by decide) hdvd)
    · have hfac : P = (X + C 1) * (X + C 1) := by rw [hPeq, ha]; simp; ring
      rcases hP.irreducible.isUnit_or_isUnit hfac with hu | hu <;>
        exact not_isUnit_X_add_C_int 1 hu
  refine ⟨habs3, ?_⟩
  rcases le_or_gt 0 a with hanonneg | haneg
  · have ha3 : (3 : ℝ) ≤ (a : ℝ) := by
      have : 3 ≤ a := by rwa [abs_of_nonneg hanonneg] at habs3
      exact_mod_cast this
    obtain ⟨x, hxIcc, hxroot⟩ :=
      exists_real_root_Icc_of_sign_change_rev P (u := -(a : ℝ)) (v := -((a : ℝ) - 1))
        (by linarith)
        (by rw [hPeq]; simp; nlinarith)
        (by rw [hPeq]; simp; nlinarith)
    have hxabs : (a : ℝ) - 1 ≤ |x| := by
      have hxv : x ≤ -((a : ℝ) - 1) := hxIcc.2
      rw [abs_of_nonpos (by linarith)]
      linarith
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (a : ℝ))]
    exact hxabs.trans (abs_le_intMahlerMeasure_of_real_eval_eq_zero hP.monic hxroot)
  · have ha3 : (a : ℝ) ≤ -3 := by
      have : 3 ≤ -a := by rwa [abs_of_neg haneg] at habs3
      have : a ≤ -3 := by omega
      exact_mod_cast this
    obtain ⟨x, hxIcc, hxroot⟩ :=
      exists_real_root_Icc_of_sign_change P (u := -(a : ℝ) - 1) (v := -(a : ℝ))
        (by linarith)
        (by rw [hPeq]; simp; nlinarith)
        (by rw [hPeq]; simp; nlinarith)
    have hxabs : -(a : ℝ) - 1 ≤ |x| := by
      have hux : -(a : ℝ) - 1 ≤ x := hxIcc.1
      rw [abs_of_nonneg (by linarith)]
      exact hux
    rw [abs_of_neg (by linarith : (a : ℝ) < 0)]
    exact hxabs.trans (abs_le_intMahlerMeasure_of_real_eval_eq_zero hP.monic hxroot)

lemma rpow_le_of_pow_le_pow {A M : ℝ} {p q : ℕ} (hA : 1 ≤ A) (hM : 0 < M)
    (hq : 0 < q) (hpow : A ^ p ≤ M ^ q) :
    A ^ ((p : ℝ) / (q : ℝ)) ≤ M := by
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hrpow : (A ^ ((p : ℝ) / (q : ℝ))) ^ q ≤ M ^ q := by
    rw [← Real.rpow_natCast (A ^ ((p : ℝ) / (q : ℝ))) q, ← Real.rpow_mul hApos.le,
      div_mul_cancel₀ _ hqR.ne', Real.rpow_natCast]
    exact hpow
  exact le_of_pow_le_pow_left₀ hq.ne' hM.le hrpow

end TruthMines.Results.LehmerMahlerCongruenceBounds
