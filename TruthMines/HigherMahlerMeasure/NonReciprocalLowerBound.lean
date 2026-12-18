import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Analysis.Complex.Exponential
import Mathlib.NumberTheory.Real.GoldenRatio
import TruthMines.HigherMahlerMeasure.CircleFourierVariance
import TruthMines.HigherMahlerMeasure.OuterDilogBound

/-!
# Sharp Unit-Endpoint Lower Bounds and Unconditional Improvements to Lalín–Sinha (2011)

This module combines the Parseval–Blaschke variance decomposition (`CircleFourierVariance`) and the
`H^2(𝔻)` outer-polynomial dilogarithm inequality (`OuterDilogBound`) to prove unconditional
improvements to Lemma 16, Theorem 4, and Remark 17 of M. N. Lalín and K. Sinha, *Higher Mahler
measure for cyclotomic polynomials and Lehmer's question*, Ramanujan J. **26** (2011), 257–294:

1. **Sharp unit-endpoint 2-higher Mahler theorem (`cStar_le_higherMahlerMeasure_two`,
   `isLeast_unitEndpoint_higherMahlerMeasure_two`)**: every complex polynomial `p : ℂ[X]` with
   `1 ≤ p.natDegree`, `1 ≤ ‖p.leadingCoeff‖`, and `1 ≤ ‖p.coeff 0‖` satisfies
   `cStar + (p.logMahlerMeasure + log sStar)^2 ≤ higherMahlerMeasure 2 p`, with sharp minimum
   `cStar ≈ 0.252490706 > π^2 / 48 ≈ 0.205616758` attained at
   `extremalUnitEndpointPoly = (X + C (sStar⁻¹)) * (X - C sStar)`.
2. **Unconditional improvement of Lemma 16 and Theorem 4 (`cStar_le_intHigherMahlerMeasure_two`,
   `cStar_pow_le_intHigherMahlerMeasure_even`)**: every non-monomial integer polynomial `P : ℤ[X]`
   (and in particular every non-monomial non-reciprocal `P : ℤ[X]`, without assuming that its roots
   avoid the unit circle `‖α_j‖ = 1`) satisfies `cStar ≤ intHigherMahlerMeasure 2 P`,
   `π^2 / 48 < intHigherMahlerMeasure 2 P`, and `cStar ^ h ≤ intHigherMahlerMeasure (2 * h) P`
   for all `1 ≤ h`.
3. **Unconditional improvement of Remark 17 (`intHigherMahlerMeasure_two_X_sq_sub_X_sub_one`,
   `intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_X_cube_add_X_add_one`)**: the non-monomial
   non-reciprocal polynomial `X^2 - X - 1 : ℤ[X]` satisfies
   `intHigherMahlerMeasure 2 (X^2 - X - 1) = (log φ)^2 + (1 / 2) * Li_2(φ⁻⁴) < 309 / 1000 <
   314 / 1000 < intHigherMahlerMeasure 2 (X^3 + X + 1)`.
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

open Polynomial Real Finset

/-! ## Section 1: Sharp unit-endpoint lower bound on `ℂ[X]` -/

/-- **Quantitative unit-endpoint 2-higher Mahler lower bound**: every `p : ℂ[X]` of positive
degree with `1 ≤ ‖p.leadingCoeff‖` and `1 ≤ ‖p.coeff 0‖` satisfies
`c_* + (m_1(p) + log s_*)^2 ≤ m_2(p)`. -/
theorem cStar_add_sq_le_higherMahlerMeasure_two {p : ℂ[X]}
    (hd : 1 ≤ p.natDegree) (hlead : 1 ≤ ‖p.leadingCoeff‖) (hconst : 1 ≤ ‖p.coeff 0‖) :
    cStar + (p.logMahlerMeasure + Real.log sStar) ^ 2 ≤ higherMahlerMeasure 2 p := by
  have hp : p ≠ 0 := by
    intro h0
    simp [h0] at hd
  have hM1 : 1 ≤ p.mahlerMeasure :=
    Polynomial.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff hlead
  have hM_pos : 0 < p.mahlerMeasure := Polynomial.mahlerMeasure_pos_of_ne_zero hp
  have hlogM_nonneg : 0 ≤ p.logMahlerMeasure := by
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    exact Real.log_nonneg hM1
  have hexp_logM : Real.exp p.logMahlerMeasure = p.mahlerMeasure := by
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, Real.exp_log hM_pos]
  let lam : Fin p.natDegree → ℂ := fun j ↦ diskRoot (polyRoots p j)
  have hlam_le1 : ∀ j : Fin p.natDegree, ‖lam j‖ ≤ 1 := fun j ↦ norm_diskRoot_le_one _
  set ρ : ℝ := ∏ j : Fin p.natDegree, ‖lam j‖
  have hρ0 : 0 ≤ ρ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hρ1 : ρ ≤ 1 := by
    have haux : ∀ s : Finset (Fin p.natDegree), ∏ j ∈ s, ‖lam j‖ ≤ 1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s _ ih =>
        rw [Finset.prod_cons]
        have hnonneg : 0 ≤ ∏ k ∈ s, ‖lam k‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
        nlinarith [hlam_le1 j]
    exact haux Finset.univ
  have hprod_id : ρ * p.mahlerMeasure ^ 2 = ‖p.leadingCoeff‖ * ‖p.coeff 0‖ :=
    prod_norm_diskRoot_polyRoots_mul_mahlerMeasure_sq hp
  have hone_le_prod : 1 ≤ ρ * p.mahlerMeasure ^ 2 := by
    rw [hprod_id]
    nlinarith
  have hone_le_sq : 1 ≤ ρ ^ 2 * p.mahlerMeasure ^ 4 := by
    have hsq : (1 : ℝ) ^ 2 ≤ (ρ * p.mahlerMeasure ^ 2) ^ 2 :=
      pow_le_pow_left₀ zero_le_one hone_le_prod 2
    linarith [show (ρ * p.mahlerMeasure ^ 2) ^ 2 = ρ ^ 2 * p.mahlerMeasure ^ 4 by ring]
  have hexp4 : p.mahlerMeasure ^ 4 = Real.exp (4 * p.logMahlerMeasure) := by
    rw [← hexp_logM, ← Real.exp_nat_mul]
    norm_num
  have hexp_le_ρ_sq : Real.exp (-4 * p.logMahlerMeasure) ≤ ρ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hone_le_sq (Real.exp_pos (-4 * p.logMahlerMeasure)).le
    have hcancel : p.mahlerMeasure ^ 4 * Real.exp (-4 * p.logMahlerMeasure) = 1 := by
      rw [hexp4, ← Real.exp_add]
      norm_num
    have hrew : (ρ ^ 2 * p.mahlerMeasure ^ 4) * Real.exp (-4 * p.logMahlerMeasure) = ρ ^ 2 := by
      rw [mul_assoc, hcancel, mul_one]
    linarith
  have hdilog_mono : realDilog (Real.exp (-4 * p.logMahlerMeasure)) ≤ realDilog (ρ ^ 2) :=
    realDilog_mono (Real.exp_pos _).le hexp_le_ρ_sq (pow_le_one₀ hρ0 hρ1)
  have houter : realDilog (ρ ^ 2) ≤ outerPowerSumEnergy p.natDegree lam :=
    outerPowerSumEnergy_ge_realDilog hd hlam_le1
  have hvar : higherMahlerMeasure 2 p =
      p.logMahlerMeasure ^ 2 + (1 / 2) * outerPowerSumEnergy p.natDegree lam :=
    higherMahlerMeasure_two_eq_add_half_outerPowerSumEnergy hp
  have henv : mahlerDilogEnvelope p.logMahlerMeasure ≤ higherMahlerMeasure 2 p := by
    rw [mahlerDilogEnvelope, hvar]
    linarith
  exact (cStar_add_sq_le_mahlerDilogEnvelope hlogM_nonneg).trans henv

/-- **Unit-endpoint 2-higher Mahler lower bound**: every `p : ℂ[X]` of positive degree with
`1 ≤ ‖p.leadingCoeff‖` and `1 ≤ ‖p.coeff 0‖` satisfies `c_* ≤ m_2(p)`. -/
theorem cStar_le_higherMahlerMeasure_two {p : ℂ[X]}
    (hd : 1 ≤ p.natDegree) (hlead : 1 ≤ ‖p.leadingCoeff‖) (hconst : 1 ≤ ‖p.coeff 0‖) :
    cStar ≤ higherMahlerMeasure 2 p := by
  linarith [cStar_add_sq_le_higherMahlerMeasure_two hd hlead hconst,
    sq_nonneg (p.logMahlerMeasure + Real.log sStar)]

private lemma realDilog_strictMono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x < y) (hy1 : y ≤ 1) :
    realDilog x < realDilog y := by
  have hy0 : 0 ≤ y := hx0.trans hxy.le
  have hsx := summable_realDilog_term (by rw [abs_of_nonneg hx0]; exact hxy.le.trans hy1)
  have hsy := summable_realDilog_term (by rw [abs_of_nonneg hy0]; exact hy1)
  rw [realDilog, realDilog, hsx.tsum_eq_zero_add, hsy.tsum_eq_zero_add]
  have h0x : x ^ (0 + 1) / (((0 : ℕ) + 1 : ℝ) ^ 2) = x := by norm_num
  have h0y : y ^ (0 + 1) / (((0 : ℕ) + 1 : ℝ) ^ 2) = y := by norm_num
  rw [h0x, h0y]
  have htail := ((summable_nat_add_iff 1).2 hsx).tsum_le_tsum
    (fun k ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hxy.le (k + 2)) (sq_nonneg _))
    ((summable_nat_add_iff 1).2 hsy)
  linarith

/-- **Equality rigidity for the unit-endpoint 2-higher Mahler lower bound**: if `p : ℂ[X]` has
`1 ≤ p.natDegree`, `1 ≤ ‖p.leadingCoeff‖`, `1 ≤ ‖p.coeff 0‖`, and `m_2(p) = c_*`, then
`p.mahlerMeasure = s_*⁻¹`, `‖p.leadingCoeff‖ = 1`, `‖p.coeff 0‖ = 1`, and the reflected inner
roots of `p` form a pure binomial outer polynomial `1 + c_d X^d` with `‖c_d‖ = s_*^2`. -/
theorem higherMahlerMeasure_two_eq_cStar_rigidity {p : ℂ[X]}
    (hd : 1 ≤ p.natDegree) (hlead : 1 ≤ ‖p.leadingCoeff‖) (hconst : 1 ≤ ‖p.coeff 0‖)
    (heq : higherMahlerMeasure 2 p = cStar) :
    p.mahlerMeasure = sStar⁻¹ ∧ ‖p.leadingCoeff‖ = 1 ∧ ‖p.coeff 0‖ = 1 ∧
      outerPoly p.natDegree (fun j ↦ diskRoot (polyRoots p j)) =
        1 + C ((outerPoly p.natDegree (fun j ↦ diskRoot (polyRoots p j))).coeff p.natDegree) *
          X ^ p.natDegree := by
  have hp : p ≠ 0 := fun h0 ↦ by simp [h0] at hd
  have hcoerc := cStar_add_sq_le_higherMahlerMeasure_two hd hlead hconst
  have hsq0 : (p.logMahlerMeasure + Real.log sStar) ^ 2 ≤ 0 := by linarith
  have hlogM_eq : p.logMahlerMeasure = -Real.log sStar := by
    have h0 : p.logMahlerMeasure + Real.log sStar = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    linarith
  have hM_pos : 0 < p.mahlerMeasure := Polynomial.mahlerMeasure_pos_of_ne_zero hp
  have hM_eq : p.mahlerMeasure = sStar⁻¹ := by
    rw [← Real.exp_log hM_pos, ← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
      hlogM_eq, Real.exp_neg, Real.exp_log sStar_pos]
  let lam : Fin p.natDegree → ℂ := fun j ↦ diskRoot (polyRoots p j)
  have hlam_le1 : ∀ j : Fin p.natDegree, ‖lam j‖ ≤ 1 := fun j ↦ norm_diskRoot_le_one _
  set ρ : ℝ := ∏ j : Fin p.natDegree, ‖lam j‖
  have hρ0 : 0 ≤ ρ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hρ1 : ρ ≤ 1 := by
    have haux : ∀ s : Finset (Fin p.natDegree), ∏ j ∈ s, ‖lam j‖ ≤ 1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s _ ih =>
        rw [Finset.prod_cons]
        have hnonneg : 0 ≤ ∏ k ∈ s, ‖lam k‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
        nlinarith [hlam_le1 j]
    exact haux Finset.univ
  have hprod_id : ρ * p.mahlerMeasure ^ 2 = ‖p.leadingCoeff‖ * ‖p.coeff 0‖ :=
    prod_norm_diskRoot_polyRoots_mul_mahlerMeasure_sq hp
  have hs2_le_ρ : sStar ^ 2 ≤ ρ := by
    have h1 : 1 ≤ ρ * (sStar⁻¹) ^ 2 := by
      rw [← hM_eq, hprod_id]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg sStar)
    have hcancel : (sStar⁻¹) ^ 2 * sStar ^ 2 = 1 := by
      field_simp [sStar_pos.ne']
    rw [mul_assoc, hcancel, mul_one, one_mul] at hmul
    exact hmul
  have hs4_le_ρ2 : sStar ^ 4 ≤ ρ ^ 2 := by
    have hsq := pow_le_pow_left₀ (sq_nonneg sStar) hs2_le_ρ 2
    linarith [show (sStar ^ 2) ^ 2 = sStar ^ 4 by ring]
  have hvar : higherMahlerMeasure 2 p =
      p.logMahlerMeasure ^ 2 + (1 / 2) * outerPowerSumEnergy p.natDegree lam :=
    higherMahlerMeasure_two_eq_add_half_outerPowerSumEnergy hp
  have henergy_eq : outerPowerSumEnergy p.natDegree lam = realDilog (sStar ^ 4) := by
    rw [heq, hlogM_eq, cStar] at hvar
    linarith
  have houter_ge : realDilog (ρ ^ 2) ≤ outerPowerSumEnergy p.natDegree lam :=
    outerPowerSumEnergy_ge_realDilog hd hlam_le1
  have hρ2_eq : ρ ^ 2 = sStar ^ 4 := by
    by_contra hne
    have hlt : sStar ^ 4 < ρ ^ 2 := lt_of_le_of_ne hs4_le_ρ2 (Ne.symm hne)
    have hdlt := realDilog_strictMono (by positivity) hlt (pow_le_one₀ hρ0 hρ1)
    linarith
  have hρ_eq : ρ = sStar ^ 2 := by
    nlinarith [sq_nonneg sStar]
  have hprod_one : ‖p.leadingCoeff‖ * ‖p.coeff 0‖ = 1 := by
    rw [← hprod_id, hρ_eq, hM_eq]
    field_simp [sStar_pos.ne']
  have hlead_eq : ‖p.leadingCoeff‖ = 1 := by nlinarith
  have hconst_eq : ‖p.coeff 0‖ = 1 := by nlinarith
  have hρ_pos : 0 < ρ := by rw [hρ_eq]; exact pow_pos sStar_pos 2
  have hρ_lt1 : ρ < 1 := by
    rw [hρ_eq]
    exact pow_lt_one₀ sStar_pos.le sStar_lt_one (by omega)
  have hbinom : outerPoly p.natDegree lam =
      1 + C ((outerPoly p.natDegree lam).coeff p.natDegree) * X ^ p.natDegree :=
    (outerPowerSumEnergy_eq_realDilog_iff hd hlam_le1 hρ_pos hρ_lt1).mp
      (by rw [henergy_eq, hρ2_eq])
  exact ⟨hM_eq, hlead_eq, hconst_eq, hbinom⟩

/-- Exact 2-higher Mahler measure of any quadratic `(X - C (s * t⁻¹)) * (X - C (-s * t))` with
`0 < t < 1` and `s^2 = 1`: its reflected inner roots `± s * t` form the pure binomial outer
polynomial `1 - t^2 X^2`, attaining the dilogarithm envelope `(log t)^2 + (1 / 2) * Li_2(t^4)`. -/
lemma higherMahlerMeasure_two_quadratic_antipodal {t s : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hs : s ^ 2 = 1) :
    higherMahlerMeasure 2
        ((X - C ((s * t⁻¹ : ℝ) : ℂ)) * (X - C ((-s * t : ℝ) : ℂ))) =
      (Real.log t) ^ 2 + (1 / 2) * realDilog (t ^ 4) := by
  have hs_abs : |s| = 1 := by
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have ht_inv_gt1 : 1 < t⁻¹ := by
    rw [lt_inv_comm₀ zero_lt_one ht0, inv_one]
    exact ht1
  let α : Fin 2 → ℂ := ![((s * t⁻¹ : ℝ) : ℂ), ((-s * t : ℝ) : ℂ)]
  set p : ℂ[X] := (X - C ((s * t⁻¹ : ℝ) : ℂ)) * (X - C ((-s * t : ℝ) : ℂ))
  have hp_eq : p = C (1 : ℂ) * ∏ j : Fin 2, (X - C (α j)) := by
    rw [Fin.prod_univ_two, map_one, one_mul]
    rfl
  have hnorm0 : ‖α 0‖ = t⁻¹ := by
    dsimp [α]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hs_abs, one_mul,
      abs_of_pos (inv_pos.mpr ht0)]
  have hnorm1 : ‖α 1‖ = t := by
    dsimp [α]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, hs_abs, one_mul, abs_of_pos ht0]
  have hM : p.mahlerMeasure = t⁻¹ := by
    dsimp [p]
    rw [Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
      Polynomial.mahlerMeasure_X_sub_C]
    change max 1 ‖α 0‖ * max 1 ‖α 1‖ = t⁻¹
    rw [hnorm0, hnorm1, max_eq_right ht_inv_gt1.le, max_eq_left ht1.le, mul_one]
  have hlogM_sq : p.logMahlerMeasure ^ 2 = (Real.log t) ^ 2 := by
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, hM, Real.log_inv]
    ring
  have hdisk0 : diskRoot (α 0) = ((s * t : ℝ) : ℂ) := by
    have hnot : ¬ ‖α 0‖ ≤ 1 := not_le_of_gt (by rw [hnorm0]; exact ht_inv_gt1)
    simp only [diskRoot, hnot, ↓reduceIte]
    dsimp [α]
    rw [Complex.conj_ofReal, ← Complex.ofReal_inv]
    congr 1
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> field_simp [ht0.ne']
  have hdisk1 : diskRoot (α 1) = ((-s * t : ℝ) : ℂ) := by
    have hle : ‖α 1‖ ≤ 1 := by rw [hnorm1]; exact ht1.le
    simp only [diskRoot, hle, ↓reduceIte]
    rfl
  let lam : Fin 2 → ℂ := fun j ↦ diskRoot (α j)
  have hlam0 : lam 0 = ((s * t : ℝ) : ℂ) := hdisk0
  have hlam1 : lam 1 = ((-s * t : ℝ) : ℂ) := hdisk1
  have houter_eq : outerPoly 2 lam = 1 + C ((-(t ^ 2) : ℝ) : ℂ) * X ^ 2 := by
    dsimp [outerPoly]
    rw [Fin.prod_univ_two, hlam0, hlam1]
    have hsum : ((s * t : ℝ) : ℂ) + ((-s * t : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_add]; norm_num
    have hmul : ((s * t : ℝ) : ℂ) * ((-s * t : ℝ) : ℂ) = ((-(t ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      linear_combination -(t ^ 2) * hs
    calc
      (1 - C ((s * t : ℝ) : ℂ) * X) * (1 - C ((-s * t : ℝ) : ℂ) * X)
        = 1 - C (((s * t : ℝ) : ℂ) + ((-s * t : ℝ) : ℂ)) * X +
            C (((s * t : ℝ) : ℂ) * ((-s * t : ℝ) : ℂ)) * X ^ 2 := by
            simp only [map_add, map_mul]
            ring
      _ = 1 + C ((-(t ^ 2) : ℝ) : ℂ) * X ^ 2 := by
            rw [hsum, hmul, map_zero, zero_mul, sub_zero]
  have hcoeff2 : (outerPoly 2 lam).coeff 2 = ((-(t ^ 2) : ℝ) : ℂ) := by
    rw [houter_eq, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow]
    norm_num
  have hbinom : outerPoly 2 lam = 1 + C ((outerPoly 2 lam).coeff 2) * X ^ 2 := by
    rw [hcoeff2]
    exact houter_eq
  have hprod_lam : (∏ j : Fin 2, ‖lam j‖) ^ 2 = t ^ 4 := by
    rw [Fin.prod_univ_two, hlam0, hlam1, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, hs_abs, one_mul,
      abs_of_pos ht0]
    ring
  have henergy : outerPowerSumEnergy 2 lam = realDilog (t ^ 4) := by
    rw [outerPowerSumEnergy_eq_realDilog_of_binomial (by norm_num : 1 ≤ 2) lam hbinom, hprod_lam]
  rw [higherMahlerMeasure_two_of_eq_prod_roots one_ne_zero α hp_eq, hlogM_sq]
  change (Real.log t) ^ 2 + (1 / 2) * outerPowerSumEnergy 2 lam = _
  rw [henergy]

/-- The extremal unit-endpoint complex polynomial
`p_*(X) = (X + C (s_*⁻¹)) * (X - C s_*) = X^2 + (s_*⁻¹ - s_*) X - 1`. -/
noncomputable def extremalUnitEndpointPoly : ℂ[X] :=
  (X + C ((sStar⁻¹ : ℝ) : ℂ)) * (X - C ((sStar : ℝ) : ℂ))

lemma extremalUnitEndpointPoly_expand :
    extremalUnitEndpointPoly =
      X ^ 2 + C (((sStar⁻¹ - sStar : ℝ)) : ℂ) * X - 1 := by
  dsimp [extremalUnitEndpointPoly]
  have hmul : ((sStar⁻¹ : ℝ) : ℂ) * ((sStar : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ sStar_pos.ne', Complex.ofReal_one]
  calc
    (X + C ((sStar⁻¹ : ℝ) : ℂ)) * (X - C ((sStar : ℝ) : ℂ))
      = X ^ 2 + (C ((sStar⁻¹ : ℝ) : ℂ) - C ((sStar : ℝ) : ℂ)) * X -
          C (((sStar⁻¹ : ℝ) : ℂ) * ((sStar : ℝ) : ℂ)) := by
          rw [map_mul]
          ring
    _ = X ^ 2 + C (((sStar⁻¹ - sStar : ℝ)) : ℂ) * X - 1 := by
          rw [hmul, map_one, ← map_sub, Complex.ofReal_sub]

lemma natDegree_extremalUnitEndpointPoly :
    extremalUnitEndpointPoly.natDegree = 2 := by
  have h1 : (X + C ((sStar⁻¹ : ℝ) : ℂ)).Monic := Polynomial.monic_X_add_C _
  have h2 : (X - C ((sStar : ℝ) : ℂ)).Monic := Polynomial.monic_X_sub_C _
  dsimp [extremalUnitEndpointPoly]
  rw [h1.natDegree_mul h2, Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_sub_C]

lemma norm_leadingCoeff_extremalUnitEndpointPoly :
    ‖extremalUnitEndpointPoly.leadingCoeff‖ = 1 := by
  have hmonic : extremalUnitEndpointPoly.Monic :=
    (Polynomial.monic_X_add_C _).mul (Polynomial.monic_X_sub_C _)
  rw [hmonic.leadingCoeff, norm_one]

lemma norm_coeff_zero_extremalUnitEndpointPoly :
    ‖extremalUnitEndpointPoly.coeff 0‖ = 1 := by
  rw [extremalUnitEndpointPoly_expand]
  simp

/-- **Sharp attainment of `c_*` on unit-endpoint complex polynomials**:
`m_2(extremalUnitEndpointPoly) = c_*`. -/
theorem higherMahlerMeasure_two_extremalUnitEndpointPoly :
    higherMahlerMeasure 2 extremalUnitEndpointPoly = cStar := by
  have hrew : extremalUnitEndpointPoly =
      (X - C (((-1 : ℝ) * sStar⁻¹ : ℝ) : ℂ)) * (X - C ((-(-1 : ℝ) * sStar : ℝ) : ℂ)) := by
    dsimp [extremalUnitEndpointPoly]
    have h1 : (((-1 : ℝ) * sStar⁻¹ : ℝ) : ℂ) = -((sStar⁻¹ : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : ((-(-1 : ℝ) * sStar : ℝ) : ℂ) = ((sStar : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, h2, map_neg, sub_neg_eq_add]
  rw [hrew]
  exact higherMahlerMeasure_two_quadratic_antipodal sStar_pos sStar_lt_one (by norm_num)

/-- **`c_*` is the exact sharp minimum of `m_2(p)` over unit-endpoint complex polynomials of
positive degree** (`1 ≤ p.natDegree`, `‖p.leadingCoeff‖ = 1`, `‖p.coeff 0‖ = 1`). -/
theorem isLeast_unitEndpoint_higherMahlerMeasure_two :
    IsLeast
      {y : ℝ | ∃ p : ℂ[X],
        1 ≤ p.natDegree ∧ ‖p.leadingCoeff‖ = 1 ∧ ‖p.coeff 0‖ = 1 ∧
          y = higherMahlerMeasure 2 p}
      cStar := by
  refine ⟨⟨extremalUnitEndpointPoly, ?_, norm_leadingCoeff_extremalUnitEndpointPoly,
      norm_coeff_zero_extremalUnitEndpointPoly,
      higherMahlerMeasure_two_extremalUnitEndpointPoly.symm⟩, ?_⟩
  · rw [natDegree_extremalUnitEndpointPoly]
    omega
  · rintro y ⟨p, hd, hlead, hconst, rfl⟩
    exact cStar_le_higherMahlerMeasure_two hd (by linarith) (by linarith)

/-! ## Section 2: Unconditional improvement of Lalín–Sinha (2011), Lemma 16 & Theorem 4 -/

/-- Multiplying a complex polynomial by `X ^ r` does not change its `k`-higher Mahler measure,
since `‖e^{iθ}‖^r = 1` on the unit circle. -/
theorem higherMahlerMeasure_mul_X_pow (k : ℕ) (q : ℂ[X]) (r : ℕ) :
    higherMahlerMeasure k (q * X ^ r) = higherMahlerMeasure k q := by
  rw [higherMahlerMeasure, higherMahlerMeasure, Real.circleAverage_def, Real.circleAverage_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hz : ‖circleMap 0 1 θ‖ = 1 := by simp
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_pow, hz]

/-- Multiplying an integer polynomial by `X ^ r` does not change its `k`-higher Mahler measure. -/
theorem intHigherMahlerMeasure_mul_X_pow (k : ℕ) (Q : ℤ[X]) (r : ℕ) :
    intHigherMahlerMeasure k (Q * X ^ r) = intHigherMahlerMeasure k Q := by
  simp only [intHigherMahlerMeasure, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    higherMahlerMeasure_mul_X_pow]

private lemma one_le_norm_intCast_of_ne_zero {m : ℤ} (hm : m ≠ 0) :
    (1 : ℝ) ≤ ‖(m : ℂ)‖ := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hm

/-- Every non-monomial integer polynomial `P : ℤ[X]` factors as `P = Q * X ^ r` for an integer
polynomial `Q` with `1 ≤ Q.natDegree`, `Q.leadingCoeff ≠ 0`, and `Q.coeff 0 ≠ 0`. -/
lemma exists_factor_X_pow_of_not_isMonomialPoly {P : ℤ[X]} (hP : ¬ IsMonomialPoly P) :
    ∃ (Q : ℤ[X]) (r : ℕ),
      P = Q * X ^ r ∧ 1 ≤ Q.natDegree ∧ Q.leadingCoeff ≠ 0 ∧ Q.coeff 0 ≠ 0 := by
  have hP_ne : P ≠ 0 := by
    rintro rfl
    exact hP ⟨0, 0, by simp⟩
  let r : ℕ := P.natTrailingDegree
  let Q : ℤ[X] := ∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff (i + r)) * X ^ i
  have hP_eq : P = Q * X ^ r := by
    ext m
    rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
    have hterm : ∀ i : ℕ,
        (C (P.coeff (i + r)) * X ^ i * X ^ r).coeff m =
          if m = i + r then P.coeff (i + r) else 0 := fun i ↦ by
      rw [mul_assoc, ← pow_add, Polynomial.coeff_C_mul_X_pow]
    simp_rw [hterm]
    by_cases hmr : m < r
    · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hmr, Finset.sum_eq_zero]
      intro i _
      have hne : m ≠ i + r := by omega
      simp [hne]
    · have hmr' : r ≤ m := Nat.le_of_not_lt hmr
      by_cases hmd : m ≤ P.natDegree
      · rw [Finset.sum_eq_single (m - r)]
        · have heq : m - r + r = m := Nat.sub_add_cancel hmr'
          simp [heq]
        · intro i _ hne
          have hne' : m ≠ i + r := by omega
          simp [hne']
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · have hmd' : P.natDegree < m := Nat.lt_of_not_le hmd
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hmd', Finset.sum_eq_zero]
        intro i _
        by_cases heq : m = i + r
        · subst heq
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hmd']
        · simp [heq]
  have hQ0 : Q.coeff 0 ≠ 0 := by
    dsimp [Q]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · rw [Polynomial.coeff_C_mul_X_pow]
      simp only [↓reduceIte, zero_add]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP_ne
    · intro i _ hi0
      rw [Polynomial.coeff_C_mul_X_pow]
      have hne : (0 : ℕ) ≠ i := hi0.symm
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hQ0 (by simp [h0])
  have hQ_deg : 1 ≤ Q.natDegree := by
    by_contra hlt
    have hdeg0 : Q.natDegree = 0 := by omega
    have hQ_const : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    exact hP ⟨Q.coeff 0, r, by rw [hP_eq]; exact congrArg (· * X ^ r) hQ_const⟩
  exact ⟨Q, r, hP_eq, hQ_deg, Polynomial.leadingCoeff_ne_zero.mpr hQ_ne, hQ0⟩

/-- **Unconditional improvement of Lalín and Sinha (2011), Lemma 16**: every non-monomial integer
polynomial `P : ℤ[X]` satisfies `c_* ≤ m_2(P)`, with no restriction excluding roots on the unit
circle. -/
theorem cStar_le_intHigherMahlerMeasure_two {P : ℤ[X]} (hP : ¬ IsMonomialPoly P) :
    cStar ≤ intHigherMahlerMeasure 2 P := by
  obtain ⟨Q, r, rfl, hdeg, hlead_ne, hconst_ne⟩ := exists_factor_X_pow_of_not_isMonomialPoly hP
  rw [intHigherMahlerMeasure_mul_X_pow, intHigherMahlerMeasure]
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have hdeg_map : 1 ≤ (Q.map (Int.castRingHom ℂ)).natDegree := by
    rwa [Polynomial.natDegree_map_eq_of_injective hinj]
  have hlead_map : 1 ≤ ‖(Q.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
    rw [Polynomial.leadingCoeff_map_of_injective hinj]
    exact one_le_norm_intCast_of_ne_zero hlead_ne
  have hconst_map : 1 ≤ ‖(Q.map (Int.castRingHom ℂ)).coeff 0‖ := by
    rw [Polynomial.coeff_map]
    exact one_le_norm_intCast_of_ne_zero hconst_ne
  exact cStar_le_higherMahlerMeasure_two hdeg_map hlead_map hconst_map

/-- Strict unconditional improvement over Lalín and Sinha's `π^2 / 48` bound for every
non-monomial `P : ℤ[X]`. -/
theorem pi_sq_div_48_lt_intHigherMahlerMeasure_two {P : ℤ[X]} (hP : ¬ IsMonomialPoly P) :
    Real.pi ^ 2 / 48 < intHigherMahlerMeasure 2 P :=
  pi_sq_div_48_lt_cStar.trans_le (cStar_le_intHigherMahlerMeasure_two hP)

/-- **Unconditional improvement of Lalín and Sinha (2011), Theorem 4**: every non-monomial integer
polynomial `P : ℤ[X]` (in particular every non-monomial non-reciprocal `P : ℤ[X]`) and every
`1 ≤ h` satisfy `c_* ^ h ≤ m_{2h}(P)`. -/
theorem cStar_pow_le_intHigherMahlerMeasure_even {P : ℤ[X]} (hP : ¬ IsMonomialPoly P)
    {h : ℕ} (hh : 1 ≤ h) :
    cStar ^ h ≤ intHigherMahlerMeasure (2 * h) P := by
  have hc0 : 0 ≤ cStar := (by positivity : (0 : ℝ) ≤ 252 / 1000).trans cStar_gt_rational.le
  have hpow : cStar ^ h ≤ (intHigherMahlerMeasure 2 P) ^ h :=
    pow_le_pow_left₀ hc0 (cStar_le_intHigherMahlerMeasure_two hP) h
  exact hpow.trans (higherMahlerMeasure_two_pow_le (P.map (Int.castRingHom ℂ)) hh)

/-! ## Section 3: Unconditional improvement of Lalín–Sinha (2011), Remark 17 -/

/-- `X^2 - X - 1 : ℤ[X]` is not a monomial. -/
theorem not_isMonomialPoly_X_sq_sub_X_sub_one :
    ¬ IsMonomialPoly (X ^ 2 - X - 1 : ℤ[X]) := by
  rintro ⟨c, r, h⟩
  have h0 := congr_arg (fun q : ℤ[X] ↦ q.coeff 0) h
  have h1 := congr_arg (fun q : ℤ[X] ↦ q.coeff 1) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow] at h0 h1
  by_cases hr0 : r = 0
  · subst hr0
    norm_num at h1
  · have h0' : (0 : ℕ) ≠ r := Ne.symm hr0
    simp [h0'] at h0

/-- `X^2 - X - 1 : ℤ[X]` is non-reciprocal (`P ≠ ± P.reverse`). -/
theorem not_isReciprocalPoly_X_sq_sub_X_sub_one :
    ¬ IsReciprocalPoly (X ^ 2 - X - 1 : ℤ[X]) := by
  set P : ℤ[X] := X ^ 2 - X - 1
  have hcoeff0 : P.coeff 0 = -1 := by simp [P]
  have hcoeff1 : P.coeff 1 = -1 := by simp [P, Polynomial.coeff_one]
  have hcoeff2 : P.coeff 2 = 1 := by simp [P, Polynomial.coeff_one, Polynomial.coeff_X]
  have hdeg_le : P.natDegree ≤ 2 := by
    dsimp [P]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_X_pow_le 2) ?_)
    exact Polynomial.natDegree_X_le.trans (by omega)
  have hdeg : P.natDegree = 2 :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by omega : P.coeff 2 ≠ 0))
  have hlead : P.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hdeg, hcoeff2]
  rintro (hpos | hneg)
  · have h := congr_arg (fun q : ℤ[X] ↦ q.coeff 0) hpos
    rw [Polynomial.coeff_zero_reverse, hcoeff0, hlead] at h
    omega
  · have h := congr_arg (fun q : ℤ[X] ↦ q.coeff 1) hneg
    rw [Polynomial.coeff_neg, Polynomial.coeff_reverse, hdeg,
      Polynomial.revAt_le (by omega : 1 ≤ 2)] at h
    norm_num [hcoeff1] at h

/-- **Exact closed-form evaluation of `m_2(X^2 - X - 1)`**:
`m_2(X^2 - X - 1) = (log φ)^2 + (1 / 2) * Li_2(φ⁻⁴) ≈ 0.307362783`. -/
theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) =
      (Real.log Real.goldenRatio) ^ 2 + (1 / 2) * realDilog (Real.goldenRatio⁻¹ ^ 4) := by
  set t : ℝ := Real.goldenRatio⁻¹
  have ht0 : 0 < t := inv_pos.mpr Real.goldenRatio_pos
  have ht1 : t < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hmap_eq : ((X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)) =
      (X - C (((1 : ℝ) * t⁻¹ : ℝ) : ℂ)) * (X - C ((-(1 : ℝ) * t : ℝ) : ℂ)) := by
    have h1 : (1 : ℝ) * t⁻¹ = Real.goldenRatio := by simp [t]
    have h2 : -(1 : ℝ) * t = Real.goldenConj := by
      dsimp [t]
      rw [neg_one_mul, Real.inv_goldenRatio, neg_neg]
    rw [h1, h2]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    have hsum : ((Real.goldenRatio : ℂ) + (Real.goldenConj : ℂ)) = 1 := by
      rw [← Complex.ofReal_add, Real.goldenRatio_add_goldenConj, Complex.ofReal_one]
    have hmul : ((Real.goldenRatio : ℂ) * (Real.goldenConj : ℂ)) = -1 := by
      rw [← Complex.ofReal_mul, Real.goldenRatio_mul_goldenConj, Complex.ofReal_neg,
        Complex.ofReal_one]
    calc
      (X ^ 2 - X - 1 : ℂ[X])
        = X ^ 2 - C ((1 : ℂ)) * X + C ((-1 : ℂ)) := by
            simp only [map_one, map_neg]
            ring
      _ = X ^ 2 - C ((Real.goldenRatio : ℂ) + (Real.goldenConj : ℂ)) * X +
            C ((Real.goldenRatio : ℂ) * (Real.goldenConj : ℂ)) := by
            rw [hsum, hmul]
      _ = (X - C (Real.goldenRatio : ℂ)) * (X - C (Real.goldenConj : ℂ)) := by
            simp only [map_add, map_mul]
            ring
  rw [intHigherMahlerMeasure, hmap_eq,
    higherMahlerMeasure_two_quadratic_antipodal ht0 ht1 (by norm_num)]
  have hlog : (Real.log t) ^ 2 = (Real.log Real.goldenRatio) ^ 2 := by
    dsimp [t]
    rw [Real.log_inv]
    ring
  rw [hlog]

private lemma realDilog_le_add_geom {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    realDilog w ≤ w + w ^ 2 / (4 * (1 - w)) := by
  have hsum := summable_realDilog_term (by rw [abs_of_nonneg hw0]; exact hw1.le)
  rw [realDilog, hsum.tsum_eq_zero_add]
  have h0 : w ^ (0 + 1) / (((0 : ℕ) + 1 : ℝ) ^ 2) = w := by norm_num
  rw [h0]
  have hshift : Summable (fun k : ℕ ↦ w ^ (k + 1 + 1) / (((k + 1 : ℕ) + 1 : ℝ) ^ 2)) :=
    (summable_nat_add_iff 1).2 hsum
  have hgeom : Summable (fun k : ℕ ↦ (w ^ 2 / 4) * w ^ k) :=
    (summable_geometric_of_lt_one hw0 hw1).mul_left (w ^ 2 / 4)
  have hterm : ∀ k : ℕ,
      w ^ (k + 1 + 1) / (((k + 1 : ℕ) + 1 : ℝ) ^ 2) ≤ (w ^ 2 / 4) * w ^ k := by
    intro k
    have hden : (4 : ℝ) ≤ (((k + 1 : ℕ) + 1 : ℝ) ^ 2) := by
      have hk : (2 : ℝ) ≤ ((k + 1 : ℕ) + 1 : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have hpow : w ^ (k + 1 + 1) = w ^ 2 * w ^ k := by ring
    rw [hpow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
  have htail := hshift.tsum_le_tsum hterm hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hw0 hw1] at htail
  have hrw : (w ^ 2 / 4) * (1 - w)⁻¹ = w ^ 2 / (4 * (1 - w)) := by
    have h1w : 1 - w ≠ 0 := by linarith
    field_simp [h1w]
  linarith

/-- Certified rational upper bound `m_2(X^2 - X - 1) < 309 / 1000`. -/
theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_rational :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < (309 : ℝ) / 1000 := by
  rw [intHigherMahlerMeasure_two_X_sq_sub_X_sub_one]
  have hφ_gt : (809 : ℝ) / 500 < Real.goldenRatio := by
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hφ_lt : Real.goldenRatio < (1619 : ℝ) / 1000 := by
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hexp_lb : (1619 : ℝ) / 1000 < Real.exp ((482 : ℝ) / 1000) := by
    have hsum_le := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 482 / 1000) 5
    have hpoly : (1619 : ℝ) / 1000 <
        ∑ i ∈ Finset.range 5, ((482 : ℝ) / 1000) ^ i / (Nat.factorial i : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    exact hpoly.trans_le hsum_le
  have hlog_lt : Real.log Real.goldenRatio < (482 : ℝ) / 1000 :=
    (Real.log_lt_iff_lt_exp Real.goldenRatio_pos).mpr (hφ_lt.trans hexp_lb)
  have hlog_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hlog_sq_lt : (Real.log Real.goldenRatio) ^ 2 < ((482 : ℝ) / 1000) ^ 2 :=
    pow_lt_pow_left₀ hlog_lt hlog_pos.le (by omega)
  have hw_nonneg : 0 ≤ Real.goldenRatio⁻¹ ^ 4 := by positivity
  have hw_lt : Real.goldenRatio⁻¹ ^ 4 < (146 : ℝ) / 1000 := by
    have hpow4 : ((809 : ℝ) / 500) ^ 4 < Real.goldenRatio ^ 4 :=
      pow_lt_pow_left₀ hφ_gt (by norm_num) (by omega)
    have hφ4_gt : (1000 : ℝ) / 146 < Real.goldenRatio ^ 4 := by
      norm_num at hpow4
      linarith
    have hinv : (Real.goldenRatio ^ 4)⁻¹ < ((1000 : ℝ) / 146)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hφ4_gt
    rw [inv_pow]
    norm_num at hinv
    linarith
  have hdilog_le1 : realDilog (Real.goldenRatio⁻¹ ^ 4) ≤ realDilog ((146 : ℝ) / 1000) :=
    realDilog_mono hw_nonneg hw_lt.le (by norm_num)
  have hdilog_le2 : realDilog ((146 : ℝ) / 1000) ≤
      (146 : ℝ) / 1000 + ((146 : ℝ) / 1000) ^ 2 / (4 * (1 - (146 : ℝ) / 1000)) :=
    realDilog_le_add_geom (by norm_num) (by norm_num)
  norm_num at hlog_sq_lt hdilog_le2
  linarith

/-- Certified rational lower bound `314 / 1000 < m_2(X^3 + X + 1)` on the degree-3 record
polynomial of Lalín and Sinha (2011), Remark 17. -/
theorem intHigherMahlerMeasure_two_X_cube_add_X_add_one_gt_rational :
    (314 : ℝ) / 1000 < intHigherMahlerMeasure 2 (X ^ 3 + X + 1 : ℤ[X]) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ 3 + t - 1)
      (Set.Icc ((6823 : ℝ) / 10000) ((6824 : ℝ) / 10000)) := by fun_prop
  have h0 : (0 : ℝ) ∈ Set.Ioo
      (((6823 : ℝ) / 10000) ^ 3 + (6823 : ℝ) / 10000 - 1)
      (((6824 : ℝ) / 10000) ^ 3 + (6824 : ℝ) / 10000 - 1) := by
    simp only [Set.mem_Ioo]; norm_num
  obtain ⟨a, ⟨ha_gt, ha_lt⟩, ha_eq⟩ :=
    intermediate_value_Ioo (by norm_num : (6823 : ℝ) / 10000 ≤ 6824 / 10000) hcont h0
  have ha_pos : 0 < a := by linarith
  have ha_lt1 : a < 1 := by linarith
  have ha3_real : a ^ 3 = 1 - a := by linarith
  have ha_inv_real : a * (a ^ 2 + 1) = 1 := by linear_combination ha_eq
  have ha_inv_eq : a⁻¹ = a ^ 2 + 1 := inv_eq_of_mul_eq_one_right ha_inv_real
  set y : ℝ := Real.sqrt (3 * a ^ 2 + 4) / 2
  have hy_sq : (a / 2) ^ 2 + y ^ 2 = a ^ 2 + 1 := by
    dsimp [y]
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 3 * a ^ 2 + 4)]
    ring
  let α₀ : ℂ := ((-a : ℝ) : ℂ)
  let α₁ : ℂ := ((a / 2 : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I
  let α₂ : ℂ := ((a / 2 : ℝ) : ℂ) - ((y : ℝ) : ℂ) * Complex.I
  let α : Fin 3 → ℂ := ![α₀, α₁, α₂]
  have hα_conj1 : starRingEnd ℂ α₁ = α₂ := by
    dsimp [α₁, α₂]; simp [map_ofNat]; ring
  have hα_conj2 : starRingEnd ℂ α₂ = α₁ := by
    dsimp [α₁, α₂]; simp [map_ofNat]
  have hα_add : α₁ + α₂ = (a : ℂ) := by
    dsimp [α₁, α₂]; push_cast; ring
  have hα_mul : α₁ * α₂ = ((a ^ 2 + 1 : ℝ) : ℂ) := by
    calc
      α₁ * α₂
        = ((a / 2 : ℝ) : ℂ) ^ 2 - (y : ℂ) ^ 2 * Complex.I ^ 2 := by
            dsimp [α₁, α₂]; ring
      _ = (((a / 2) ^ 2 + y ^ 2 : ℝ) : ℂ) := by
            rw [Complex.I_sq]; push_cast; ring
      _ = ((a ^ 2 + 1 : ℝ) : ℂ) := by rw [hy_sq]
  have hmap_eq : ((X ^ 3 + X + 1 : ℤ[X]).map (Int.castRingHom ℂ)) =
      C (1 : ℂ) * ∏ j : Fin 3, (X - C (α j)) := by
    rw [Fin.prod_univ_three, map_one, one_mul]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    change (X ^ 3 + X + 1 : ℂ[X]) = (X - C α₀) * (X - C α₁) * (X - C α₂)
    have hquad : (X - C α₁) * (X - C α₂) =
        X ^ 2 - C (a : ℂ) * X + C ((a ^ 2 + 1 : ℝ) : ℂ) := by
      calc
        (X - C α₁) * (X - C α₂)
          = X ^ 2 - C (α₁ + α₂) * X + C (α₁ * α₂) := by
              simp only [map_add, map_mul]; ring
        _ = X ^ 2 - C (a : ℂ) * X + C ((a ^ 2 + 1 : ℝ) : ℂ) := by
              rw [hα_add, hα_mul]
    have hα0_rw : X - C α₀ = X + C (a : ℂ) := by
      dsimp [α₀]; rw [Complex.ofReal_neg, map_neg, sub_neg_eq_add]
    have hconst_prod : C (a : ℂ) * C ((a ^ 2 + 1 : ℝ) : ℂ) = 1 := by
      rw [← map_mul, ← Complex.ofReal_mul, ha_inv_real, Complex.ofReal_one, map_one]
    rw [mul_assoc, hquad, hα0_rw]
    calc
      (X ^ 3 + X + 1 : ℂ[X])
        = (X ^ 3 + X) + C (a : ℂ) * C ((a ^ 2 + 1 : ℝ) : ℂ) := by rw [hconst_prod]
      _ = (X + C (a : ℂ)) * (X ^ 2 - C (a : ℂ) * X + C ((a ^ 2 + 1 : ℝ) : ℂ)) := by
            have hsub : C ((a ^ 2 + 1 : ℝ) : ℂ) - C (a : ℂ) ^ 2 = 1 := by
              rw [← map_pow, ← map_sub, ← Complex.ofReal_pow, ← Complex.ofReal_sub]
              norm_num
            calc
              (X ^ 3 + X) + C (a : ℂ) * C ((a ^ 2 + 1 : ℝ) : ℂ)
                = X ^ 3 + (C ((a ^ 2 + 1 : ℝ) : ℂ) - C (a : ℂ) ^ 2) * X +
                    C (a : ℂ) * C ((a ^ 2 + 1 : ℝ) : ℂ) := by rw [hsub, one_mul]
              _ = (X + C (a : ℂ)) * (X ^ 2 - C (a : ℂ) * X + C ((a ^ 2 + 1 : ℝ) : ℂ)) := by ring
  have hnsq1 : Complex.normSq α₁ = a ^ 2 + 1 := by
    have hc : (Complex.normSq α₁ : ℂ) = ((a ^ 2 + 1 : ℝ) : ℂ) := by
      rw [← Complex.mul_conj, hα_conj1, hα_mul]
    exact Complex.ofReal_injective hc
  have hnorm0 : ‖α₀‖ = a := by
    dsimp [α₀]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ha_pos]
  have hnorm1_gt1 : 1 < ‖α₁‖ :=
    Complex.one_lt_normSq_iff.mp (by rw [hnsq1]; nlinarith [ha_pos])
  have hnorm2_eq : ‖α₂‖ = ‖α₁‖ := by
    rw [← hα_conj1, RingHomIsometric.norm_map]
  set p : ℂ[X] := (X ^ 3 + X + 1 : ℤ[X]).map (Int.castRingHom ℂ)
  have hM : p.mahlerMeasure = a⁻¹ := by
    rw [hmap_eq, map_one, one_mul, Fin.prod_univ_three, Polynomial.mahlerMeasure_mul,
      Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
      Polynomial.mahlerMeasure_X_sub_C, Polynomial.mahlerMeasure_X_sub_C]
    change max 1 ‖α₀‖ * max 1 ‖α₁‖ * max 1 ‖α₂‖ = a⁻¹
    rw [hnorm0, hnorm2_eq, max_eq_left ha_lt1.le, max_eq_right hnorm1_gt1.le, one_mul,
      Complex.norm_mul_self_eq_normSq, hnsq1, ha_inv_eq]
  have hlogM : p.logMahlerMeasure = -Real.log a := by
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, hM, Real.log_inv]
  have hlog_lb : (3812 : ℝ) / 10000 < -Real.log a := by
    set u : ℝ := 1 - a
    have hu_gt : (3176 : ℝ) / 10000 < u := by dsimp [u]; linarith
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u < 1 := by dsimp [u]; linarith
    have hhasSum : HasSum (fun n : ℕ ↦ u ^ (n + 1) / (n + 1 : ℝ)) (-Real.log a) := by
      have habs : |u| < 1 := by rwa [abs_of_nonneg hu0]
      have h := Real.hasSum_pow_div_log_of_abs_lt_one habs
      have h1 : 1 - u = a := by dsimp [u]; ring
      rwa [h1] at h
    have hsum_le : ∑ n ∈ Finset.range 4, u ^ (n + 1) / (n + 1 : ℝ) ≤ -Real.log a := by
      rw [← hhasSum.tsum_eq]
      exact hhasSum.summable.sum_le_tsum (Finset.range 4) fun n _ ↦
        div_nonneg (pow_nonneg hu0 _) (by positivity)
    have hpoly : (3812 : ℝ) / 10000 < ∑ n ∈ Finset.range 4, u ^ (n + 1) / (n + 1 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have h2 : ((3176 : ℝ) / 10000) ^ 2 < u ^ 2 := pow_lt_pow_left₀ hu_gt (by norm_num) (by omega)
      have h3 : ((3176 : ℝ) / 10000) ^ 3 < u ^ 3 := pow_lt_pow_left₀ hu_gt (by norm_num) (by omega)
      have h4 : ((3176 : ℝ) / 10000) ^ 4 < u ^ 4 := pow_lt_pow_left₀ hu_gt (by norm_num) (by omega)
      norm_num at h2 h3 h4 ⊢
      linarith
    exact hpoly.trans_le hsum_le
  let z₁ : ℂ := (a : ℂ) * α₁
  let z₂ : ℂ := (a : ℂ) * α₂
  have hdisk0 : diskRoot (α 0) = ((-a : ℝ) : ℂ) := by
    have hle : ‖α 0‖ ≤ 1 := by change ‖α₀‖ ≤ 1; rw [hnorm0]; exact ha_lt1.le
    simp only [diskRoot, hle, ↓reduceIte]; rfl
  have hdisk1 : diskRoot (α 1) = z₁ := by
    have hnot : ¬ ‖α 1‖ ≤ 1 := not_le_of_gt hnorm1_gt1
    simp only [diskRoot, hnot, ↓reduceIte]
    change (starRingEnd ℂ α₁)⁻¹ = z₁
    rw [hα_conj1]
    refine inv_eq_of_mul_eq_one_left ?_
    dsimp [z₁]
    rw [mul_assoc, hα_mul, ← Complex.ofReal_mul, ha_inv_real, Complex.ofReal_one]
  have hdisk2 : diskRoot (α 2) = z₂ := by
    have hnot : ¬ ‖α 2‖ ≤ 1 := not_le_of_gt (by change 1 < ‖α₂‖; rwa [hnorm2_eq])
    simp only [diskRoot, hnot, ↓reduceIte]
    change (starRingEnd ℂ α₂)⁻¹ = z₂
    rw [hα_conj2]
    refine inv_eq_of_mul_eq_one_left ?_
    dsimp [z₂]
    rw [mul_assoc, mul_comm α₂ α₁, hα_mul, ← Complex.ofReal_mul, ha_inv_real, Complex.ofReal_one]
  let lam : Fin 3 → ℂ := fun j ↦ diskRoot (α j)
  have hz_add : z₁ + z₂ = ((a : ℂ) ^ 2) := by
    dsimp [z₁, z₂]
    rw [← mul_add, hα_add, sq]
  have hz_mul : z₁ * z₂ = (a : ℂ) := by
    dsimp [z₁, z₂]
    calc
      ((a : ℂ) * α₁) * ((a : ℂ) * α₂)
        = (a : ℂ) * ((a : ℂ) * (α₁ * α₂)) := by ring
      _ = (a : ℂ) * 1 := by
            rw [hα_mul, ← Complex.ofReal_mul, ha_inv_real, Complex.ofReal_one]
      _ = (a : ℂ) := mul_one _
  have ha3_c : (a : ℂ) ^ 3 = 1 - (a : ℂ) := by
    have h := congr_arg (fun r : ℝ ↦ (r : ℂ)) ha3_real
    push_cast at h
    exact h
  have hz2 : z₁ ^ 2 + z₂ ^ 2 = -((a : ℂ) ^ 2) - (a : ℂ) := by
    calc
      z₁ ^ 2 + z₂ ^ 2 = (z₁ + z₂) ^ 2 - 2 * (z₁ * z₂) := by ring
      _ = (a : ℂ) * (a : ℂ) ^ 3 - 2 * (a : ℂ) := by rw [hz_add, hz_mul]; ring
      _ = -((a : ℂ) ^ 2) - (a : ℂ) := by rw [ha3_c]; ring
  have hz3 : z₁ ^ 3 + z₂ ^ 3 = (a : ℂ) ^ 2 + (a : ℂ) - 2 := by
    calc
      z₁ ^ 3 + z₂ ^ 3 = (z₁ + z₂) * (z₁ ^ 2 + z₂ ^ 2) - (z₁ * z₂) * (z₁ + z₂) := by ring
      _ = ((a : ℂ) ^ 2) * (-((a : ℂ) ^ 2) - (a : ℂ)) - (a : ℂ) * ((a : ℂ) ^ 2) := by
            rw [hz_add, hz2, hz_mul]
      _ = -((a : ℂ) + 2) * (a : ℂ) ^ 3 := by ring
      _ = (a : ℂ) ^ 2 + (a : ℂ) - 2 := by rw [ha3_c]; ring
  have hz4 : z₁ ^ 4 + z₂ ^ 4 = -2 * (a : ℂ) ^ 2 - (a : ℂ) + 2 := by
    calc
      z₁ ^ 4 + z₂ ^ 4 = (z₁ ^ 2 + z₂ ^ 2) ^ 2 - 2 * (z₁ * z₂) ^ 2 := by ring
      _ = (-((a : ℂ) ^ 2) - (a : ℂ)) ^ 2 - 2 * (a : ℂ) ^ 2 := by rw [hz2, hz_mul]
      _ = ((a : ℂ) + 2) * (a : ℂ) ^ 3 - (a : ℂ) ^ 2 := by ring
      _ = -2 * (a : ℂ) ^ 2 - (a : ℂ) + 2 := by rw [ha3_c]; ring
  have hps1 : powerSum 3 lam 1 = ((a ^ 2 - a : ℝ) : ℂ) := by
    dsimp [powerSum, lam]
    rw [Fin.sum_univ_three, hdisk0, hdisk1, hdisk2]
    simp only [pow_one, Complex.ofReal_neg, add_assoc, hz_add]
    push_cast; ring
  have hps2 : powerSum 3 lam 2 = ((-a : ℝ) : ℂ) := by
    dsimp [powerSum, lam]
    rw [Fin.sum_univ_three, hdisk0, hdisk1, hdisk2, Complex.ofReal_neg, add_assoc, hz2]
    ring
  have hps3 : powerSum 3 lam 3 = ((a ^ 2 + 2 * a - 3 : ℝ) : ℂ) := by
    dsimp [powerSum, lam]
    rw [Fin.sum_univ_three, hdisk0, hdisk1, hdisk2, Complex.ofReal_neg, add_assoc, hz3]
    have hneg3 : (-(a : ℂ)) ^ 3 = (a : ℂ) - 1 := by
      calc (-(a : ℂ)) ^ 3 = -((a : ℂ) ^ 3) := by ring
        _ = (a : ℂ) - 1 := by rw [ha3_c]; ring
    rw [hneg3]; push_cast; ring
  have hps4 : powerSum 3 lam 4 = ((2 - 3 * a ^ 2 : ℝ) : ℂ) := by
    dsimp [powerSum, lam]
    rw [Fin.sum_univ_three, hdisk0, hdisk1, hdisk2, Complex.ofReal_neg, add_assoc, hz4]
    have hneg4 : (-(a : ℂ)) ^ 4 = (a : ℂ) - (a : ℂ) ^ 2 := by
      calc (-(a : ℂ)) ^ 4 = (a : ℂ) * (a : ℂ) ^ 3 := by ring
        _ = (a : ℂ) - (a : ℂ) ^ 2 := by rw [ha3_c]; ring
    rw [hneg4]; push_cast; ring
  have hle1 : ∀ j : Fin 3, ‖lam j‖ ≤ 1 := fun j ↦ norm_diskRoot_le_one (α j)
  have henergy_ge : (∑ n ∈ Finset.range 4,
      ‖powerSum 3 lam (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)) ≤ outerPowerSumEnergy 3 lam :=
    (summable_outerPowerSumEnergy_term 3 lam hle1).sum_le_tsum (Finset.range 4) fun _ _ ↦
      div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum4_eq : (∑ n ∈ Finset.range 4,
      ‖powerSum 3 lam (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)) =
      (a ^ 2 - a) ^ 2 + a ^ 2 / 4 + (a ^ 2 + 2 * a - 3) ^ 2 / 9 +
        (2 - 3 * a ^ 2) ^ 2 / 16 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hps1, hps2, hps3, hps4]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num
  rw [hsum4_eq] at henergy_ge
  have ha2_lt : a ^ 2 < ((6824 : ℝ) / 10000) ^ 2 :=
    pow_lt_pow_left₀ ha_lt ha_pos.le (by omega)
  have hs1_sq : ((6823 : ℝ) / 10000 - ((6824 : ℝ) / 10000) ^ 2) ^ 2 < (a ^ 2 - a) ^ 2 := by
    have h : (6823 : ℝ) / 10000 - ((6824 : ℝ) / 10000) ^ 2 < a - a ^ 2 := by linarith
    have hsq := pow_lt_pow_left₀ h (by norm_num) (by omega : 2 ≠ 0)
    linarith [show (a - a ^ 2) ^ 2 = (a ^ 2 - a) ^ 2 by ring]
  have hs2_sq : ((6823 : ℝ) / 10000) ^ 2 < a ^ 2 :=
    pow_lt_pow_left₀ ha_gt (by norm_num) (by omega)
  have hs3_sq : (3 - 2 * ((6824 : ℝ) / 10000) - ((6824 : ℝ) / 10000) ^ 2) ^ 2 <
      (a ^ 2 + 2 * a - 3) ^ 2 := by
    have h : 3 - 2 * ((6824 : ℝ) / 10000) - ((6824 : ℝ) / 10000) ^ 2 < 3 - 2 * a - a ^ 2 := by
      linarith
    have hsq := pow_lt_pow_left₀ h (by norm_num) (by omega : 2 ≠ 0)
    linarith [show (3 - 2 * a - a ^ 2) ^ 2 = (a ^ 2 + 2 * a - 3) ^ 2 by ring]
  have hs4_sq : (2 - 3 * ((6824 : ℝ) / 10000) ^ 2) ^ 2 < (2 - 3 * a ^ 2) ^ 2 := by
    have h : 2 - 3 * ((6824 : ℝ) / 10000) ^ 2 < 2 - 3 * a ^ 2 := by linarith
    exact pow_lt_pow_left₀ h (by norm_num) (by omega)
  have hlog_sq : ((3812 : ℝ) / 10000) ^ 2 < p.logMahlerMeasure ^ 2 := by
    rw [hlogM]
    exact pow_lt_pow_left₀ hlog_lb (by norm_num) (by omega)
  have hvar : intHigherMahlerMeasure 2 (X ^ 3 + X + 1 : ℤ[X]) =
      p.logMahlerMeasure ^ 2 + (1 / 2) * outerPowerSumEnergy 3 lam :=
    higherMahlerMeasure_two_of_eq_prod_roots one_ne_zero α hmap_eq
  rw [hvar]
  norm_num at hs1_sq hs2_sq hs3_sq hs4_sq hlog_sq
  linarith

/-- **Unconditional improvement of Lalín and Sinha (2011), Remark 17**:
the non-monomial, non-reciprocal integer polynomial `X^2 - X - 1` has strictly smaller
2-higher Mahler measure than `X^3 + X + 1`. -/
theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_X_cube_add_X_add_one :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) <
      intHigherMahlerMeasure 2 (X ^ 3 + X + 1 : ℤ[X]) :=
  intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_rational.trans
    ((by norm_num : (309 : ℝ) / 1000 < 314 / 1000).trans
      intHigherMahlerMeasure_two_X_cube_add_X_add_one_gt_rational)

end TruthMines.HigherMahlerMeasure
