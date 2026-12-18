import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Higher Mahler Measures, the Real Dilogarithm Envelope, and the Unit-Endpoint Constant `c_*`

This module defines the `k`-higher Mahler measure `higherMahlerMeasure k p` of a complex
polynomial `p : ℂ[X]` via Mathlib's `circleAverage`, matching Definition 1 of Lalín and Sinha
(*Ramanujan J.* **26** (2011), 257–294) and coinciding with `Polynomial.logMahlerMeasure` at
`k = 1`. It also defines the real dilogarithm series `realDilog`, constructs the unique root
`sStar ∈ (0, 1)` of `s^4 + s - 1 = 0`, proves the exact quadratic coercivity bound
`cStar + (m + log sStar)^2 ≤ m^2 + (1 / 2) * realDilog (exp (-4 * m))` for all `m : ℝ`, and
establishes the strict inequality `π^2 / 48 < 252 / 1000 < cStar`.
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

open Polynomial Real Finset

/-- The `k`-higher Mahler measure `m_k(p) = (2π)⁻¹ ∫_0^{2π} (log ‖p(e^{iθ})‖)^k dθ` of a complex
polynomial `p : ℂ[X]`, matching Lalín and Sinha (2011), Definition 1. -/
noncomputable def higherMahlerMeasure (k : ℕ) (p : ℂ[X]) : ℝ :=
  circleAverage (fun x ↦ (Real.log ‖p.eval x‖) ^ k) 0 1

/-- The `k`-higher Mahler measure of an integer polynomial `P : ℤ[X]`. -/
noncomputable def intHigherMahlerMeasure (k : ℕ) (P : ℤ[X]) : ℝ :=
  higherMahlerMeasure k (P.map (Int.castRingHom ℂ))

@[simp]
theorem higherMahlerMeasure_one (p : ℂ[X]) :
    higherMahlerMeasure 1 p = p.logMahlerMeasure := by
  simp [higherMahlerMeasure, Polynomial.logMahlerMeasure_def]

@[simp]
theorem intHigherMahlerMeasure_one (P : ℤ[X]) :
    intHigherMahlerMeasure 1 P = (P.map (Int.castRingHom ℂ)).logMahlerMeasure := by
  simp [intHigherMahlerMeasure]

/-- A polynomial `P` is a monomial if `P = C c * X ^ r` for some scalar `c` and exponent `r`. -/
def IsMonomialPoly {R : Type*} [Semiring R] (P : R[X]) : Prop :=
  ∃ (c : R) (r : ℕ), P = Polynomial.C c * Polynomial.X ^ r

/-- A polynomial `P` is reciprocal in the sense of Lalín and Sinha (2011, p. 259) if
`P(X) = ± X^{deg P} P(X⁻¹)`, i.e., `P = P.reverse ∨ P = -P.reverse`. -/
def IsReciprocalPoly {R : Type*} [Ring R] (P : R[X]) : Prop :=
  P = P.reverse ∨ P = -P.reverse

/-! ## Real dilogarithm on `[0, 1]` -/

/-- The real dilogarithm series `Li_2(x) = ∑_{n=0}^∞ x^{n+1} / (n + 1)^2`. -/
noncomputable def realDilog (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℝ) ^ 2)

lemma summable_inv_nat_succ_sq :
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) := by
  have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 2)).2 one_lt_two
  have h' : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := (summable_nat_add_iff 1).2 h
  exact h'.congr fun n ↦ by simp [one_div]

lemma summable_realDilog_term {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) := by
  refine Summable.of_norm_bounded summable_inv_nat_succ_sq fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ 2)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg x) hx) (by positivity)

@[simp]
lemma realDilog_zero : realDilog 0 = 0 := by
  simp [realDilog]

lemma realDilog_nonneg {x : ℝ} (hx0 : 0 ≤ x) : 0 ≤ realDilog x :=
  tsum_nonneg fun _ ↦ div_nonneg (pow_nonneg hx0 _) (sq_nonneg _)

lemma sum_range_le_realDilog {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, x ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) ≤ realDilog x := by
  have hsum : Summable (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) :=
    summable_realDilog_term (by rw [abs_of_nonneg hx0]; exact hx1)
  exact hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ div_nonneg (pow_nonneg hx0 _) (sq_nonneg _)

lemma realDilog_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    realDilog x ≤ realDilog y := by
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hsx := summable_realDilog_term (by rw [abs_of_nonneg hx0]; exact hxy.trans hy1)
  have hsy := summable_realDilog_term (by rw [abs_of_nonneg hy0]; exact hy1)
  exact hsx.tsum_le_tsum (fun n ↦ div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hx0 hxy (n + 1)) (sq_nonneg _)) hsy

/-! ## The extremal root `s_*` (`s^4 + s - 1 = 0`), constant `c_*`, and quadratic coercivity -/

lemma exists_sStar : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s ^ 4 + s - 1 = 0 := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ 4 + s - 1) (Set.Icc 0 1) := by fun_prop
  have h0 : (0 : ℝ) ∈ Set.Ioo ((0 : ℝ) ^ 4 + 0 - 1) ((1 : ℝ) ^ 4 + 1 - 1) := by
    simp only [Set.mem_Ioo]; norm_num
  obtain ⟨s, hs, heq⟩ := intermediate_value_Ioo zero_le_one hcont h0
  exact ⟨s, hs.1, hs.2, heq⟩

/-- The unique real root `s_* ∈ (0, 1)` of `s^4 + s - 1 = 0` (`s_* ≈ 0.724491959`). -/
noncomputable def sStar : ℝ :=
  Classical.choose exists_sStar

lemma sStar_pos : 0 < sStar :=
  (Classical.choose_spec exists_sStar).1

lemma sStar_lt_one : sStar < 1 :=
  (Classical.choose_spec exists_sStar).2.1

lemma sStar_eq : sStar ^ 4 + sStar - 1 = 0 :=
  (Classical.choose_spec exists_sStar).2.2

lemma sStar_pow_four : sStar ^ 4 = 1 - sStar := by
  linarith [sStar_eq]

lemma sStar_lt_rational : sStar < (1449 : ℝ) / 2000 := by
  by_contra hge
  have hge' : (1449 : ℝ) / 2000 ≤ sStar := le_of_not_gt hge
  have h0 : (0 : ℝ) ≤ (1449 : ℝ) / 2000 := by norm_num
  have hpow : ((1449 : ℝ) / 2000) ^ 4 ≤ sStar ^ 4 := pow_le_pow_left₀ h0 hge' 4
  have hval : (0 : ℝ) < ((1449 : ℝ) / 2000) ^ 4 + (1449 : ℝ) / 2000 - 1 := by norm_num
  linarith [sStar_eq]

/-- The sharp unit-endpoint 2-higher Mahler constant
`c_* = (log s_*)^2 + (1 / 2) * Li_2(s_*^4) ≈ 0.252490706472`. -/
noncomputable def cStar : ℝ :=
  (Real.log sStar) ^ 2 + (1 / 2) * realDilog (sStar ^ 4)

/-- The dilogarithm variance envelope `H(m) = m^2 + (1 / 2) * Li_2(exp(-4 * m))`. -/
noncomputable def mahlerDilogEnvelope (m : ℝ) : ℝ :=
  m ^ 2 + (1 / 2) * realDilog (Real.exp (-4 * m))

/-- **Exact quadratic coercivity of the dilogarithm Mahler envelope**: for every `m ≥ 0`,
`c_* + (m + log s_*)^2 ≤ m^2 + (1 / 2) * Li_2(exp(-4 * m))`. -/
theorem cStar_add_sq_le_mahlerDilogEnvelope {m : ℝ} (hm : 0 ≤ m) :
    cStar + (m + Real.log sStar) ^ 2 ≤ mahlerDilogEnvelope m := by
  set mStar : ℝ := -Real.log sStar
  have hs0 : 0 ≤ sStar ^ 4 := by positivity
  have hs1 : sStar ^ 4 < 1 := by
    rw [sStar_pow_four]
    linarith [sStar_pos]
  have hexp_le : Real.exp (-4 * m) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hsum_dilog_m : Summable (fun n : ℕ ↦ (Real.exp (-4 * m)) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) :=
    summable_realDilog_term (by rw [abs_of_pos (Real.exp_pos _)]; exact hexp_le)
  have hsum_dilog_s : Summable (fun n : ℕ ↦ (sStar ^ 4) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) :=
    summable_realDilog_term (by rw [abs_of_nonneg hs0]; exact hs1.le)
  have hhasSum_log : HasSum (fun n : ℕ ↦ (sStar ^ 4) ^ (n + 1) / (n + 1 : ℝ)) mStar := by
    have habs : |sStar ^ 4| < 1 := by rwa [abs_of_nonneg hs0]
    have h := Real.hasSum_pow_div_log_of_abs_lt_one habs
    have h1 : 1 - sStar ^ 4 = sStar := by linarith [sStar_pow_four]
    simpa [h1, mStar] using h
  have hsum_log : Summable (fun n : ℕ ↦ (sStar ^ 4) ^ (n + 1) / (n + 1 : ℝ)) :=
    hhasSum_log.summable
  have hterm : ∀ n : ℕ,
      (sStar ^ 4) ^ (n + 1) / ((n + 1 : ℝ) ^ 2) -
        4 * (m - mStar) * ((sStar ^ 4) ^ (n + 1) / (n + 1 : ℝ)) ≤
      (Real.exp (-4 * m)) ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := by
    intro n
    have hlin : 1 - 4 * (n + 1 : ℝ) * (m - mStar) ≤ Real.exp (-4 * (n + 1 : ℝ) * (m - mStar)) := by
      have h1 := Real.add_one_le_exp (-4 * (n + 1 : ℝ) * (m - mStar))
      linarith
    have hs_exp : sStar = Real.exp (-mStar) := by
      simp [mStar, Real.exp_log sStar_pos]
    have hprod_eq : (sStar ^ 4) ^ (n + 1) * Real.exp (-4 * (n + 1 : ℝ) * (m - mStar)) =
        (Real.exp (-4 * m)) ^ (n + 1) := by
      rw [hs_exp, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hmul : (sStar ^ 4) ^ (n + 1) * (1 - 4 * (n + 1 : ℝ) * (m - mStar)) ≤
        (Real.exp (-4 * m)) ^ (n + 1) := by
      rw [← hprod_eq]
      exact mul_le_mul_of_nonneg_left hlin (pow_nonneg hs0 _)
    have hden : (0 : ℝ) < (n + 1 : ℝ) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hmul hden.le
    have hne : (n + 1 : ℝ) ≠ 0 := by positivity
    calc
      (sStar ^ 4) ^ (n + 1) / ((n + 1 : ℝ) ^ 2) -
          4 * (m - mStar) * ((sStar ^ 4) ^ (n + 1) / (n + 1 : ℝ))
        = (sStar ^ 4) ^ (n + 1) * (1 - 4 * (n + 1 : ℝ) * (m - mStar)) / ((n + 1 : ℝ) ^ 2) := by
            field_simp [hne]
      _ ≤ (Real.exp (-4 * m)) ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := hdiv
  have hsub_sum : Summable (fun n : ℕ ↦
      (sStar ^ 4) ^ (n + 1) / ((n + 1 : ℝ) ^ 2) -
        4 * (m - mStar) * ((sStar ^ 4) ^ (n + 1) / (n + 1 : ℝ))) :=
    hsum_dilog_s.sub (hsum_log.mul_left _)
  have htsum_le := hsub_sum.tsum_le_tsum hterm hsum_dilog_m
  rw [hsum_dilog_s.tsum_sub (hsum_log.mul_left _), tsum_mul_left, hhasSum_log.tsum_eq] at htsum_le
  change realDilog (sStar ^ 4) - 4 * (m - mStar) * mStar ≤ realDilog (Real.exp (-4 * m)) at htsum_le
  have hc : cStar = mStar ^ 2 + (1 / 2) * realDilog (sStar ^ 4) := by
    simp [cStar, mStar]
  have harg : m + Real.log sStar = m - mStar := by
    simp [mStar, sub_eq_add_neg]
  rw [mahlerDilogEnvelope, hc, harg]
  linarith

theorem cStar_le_mahlerDilogEnvelope {m : ℝ} (hm : 0 ≤ m) :
    cStar ≤ mahlerDilogEnvelope m := by
  linarith [cStar_add_sq_le_mahlerDilogEnvelope hm, sq_nonneg (m + Real.log sStar)]

lemma cStar_gt_rational : (252 : ℝ) / 1000 < cStar := by
  set u : ℝ := 1 - sStar
  have hu_gt : (551 : ℝ) / 2000 < u := by
    dsimp [u]
    linarith [sStar_lt_rational]
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u < 1 := by
    dsimp [u]
    linarith [sStar_pos]
  have hhasSum : HasSum (fun n : ℕ ↦ u ^ (n + 1) / (n + 1 : ℝ)) (-Real.log sStar) := by
    have habs : |u| < 1 := by rwa [abs_of_nonneg hu0]
    have h := Real.hasSum_pow_div_log_of_abs_lt_one habs
    have h1 : 1 - u = sStar := by dsimp [u]; ring
    rwa [h1] at h
  have hlog_ge : ∑ n ∈ Finset.range 4, u ^ (n + 1) / (n + 1 : ℝ) ≤ -Real.log sStar := by
    rw [← hhasSum.tsum_eq]
    exact hhasSum.summable.sum_le_tsum (Finset.range 4) fun n _ ↦
      div_nonneg (pow_nonneg hu0 _) (by positivity)
  have hlog_num : (3218 : ℝ) / 10000 < -Real.log sStar := by
    have hpoly : (3218 : ℝ) / 10000 < ∑ n ∈ Finset.range 4, u ^ (n + 1) / (n + 1 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have h2 : ((551 : ℝ) / 2000) ^ 2 < u ^ 2 := pow_lt_pow_left₀ hu_gt (by norm_num) (by omega)
      have h3 : ((551 : ℝ) / 2000) ^ 3 < u ^ 3 := pow_lt_pow_left₀ hu_gt (by norm_num) (by omega)
      have h4 : ((551 : ℝ) / 2000) ^ 4 < u ^ 4 := pow_lt_pow_left₀ hu_gt (by norm_num) (by omega)
      norm_num at h2 h3 h4 ⊢
      linarith
    exact hpoly.trans_le hlog_ge
  have hdilog_ge : ∑ n ∈ Finset.range 4, u ^ (n + 1) / ((n + 1 : ℝ) ^ 2) ≤ realDilog (sStar ^ 4) := by
    have heq : sStar ^ 4 = u := sStar_pow_four
    rw [heq]
    exact sum_range_le_realDilog hu0 hu1.le 4
  have hdilog_num : (2971 : ℝ) / 10000 < realDilog (sStar ^ 4) := by
    have hpoly : (2971 : ℝ) / 10000 < ∑ n ∈ Finset.range 4, u ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have h2 : ((551 : ℝ) / 2000) ^ 2 < u ^ 2 := pow_lt_pow_left₀ hu_gt (by norm_num) (by omega)
      have h3 : ((551 : ℝ) / 2000) ^ 3 < u ^ 3 := pow_lt_pow_left₀ hu_gt (by norm_num) (by omega)
      have h4 : ((551 : ℝ) / 2000) ^ 4 < u ^ 4 := pow_lt_pow_left₀ hu_gt (by norm_num) (by omega)
      norm_num at h2 h3 h4 ⊢
      linarith
    exact hpoly.trans_le hdilog_ge
  have hsq : ((3218 : ℝ) / 10000) ^ 2 < (Real.log sStar) ^ 2 := by
    have : ((3218 : ℝ) / 10000) ^ 2 < (-Real.log sStar) ^ 2 :=
      pow_lt_pow_left₀ hlog_num (by norm_num) (by omega)
    simpa using this
  rw [cStar]
  linarith

/-- Strict improvement over Lalín and Sinha's constant `π^2 / 48 ≈ 0.205616758`. -/
theorem pi_sq_div_48_lt_cStar : Real.pi ^ 2 / 48 < cStar := by
  have hpi : Real.pi < (315 : ℝ) / 100 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    exact this
  have hpi_pos : 0 ≤ Real.pi := Real.pi_pos.le
  have hsq : Real.pi ^ 2 < ((315 : ℝ) / 100) ^ 2 :=
    pow_lt_pow_left₀ hpi hpi_pos (by omega)
  have hlt : Real.pi ^ 2 / 48 < (252 : ℝ) / 1000 := by linarith
  exact hlt.trans cStar_gt_rational

end TruthMines.HigherMahlerMeasure
