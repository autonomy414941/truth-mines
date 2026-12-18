import TruthMines.HigherMahlerMeasure.OuterBoundaryExclusion
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.EquivFin

/-!
# The `H^2(𝔻)` Dilogarithm Inequality and Binomial Rigidity for Outer Polynomials

This module completes the proof of the sharp `H^2(𝔻)` dilogarithm lower bound for polynomials
`F(X) = ∏_{j=1}^d (1 - λ_j X)` with `|λ_j| ≤ 1`:
`∑_{n=0}^∞ ‖∑_{j=1}^d λ_j^{n+1}‖^2 / (n + 1)^2 ≥ realDilog ((∏_{j=1}^d ‖λ_j‖)^2)`,
with equality for `0 < ∏_{j=1}^d ‖λ_j‖ < 1` if and only if `F(X) = 1 + c_d X^d`.

Combined with `OuterBoundaryExclusion` (which rules out boundary coordinates `|λ_j| = 1` at an
extremizer) and `OuterPolynomialRigidity` (which collapses stationary outer polynomials to
`1 + c_d X^d`), we establish first-order and higher-order cyclotomic stationarity of the
logarithmic potential at an interior minimizer and deduce the full root-multiplicity divisibility
condition `(reflectedRootPoly d lam0) ∣ (conjOuterPoly d lam0 - C α)`.
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

open Polynomial Finset Filter
open scoped Topology

/-! ## Weighted geometric summability and universal exponential Taylor remainder -/

lemma summable_nat_succ_pow_mul_geom (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ k) * r ^ (n + 1)) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have h0 : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k hnorm
  have h1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * r ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr h0
  exact h1.congr fun n ↦ by push_cast; rfl

/-- Universal Taylor tail bound for `Complex.exp z`, valid for all `z : ℂ` and `m : ℕ` without
smallness restrictions on `‖z‖`. -/
lemma norm_exp_sub_sum_range_le (z : ℂ) (m : ℕ) :
    ‖Complex.exp z - ∑ r ∈ Finset.range m, z ^ r / (r.factorial : ℂ)‖ ≤
      (‖z‖ ^ m / (m.factorial : ℝ)) * Real.exp ‖z‖ := by
  have hzc0 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • z ^ n) (NormedSpace.exp z) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (𝔸 := ℂ) z
  have hzc : HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    refine hzc0.congr_fun fun n ↦ ?_
    rw [smul_eq_mul, inv_mul_eq_div]
  have hzr0 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • ‖z‖ ^ n) (NormedSpace.exp ‖z‖) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ℝ) ‖z‖
  have hzr : HasSum (fun n : ℕ ↦ ‖z‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖z‖) := by
    rw [Real.exp_eq_exp_ℝ]
    refine hzr0.congr_fun fun n ↦ ?_
    rw [smul_eq_mul, inv_mul_eq_div]
  have htail : HasSum (fun s : ℕ ↦ z ^ (s + m) / ((s + m).factorial : ℂ))
      (Complex.exp z - ∑ r ∈ Finset.range m, z ^ r / (r.factorial : ℂ)) :=
    (hasSum_nat_add_iff' m).mpr hzc
  have hnorm_sum : Summable (fun s : ℕ ↦ ‖z ^ (s + m) / ((s + m).factorial : ℂ)‖) :=
    htail.summable.norm
  rw [← htail.tsum_eq]
  calc
    ‖∑' s : ℕ, z ^ (s + m) / ((s + m).factorial : ℂ)‖
      ≤ ∑' s : ℕ, ‖z ^ (s + m) / ((s + m).factorial : ℂ)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' s : ℕ, (‖z‖ ^ m / (m.factorial : ℝ)) * (‖z‖ ^ s / (s.factorial : ℝ)) := by
        refine hnorm_sum.tsum_le_tsum (fun s ↦ ?_) (hzr.summable.mul_left _)
        rw [norm_div, norm_pow, Complex.norm_natCast, pow_add]
        have hdvd : m.factorial * s.factorial ∣ (s + m).factorial := by
          rw [add_comm]
          exact Nat.factorial_mul_factorial_dvd_factorial_add m s
        have hfac_le : ((m.factorial : ℝ) * (s.factorial : ℝ)) ≤ ((s + m).factorial : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) hdvd
        have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) * (s.factorial : ℝ) := by positivity
        calc
          ‖z‖ ^ s * ‖z‖ ^ m / ((s + m).factorial : ℝ)
            ≤ ‖z‖ ^ s * ‖z‖ ^ m / ((m.factorial : ℝ) * (s.factorial : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hfac_pos hfac_le
          _ = (‖z‖ ^ m / (m.factorial : ℝ)) * (‖z‖ ^ s / (s.factorial : ℝ)) := by ring
    _ = (‖z‖ ^ m / (m.factorial : ℝ)) * Real.exp ‖z‖ := by
        rw [tsum_mul_left, hzr.tsum_eq]

lemma norm_exp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have h := norm_exp_sub_sum_range_le z 1
  simpa [Finset.sum_range_one] using h

lemma norm_exp_sub_one_sub_le (z : ℂ) :
    ‖Complex.exp z - 1 - z‖ ≤ (‖z‖ ^ 2 / 2) * Real.exp ‖z‖ := by
  have h := norm_exp_sub_sum_range_le z 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  have hrw : Complex.exp z - (z ^ 0 / (Nat.factorial 0 : ℂ) + z ^ 1 / (Nat.factorial 1 : ℂ)) =
      Complex.exp z - 1 - z := by
    simp [Nat.factorial]
    ring
  rw [hrw] at h
  simpa [Nat.factorial] using h

/-! ## Logarithmic potential and exponential identity for `conjOuterPoly` -/

/-- The logarithmic potential `Ψ(z) = ∑_{n=0}^∞ (conj (S_{n+1}) / (n + 1)) * z^{n+1}` on `‖z‖ < 1`,
satisfying `(conjOuterPoly d lam).eval z = Complex.exp (- logPotential d lam z)`. -/
noncomputable def logPotential (d : ℕ) (lam : Fin d → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (starRingEnd ℂ (powerSum d lam (n + 1)) / (n + 1 : ℂ)) * z ^ (n + 1)

lemma summable_logPotential_term {d : ℕ} {lam : Fin d → ℂ} (hle1 : ∀ j : Fin d, ‖lam j‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦
      (starRingEnd ℂ (powerSum d lam (n + 1)) / (n + 1 : ℂ)) * z ^ (n + 1)) := by
  have hgeom : Summable (fun n : ℕ ↦ (d : ℝ) * ‖z‖ ^ (n + 1)) := by
    have : (fun n : ℕ ↦ (d : ℝ) * ‖z‖ ^ (n + 1)) = fun n : ℕ ↦ ((d : ℝ) * ‖z‖) * ‖z‖ ^ n := by
      ext n; rw [pow_succ']; ring
    rw [this]
    exact (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [norm_mul, norm_div, RingHomIsometric.norm_map, norm_pow]
  have hden : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]
    push_cast; rfl
  rw [hden]
  have hdiv_le : ‖powerSum d lam (n + 1)‖ / (n + 1 : ℝ) ≤ (d : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc
      ‖powerSum d lam (n + 1)‖ / (n + 1 : ℝ)
        ≤ ‖powerSum d lam (n + 1)‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one h1
      _ = ‖powerSum d lam (n + 1)‖ := div_one _
      _ ≤ (d : ℝ) := norm_powerSum_le_of_le_one hle1 (n + 1)
  exact mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg (norm_nonneg z) _)

lemma eval_conjOuterPoly_eq_exp_neg_logPotential {d : ℕ} {lam : Fin d → ℂ}
    (hle1 : ∀ j : Fin d, ‖lam j‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (conjOuterPoly d lam).eval z = Complex.exp (-logPotential d lam z) := by
  have hfactor : ∀ j : Fin d,
      HasSum (fun n : ℕ ↦ (starRingEnd ℂ (lam j) * z) ^ (n + 1) / (n + 1 : ℂ))
        (-Complex.log (1 - starRingEnd ℂ (lam j) * z)) := by
    intro j
    have hlt : ‖starRingEnd ℂ (lam j) * z‖ < 1 := by
      rw [norm_mul, RingHomIsometric.norm_map]
      calc
        ‖lam j‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (hle1 j) (norm_nonneg z)
        _ < 1 := by rwa [one_mul]
    exact Complex.hasSum_taylorSeries_neg_log' hlt
  have hsum_all : HasSum
      (fun n : ℕ ↦ ∑ j : Fin d, (starRingEnd ℂ (lam j) * z) ^ (n + 1) / (n + 1 : ℂ))
      (∑ j : Fin d, -Complex.log (1 - starRingEnd ℂ (lam j) * z)) :=
    hasSum_sum fun j _ ↦ hfactor j
  have hcongr : (fun n : ℕ ↦ ∑ j : Fin d, (starRingEnd ℂ (lam j) * z) ^ (n + 1) / (n + 1 : ℂ)) =
      fun n : ℕ ↦ (starRingEnd ℂ (powerSum d lam (n + 1)) / (n + 1 : ℂ)) * z ^ (n + 1) := by
    ext n
    dsimp [powerSum]
    rw [map_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, map_pow, div_mul_eq_mul_div]
  rw [hcongr] at hsum_all
  have hpsi : logPotential d lam z =
      ∑ j : Fin d, -Complex.log (1 - starRingEnd ℂ (lam j) * z) :=
    hsum_all.tsum_eq
  rw [hpsi, Finset.sum_neg_distrib, neg_neg, Complex.exp_sum]
  dsimp [conjOuterPoly, outerPoly]
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  have hne : 1 - starRingEnd ℂ (lam j) * z ≠ 0 := by
    intro h0
    have h1 : starRingEnd ℂ (lam j) * z = 1 := (sub_eq_zero.mp h0).symm
    have hn : ‖starRingEnd ℂ (lam j) * z‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, RingHomIsometric.norm_map] at hn
    have hlt : ‖lam j‖ * ‖z‖ < 1 :=
      (mul_le_mul_of_nonneg_right (hle1 j) (norm_nonneg z)).trans_lt (by rwa [one_mul])
    linarith
  exact (Complex.exp_log hne).symm

/-! ## Polar-angle vanishing lemma for stationary perturbations -/

/-- If `2 * Re(w^k * B) + C * ‖w‖^{k+1} ≥ 0` for all `0 < ‖w‖ < δ` (`1 ≤ k`), then `B = 0`. -/
lemma eq_zero_of_re_mul_pow_add_pow_nonneg {k : ℕ} (hk : 1 ≤ k) {B : ℂ} {C δ : ℝ} (hδ : 0 < δ)
    (hineq : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < δ → 0 ≤ 2 * (w ^ k * B).re + C * ‖w‖ ^ (k + 1)) :
    B = 0 := by
  by_contra hB
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB
  let θ : ℝ := (-Complex.arg B + Real.pi) / (k : ℝ)
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have huk_B : u ^ k * B = -((‖B‖ : ℝ) : ℂ) := by
    have hk_ne_c : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have huk : u ^ k = -Complex.exp (-((Complex.arg B : ℂ) * Complex.I)) := by
      dsimp [u]
      rw [← Complex.exp_nat_mul]
      have hexp_arg : ((k : ℂ) * ((θ : ℂ) * Complex.I)) =
          -((Complex.arg B : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
        dsimp [θ]
        push_cast
        field_simp [hk_ne_c]
      rw [hexp_arg, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [huk]
    have hB_polar := (Complex.norm_mul_exp_arg_mul_I B).symm
    conv_lhs => enter [2]; rw [hB_polar]
    have hcancel : Complex.exp (-((Complex.arg B : ℂ) * Complex.I)) *
        Complex.exp ((Complex.arg B : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc
      -Complex.exp (-((Complex.arg B : ℂ) * Complex.I)) *
          ((‖B‖ : ℂ) * Complex.exp ((Complex.arg B : ℂ) * Complex.I))
        = -((‖B‖ : ℂ) * (Complex.exp (-((Complex.arg B : ℂ) * Complex.I)) *
            Complex.exp ((Complex.arg B : ℂ) * Complex.I))) := by ring
      _ = -((‖B‖ : ℂ) * 1) := by rw [hcancel]
      _ = -((‖B‖ : ℝ) : ℂ) := by ring
  let C_pos : ℝ := max C 0 + 1
  have hC_pos : 0 < C_pos := by positivity
  let t : ℝ := min (δ / 2) (‖B‖ / C_pos)
  have ht_pos : 0 < t := lt_min (by positivity) (div_pos hB_pos hC_pos)
  have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have ht_le_B : t ≤ ‖B‖ / C_pos := min_le_right _ _
  let w : ℂ := (t : ℂ) * u
  have hw_norm : ‖w‖ = t := by
    dsimp [w]
    rw [norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
  have hwk_re : (w ^ k * B).re = -(t ^ k * ‖B‖) := by
    dsimp [w]
    rw [mul_pow, mul_assoc, huk_B, ← Complex.ofReal_pow]
    have : ((t ^ k : ℝ) : ℂ) * (-((‖B‖ : ℝ) : ℂ)) = -(((t ^ k * ‖B‖ : ℝ) : ℂ)) := by
      push_cast; ring
    rw [this, Complex.neg_re, Complex.ofReal_re]
  have hval := hineq w (by linarith) (by linarith)
  rw [hwk_re, hw_norm] at hval
  have hC_le : C * t ^ (k + 1) ≤ C_pos * t ^ (k + 1) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    dsimp [C_pos]
    linarith [le_max_left C 0]
  have hCt_le : C_pos * t ≤ ‖B‖ := (le_div_iff₀' hC_pos).mp ht_le_B
  have hStrict : 2 * -(t ^ k * ‖B‖) + C * t ^ (k + 1) < 0 := by
    have hpow_pos : 0 < t ^ k := pow_pos ht_pos k
    calc
      2 * -(t ^ k * ‖B‖) + C * t ^ (k + 1)
        ≤ -2 * (t ^ k * ‖B‖) + C_pos * t ^ (k + 1) := by linarith
      _ = t ^ k * (-2 * ‖B‖ + C_pos * t) := by rw [pow_succ]; ring
      _ ≤ t ^ k * (-2 * ‖B‖ + ‖B‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hpow_pos.le
      _ = -(t ^ k * ‖B‖) := by ring
      _ < 0 := by nlinarith
  linarith

/-! ## First-order two-coordinate complex stationarity -/

private noncomputable def pairComplexPerturb {d : ℕ} (lam0 : Fin d → ℂ)
    (j1 j2 : Fin d) (w : ℂ) : Fin d → ℂ :=
  fun j ↦
    if j = j1 then lam0 j1 * Complex.exp w
    else if j = j2 then lam0 j2 * Complex.exp (-w)
    else lam0 j

private lemma pairComplexPerturb_mem_outerDomain {d : ℕ} {ρ : ℝ}
    {lam0 : Fin d → ℂ} (hmem : lam0 ∈ outerDomain d ρ)
    {j1 j2 : Fin d} (hj2_ne : j2 ≠ j1) {w : ℂ}
    (hw1 : ‖lam0 j1‖ * Real.exp ‖w‖ ≤ 1) (hw2 : ‖lam0 j2‖ * Real.exp ‖w‖ ≤ 1) :
    pairComplexPerturb lam0 j1 j2 w ∈ outerDomain d ρ := by
  let lam_w := pairComplexPerturb lam0 j1 j2 w
  refine ⟨fun j ↦ ?_, ?_⟩
  · dsimp [lam_w, pairComplexPerturb]
    split_ifs
    · rw [norm_mul, Complex.norm_exp]
      have hre : w.re ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_re_le_norm w)
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _)).trans hw1
    · rw [norm_mul, Complex.norm_exp, Complex.neg_re]
      have hre : -w.re ≤ ‖w‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm w)
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _)).trans hw2
    · exact hmem.1 j
  · rw [← Finset.mul_prod_erase Finset.univ (fun x ↦ ‖lam_w x‖) (Finset.mem_univ j1)]
    have hj2_er : j2 ∈ Finset.univ.erase j1 := Finset.mem_erase.mpr ⟨hj2_ne, Finset.mem_univ j2⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase j1) (fun x ↦ ‖lam_w x‖) hj2_er]
    have h1 : ‖lam_w j1‖ = ‖lam0 j1‖ * Real.exp w.re := by
      have : lam_w j1 = lam0 j1 * Complex.exp w := by simp [lam_w, pairComplexPerturb]
      rw [this, norm_mul, Complex.norm_exp]
    have h2 : ‖lam_w j2‖ = ‖lam0 j2‖ * Real.exp (-w.re) := by
      have : lam_w j2 = lam0 j2 * Complex.exp (-w) := by simp [lam_w, pairComplexPerturb, hj2_ne]
      rw [this, norm_mul, Complex.norm_exp, Complex.neg_re]
    have hrest : ∏ x ∈ (Finset.univ.erase j1).erase j2, ‖lam_w x‖ =
        ∏ x ∈ (Finset.univ.erase j1).erase j2, ‖lam0 x‖ := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hx2 : x ≠ j2 := (Finset.mem_erase.mp hx).1
      have hx1 : x ≠ j1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [lam_w, pairComplexPerturb, hx1, hx2]
    rw [h1, h2, hrest]
    have horig : ‖lam0 j1‖ * (‖lam0 j2‖ * ∏ x ∈ (Finset.univ.erase j1).erase j2, ‖lam0 x‖) = ρ := by
      rw [Finset.mul_prod_erase (Finset.univ.erase j1) (fun x ↦ ‖lam0 x‖) hj2_er,
        Finset.mul_prod_erase Finset.univ (fun x ↦ ‖lam0 x‖) (Finset.mem_univ j1)]
      exact hmem.2
    calc
      ‖lam0 j1‖ * Real.exp w.re *
          (‖lam0 j2‖ * Real.exp (-w.re) * ∏ x ∈ (Finset.univ.erase j1).erase j2, ‖lam0 x‖)
        = (Real.exp w.re * Real.exp (-w.re)) *
            (‖lam0 j1‖ * (‖lam0 j2‖ * ∏ x ∈ (Finset.univ.erase j1).erase j2, ‖lam0 x‖)) := by ring
      _ = 1 * ρ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, horig]
      _ = ρ := one_mul ρ

private lemma powerSum_pairComplexPerturb {d : ℕ} (lam0 : Fin d → ℂ)
    {j1 j2 : Fin d} (hj2_ne : j2 ≠ j1) (w : ℂ) (n : ℕ) :
    powerSum d (pairComplexPerturb lam0 j1 j2 w) (n + 1) =
      powerSum d lam0 (n + 1) +
        ((lam0 j1) ^ (n + 1) * (Complex.exp ((n + 1 : ℂ) * w) - 1) +
          (lam0 j2) ^ (n + 1) * (Complex.exp (-((n + 1 : ℂ) * w)) - 1)) := by
  let lam_w := pairComplexPerturb lam0 j1 j2 w
  dsimp [powerSum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j1)]
  have hj2_er : j2 ∈ Finset.univ.erase j1 := Finset.mem_erase.mpr ⟨hj2_ne, Finset.mem_univ j2⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase j1) _ hj2_er]
  conv_rhs =>
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j1)]
    rw [← Finset.add_sum_erase (Finset.univ.erase j1) _ hj2_er]
  have hrest : ∑ x ∈ (Finset.univ.erase j1).erase j2, (lam_w x) ^ (n + 1) =
      ∑ x ∈ (Finset.univ.erase j1).erase j2, (lam0 x) ^ (n + 1) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx2 : x ≠ j2 := (Finset.mem_erase.mp hx).1
    have hx1 : x ≠ j1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [lam_w, pairComplexPerturb, hx1, hx2]
  have h1p : (lam_w j1) ^ (n + 1) = (lam0 j1) ^ (n + 1) * Complex.exp ((n + 1 : ℂ) * w) := by
    have : lam_w j1 = lam0 j1 * Complex.exp w := by simp [lam_w, pairComplexPerturb]
    rw [this, mul_pow, ← Complex.exp_nat_mul]
    push_cast; rfl
  have h2p : (lam_w j2) ^ (n + 1) = (lam0 j2) ^ (n + 1) * Complex.exp (-((n + 1 : ℂ) * w)) := by
    have : lam_w j2 = lam0 j2 * Complex.exp (-w) := by simp [lam_w, pairComplexPerturb, hj2_ne]
    rw [this, mul_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  rw [hrest, h1p, h2p]
  ring

private lemma pairComplexPerturb_term_diff_le {d : ℕ} {S z1 z2 w : ℂ} {r1 : ℝ}
    (hS : ‖S‖ ≤ (d : ℝ)) (hr1_pos : 0 < r1) (hr1_lt1 : r1 < 1)
    (hz1 : ‖z1‖ * Real.exp ‖w‖ ≤ r1) (hz2 : ‖z2‖ * Real.exp ‖w‖ ≤ r1) (n : ℕ) :
    let δ := z1 ^ (n + 1) * (Complex.exp ((n + 1 : ℂ) * w) - 1) +
        z2 ^ (n + 1) * (Complex.exp (-((n + 1 : ℂ) * w)) - 1)
    ‖S + δ‖ ^ 2 / ((n + 1 : ℝ) ^ 2) - ‖S‖ ^ 2 / ((n + 1 : ℝ) ^ 2) ≤
      2 * (w * ((starRingEnd ℂ S / (n + 1 : ℂ)) * z1 ^ (n + 1) -
        (starRingEnd ℂ S / (n + 1 : ℂ)) * z2 ^ (n + 1))).re +
        (2 * (d : ℝ) + 4) * ‖w‖ ^ 2 * r1 ^ (n + 1) := by
  intro δ
  rw [complex_norm_add_sq]
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hn_norm : ‖((n + 1 : ℂ) * w)‖ = (n + 1 : ℝ) * ‖w‖ := by
    rw [norm_mul, ← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]
    push_cast; rfl
  have hexp_pow1 : ‖z1‖ ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ‖w‖) ≤ r1 ^ (n + 1) := by
    have hrw : Real.exp ((n + 1 : ℝ) * ‖w‖) = (Real.exp ‖w‖) ^ (n + 1) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; rfl
    rw [hrw, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hz1 (n + 1)
  have hexp_pow2 : ‖z2‖ ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ‖w‖) ≤ r1 ^ (n + 1) := by
    have hrw : Real.exp ((n + 1 : ℝ) * ‖w‖) = (Real.exp ‖w‖) ^ (n + 1) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; rfl
    rw [hrw, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hz2 (n + 1)
  have hδ_norm : ‖δ‖ ≤ 2 * (n + 1 : ℝ) * ‖w‖ * r1 ^ (n + 1) := by
    dsimp [δ]
    have hb1 : ‖z1 ^ (n + 1) * (Complex.exp ((n + 1 : ℂ) * w) - 1)‖ ≤
        (n + 1 : ℝ) * ‖w‖ * r1 ^ (n + 1) := by
      rw [norm_mul, norm_pow]
      have h1 := norm_exp_sub_one_le ((n + 1 : ℂ) * w)
      rw [hn_norm] at h1
      calc
        ‖z1‖ ^ (n + 1) * ‖Complex.exp ((n + 1 : ℂ) * w) - 1‖
          ≤ ‖z1‖ ^ (n + 1) * (((n + 1 : ℝ) * ‖w‖) * Real.exp ((n + 1 : ℝ) * ‖w‖)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (n + 1 : ℝ) * ‖w‖ * (‖z1‖ ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ‖w‖)) := by ring
        _ ≤ (n + 1 : ℝ) * ‖w‖ * r1 ^ (n + 1) :=
            mul_le_mul_of_nonneg_left hexp_pow1 (by positivity)
    have hb2 : ‖z2 ^ (n + 1) * (Complex.exp (-((n + 1 : ℂ) * w)) - 1)‖ ≤
        (n + 1 : ℝ) * ‖w‖ * r1 ^ (n + 1) := by
      rw [norm_mul, norm_pow]
      have h1 := norm_exp_sub_one_le (-((n + 1 : ℂ) * w))
      rw [norm_neg, hn_norm] at h1
      calc
        ‖z2‖ ^ (n + 1) * ‖Complex.exp (-((n + 1 : ℂ) * w)) - 1‖
          ≤ ‖z2‖ ^ (n + 1) * (((n + 1 : ℝ) * ‖w‖) * Real.exp ((n + 1 : ℝ) * ‖w‖)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (n + 1 : ℝ) * ‖w‖ * (‖z2‖ ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ‖w‖)) := by ring
        _ ≤ (n + 1 : ℝ) * ‖w‖ * r1 ^ (n + 1) :=
            mul_le_mul_of_nonneg_left hexp_pow2 (by positivity)
    calc
      ‖z1 ^ (n + 1) * (Complex.exp ((n + 1 : ℂ) * w) - 1) +
          z2 ^ (n + 1) * (Complex.exp (-((n + 1 : ℂ) * w)) - 1)‖
        ≤ ‖z1 ^ (n + 1) * (Complex.exp ((n + 1 : ℂ) * w) - 1)‖ +
            ‖z2 ^ (n + 1) * (Complex.exp (-((n + 1 : ℂ) * w)) - 1)‖ := norm_add_le _ _
      _ ≤ 2 * (n + 1 : ℝ) * ‖w‖ * r1 ^ (n + 1) := by linarith
  have hδ_sq : ‖δ‖ ^ 2 / ((n + 1 : ℝ) ^ 2) ≤ 4 * ‖w‖ ^ 2 * r1 ^ (n + 1) := by
    have hsq : ‖δ‖ ^ 2 ≤ (2 * (n + 1 : ℝ) * ‖w‖ * r1 ^ (n + 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hδ_norm 2
    have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) ^ 2)
    have hr1_pow_le : (r1 ^ (n + 1)) ^ 2 ≤ r1 ^ (n + 1) := by
      have hr1_1 : r1 ^ (n + 1) ≤ 1 := pow_le_one₀ hr1_pos.le hr1_lt1.le
      nlinarith [pow_nonneg hr1_pos.le (n + 1)]
    have hne : (n + 1 : ℝ) ≠ 0 := hn_pos.ne'
    calc
      ‖δ‖ ^ 2 / ((n + 1 : ℝ) ^ 2)
        ≤ (2 * (n + 1 : ℝ) * ‖w‖ * r1 ^ (n + 1)) ^ 2 / ((n + 1 : ℝ) ^ 2) := hdiv
      _ = 4 * ‖w‖ ^ 2 * (r1 ^ (n + 1)) ^ 2 := by field_simp [hne]; ring
      _ ≤ 4 * ‖w‖ ^ 2 * r1 ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hr1_pow_le (by positivity)
  let lin : ℂ := ((n + 1 : ℂ) * w) * (z1 ^ (n + 1) - z2 ^ (n + 1))
  have hrem_norm : ‖δ - lin‖ ≤ (n + 1 : ℝ) ^ 2 * ‖w‖ ^ 2 * r1 ^ (n + 1) := by
    have hsplit : δ - lin =
        z1 ^ (n + 1) * (Complex.exp ((n + 1 : ℂ) * w) - 1 - ((n + 1 : ℂ) * w)) +
          z2 ^ (n + 1) * (Complex.exp (-((n + 1 : ℂ) * w)) - 1 - (-((n + 1 : ℂ) * w))) := by
      dsimp [δ, lin]; ring
    rw [hsplit]
    have hr1_b : ‖z1 ^ (n + 1) * (Complex.exp ((n + 1 : ℂ) * w) - 1 - ((n + 1 : ℂ) * w))‖ ≤
        ((n + 1 : ℝ) ^ 2 * ‖w‖ ^ 2 / 2) * r1 ^ (n + 1) := by
      rw [norm_mul, norm_pow]
      have h2 := norm_exp_sub_one_sub_le ((n + 1 : ℂ) * w)
      rw [hn_norm] at h2
      calc
        ‖z1‖ ^ (n + 1) * ‖Complex.exp ((n + 1 : ℂ) * w) - 1 - ((n + 1 : ℂ) * w)‖
          ≤ ‖z1‖ ^ (n + 1) * ((((n + 1 : ℝ) * ‖w‖) ^ 2 / 2) * Real.exp ((n + 1 : ℝ) * ‖w‖)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((n + 1 : ℝ) ^ 2 * ‖w‖ ^ 2 / 2) *
            (‖z1‖ ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ‖w‖)) := by ring
        _ ≤ ((n + 1 : ℝ) ^ 2 * ‖w‖ ^ 2 / 2) * r1 ^ (n + 1) :=
            mul_le_mul_of_nonneg_left hexp_pow1 (by positivity)
    have hr2_b : ‖z2 ^ (n + 1) * (Complex.exp (-((n + 1 : ℂ) * w)) - 1 - (-((n + 1 : ℂ) * w)))‖ ≤
        ((n + 1 : ℝ) ^ 2 * ‖w‖ ^ 2 / 2) * r1 ^ (n + 1) := by
      rw [norm_mul, norm_pow]
      have h2 := norm_exp_sub_one_sub_le (-((n + 1 : ℂ) * w))
      rw [norm_neg, hn_norm] at h2
      calc
        ‖z2‖ ^ (n + 1) * ‖Complex.exp (-((n + 1 : ℂ) * w)) - 1 - (-((n + 1 : ℂ) * w))‖
          ≤ ‖z2‖ ^ (n + 1) * ((((n + 1 : ℝ) * ‖w‖) ^ 2 / 2) * Real.exp ((n + 1 : ℝ) * ‖w‖)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((n + 1 : ℝ) ^ 2 * ‖w‖ ^ 2 / 2) *
            (‖z2‖ ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ‖w‖)) := by ring
        _ ≤ ((n + 1 : ℝ) ^ 2 * ‖w‖ ^ 2 / 2) * r1 ^ (n + 1) :=
            mul_le_mul_of_nonneg_left hexp_pow2 (by positivity)
    calc
      ‖z1 ^ (n + 1) * (Complex.exp ((n + 1 : ℂ) * w) - 1 - ((n + 1 : ℂ) * w)) +
          z2 ^ (n + 1) * (Complex.exp (-((n + 1 : ℂ) * w)) - 1 - (-((n + 1 : ℂ) * w)))‖
        ≤ ‖z1 ^ (n + 1) * (Complex.exp ((n + 1 : ℂ) * w) - 1 - ((n + 1 : ℂ) * w))‖ +
            ‖z2 ^ (n + 1) * (Complex.exp (-((n + 1 : ℂ) * w)) - 1 - (-((n + 1 : ℂ) * w)))‖ :=
          norm_add_le _ _
      _ ≤ (n + 1 : ℝ) ^ 2 * ‖w‖ ^ 2 * r1 ^ (n + 1) := by linarith
  have hcross_le : 2 * (starRingEnd ℂ S * δ).re / ((n + 1 : ℝ) ^ 2) ≤
      2 * (w * ((starRingEnd ℂ S / (n + 1 : ℂ)) * z1 ^ (n + 1) -
        (starRingEnd ℂ S / (n + 1 : ℂ)) * z2 ^ (n + 1))).re +
        2 * (d : ℝ) * ‖w‖ ^ 2 * r1 ^ (n + 1) := by
    have hlin_id : (starRingEnd ℂ S * lin).re / ((n + 1 : ℝ) ^ 2) =
        (w * ((starRingEnd ℂ S / (n + 1 : ℂ)) * z1 ^ (n + 1) -
          (starRingEnd ℂ S / (n + 1 : ℂ)) * z2 ^ (n + 1))).re := by
      have hne_c : (n + 1 : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.succ_ne_zero n)
      have hc_eq : ((starRingEnd ℂ S * lin) / (((n + 1 : ℝ) ^ 2 : ℝ) : ℂ)) =
          w * ((starRingEnd ℂ S / (n + 1 : ℂ)) * z1 ^ (n + 1) -
            (starRingEnd ℂ S / (n + 1 : ℂ)) * z2 ^ (n + 1)) := by
        dsimp [lin]
        push_cast
        field_simp [hne_c]
      rw [← hc_eq, div_eq_mul_inv ((starRingEnd ℂ S * lin)),
        ← Complex.ofReal_inv, mul_comm _ (((((n + 1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)),
        Complex.re_ofReal_mul]
      ring
    have hrem_re : 2 * (starRingEnd ℂ S * (δ - lin)).re / ((n + 1 : ℝ) ^ 2) ≤
        2 * (d : ℝ) * ‖w‖ ^ 2 * r1 ^ (n + 1) := by
      have hre_b : (starRingEnd ℂ S * (δ - lin)).re ≤
          (d : ℝ) * ((n + 1 : ℝ) ^ 2 * ‖w‖ ^ 2 * r1 ^ (n + 1)) := by
        refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
        rw [norm_mul, RingHomIsometric.norm_map]
        exact mul_le_mul hS hrem_norm (norm_nonneg _) (by positivity)
      have hdiv := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hre_b zero_le_two) (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) ^ 2)
      have hne : (n + 1 : ℝ) ≠ 0 := hn_pos.ne'
      calc
        2 * (starRingEnd ℂ S * (δ - lin)).re / ((n + 1 : ℝ) ^ 2)
          ≤ 2 * ((d : ℝ) * ((n + 1 : ℝ) ^ 2 * ‖w‖ ^ 2 * r1 ^ (n + 1))) / ((n + 1 : ℝ) ^ 2) := hdiv
        _ = 2 * (d : ℝ) * ‖w‖ ^ 2 * r1 ^ (n + 1) := by field_simp [hne]
    have hadd : (starRingEnd ℂ S * δ).re =
        (starRingEnd ℂ S * lin).re + (starRingEnd ℂ S * (δ - lin)).re := by
      rw [← Complex.add_re, ← mul_add, add_sub_cancel]
    have hsplit_div : 2 * (starRingEnd ℂ S * δ).re / ((n + 1 : ℝ) ^ 2) =
        2 * ((starRingEnd ℂ S * lin).re / ((n + 1 : ℝ) ^ 2)) +
          2 * (starRingEnd ℂ S * (δ - lin)).re / ((n + 1 : ℝ) ^ 2) := by
      rw [hadd]; ring
    rw [hsplit_div, hlin_id]
    linarith
  calc
    (‖S‖ ^ 2 + 2 * (starRingEnd ℂ S * δ).re + ‖δ‖ ^ 2) / ((n + 1 : ℝ) ^ 2) -
        ‖S‖ ^ 2 / ((n + 1 : ℝ) ^ 2)
      = 2 * (starRingEnd ℂ S * δ).re / ((n + 1 : ℝ) ^ 2) +
          ‖δ‖ ^ 2 / ((n + 1 : ℝ) ^ 2) := by ring
    _ ≤ 2 * (w * ((starRingEnd ℂ S / (n + 1 : ℂ)) * z1 ^ (n + 1) -
          (starRingEnd ℂ S / (n + 1 : ℂ)) * z2 ^ (n + 1))).re +
          (2 * (d : ℝ) + 4) * ‖w‖ ^ 2 * r1 ^ (n + 1) := by linarith

/-- **First-order stationarity**: at any minimizer `lam0` of `outerPowerSumEnergy d` on
`outerDomain d ρ` (`0 < ρ < 1`), the logarithmic potential `logPotential d lam0` takes the exact
same complex value at every coordinate `lam0 j`. -/
lemma logPotential_eq_of_isMinOn_outerDomain {d : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {lam0 : Fin d → ℂ} (hmem : lam0 ∈ outerDomain d ρ)
    (hmin : ∀ lam ∈ outerDomain d ρ, outerPowerSumEnergy d lam0 ≤ outerPowerSumEnergy d lam)
    (j1 j2 : Fin d) :
    logPotential d lam0 (lam0 j1) = logPotential d lam0 (lam0 j2) := by
  by_cases hjeq : j2 = j1
  · subst hjeq; rfl
  have hlt1 : ∀ j : Fin d, ‖lam0 j‖ < 1 := norm_lt_one_of_isMinOn_outerDomain hρ0 hρ1 hmem hmin
  have hpos : ∀ j : Fin d, 0 < ‖lam0 j‖ := fun j ↦ by
    by_contra hle0
    have h0 : ‖lam0 j‖ = 0 := le_antisymm (le_of_not_gt hle0) (norm_nonneg _)
    have hp0 : (∏ i : Fin d, ‖lam0 i‖) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
    linarith [hmem.2]
  let r0 : ℝ := max ‖lam0 j1‖ ‖lam0 j2‖
  have hr0_pos : 0 < r0 := lt_max_of_lt_left (hpos j1)
  have hr0_lt1 : r0 < 1 := max_lt (hlt1 j1) (hlt1 j2)
  let δ : ℝ := (-Real.log r0) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith [Real.log_neg hr0_pos hr0_lt1]
  let r1 : ℝ := r0 * Real.exp δ
  have hr1_eq : r1 = Real.sqrt r0 := by
    dsimp [r1, δ]
    have hr0_exp : r0 = Real.exp (Real.log r0) := (Real.exp_log hr0_pos).symm
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr0_pos]
    calc
      r0 * Real.exp (-Real.log r0 / 2)
        = Real.exp (Real.log r0) * Real.exp (-Real.log r0 / 2) := by rw [← hr0_exp]
      _ = Real.exp (Real.log r0 + (-Real.log r0 / 2)) := (Real.exp_add _ _).symm
      _ = Real.exp (Real.log r0 * (1 / 2)) := by congr 1; ring
  have hr1_pos : 0 < r1 := by rw [hr1_eq]; exact Real.sqrt_pos.mpr hr0_pos
  have hr1_lt1 : r1 < 1 := by
    rw [hr1_eq]
    calc
      Real.sqrt r0 < Real.sqrt 1 := Real.sqrt_lt_sqrt hr0_pos.le hr0_lt1
      _ = 1 := Real.sqrt_one
  let C : ℝ := (2 * (d : ℝ) + 4) * (r1 / (1 - r1))
  refine sub_eq_zero.mp (eq_zero_of_re_mul_pow_add_pow_nonneg (le_refl 1) (C := C) hδ_pos ?_)
  intro w _ hw_lt
  rw [pow_one]
  have hw1 : ‖lam0 j1‖ * Real.exp ‖w‖ ≤ r1 := by
    dsimp [r1]
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hw_lt.le) (by positivity) hr0_pos.le
  have hw2 : ‖lam0 j2‖ * Real.exp ‖w‖ ≤ r1 := by
    dsimp [r1]
    exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr hw_lt.le) (by positivity) hr0_pos.le
  let lam_w := pairComplexPerturb lam0 j1 j2 w
  have hmem_w : lam_w ∈ outerDomain d ρ :=
    pairComplexPerturb_mem_outerDomain hmem hjeq (hw1.trans hr1_lt1.le) (hw2.trans hr1_lt1.le)
  have h0_le : 0 ≤ outerPowerSumEnergy d lam_w - outerPowerSumEnergy d lam0 :=
    sub_nonneg.mpr (hmin lam_w hmem_w)
  have hsum_w := summable_outerPowerSumEnergy_term d lam_w hmem_w.1
  have hsum_0 := summable_outerPowerSumEnergy_term d lam0 hmem.1
  have hpsi1 := summable_logPotential_term hmem.1 (hlt1 j1)
  have hpsi2 := summable_logPotential_term hmem.1 (hlt1 j2)
  have hlin_c : Summable (fun n : ℕ ↦
      w * ((starRingEnd ℂ (powerSum d lam0 (n + 1)) / (n + 1 : ℂ)) * (lam0 j1) ^ (n + 1) -
        (starRingEnd ℂ (powerSum d lam0 (n + 1)) / (n + 1 : ℂ)) * (lam0 j2) ^ (n + 1))) :=
    (hpsi1.sub hpsi2).mul_left w
  have hlin_re : Summable (fun n : ℕ ↦
      2 * (w * ((starRingEnd ℂ (powerSum d lam0 (n + 1)) / (n + 1 : ℂ)) * (lam0 j1) ^ (n + 1) -
        (starRingEnd ℂ (powerSum d lam0 (n + 1)) / (n + 1 : ℂ)) * (lam0 j2) ^ (n + 1))).re) :=
    (Complex.reCLM.summable hlin_c).mul_left 2
  have hrem_sum : Summable (fun n : ℕ ↦ (2 * (d : ℝ) + 4) * ‖w‖ ^ 2 * r1 ^ (n + 1)) := by
    have : (fun n : ℕ ↦ (2 * (d : ℝ) + 4) * ‖w‖ ^ 2 * r1 ^ (n + 1)) =
        fun n : ℕ ↦ ((2 * (d : ℝ) + 4) * ‖w‖ ^ 2 * r1) * r1 ^ n := by
      ext n; rw [pow_succ']; ring
    rw [this]
    exact (summable_geometric_of_lt_one hr1_pos.le hr1_lt1).mul_left _
  have hterm : ∀ n : ℕ,
      ‖powerSum d lam_w (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2) -
        ‖powerSum d lam0 (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2) ≤
      2 * (w * ((starRingEnd ℂ (powerSum d lam0 (n + 1)) / (n + 1 : ℂ)) * (lam0 j1) ^ (n + 1) -
        (starRingEnd ℂ (powerSum d lam0 (n + 1)) / (n + 1 : ℂ)) * (lam0 j2) ^ (n + 1))).re +
        (2 * (d : ℝ) + 4) * ‖w‖ ^ 2 * r1 ^ (n + 1) := by
    intro n
    rw [powerSum_pairComplexPerturb lam0 hjeq w n]
    exact pairComplexPerturb_term_diff_le (norm_powerSum_le_of_le_one hmem.1 (n + 1))
      hr1_pos hr1_lt1 hw1 hw2 n
  have htsum_le := (hsum_w.sub hsum_0).tsum_le_tsum hterm (hlin_re.add hrem_sum)
  rw [hsum_w.tsum_sub hsum_0, hlin_re.tsum_add hrem_sum] at htsum_le
  change outerPowerSumEnergy d lam_w - outerPowerSumEnergy d lam0 ≤ _ at htsum_le
  have hlin_tsum : (∑' n : ℕ,
      2 * (w * ((starRingEnd ℂ (powerSum d lam0 (n + 1)) / (n + 1 : ℂ)) * (lam0 j1) ^ (n + 1) -
        (starRingEnd ℂ (powerSum d lam0 (n + 1)) / (n + 1 : ℂ)) * (lam0 j2) ^ (n + 1))).re) =
      2 * (w * (logPotential d lam0 (lam0 j1) - logPotential d lam0 (lam0 j2))).re := by
    rw [tsum_mul_left, ← Complex.re_tsum hlin_c, tsum_mul_left, hpsi1.tsum_sub hpsi2]
    rfl
  have hrem_tsum : (∑' n : ℕ, (2 * (d : ℝ) + 4) * ‖w‖ ^ 2 * r1 ^ (n + 1)) = C * ‖w‖ ^ (1 + 1) := by
    have : (fun n : ℕ ↦ (2 * (d : ℝ) + 4) * ‖w‖ ^ 2 * r1 ^ (n + 1)) =
        fun n : ℕ ↦ ((2 * (d : ℝ) + 4) * ‖w‖ ^ 2 * r1) * r1 ^ n := by
      ext n; rw [pow_succ']; ring
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one hr1_pos.le hr1_lt1]
    dsimp [C]; ring
  rw [hlin_tsum, hrem_tsum] at htsum_le
  linarith

/-! ## Roots of unity and higher-order cyclotomic stationarity -/

/-- The canonical `k`-th root of unity `exp (2πi / k)`. -/
noncomputable def primRoot (k : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ))

lemma norm_primRoot (k : ℕ) : ‖primRoot k‖ = 1 := by
  have hrw : 2 * (Real.pi : ℂ) * Complex.I / (k : ℂ) =
      (((2 * Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [primRoot, hrw]
  exact Complex.norm_exp_ofReal_mul_I _

lemma primRoot_pow_self {k : ℕ} (hk : 1 ≤ k) : (primRoot k) ^ k = 1 := by
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [primRoot, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨1, ?_⟩
  push_cast
  field_simp [hk_ne]

lemma primRoot_pow_ne_one {k s : ℕ} (hs1 : 1 ≤ s) (hsk : s < k) :
    (primRoot k) ^ s ≠ 1 := by
  intro h1
  rw [primRoot, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hmul : (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      (((m * (k : ℤ) : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have h2 := congr_arg (fun z : ℂ ↦ z * (k : ℂ)) hm
    have hlhs : (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ)) * (k : ℂ) =
        (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      field_simp [hk_ne]
    rw [hlhs] at h2
    rw [h2]
    push_cast; ring
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  have hcast : (((s : ℤ) : ℂ)) = (((m * (k : ℤ) : ℤ) : ℂ)) := by
    simpa using mul_right_cancel₀ h2pi_ne hmul
  have hint : (s : ℤ) = m * (k : ℤ) := Int.cast_injective hcast
  have hs_pos : (0 : ℤ) < (s : ℤ) := by omega
  have hs_lt : (s : ℤ) < (k : ℤ) := by omega
  rcases le_or_gt m 0 with hm0 | hm1
  · have hnonpos : m * (k : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm0 (by omega)
    omega
  · have hm_ge1 : (1 : ℤ) ≤ m := by omega
    have hge_k : (k : ℤ) ≤ m * (k : ℤ) := by nlinarith
    omega

lemma sum_fin_primRoot_pow {k : ℕ} (hk : 2 ≤ k) {s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    (∑ a : Fin k, ((primRoot k) ^ (a : ℕ)) ^ s) = if s = k then (k : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ ((primRoot k) ^ a) ^ s)]
  rcases eq_or_lt_of_le hsk with rfl | hlt
  · simp only [ ↓reduceIte]
    calc
      ∑ a ∈ Finset.range s, ((primRoot s) ^ a) ^ s
        = ∑ _a ∈ Finset.range s, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [pow_right_comm, primRoot_pow_self (by omega), one_pow]
      _ = (s : ℂ) := by simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne]
    set ξ : ℂ := (primRoot k) ^ s
    have hrew : (∑ a ∈ Finset.range k, ((primRoot k) ^ a) ^ s) =
        ∑ a ∈ Finset.range k, ξ ^ a :=
      Finset.sum_congr rfl fun a _ ↦ pow_right_comm (primRoot k) a s
    rw [hrew]
    have hgeom : ∀ m : ℕ, (1 - ξ) * (∑ a ∈ Finset.range m, ξ ^ a) = 1 - ξ ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          ring
    have hm := hgeom k
    have hξk : ξ ^ k = 1 := by
      dsimp [ξ]; rw [pow_right_comm, primRoot_pow_self (by omega), one_pow]
    rw [hξk, sub_self] at hm
    have hne0 : 1 - ξ ≠ 0 := sub_ne_zero.mpr (primRoot_pow_ne_one hs1 hlt).symm
    exact (mul_eq_zero.mp hm).resolve_left hne0

private noncomputable def cycloFactor {k d : ℕ} (e : Fin k → Fin d) (w : ℂ) (j : Fin d) : ℂ :=
  ∏ a : Fin k, if e a = j then Complex.exp (w * (primRoot k) ^ (a : ℕ)) else 1

private noncomputable def cycloPerturb {k d : ℕ} (lam0 : Fin d → ℂ)
    (e : Fin k → Fin d) (w : ℂ) (j : Fin d) : ℂ :=
  lam0 j * cycloFactor e w j

private lemma cycloPerturb_mem_outerDomain {k d : ℕ} (hk : 2 ≤ k) {ρ : ℝ}
    {lam0 : Fin d → ℂ} (hmem : lam0 ∈ outerDomain d ρ)
    {e : Fin k → Fin d} (he : Function.Injective e)
    {μ : ℂ} (hμ : ∀ a : Fin k, lam0 (e a) = μ)
    {w : ℂ} (hw : ‖μ‖ * Real.exp ‖w‖ ≤ 1) :
    cycloPerturb lam0 e w ∈ outerDomain d ρ := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · dsimp [cycloPerturb]
    by_cases hex : ∃ a : Fin k, e a = j
    · obtain ⟨a0, rfl⟩ := hex
      have hfac : cycloFactor e w (e a0) = Complex.exp (w * (primRoot k) ^ (a0 : ℕ)) := by
        dsimp [cycloFactor]
        rw [Finset.prod_eq_single a0]
        · simp
        · intro a _ ha
          have hne : e a ≠ e a0 := fun h ↦ ha (he h); simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ a0) hnot
      rw [hμ a0, hfac, norm_mul, Complex.norm_exp]
      have hre : (w * (primRoot k) ^ (a0 : ℕ)).re ≤ ‖w‖ := by
        refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
        rw [norm_mul, norm_pow, norm_primRoot, one_pow, mul_one]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg μ)).trans hw
    · have hfac : cycloFactor e w j = 1 := by
        dsimp [cycloFactor]
        refine Finset.prod_eq_one fun a _ ↦ ?_
        have hne : e a ≠ j := fun h ↦ hex ⟨a, h⟩; simp [hne]
      rw [hfac, mul_one]
      exact hmem.1 j
  · dsimp [cycloPerturb]
    simp_rw [norm_mul]
    rw [Finset.prod_mul_distrib, hmem.2]
    have hprod1 : (∏ j : Fin d, ‖cycloFactor e w j‖) = 1 := by
      dsimp [cycloFactor]
      simp_rw [norm_prod]
      rw [Finset.prod_comm]
      have hinner : ∀ a : Fin k,
          (∏ j : Fin d, ‖if e a = j then Complex.exp (w * (primRoot k) ^ (a : ℕ)) else (1 : ℂ)‖) =
            Real.exp (w * (primRoot k) ^ (a : ℕ)).re := by
        intro a
        rw [Finset.prod_eq_single (e a)]
        · simp [Complex.norm_exp]
        · intro j _ hj
          simp [hj.symm]
        · intro hnot; exact absurd (Finset.mem_univ (e a)) hnot
      simp_rw [hinner, ← Real.exp_sum]
      have hsum0 : (∑ a : Fin k, (w * (primRoot k) ^ (a : ℕ)).re) = 0 := by
        rw [← Complex.re_sum, ← Finset.mul_sum]
        have h1 : (∑ a : Fin k, (primRoot k) ^ (a : ℕ)) = 0 := by
          have hs := sum_fin_primRoot_pow hk (le_refl 1) (by omega : 1 ≤ k)
          simp only [pow_one, show ¬(1 = k) by omega, ↓reduceIte] at hs
          exact hs
        rw [h1, mul_zero, Complex.zero_re]
      rw [hsum0, Real.exp_zero]
    rw [hprod1, mul_one]

private lemma powerSum_cycloPerturb {k d : ℕ} (lam0 : Fin d → ℂ)
    {e : Fin k → Fin d} (he : Function.Injective e)
    {μ : ℂ} (hμ : ∀ a : Fin k, lam0 (e a) = μ) (w : ℂ) (n : ℕ) :
    powerSum d (cycloPerturb lam0 e w) (n + 1) =
      powerSum d lam0 (n + 1) +
        μ ^ (n + 1) * ∑ a : Fin k,
          (Complex.exp ((n + 1 : ℂ) * w * (primRoot k) ^ (a : ℕ)) - 1) := by
  have hfac_pow : ∀ j : Fin d,
      (cycloFactor e w j) ^ (n + 1) - 1 =
        ∑ a : Fin k,
          if e a = j then (Complex.exp ((n + 1 : ℂ) * w * (primRoot k) ^ (a : ℕ)) - 1) else 0 := by
    intro j
    by_cases hex : ∃ a : Fin k, e a = j
    · obtain ⟨a0, rfl⟩ := hex
      have hfac : cycloFactor e w (e a0) = Complex.exp (w * (primRoot k) ^ (a0 : ℕ)) := by
        dsimp [cycloFactor]
        rw [Finset.prod_eq_single a0]
        · simp
        · intro a _ ha; have hne : e a ≠ e a0 := fun h ↦ ha (he h); simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ a0) hnot
      rw [hfac, ← Complex.exp_nat_mul]
      rw [Finset.sum_eq_single a0]
      · simp only [ ↓reduceIte]
        congr 2; push_cast; ring
      · intro a _ ha; have hne : e a ≠ e a0 := fun h ↦ ha (he h); simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ a0) hnot
    · have hfac : cycloFactor e w j = 1 := by
        dsimp [cycloFactor]
        refine Finset.prod_eq_one fun a _ ↦ ?_; have hne : e a ≠ j := fun h ↦ hex ⟨a, h⟩; simp [hne]
      rw [hfac, one_pow, sub_self, eq_comm]
      refine Finset.sum_eq_zero fun a _ ↦ ?_; have hne : e a ≠ j := fun h ↦ hex ⟨a, h⟩; simp [hne]
  have hdiff : powerSum d (cycloPerturb lam0 e w) (n + 1) - powerSum d lam0 (n + 1) =
      μ ^ (n + 1) * ∑ a : Fin k,
        (Complex.exp ((n + 1 : ℂ) * w * (primRoot k) ^ (a : ℕ)) - 1) := by
    dsimp [powerSum, cycloPerturb]
    rw [← Finset.sum_sub_distrib]
    have hmul : ∀ j : Fin d,
        (lam0 j * cycloFactor e w j) ^ (n + 1) - (lam0 j) ^ (n + 1) =
          ∑ a : Fin k,
            if e a = j then
              (lam0 j) ^ (n + 1) * (Complex.exp ((n + 1 : ℂ) * w * (primRoot k) ^ (a : ℕ)) - 1)
            else 0 := by
      intro j
      rw [mul_pow, ← mul_sub_one, hfac_pow j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hmul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single (e a)]
    · simp [hμ a]
    · intro j _ hj; simp [hj.symm]
    · intro hnot; exact absurd (Finset.mem_univ (e a)) hnot
  rw [← hdiff]
  ring

private lemma cycloSum_sub_lead_norm_le {k : ℕ} (hk : 2 ≤ k) (w : ℂ) (n : ℕ) :
    ‖(∑ a : Fin k, (Complex.exp ((n + 1 : ℂ) * w * (primRoot k) ^ (a : ℕ)) - 1)) -
        ((((n + 1 : ℂ) * w) ^ k / (k.factorial : ℂ)) * (k : ℂ))‖ ≤
      (k : ℝ) * (n + 1 : ℝ) ^ (k + 1) * ‖w‖ ^ (k + 1) * Real.exp ((n + 1 : ℝ) * ‖w‖) := by
  let z : Fin k → ℂ := fun a ↦ (n + 1 : ℂ) * w * (primRoot k) ^ (a : ℕ)
  have hz_norm : ∀ a : Fin k, ‖z a‖ = (n + 1 : ℝ) * ‖w‖ := by
    intro a
    dsimp [z]
    rw [norm_mul, norm_mul, norm_pow, norm_primRoot, one_pow, mul_one,
      ← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]
    push_cast; rfl
  have hpoly : (∑ a : Fin k, ∑ r ∈ Finset.range k, (z a) ^ (r + 1) / ((r + 1).factorial : ℂ)) =
      ((((n + 1 : ℂ) * w) ^ k / (k.factorial : ℂ)) * (k : ℂ)) := by
    rw [Finset.sum_comm]
    have hfactor : ∀ r : ℕ,
        (∑ a : Fin k, (z a) ^ (r + 1) / ((r + 1).factorial : ℂ)) =
          ((((n + 1 : ℂ) * w) ^ (r + 1) / ((r + 1).factorial : ℂ)) *
            ∑ a : Fin k, ((primRoot k) ^ (a : ℕ)) ^ (r + 1)) := by
      intro r
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp [z]
      rw [mul_pow, div_mul_eq_mul_div]
    simp_rw [hfactor]
    rw [Finset.sum_eq_single (k - 1)]
    · have hk1 : k - 1 + 1 = k := by omega
      rw [hk1, sum_fin_primRoot_pow hk (by omega) (le_refl k)]
      simp
    · intro r hr hne
      have hlt : r < k := Finset.mem_range.mp hr
      have hne_k : r + 1 ≠ k := by omega
      rw [sum_fin_primRoot_pow hk (by omega) (by omega)]
      simp [hne_k]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega : k - 1 < k)) hnot
  have hsplit : (∑ a : Fin k, (Complex.exp (z a) - 1)) -
      ((((n + 1 : ℂ) * w) ^ k / (k.factorial : ℂ)) * (k : ℂ)) =
      ∑ a : Fin k, (Complex.exp (z a) - ∑ r ∈ Finset.range (k + 1), (z a) ^ r / (r.factorial : ℂ)) := by
    rw [← hpoly, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_range_succ']
    simp [Nat.factorial]
    ring
  change ‖(∑ a : Fin k, (Complex.exp (z a) - 1)) - _‖ ≤ _
  rw [hsplit]
  calc
    ‖∑ a : Fin k, (Complex.exp (z a) - ∑ r ∈ Finset.range (k + 1), (z a) ^ r / (r.factorial : ℂ))‖
      ≤ ∑ a : Fin k, ‖Complex.exp (z a) - ∑ r ∈ Finset.range (k + 1), (z a) ^ r / (r.factorial : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a : Fin k, ((n + 1 : ℝ) ^ (k + 1) * ‖w‖ ^ (k + 1)) * Real.exp ((n + 1 : ℝ) * ‖w‖) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hrem := norm_exp_sub_sum_range_le (z a) (k + 1)
        rw [hz_norm a, mul_pow] at hrem
        have hfac1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos (k + 1)))
        have hdiv_le : ((n + 1 : ℝ) ^ (k + 1) * ‖w‖ ^ (k + 1)) / ((k + 1).factorial : ℝ) ≤
            (n + 1 : ℝ) ^ (k + 1) * ‖w‖ ^ (k + 1) := by
          calc
            ((n + 1 : ℝ) ^ (k + 1) * ‖w‖ ^ (k + 1)) / ((k + 1).factorial : ℝ)
              ≤ ((n + 1 : ℝ) ^ (k + 1) * ‖w‖ ^ (k + 1)) / 1 :=
                div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac1
            _ = (n + 1 : ℝ) ^ (k + 1) * ‖w‖ ^ (k + 1) := div_one _
        exact hrem.trans (mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le)
    _ = (k : ℝ) * (n + 1 : ℝ) ^ (k + 1) * ‖w‖ ^ (k + 1) * Real.exp ((n + 1 : ℝ) * ‖w‖) := by
        simp; ring

private lemma cycloPerturb_term_diff_le {k d : ℕ} (hk : 2 ≤ k)
    {S μ w : ℂ} {r1 : ℝ} (hS : ‖S‖ ≤ (d : ℝ))
    (hr1_pos : 0 < r1) (hr1_lt1 : r1 < 1)
    (hμ_le : ‖μ‖ ≤ r1) (hμ_exp : ‖μ‖ * Real.exp ‖w‖ ≤ r1) (hw1 : ‖w‖ ≤ 1) (n : ℕ) :
    let δ := μ ^ (n + 1) * ∑ a : Fin k,
        (Complex.exp ((n + 1 : ℂ) * w * (primRoot k) ^ (a : ℕ)) - 1)
    ‖S + δ‖ ^ 2 / ((n + 1 : ℝ) ^ 2) - ‖S‖ ^ 2 / ((n + 1 : ℝ) ^ 2) ≤
      2 * (w ^ k * (((k : ℂ) / (k.factorial : ℂ)) *
        (starRingEnd ℂ S * ((n + 1 : ℂ) ^ (k - 2)) * μ ^ (n + 1)))).re +
        (2 * (d : ℝ) * (k : ℝ) * ((n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)) +
          4 * (k : ℝ) ^ 2 * ((n + 1 : ℝ) ^ (2 * k + 2) * r1 ^ (n + 1))) * ‖w‖ ^ (k + 1) := by
  intro δ
  rw [complex_norm_add_sq]
  let lead : ℂ := μ ^ (n + 1) * ((((n + 1 : ℂ) * w) ^ k / (k.factorial : ℂ)) * (k : ℂ))
  have hexp_pow : ‖μ‖ ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ‖w‖) ≤ r1 ^ (n + 1) := by
    have hrw : Real.exp ((n + 1 : ℝ) * ‖w‖) = (Real.exp ‖w‖) ^ (n + 1) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; rfl
    rw [hrw, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hμ_exp (n + 1)
  have hrem_norm : ‖δ - lead‖ ≤ (k : ℝ) * ((n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)) * ‖w‖ ^ (k + 1) := by
    have hsub : δ - lead = μ ^ (n + 1) *
        ((∑ a : Fin k, (Complex.exp ((n + 1 : ℂ) * w * (primRoot k) ^ (a : ℕ)) - 1)) -
          ((((n + 1 : ℂ) * w) ^ k / (k.factorial : ℂ)) * (k : ℂ))) := by
      dsimp [δ, lead]; ring
    rw [hsub, norm_mul, norm_pow]
    calc
      ‖μ‖ ^ (n + 1) * ‖(∑ a : Fin k, (Complex.exp ((n + 1 : ℂ) * w * (primRoot k) ^ (a : ℕ)) - 1)) -
          ((((n + 1 : ℂ) * w) ^ k / (k.factorial : ℂ)) * (k : ℂ))‖
        ≤ ‖μ‖ ^ (n + 1) * ((k : ℝ) * (n + 1 : ℝ) ^ (k + 1) * ‖w‖ ^ (k + 1) *
            Real.exp ((n + 1 : ℝ) * ‖w‖)) :=
          mul_le_mul_of_nonneg_left (cycloSum_sub_lead_norm_le hk w n) (by positivity)
      _ = (k : ℝ) * (n + 1 : ℝ) ^ (k + 1) * ‖w‖ ^ (k + 1) *
            (‖μ‖ ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ‖w‖)) := by ring
      _ ≤ (k : ℝ) * (n + 1 : ℝ) ^ (k + 1) * ‖w‖ ^ (k + 1) * r1 ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hexp_pow (by positivity)
      _ = (k : ℝ) * ((n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)) * ‖w‖ ^ (k + 1) := by ring
  have hlead_norm : ‖lead‖ ≤ (k : ℝ) * ((n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)) * ‖w‖ ^ k := by
    dsimp [lead]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast]
    have hn_cast : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; rfl
    rw [hn_cast, mul_pow]
    have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos k))
    have hdiv_le : ((n + 1 : ℝ) ^ k * ‖w‖ ^ k) / (k.factorial : ℝ) ≤ (n + 1 : ℝ) ^ k * ‖w‖ ^ k := by
      calc
        ((n + 1 : ℝ) ^ k * ‖w‖ ^ k) / (k.factorial : ℝ)
          ≤ ((n + 1 : ℝ) ^ k * ‖w‖ ^ k) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac1
        _ = (n + 1 : ℝ) ^ k * ‖w‖ ^ k := div_one _
    have hpow_n : (n + 1 : ℝ) ^ k ≤ (n + 1 : ℝ) ^ (k + 1) := by
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      calc
        (n + 1 : ℝ) ^ k = (n + 1 : ℝ) ^ k * 1 := (mul_one _).symm
        _ ≤ (n + 1 : ℝ) ^ k * (n + 1 : ℝ) := mul_le_mul_of_nonneg_left hn1 (by positivity)
        _ = (n + 1 : ℝ) ^ (k + 1) := (pow_succ _ _).symm
    have hμ_pow : ‖μ‖ ^ (n + 1) ≤ r1 ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg μ) hμ_le (n + 1)
    calc
      ‖μ‖ ^ (n + 1) * (((n + 1 : ℝ) ^ k * ‖w‖ ^ k / (k.factorial : ℝ)) * (k : ℝ))
        ≤ ‖μ‖ ^ (n + 1) * (((n + 1 : ℝ) ^ k * ‖w‖ ^ k) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv_le (by positivity)) (by positivity)
      _ = (k : ℝ) * (‖μ‖ ^ (n + 1) * (n + 1 : ℝ) ^ k) * ‖w‖ ^ k := by ring
      _ ≤ (k : ℝ) * (r1 ^ (n + 1) * (n + 1 : ℝ) ^ (k + 1)) * ‖w‖ ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul hμ_pow hpow_n (by positivity) (by positivity)) (by positivity))
            (by positivity)
      _ = (k : ℝ) * ((n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)) * ‖w‖ ^ k := by ring
  have hδ_norm : ‖δ‖ ≤ 2 * (k : ℝ) * ((n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)) * ‖w‖ ^ k := by
    have hwk1 : ‖w‖ ^ (k + 1) ≤ ‖w‖ ^ k :=
      pow_le_pow_of_le_one (norm_nonneg w) hw1 (Nat.le_succ k)
    have hrem_k : ‖δ - lead‖ ≤ (k : ℝ) * ((n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)) * ‖w‖ ^ k :=
      hrem_norm.trans (mul_le_mul_of_nonneg_left hwk1 (by positivity))
    calc
      ‖δ‖ = ‖lead + (δ - lead)‖ := by ring_nf
      _ ≤ ‖lead‖ + ‖δ - lead‖ := norm_add_le _ _
      _ ≤ 2 * (k : ℝ) * ((n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)) * ‖w‖ ^ k := by linarith
  have hδ_sq : ‖δ‖ ^ 2 / ((n + 1 : ℝ) ^ 2) ≤
      4 * (k : ℝ) ^ 2 * ((n + 1 : ℝ) ^ (2 * k + 2) * r1 ^ (n + 1)) * ‖w‖ ^ (k + 1) := by
    have hn_sq1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith
    have hdiv1 : ‖δ‖ ^ 2 / ((n + 1 : ℝ) ^ 2) ≤ ‖δ‖ ^ 2 := by
      calc
        ‖δ‖ ^ 2 / ((n + 1 : ℝ) ^ 2) ≤ ‖δ‖ ^ 2 / 1 :=
          div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hn_sq1
        _ = ‖δ‖ ^ 2 := div_one _
    have hsq : ‖δ‖ ^ 2 ≤ (2 * (k : ℝ) * ((n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)) * ‖w‖ ^ k) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hδ_norm 2
    have hr1_sq : (r1 ^ (n + 1)) ^ 2 ≤ r1 ^ (n + 1) := by
      have : r1 ^ (n + 1) ≤ 1 := pow_le_one₀ hr1_pos.le hr1_lt1.le
      nlinarith [pow_nonneg hr1_pos.le (n + 1)]
    have hw_2k : ‖w‖ ^ (2 * k) ≤ ‖w‖ ^ (k + 1) :=
      pow_le_pow_of_le_one (norm_nonneg w) hw1 (by omega)
    have hpow_rw : ((n + 1 : ℝ) ^ (k + 1)) ^ 2 = (n + 1 : ℝ) ^ (2 * k + 2) := by
      rw [← pow_mul]; congr 1; omega
    have hwk_rw : (‖w‖ ^ k) ^ 2 = ‖w‖ ^ (2 * k) := by
      rw [← pow_mul]; congr 1; omega
    calc
      ‖δ‖ ^ 2 / ((n + 1 : ℝ) ^ 2) ≤ ‖δ‖ ^ 2 := hdiv1
      _ ≤ 4 * (k : ℝ) ^ 2 * ((n + 1 : ℝ) ^ (k + 1)) ^ 2 * (r1 ^ (n + 1)) ^ 2 * (‖w‖ ^ k) ^ 2 := by
          linarith [show (2 * (k : ℝ) * ((n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)) * ‖w‖ ^ k) ^ 2 =
            4 * (k : ℝ) ^ 2 * ((n + 1 : ℝ) ^ (k + 1)) ^ 2 * (r1 ^ (n + 1)) ^ 2 * (‖w‖ ^ k) ^ 2 by ring]
      _ = 4 * (k : ℝ) ^ 2 * (n + 1 : ℝ) ^ (2 * k + 2) * ((r1 ^ (n + 1)) ^ 2 * ‖w‖ ^ (2 * k)) := by
          rw [hpow_rw, hwk_rw]; ring
      _ ≤ 4 * (k : ℝ) ^ 2 * (n + 1 : ℝ) ^ (2 * k + 2) * (r1 ^ (n + 1) * ‖w‖ ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hr1_sq hw_2k (by positivity) (by positivity))
            (by positivity)
      _ = 4 * (k : ℝ) ^ 2 * ((n + 1 : ℝ) ^ (2 * k + 2) * r1 ^ (n + 1)) * ‖w‖ ^ (k + 1) := by ring
  have hcross_le : 2 * (starRingEnd ℂ S * δ).re / ((n + 1 : ℝ) ^ 2) ≤
      2 * (w ^ k * (((k : ℂ) / (k.factorial : ℂ)) *
        (starRingEnd ℂ S * ((n + 1 : ℂ) ^ (k - 2)) * μ ^ (n + 1)))).re +
        2 * (d : ℝ) * (k : ℝ) * ((n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)) * ‖w‖ ^ (k + 1) := by
    have hlead_id : (starRingEnd ℂ S * lead).re / ((n + 1 : ℝ) ^ 2) =
        (w ^ k * (((k : ℂ) / (k.factorial : ℂ)) *
          (starRingEnd ℂ S * ((n + 1 : ℂ) ^ (k - 2)) * μ ^ (n + 1)))).re := by
      have hne_c : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
      have hk_split : (n + 1 : ℂ) ^ k = (n + 1 : ℂ) ^ (k - 2) * (n + 1 : ℂ) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      have hc_eq : ((starRingEnd ℂ S * lead) / (((n + 1 : ℝ) ^ 2 : ℝ) : ℂ)) =
          w ^ k * (((k : ℂ) / (k.factorial : ℂ)) *
            (starRingEnd ℂ S * ((n + 1 : ℂ) ^ (k - 2)) * μ ^ (n + 1))) := by
        dsimp [lead]
        rw [mul_pow, hk_split]
        push_cast
        field_simp [hne_c]
      rw [← hc_eq, div_eq_mul_inv ((starRingEnd ℂ S * lead)),
        ← Complex.ofReal_inv, mul_comm _ (((((n + 1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)),
        Complex.re_ofReal_mul]
      ring
    have hrem_re : 2 * (starRingEnd ℂ S * (δ - lead)).re / ((n + 1 : ℝ) ^ 2) ≤
        2 * (d : ℝ) * (k : ℝ) * ((n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)) * ‖w‖ ^ (k + 1) := by
      have hn_sq1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        nlinarith
      have hre_b : (starRingEnd ℂ S * (δ - lead)).re ≤
          (d : ℝ) * ((k : ℝ) * ((n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)) * ‖w‖ ^ (k + 1)) := by
        refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
        rw [norm_mul, RingHomIsometric.norm_map]
        exact mul_le_mul hS hrem_norm (norm_nonneg _) (by positivity)
      have h2_le : 2 * (starRingEnd ℂ S * (δ - lead)).re ≤
          2 * (d : ℝ) * (k : ℝ) * ((n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)) * ‖w‖ ^ (k + 1) := by
        linarith
      rcases le_or_gt (2 * (starRingEnd ℂ S * (δ - lead)).re) 0 with hneg | hpos
      · exact (div_nonpos_of_nonpos_of_nonneg hneg (by positivity)).trans (by positivity)
      · calc
          2 * (starRingEnd ℂ S * (δ - lead)).re / ((n + 1 : ℝ) ^ 2)
            ≤ 2 * (starRingEnd ℂ S * (δ - lead)).re / 1 :=
              div_le_div_of_nonneg_left hpos.le zero_lt_one hn_sq1
          _ = 2 * (starRingEnd ℂ S * (δ - lead)).re := div_one _
          _ ≤ 2 * (d : ℝ) * (k : ℝ) * ((n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)) * ‖w‖ ^ (k + 1) := h2_le
    have hadd : (starRingEnd ℂ S * δ).re =
        (starRingEnd ℂ S * lead).re + (starRingEnd ℂ S * (δ - lead)).re := by
      rw [← Complex.add_re, ← mul_add, add_sub_cancel]
    have hsplit_div : 2 * (starRingEnd ℂ S * δ).re / ((n + 1 : ℝ) ^ 2) =
        2 * ((starRingEnd ℂ S * lead).re / ((n + 1 : ℝ) ^ 2)) +
          2 * (starRingEnd ℂ S * (δ - lead)).re / ((n + 1 : ℝ) ^ 2) := by
      rw [hadd]; ring
    rw [hsplit_div, hlead_id]
    linarith
  calc
    (‖S‖ ^ 2 + 2 * (starRingEnd ℂ S * δ).re + ‖δ‖ ^ 2) / ((n + 1 : ℝ) ^ 2) -
        ‖S‖ ^ 2 / ((n + 1 : ℝ) ^ 2)
      = 2 * (starRingEnd ℂ S * δ).re / ((n + 1 : ℝ) ^ 2) +
          ‖δ‖ ^ 2 / ((n + 1 : ℝ) ^ 2) := by ring
    _ ≤ 2 * (w ^ k * (((k : ℂ) / (k.factorial : ℂ)) *
          (starRingEnd ℂ S * ((n + 1 : ℂ) ^ (k - 2)) * μ ^ (n + 1)))).re +
          (2 * (d : ℝ) * (k : ℝ) * ((n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)) +
            4 * (k : ℝ) ^ 2 * ((n + 1 : ℝ) ^ (2 * k + 2) * r1 ^ (n + 1))) * ‖w‖ ^ (k + 1) := by
        linarith

/-- **Higher-order cyclotomic stationarity**: if `lam0` minimizes `outerPowerSumEnergy d` on
`outerDomain d ρ` (`0 < ρ < 1`) and `μ` appears with multiplicity at least `k ≥ 2` among the
coordinates of `lam0`, then the `(k - 2)`-weighted logarithmic moment at `μ` vanishes. -/
lemma higherMoment_eq_zero_of_isMinOn_outerDomain {k d : ℕ} (hk : 2 ≤ k)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {lam0 : Fin d → ℂ} (hmem : lam0 ∈ outerDomain d ρ)
    (hmin : ∀ lam ∈ outerDomain d ρ, outerPowerSumEnergy d lam0 ≤ outerPowerSumEnergy d lam)
    {e : Fin k → Fin d} (he : Function.Injective e)
    {μ : ℂ} (hμ : ∀ a : Fin k, lam0 (e a) = μ) :
    (∑' n : ℕ, starRingEnd ℂ (powerSum d lam0 (n + 1)) *
      ((n + 1 : ℂ) ^ (k - 2)) * μ ^ (n + 1)) = 0 := by
  have hlt1 : ∀ j : Fin d, ‖lam0 j‖ < 1 := norm_lt_one_of_isMinOn_outerDomain hρ0 hρ1 hmem hmin
  have hpos : ∀ j : Fin d, 0 < ‖lam0 j‖ := fun j ↦ by
    by_contra hle0
    have h0 : ‖lam0 j‖ = 0 := le_antisymm (le_of_not_gt hle0) (norm_nonneg _)
    have hp0 : (∏ i : Fin d, ‖lam0 i‖) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
    linarith [hmem.2]
  let a0 : Fin k := ⟨0, by omega⟩
  have hμ_pos : 0 < ‖μ‖ := by rw [← hμ a0]; exact hpos (e a0)
  have hμ_lt1 : ‖μ‖ < 1 := by rw [← hμ a0]; exact hlt1 (e a0)
  let δ : ℝ := min 1 ((-Real.log ‖μ‖) / 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith [Real.log_neg hμ_pos hμ_lt1])
  let r1 : ℝ := ‖μ‖ * Real.exp ((-Real.log ‖μ‖) / 2)
  have hr1_eq : r1 = Real.sqrt ‖μ‖ := by
    dsimp [r1]
    have hμ_exp : ‖μ‖ = Real.exp (Real.log ‖μ‖) := (Real.exp_log hμ_pos).symm
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hμ_pos]
    calc
      ‖μ‖ * Real.exp (-Real.log ‖μ‖ / 2)
        = Real.exp (Real.log ‖μ‖) * Real.exp (-Real.log ‖μ‖ / 2) := by rw [← hμ_exp]
      _ = Real.exp (Real.log ‖μ‖ + (-Real.log ‖μ‖ / 2)) := (Real.exp_add _ _).symm
      _ = Real.exp (Real.log ‖μ‖ * (1 / 2)) := by congr 1; ring
  have hr1_pos : 0 < r1 := by rw [hr1_eq]; exact Real.sqrt_pos.mpr hμ_pos
  have hr1_lt1 : r1 < 1 := by
    rw [hr1_eq]
    calc
      Real.sqrt ‖μ‖ < Real.sqrt 1 := Real.sqrt_lt_sqrt hμ_pos.le hμ_lt1
      _ = 1 := Real.sqrt_one
  have hμ_le_r1 : ‖μ‖ ≤ r1 := by
    dsimp [r1]
    have h1 : 1 ≤ Real.exp ((-Real.log ‖μ‖) / 2) :=
      Real.one_le_exp (by linarith [Real.log_neg hμ_pos hμ_lt1])
    calc
      ‖μ‖ = ‖μ‖ * 1 := (mul_one _).symm
      _ ≤ ‖μ‖ * Real.exp ((-Real.log ‖μ‖) / 2) := mul_le_mul_of_nonneg_left h1 hμ_pos.le
  let g1 : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) ^ (k + 1) * r1 ^ (n + 1)
  let g2 : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) ^ (2 * k + 2) * r1 ^ (n + 1)
  have hg1_sum : Summable g1 := summable_nat_succ_pow_mul_geom (k + 1) hr1_pos.le hr1_lt1
  have hg2_sum : Summable g2 := summable_nat_succ_pow_mul_geom (2 * k + 2) hr1_pos.le hr1_lt1
  let C : ℝ := 2 * (d : ℝ) * (k : ℝ) * (∑' n : ℕ, g1 n) +
      4 * (k : ℝ) ^ 2 * (∑' n : ℕ, g2 n)
  let M : ℂ := ∑' n : ℕ, starRingEnd ℂ (powerSum d lam0 (n + 1)) *
      ((n + 1 : ℂ) ^ (k - 2)) * μ ^ (n + 1)
  have hM_sum : Summable (fun n : ℕ ↦ starRingEnd ℂ (powerSum d lam0 (n + 1)) *
      ((n + 1 : ℂ) ^ (k - 2)) * μ ^ (n + 1)) := by
    have hdom := (summable_nat_succ_pow_mul_geom (k - 2) hμ_pos.le hμ_lt1).mul_left (d : ℝ)
    refine Summable.of_norm_bounded hdom fun n ↦ ?_
    rw [norm_mul, norm_mul, RingHomIsometric.norm_map, norm_pow, norm_pow]
    have hn_cast : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; rfl
    rw [hn_cast, mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_powerSum_le_of_le_one hmem.1 (n + 1)) (by positivity)
  have hB0 : (((k : ℂ) / (k.factorial : ℂ)) * M) = 0 := by
    refine eq_zero_of_re_mul_pow_add_pow_nonneg (by omega : 1 ≤ k) (C := C) hδ_pos ?_
    intro w _ hw_lt
    have hw_le1 : ‖w‖ ≤ 1 := hw_lt.le.trans (min_le_left _ _)
    have hw_log : ‖w‖ ≤ (-Real.log ‖μ‖) / 2 := hw_lt.le.trans (min_le_right _ _)
    have hμ_exp : ‖μ‖ * Real.exp ‖w‖ ≤ r1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw_log) hμ_pos.le
    let lam_w := cycloPerturb lam0 e w
    have hmem_w : lam_w ∈ outerDomain d ρ :=
      cycloPerturb_mem_outerDomain hk hmem he hμ (hμ_exp.trans hr1_lt1.le)
    have h0_le : 0 ≤ outerPowerSumEnergy d lam_w - outerPowerSumEnergy d lam0 :=
      sub_nonneg.mpr (hmin lam_w hmem_w)
    have hsum_w := summable_outerPowerSumEnergy_term d lam_w hmem_w.1
    have hsum_0 := summable_outerPowerSumEnergy_term d lam0 hmem.1
    have hlead_c : Summable (fun n : ℕ ↦
        w ^ k * (((k : ℂ) / (k.factorial : ℂ)) *
          (starRingEnd ℂ (powerSum d lam0 (n + 1)) * ((n + 1 : ℂ) ^ (k - 2)) * μ ^ (n + 1)))) :=
      (hM_sum.mul_left ((k : ℂ) / (k.factorial : ℂ))).mul_left (w ^ k)
    have hlead_re : Summable (fun n : ℕ ↦
        2 * (w ^ k * (((k : ℂ) / (k.factorial : ℂ)) *
          (starRingEnd ℂ (powerSum d lam0 (n + 1)) * ((n + 1 : ℂ) ^ (k - 2)) * μ ^ (n + 1)))).re) :=
      (Complex.reCLM.summable hlead_c).mul_left 2
    have herr_sum : Summable (fun n : ℕ ↦
        (2 * (d : ℝ) * (k : ℝ) * g1 n + 4 * (k : ℝ) ^ 2 * g2 n) * ‖w‖ ^ (k + 1)) :=
      ((hg1_sum.mul_left (2 * (d : ℝ) * (k : ℝ))).add
        (hg2_sum.mul_left (4 * (k : ℝ) ^ 2))).mul_right (‖w‖ ^ (k + 1))
    have hterm : ∀ n : ℕ,
        ‖powerSum d lam_w (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2) -
          ‖powerSum d lam0 (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2) ≤
        2 * (w ^ k * (((k : ℂ) / (k.factorial : ℂ)) *
          (starRingEnd ℂ (powerSum d lam0 (n + 1)) * ((n + 1 : ℂ) ^ (k - 2)) * μ ^ (n + 1)))).re +
          (2 * (d : ℝ) * (k : ℝ) * g1 n + 4 * (k : ℝ) ^ 2 * g2 n) * ‖w‖ ^ (k + 1) := by
      intro n
      rw [powerSum_cycloPerturb lam0 he hμ w n]
      exact cycloPerturb_term_diff_le hk (norm_powerSum_le_of_le_one hmem.1 (n + 1))
        hr1_pos hr1_lt1 hμ_le_r1 hμ_exp hw_le1 n
    have htsum_le := (hsum_w.sub hsum_0).tsum_le_tsum hterm (hlead_re.add herr_sum)
    rw [hsum_w.tsum_sub hsum_0, hlead_re.tsum_add herr_sum] at htsum_le
    change outerPowerSumEnergy d lam_w - outerPowerSumEnergy d lam0 ≤ _ at htsum_le
    have hlead_tsum : (∑' n : ℕ,
        2 * (w ^ k * (((k : ℂ) / (k.factorial : ℂ)) *
          (starRingEnd ℂ (powerSum d lam0 (n + 1)) * ((n + 1 : ℂ) ^ (k - 2)) * μ ^ (n + 1)))).re) =
        2 * (w ^ k * (((k : ℂ) / (k.factorial : ℂ)) * M)).re := by
      rw [tsum_mul_left, ← Complex.re_tsum hlead_c, tsum_mul_left, tsum_mul_left]
    have herr_tsum : (∑' n : ℕ,
        (2 * (d : ℝ) * (k : ℝ) * g1 n + 4 * (k : ℝ) ^ 2 * g2 n) * ‖w‖ ^ (k + 1)) =
        C * ‖w‖ ^ (k + 1) := by
      rw [tsum_mul_right,
        (hg1_sum.mul_left (2 * (d : ℝ) * (k : ℝ))).tsum_add (hg2_sum.mul_left (4 * (k : ℝ) ^ 2)),
        tsum_mul_left, tsum_mul_left]
    rw [hlead_tsum, herr_tsum] at htsum_le
    linarith
  have hcoef_ne : ((k : ℂ) / (k.factorial : ℂ)) ≠ 0 := by
    refine div_ne_zero ?_ ?_
    · exact_mod_cast (by omega : k ≠ 0)
    · exact_mod_cast (Nat.factorial_ne_zero k)
  exact (mul_eq_zero.mp hB0).resolve_left hcoef_ne

/-! ## Root-multiplicity bound and the master `H^2(𝔻)` dilogarithm theorem -/

/-- If a nonzero polynomial `Q : ℂ[X]` satisfies `‖Q.eval (μ * exp t)‖ ≤ C * t ^ m` for small
`t > 0` at `μ ≠ 0`, then `Q` vanishes at `μ` to multiplicity at least `m`. -/
lemma le_rootMultiplicity_of_eval_exp_bound {Q : ℂ[X]} (hQ : Q ≠ 0) {μ : ℂ} (hμ : μ ≠ 0)
    {m : ℕ} {C δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ t : ℝ, 0 < t → t < δ → ‖Q.eval (μ * Complex.exp (t : ℂ))‖ ≤ C * t ^ m) :
    m ≤ Q.rootMultiplicity μ := by
  by_contra hlt_not
  have hlt : Q.rootMultiplicity μ < m := Nat.lt_of_not_ge hlt_not
  set k := Q.rootMultiplicity μ
  have hkm : k + 1 ≤ m := Nat.succ_le_of_lt hlt
  obtain ⟨R, hQR, hndvd⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ μ
  have hR_ne : R.eval μ ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hR_pos : 0 < ‖R.eval μ‖ := norm_pos_iff.mpr hR_ne
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  let g : ℝ → ℝ := fun t ↦ ‖R.eval (μ * Complex.exp (t : ℂ))‖
  have hcont : Continuous g :=
    continuous_norm.comp
      (R.continuous.comp (continuous_const.mul (Complex.continuous_exp.comp Complex.continuous_ofReal)))
  have hg0 : g 0 = ‖R.eval μ‖ := by simp [g]
  obtain ⟨δ1, hδ1_pos, hδ1⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt (‖R.eval μ‖ / 2) (by positivity)
  let C_pos : ℝ := max C 0 + 1
  have hC_pos : 0 < C_pos := by positivity
  let A : ℝ := ‖μ‖ ^ k * (‖R.eval μ‖ / 2)
  have hA_pos : 0 < A := by positivity
  let t_cap : ℝ := min (min (min δ δ1) 1) (A / C_pos)
  have ht_cap_pos : 0 < t_cap :=
    lt_min (lt_min (lt_min hδ hδ1_pos) zero_lt_one) (div_pos hA_pos hC_pos)
  let t : ℝ := t_cap / 2
  have ht_pos : 0 < t := by positivity
  have ht_lt_cap : t < t_cap := by dsimp [t]; linarith
  have ht_lt_δ : t < δ :=
    ht_lt_cap.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have ht_lt_δ1 : t < δ1 :=
    ht_lt_cap.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have ht_lt1 : t < 1 :=
    ht_lt_cap.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht_lt_AC : t < A / C_pos :=
    ht_lt_cap.trans_le (min_le_right _ _)
  have hR_half : ‖R.eval μ‖ / 2 ≤ ‖R.eval (μ * Complex.exp (t : ℂ))‖ := by
    have hdist : dist t 0 < δ1 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact ht_lt_δ1
    have hgt := hδ1 hdist
    rw [Real.dist_eq, hg0] at hgt
    have hlow := (abs_lt.mp hgt).1
    dsimp [g] at hlow
    linarith
  have hfactor_ge : (‖μ‖ * t) ^ k ≤ ‖μ * Complex.exp (t : ℂ) - μ‖ ^ k := by
    refine pow_le_pow_left₀ (by positivity) ?_ k
    have hsub : μ * Complex.exp (t : ℂ) - μ = μ * (((Real.exp t - 1 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one]
      ring
    have hexp_ge : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left hexp_ge hμ_pos.le
  have hQ_eval : ‖Q.eval (μ * Complex.exp (t : ℂ))‖ =
      ‖μ * Complex.exp (t : ℂ) - μ‖ ^ k * ‖R.eval (μ * Complex.exp (t : ℂ))‖ := by
    have hQR' : Q = (X - Polynomial.C μ) ^ k * R := hQR
    rw [hQR', eval_mul, eval_pow, eval_sub, eval_X, eval_C, norm_mul, norm_pow]
  have hlow_Q : t ^ k * A ≤ ‖Q.eval (μ * Complex.exp (t : ℂ))‖ := by
    rw [hQ_eval]
    calc
      t ^ k * A = (‖μ‖ * t) ^ k * (‖R.eval μ‖ / 2) := by dsimp [A]; ring
      _ ≤ ‖μ * Complex.exp (t : ℂ) - μ‖ ^ k * ‖R.eval (μ * Complex.exp (t : ℂ))‖ :=
          mul_le_mul hfactor_ge hR_half (by positivity) (by positivity)
  have hhigh_Q : ‖Q.eval (μ * Complex.exp (t : ℂ))‖ ≤ t ^ k * (C_pos * t) := by
    have hb := hbound t ht_pos ht_lt_δ
    have hC_le : C * t ^ m ≤ C_pos * t ^ m := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      dsimp [C_pos]; linarith [le_max_left C 0]
    have htm_le : t ^ m ≤ t ^ (k + 1) :=
      pow_le_pow_of_le_one ht_pos.le ht_lt1.le hkm
    calc
      ‖Q.eval (μ * Complex.exp (t : ℂ))‖ ≤ C * t ^ m := hb
      _ ≤ C_pos * t ^ m := hC_le
      _ ≤ C_pos * t ^ (k + 1) := mul_le_mul_of_nonneg_left htm_le hC_pos.le
      _ = t ^ k * (C_pos * t) := by rw [pow_succ]; ring
  have hA_le : A ≤ C_pos * t :=
    le_of_mul_le_mul_left (hlow_Q.trans hhigh_Q) (pow_pos ht_pos k)
  have hCt_lt : C_pos * t < A := (lt_div_iff₀' hC_pos).mp ht_lt_AC
  linarith

private lemma logPotential_exp_shift_norm_le {d m : ℕ} (hm : 1 ≤ m)
    {lam0 : Fin d → ℂ} (hle1 : ∀ j : Fin d, ‖lam0 j‖ ≤ 1)
    {μ : ℂ} (hμ_lt1 : ‖μ‖ < 1)
    {r1 : ℝ} (hr1_pos : 0 < r1) (hr1_lt1 : r1 < 1)
    (hmom : ∀ s : ℕ, s < m - 1 →
      (∑' n : ℕ, starRingEnd ℂ (powerSum d lam0 (n + 1)) *
        ((n + 1 : ℂ) ^ s) * μ ^ (n + 1)) = 0)
    {t : ℝ} (ht_pos : 0 < t) (hμ_exp : ‖μ‖ * Real.exp t ≤ r1) :
    ‖logPotential d lam0 (μ * Complex.exp (t : ℂ)) - logPotential d lam0 μ‖ ≤
      ((d : ℝ) * ∑' n : ℕ, (n + 1 : ℝ) ^ m * r1 ^ (n + 1)) * t ^ m := by
  have hz_lt1 : ‖μ * Complex.exp (t : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp, Complex.ofReal_re]
    exact hμ_exp.trans_lt hr1_lt1
  have hsum_z := summable_logPotential_term hle1 hz_lt1
  have hsum_0 := summable_logPotential_term hle1 hμ_lt1
  let q : ℕ := m - 1
  have hmq : q + 1 = m := Nat.sub_add_cancel hm
  have hexp_pow : ∀ n : ℕ, ‖μ‖ ^ (n + 1) * Real.exp ((n + 1 : ℝ) * t) ≤ r1 ^ (n + 1) := by
    intro n
    have hrw : Real.exp ((n + 1 : ℝ) * t) = (Real.exp t) ^ (n + 1) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; rfl
    rw [hrw, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hμ_exp (n + 1)
  let polyTerm : ℕ → ℕ → ℂ := fun s n ↦
    (((t : ℂ) ^ (s + 1) / ((s + 1).factorial : ℂ)) *
      (starRingEnd ℂ (powerSum d lam0 (n + 1)) * ((n + 1 : ℂ) ^ s) * μ ^ (n + 1)))
  let remTerm : ℕ → ℂ := fun n ↦
    (starRingEnd ℂ (powerSum d lam0 (n + 1)) / (n + 1 : ℂ)) * μ ^ (n + 1) *
      (Complex.exp ((n + 1 : ℂ) * (t : ℂ)) -
        ∑ r ∈ Finset.range m, ((n + 1 : ℂ) * (t : ℂ)) ^ r / (r.factorial : ℂ))
  have hpoly_sum : ∀ s ∈ Finset.range q, Summable (polyTerm s) := by
    intro s _
    have hdom := (summable_nat_succ_pow_mul_geom s (norm_nonneg μ) hμ_lt1).mul_left (d : ℝ)
    have hbase : Summable (fun n : ℕ ↦
        starRingEnd ℂ (powerSum d lam0 (n + 1)) * ((n + 1 : ℂ) ^ s) * μ ^ (n + 1)) := by
      refine Summable.of_norm_bounded hdom fun n ↦ ?_
      rw [norm_mul, norm_mul, RingHomIsometric.norm_map, norm_pow, norm_pow]
      have hn_cast : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; rfl
      rw [hn_cast, mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_powerSum_le_of_le_one hle1 (n + 1)) (by positivity)
    exact hbase.mul_left _
  have hrem_bound : ∀ n : ℕ,
      ‖remTerm n‖ ≤ (d : ℝ) * ((n + 1 : ℝ) ^ m * r1 ^ (n + 1)) * t ^ m := by
    intro n
    dsimp [remTerm]
    rw [norm_mul, norm_mul, norm_div, RingHomIsometric.norm_map, norm_pow]
    have hn_cast : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; rfl
    rw [hn_cast]
    have hS_div : ‖powerSum d lam0 (n + 1)‖ / (n + 1 : ℝ) ≤ (d : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      calc
        ‖powerSum d lam0 (n + 1)‖ / (n + 1 : ℝ) ≤ ‖powerSum d lam0 (n + 1)‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hn1
        _ = ‖powerSum d lam0 (n + 1)‖ := div_one _
        _ ≤ (d : ℝ) := norm_powerSum_le_of_le_one hle1 (n + 1)
    have harg_norm : ‖(n + 1 : ℂ) * (t : ℂ)‖ = (n + 1 : ℝ) * t := by
      rw [norm_mul, hn_cast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hexp_rem := norm_exp_sub_sum_range_le ((n + 1 : ℂ) * (t : ℂ)) m
    rw [harg_norm, mul_pow] at hexp_rem
    have hfac1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos m))
    have hdiv_le : ((n + 1 : ℝ) ^ m * t ^ m) / (m.factorial : ℝ) ≤ (n + 1 : ℝ) ^ m * t ^ m := by
      calc
        ((n + 1 : ℝ) ^ m * t ^ m) / (m.factorial : ℝ) ≤ ((n + 1 : ℝ) ^ m * t ^ m) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac1
        _ = (n + 1 : ℝ) ^ m * t ^ m := div_one _
    have hexp_rem2 : ‖Complex.exp ((n + 1 : ℂ) * (t : ℂ)) -
        ∑ r ∈ Finset.range m, ((n + 1 : ℂ) * (t : ℂ)) ^ r / (r.factorial : ℂ)‖ ≤
        ((n + 1 : ℝ) ^ m * t ^ m) * Real.exp ((n + 1 : ℝ) * t) :=
      hexp_rem.trans (mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le)
    calc
      (‖powerSum d lam0 (n + 1)‖ / (n + 1 : ℝ)) * ‖μ‖ ^ (n + 1) *
          ‖Complex.exp ((n + 1 : ℂ) * (t : ℂ)) -
            ∑ r ∈ Finset.range m, ((n + 1 : ℂ) * (t : ℂ)) ^ r / (r.factorial : ℂ)‖
        ≤ (d : ℝ) * ‖μ‖ ^ (n + 1) * (((n + 1 : ℝ) ^ m * t ^ m) * Real.exp ((n + 1 : ℝ) * t)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hS_div (by positivity))
            hexp_rem2 (norm_nonneg _) (by positivity)
      _ = (d : ℝ) * (n + 1 : ℝ) ^ m * (‖μ‖ ^ (n + 1) * Real.exp ((n + 1 : ℝ) * t)) * t ^ m := by ring
      _ ≤ (d : ℝ) * (n + 1 : ℝ) ^ m * r1 ^ (n + 1) * t ^ m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hexp_pow n) (by positivity)) (by positivity)
      _ = (d : ℝ) * ((n + 1 : ℝ) ^ m * r1 ^ (n + 1)) * t ^ m := by ring
  have hdom_m : Summable (fun n : ℕ ↦ (d : ℝ) * ((n + 1 : ℝ) ^ m * r1 ^ (n + 1)) * t ^ m) :=
    ((summable_nat_succ_pow_mul_geom m hr1_pos.le hr1_lt1).mul_left (d : ℝ)).mul_right (t ^ m)
  have hrem_sum : Summable remTerm := Summable.of_norm_bounded hdom_m hrem_bound
  have hterm_eq : ∀ n : ℕ,
      (starRingEnd ℂ (powerSum d lam0 (n + 1)) / (n + 1 : ℂ)) *
          (μ * Complex.exp (t : ℂ)) ^ (n + 1) -
        (starRingEnd ℂ (powerSum d lam0 (n + 1)) / (n + 1 : ℂ)) * μ ^ (n + 1) =
      (∑ s ∈ Finset.range q, polyTerm s n) + remTerm n := by
    intro n
    have hne_c : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have hpow_z : (μ * Complex.exp (t : ℂ)) ^ (n + 1) =
        μ ^ (n + 1) * Complex.exp ((n + 1 : ℂ) * (t : ℂ)) := by
      rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; rfl
    rw [hpow_z]
    have hrange_split : ∑ r ∈ Finset.range m, ((n + 1 : ℂ) * (t : ℂ)) ^ r / (r.factorial : ℂ) =
        (∑ s ∈ Finset.range q, ((n + 1 : ℂ) * (t : ℂ)) ^ (s + 1) / ((s + 1).factorial : ℂ)) + 1 := by
      rw [← hmq, Finset.sum_range_succ']
      simp [Nat.factorial]
    have hpoly_id : (starRingEnd ℂ (powerSum d lam0 (n + 1)) / (n + 1 : ℂ)) * μ ^ (n + 1) *
        (∑ s ∈ Finset.range q, ((n + 1 : ℂ) * (t : ℂ)) ^ (s + 1) / ((s + 1).factorial : ℂ)) =
        ∑ s ∈ Finset.range q, polyTerm s n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp [polyTerm]
      rw [mul_pow, pow_succ' (n + 1 : ℂ) s]
      field_simp [hne_c]
    dsimp [remTerm]
    rw [hrange_split, ← hpoly_id]
    ring
  have hdiff_eq : logPotential d lam0 (μ * Complex.exp (t : ℂ)) - logPotential d lam0 μ =
      ∑' n : ℕ, remTerm n := by
    dsimp [logPotential]
    rw [← hsum_z.tsum_sub hsum_0]
    have hfn : (fun n : ℕ ↦
        (starRingEnd ℂ (powerSum d lam0 (n + 1)) / (n + 1 : ℂ)) *
            (μ * Complex.exp (t : ℂ)) ^ (n + 1) -
          (starRingEnd ℂ (powerSum d lam0 (n + 1)) / (n + 1 : ℂ)) * μ ^ (n + 1)) =
        fun n : ℕ ↦ (∑ s ∈ Finset.range q, polyTerm s n) + remTerm n :=
      funext hterm_eq
    rw [hfn, (summable_sum hpoly_sum).tsum_add hrem_sum, Summable.tsum_finsetSum hpoly_sum]
    have hpoly0 : (∑ s ∈ Finset.range q, ∑' n : ℕ, polyTerm s n) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      dsimp [polyTerm]
      rw [tsum_mul_left, hmom s (Finset.mem_range.mp hs), mul_zero]
    rw [hpoly0, zero_add]
  rw [hdiff_eq]
  calc
    ‖∑' n : ℕ, remTerm n‖ ≤ ∑' n : ℕ, ‖remTerm n‖ := norm_tsum_le_tsum_norm hrem_sum.norm
    _ ≤ ∑' n : ℕ, (d : ℝ) * ((n + 1 : ℝ) ^ m * r1 ^ (n + 1)) * t ^ m :=
        hrem_sum.norm.tsum_le_tsum hrem_bound hdom_m
    _ = ((d : ℝ) * ∑' n : ℕ, (n + 1 : ℝ) ^ m * r1 ^ (n + 1)) * t ^ m := by
        rw [tsum_mul_right, tsum_mul_left]

/-- **Binomial collapse of every interior extremizer**: for `1 ≤ d` and `0 < ρ < 1`, any global
minimizer `lam0` of `outerPowerSumEnergy d` on `outerDomain d ρ` has `‖lam0 j‖ < 1` for all `j`
and `outerPoly d lam0 = 1 + C ((outerPoly d lam0).coeff d) * X ^ d`. -/
theorem minimizer_outerPoly_eq_binomial {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {lam0 : Fin d → ℂ} (hmem : lam0 ∈ outerDomain d ρ)
    (hmin : ∀ lam ∈ outerDomain d ρ, outerPowerSumEnergy d lam0 ≤ outerPowerSumEnergy d lam) :
    (∀ j : Fin d, ‖lam0 j‖ < 1) ∧
      outerPoly d lam0 = 1 + C ((outerPoly d lam0).coeff d) * X ^ d := by
  have hlt1 : ∀ j : Fin d, ‖lam0 j‖ < 1 := norm_lt_one_of_isMinOn_outerDomain hρ0 hρ1 hmem hmin
  have hpos : ∀ j : Fin d, 0 < ‖lam0 j‖ := fun j ↦ by
    by_contra hle0
    have h0 : ‖lam0 j‖ = 0 := le_antisymm (le_of_not_gt hle0) (norm_nonneg _)
    have hp0 : (∏ i : Fin d, ‖lam0 i‖) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
    linarith [hmem.2]
  refine ⟨hlt1, ?_⟩
  let j0 : Fin d := ⟨0, by omega⟩
  let ψ0 : ℂ := logPotential d lam0 (lam0 j0)
  let α : ℂ := Complex.exp (-ψ0)
  let Q : ℂ[X] := conjOuterPoly d lam0 - C α
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hcoeff := congr_arg (fun p : ℂ[X] ↦ p.coeff d) h0
    have hCα : (C α : ℂ[X]).coeff d = 0 := Polynomial.coeff_C_of_ne_zero (by omega)
    simp only [Q, Polynomial.coeff_sub, hCα, sub_zero, Polynomial.coeff_zero] at hcoeff
    have hnorm := congr_arg norm hcoeff
    rw [conjOuterPoly_coeff, RingHomIsometric.norm_map, norm_outerPoly_coeff_d,
      hmem.2, norm_zero] at hnorm
    linarith
  refine outerPoly_eq_one_add_coeff_d_mul_X_pow lam0 (α := α) (by rwa [hmem.2]) fun μ ↦ ?_
  let S_μ : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ lam0 j = μ
  change S_μ.card ≤ Q.rootMultiplicity μ
  rcases Nat.eq_zero_or_pos S_μ.card with hm0 | hm_pos
  · rw [hm0]; exact Nat.zero_le _
  set m : ℕ := S_μ.card
  have hm1 : 1 ≤ m := hm_pos
  obtain ⟨j_μ, hj_μ_mem⟩ := Finset.card_pos.mp hm_pos
  have hj_μ_eq : lam0 j_μ = μ := (Finset.mem_filter.mp hj_μ_mem).2
  have hμ_pos : 0 < ‖μ‖ := by rw [← hj_μ_eq]; exact hpos j_μ
  have hμ_lt1 : ‖μ‖ < 1 := by rw [← hj_μ_eq]; exact hlt1 j_μ
  have hμ_ne : μ ≠ 0 := norm_pos_iff.mp hμ_pos
  have hψ_μ : logPotential d lam0 μ = ψ0 := by
    rw [← hj_μ_eq]
    exact logPotential_eq_of_isMinOn_outerDomain hρ0 hρ1 hmem hmin j_μ j0
  have hmom : ∀ s : ℕ, s < m - 1 →
      (∑' n : ℕ, starRingEnd ℂ (powerSum d lam0 (n + 1)) *
        ((n + 1 : ℂ) ^ s) * μ ^ (n + 1)) = 0 := by
    intro s hs
    let k : ℕ := s + 2
    have hk2 : 2 ≤ k := by omega
    have hkm : k ≤ S_μ.card := by omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hkm
    have hcard_coe : Fintype.card T = k := (Fintype.card_coe T).trans hT_card
    let eqv : T ≃ Fin k := Fintype.equivFinOfCardEq hcard_coe
    let e : Fin k → Fin d := fun a ↦ (eqv.symm a : Fin d)
    have he : Function.Injective e := fun a1 a2 h ↦ eqv.symm.injective (Subtype.ext h)
    have he_μ : ∀ a : Fin k, lam0 (e a) = μ := fun a ↦
      (Finset.mem_filter.mp (hT_sub (eqv.symm a).2)).2
    have hks : k - 2 = s := by omega
    rw [← hks]
    exact higherMoment_eq_zero_of_isMinOn_outerDomain hk2 hρ0 hρ1 hmem hmin he he_μ
  let r1 : ℝ := ‖μ‖ * Real.exp ((-Real.log ‖μ‖) / 2)
  have hr1_eq : r1 = Real.sqrt ‖μ‖ := by
    dsimp [r1]
    have hμ_exp : ‖μ‖ = Real.exp (Real.log ‖μ‖) := (Real.exp_log hμ_pos).symm
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hμ_pos]
    calc
      ‖μ‖ * Real.exp (-Real.log ‖μ‖ / 2)
        = Real.exp (Real.log ‖μ‖) * Real.exp (-Real.log ‖μ‖ / 2) := by rw [← hμ_exp]
      _ = Real.exp (Real.log ‖μ‖ + (-Real.log ‖μ‖ / 2)) := (Real.exp_add _ _).symm
      _ = Real.exp (Real.log ‖μ‖ * (1 / 2)) := by congr 1; ring
  have hr1_pos : 0 < r1 := by rw [hr1_eq]; exact Real.sqrt_pos.mpr hμ_pos
  have hr1_lt1 : r1 < 1 := by
    rw [hr1_eq]
    calc
      Real.sqrt ‖μ‖ < Real.sqrt 1 := Real.sqrt_lt_sqrt hμ_pos.le hμ_lt1
      _ = 1 := Real.sqrt_one
  let C_ψ : ℝ := (d : ℝ) * ∑' n : ℕ, (n + 1 : ℝ) ^ m * r1 ^ (n + 1)
  have hC_ψ_nonneg : 0 ≤ C_ψ :=
    mul_nonneg (Nat.cast_nonneg d) (tsum_nonneg fun _ ↦ by positivity)
  let δ : ℝ := min ((-Real.log ‖μ‖) / 2) (min 1 (1 / (C_ψ + 1)))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith [Real.log_neg hμ_pos hμ_lt1])
      (lt_min zero_lt_one (by positivity))
  refine le_rootMultiplicity_of_eval_exp_bound hQ_ne hμ_ne
    (C := ‖α‖ * C_ψ * Real.exp 1) hδ_pos fun t ht_pos ht_lt ↦ ?_
  have ht_log : t ≤ (-Real.log ‖μ‖) / 2 := ht_lt.le.trans (min_le_left _ _)
  have ht_le1 : t ≤ 1 := ht_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_C : t ≤ 1 / (C_ψ + 1) := ht_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hμ_exp : ‖μ‖ * Real.exp t ≤ r1 :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht_log) hμ_pos.le
  have hψ_shift : ‖logPotential d lam0 (μ * Complex.exp (t : ℂ)) - ψ0‖ ≤ C_ψ * t ^ m := by
    rw [← hψ_μ]
    exact logPotential_exp_shift_norm_le hm1 hmem.1 hμ_lt1 hr1_pos hr1_lt1 hmom ht_pos hμ_exp
  have hz_lt1 : ‖μ * Complex.exp (t : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp, Complex.ofReal_re]
    exact hμ_exp.trans_lt hr1_lt1
  have hQ_id : Q.eval (μ * Complex.exp (t : ℂ)) =
      α * (Complex.exp (-(logPotential d lam0 (μ * Complex.exp (t : ℂ)) - ψ0)) - 1) := by
    dsimp [Q, α]
    rw [eval_sub, eval_C, eval_conjOuterPoly_eq_exp_neg_logPotential hmem.1 hz_lt1,
      mul_sub, mul_one, ← Complex.exp_add]
    have hexp_eq : -ψ0 + -(logPotential d lam0 (μ * Complex.exp (t : ℂ)) - ψ0) =
        -logPotential d lam0 (μ * Complex.exp (t : ℂ)) := by ring
    rw [hexp_eq]
  have hshift_le1 : ‖-(logPotential d lam0 (μ * Complex.exp (t : ℂ)) - ψ0)‖ ≤ 1 := by
    rw [norm_neg]
    have htm_le_t : t ^ m ≤ t := by
      simpa using pow_le_pow_of_le_one ht_pos.le ht_le1 hm1
    have hCt_le1 : C_ψ * t ≤ 1 := by
      have h1 : (C_ψ + 1) * t ≤ 1 := (le_div_iff₀' (by positivity : 0 < C_ψ + 1)).mp ht_C
      nlinarith
    exact hψ_shift.trans ((mul_le_mul_of_nonneg_left htm_le_t hC_ψ_nonneg).trans hCt_le1)
  rw [hQ_id, norm_mul]
  have hexp_b := norm_exp_sub_one_le (-(logPotential d lam0 (μ * Complex.exp (t : ℂ)) - ψ0))
  have hexp_e1 : Real.exp ‖-(logPotential d lam0 (μ * Complex.exp (t : ℂ)) - ψ0)‖ ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr hshift_le1
  rw [norm_neg] at hexp_b hexp_e1
  calc
    ‖α‖ * ‖Complex.exp (-(logPotential d lam0 (μ * Complex.exp (t : ℂ)) - ψ0)) - 1‖
      ≤ ‖α‖ * (‖logPotential d lam0 (μ * Complex.exp (t : ℂ)) - ψ0‖ * Real.exp 1) :=
        mul_le_mul_of_nonneg_left
          (hexp_b.trans (mul_le_mul_of_nonneg_left hexp_e1 (norm_nonneg _))) (norm_nonneg α)
    _ ≤ ‖α‖ * ((C_ψ * t ^ m) * Real.exp 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hψ_shift (Real.exp_pos 1).le) (norm_nonneg α)
    _ = (‖α‖ * C_ψ * Real.exp 1) * t ^ m := by ring

/-- **Master `H^2(𝔻)` Dilogarithm Theorem**: for every `d ≥ 1` and `lam : Fin d → ℂ` with
`‖lam j‖ ≤ 1` for all `j`,
`realDilog ((∏ j, ‖lam j‖)^2) ≤ ∑_{n=0}^∞ ‖∑_j (lam j)^{n+1}‖^2 / (n + 1)^2`. -/
theorem outerPowerSumEnergy_ge_realDilog {d : ℕ} (hd : 1 ≤ d) {lam : Fin d → ℂ}
    (hle1 : ∀ j : Fin d, ‖lam j‖ ≤ 1) :
    realDilog ((∏ j : Fin d, ‖lam j‖) ^ 2) ≤ outerPowerSumEnergy d lam := by
  set ρ : ℝ := ∏ j : Fin d, ‖lam j‖
  have hρ_nonneg : 0 ≤ ρ := Finset.prod_nonneg fun j _ ↦ norm_nonneg (lam j)
  have hρ_le1 : ρ ≤ 1 := by
    dsimp [ρ]
    calc
      ∏ j : Fin d, ‖lam j‖ ≤ ∏ _j : Fin d, (1 : ℝ) := by
        gcongr with j
        exact hle1 j
      _ = 1 := by simp
  rcases eq_or_lt_of_le hρ_nonneg with h0 | hρ_pos
  · rw [← h0, zero_pow two_ne_zero, realDilog_zero]
    exact tsum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  rcases lt_or_eq_of_le hρ_le1 with hρ_lt1 | hρ_eq1
  · obtain ⟨lam0, hmem0, hmin0⟩ := exists_min_outerPowerSumEnergy hd hρ_pos.le hρ_lt1.le
    obtain ⟨_, hbinom0⟩ := minimizer_outerPoly_eq_binomial hd hρ_pos hρ_lt1 hmem0 hmin0
    have heq0 := outerPowerSumEnergy_eq_realDilog_of_binomial hd lam0 hbinom0
    rw [hmem0.2] at heq0
    exact heq0.symm.le.trans (hmin0 lam ⟨hle1, rfl⟩)
  · rw [hρ_eq1, one_pow]
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
    have hne : (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo zero_ne_one]
        exact ⟨zero_le_one, le_refl 1⟩)
    have hcont : Continuous
        (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ((r ^ d) ^ 2) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) := by
      fun_prop
    have htend : Tendsto
        (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ((r ^ d) ^ 2) ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
        (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ))
        (𝓝 (∑ n ∈ Finset.range N, (1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 2))) := by
      have h1 := hcont.continuousAt (x := (1 : ℝ)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
      simpa using h1
    refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 := hr.2
    let lam_r : Fin d → ℂ := fun j ↦ (r : ℂ) * lam j
    have hlam_r_le1 : ∀ j : Fin d, ‖lam_r j‖ ≤ 1 := fun j ↦ by
      dsimp [lam_r]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      exact (mul_le_mul_of_nonneg_left (hle1 j) hr0.le).trans (by linarith)
    have hprod_r : (∏ j : Fin d, ‖lam_r j‖) = r ^ d := by
      dsimp [lam_r]
      simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      rw [Finset.prod_mul_distrib, show ∏ j : Fin d, ‖lam j‖ = 1 from hρ_eq1, mul_one]
      simp
    have hrd_pos : 0 < r ^ d := pow_pos hr0 d
    have hrd_lt1 : r ^ d < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
    obtain ⟨lam0, hmem0, hmin0⟩ := exists_min_outerPowerSumEnergy hd hrd_pos.le hrd_lt1.le
    obtain ⟨_, hbinom0⟩ := minimizer_outerPoly_eq_binomial hd hrd_pos hrd_lt1 hmem0 hmin0
    have heq0 := outerPowerSumEnergy_eq_realDilog_of_binomial hd lam0 hbinom0
    rw [hmem0.2] at heq0
    have hstep1 : (∑ n ∈ Finset.range N, ((r ^ d) ^ 2) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) ≤
        realDilog ((r ^ d) ^ 2) :=
      sum_range_le_realDilog (sq_nonneg _) (pow_le_one₀ hrd_pos.le hrd_lt1.le) N
    have hstep2 : realDilog ((r ^ d) ^ 2) ≤ outerPowerSumEnergy d lam_r :=
      heq0.symm.le.trans (hmin0 lam_r ⟨hlam_r_le1, hprod_r⟩)
    have hstep3 : outerPowerSumEnergy d lam_r ≤ outerPowerSumEnergy d lam := by
      refine (summable_outerPowerSumEnergy_term d lam_r hlam_r_le1).tsum_le_tsum (fun n ↦ ?_)
        (summable_outerPowerSumEnergy_term d lam hle1)
      have hps_r : powerSum d lam_r (n + 1) = (r : ℂ) ^ (n + 1) * powerSum d lam (n + 1) := by
        dsimp [powerSum, lam_r]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ mul_pow (r : ℂ) (lam j) (n + 1)
      rw [hps_r, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, mul_pow]
      have hr_pow1 : (r ^ (n + 1)) ^ 2 ≤ 1 :=
        pow_le_one₀ (pow_nonneg hr0.le _) (pow_le_one₀ hr0.le hr1.le)
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      calc
        (r ^ (n + 1)) ^ 2 * ‖powerSum d lam (n + 1)‖ ^ 2
          ≤ 1 * ‖powerSum d lam (n + 1)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hr_pow1 (sq_nonneg _)
        _ = ‖powerSum d lam (n + 1)‖ ^ 2 := one_mul _
    exact (hstep1.trans hstep2).trans hstep3

/-- **Equality characterization for the `H^2(𝔻)` Dilogarithm Theorem**: when `1 ≤ d`,
`∀ j, ‖lam j‖ ≤ 1`, and `0 < ∏ j, ‖lam j‖ < 1`, equality holds in
`outerPowerSumEnergy_ge_realDilog` if and only if `outerPoly d lam` is the pure binomial
`1 + C ((outerPoly d lam).coeff d) * X ^ d`. -/
theorem outerPowerSumEnergy_eq_realDilog_iff {d : ℕ} (hd : 1 ≤ d) {lam : Fin d → ℂ}
    (hle1 : ∀ j : Fin d, ‖lam j‖ ≤ 1)
    (hρ0 : 0 < ∏ j : Fin d, ‖lam j‖) (hρ1 : (∏ j : Fin d, ‖lam j‖) < 1) :
    outerPowerSumEnergy d lam = realDilog ((∏ j : Fin d, ‖lam j‖) ^ 2) ↔
      outerPoly d lam = 1 + C ((outerPoly d lam).coeff d) * X ^ d := by
  constructor
  · intro heq
    set ρ : ℝ := ∏ j : Fin d, ‖lam j‖
    have hmem : lam ∈ outerDomain d ρ := ⟨hle1, rfl⟩
    have hmin : ∀ lam' ∈ outerDomain d ρ,
        outerPowerSumEnergy d lam ≤ outerPowerSumEnergy d lam' := by
      intro lam' hmem'
      rw [heq, ← hmem'.2]
      exact outerPowerSumEnergy_ge_realDilog hd hmem'.1
    exact (minimizer_outerPoly_eq_binomial hd hρ0 hρ1 hmem hmin).2
  · exact outerPowerSumEnergy_eq_realDilog_of_binomial hd lam

end TruthMines.HigherMahlerMeasure
