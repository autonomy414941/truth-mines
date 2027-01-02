module

public import TruthMines.Analysis.PolynomialDerivativeZeros.Statement

public import Mathlib.Topology.Order.IntermediateValue
import TruthMines.Analysis.PolynomialDerivativeZeros.Proof.HigherDerivativeRadius

/-!
# Universal `1 + 8 / (75 n)` Lower Bound for Higher-Derivative Sendov Radii (`s ≥ 2`)

Blagovest Sendov (*Serdica Math. J.* **28** (2002), Theorem 6, p. 295) proved qualitatively by
contradiction that for every `s ≥ 2` and `n ≥ s + 1`, the extremal higher-derivative Sendov radius
satisfies `ρ_{n, s} > 1`, using the trinomial `z^n - z - 1`.

This module upgrades Sendov's qualitative argument into an explicit, universal, derivative-free
algebraic lower bound valid for every `s ≥ 2` and `n > s`:

* By shifting the trinomial `z^n - z - 1` by `c = 4 / (25 n)` and rescaling by `r_+ - c`, where
  `r_+ ∈ (1, 3 / 2)` is the unique positive root of `t^n - t - 1 = 0`, we construct an explicit
  degree-`n` unit-disk polynomial `P_n` with a root at `1` whose `s`-th derivative (`2 ≤ s < n`)
  has all `n - s` zeros concentrated at the single point `-c / (r_+ - c)`.
* Consequently, for all `2 ≤ s < n`,
  `1 + 8 / (75 * n) < higherDerivSendovRadius n s` and
  `1 + 8 / (75 * n) < sendovNormalizedRadius n s`
  (and the same lower bound holds even for the distance from `1` to the convex hull `H(P_n^{(s)})`,
  since `H(P_n^{(s)})` is a singleton).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TruthMines.Analysis.PolynomialDerivativeZeros

open scoped Polynomial
open Polynomial

private lemma pow_sub_pow_eq_sub_mul_sum (x y : ℝ) :
    ∀ n : ℕ, x ^ n - y ^ n = (x - y) * ∑ k ∈ Finset.range n, x ^ k * y ^ (n - 1 - k)
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hsum :
          ∑ x_1 ∈ Finset.range n, x ^ x_1 * y ^ (n - x_1) =
            (∑ k ∈ Finset.range n, x ^ k * y ^ (n - 1 - k)) * y := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        have hexp : n - k = (n - 1 - k) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hsum, mul_add, ← mul_assoc, ← pow_sub_pow_eq_sub_mul_sum x y n]
      ring

/-- For `n ≥ 3`, `t^n - t - 1 = 0` has a real root `r_+` strictly between `1` and `3 / 2`. -/
theorem exists_trinomial_positive_root {n : ℕ} (hn : 3 ≤ n) :
    ∃ r_pos : ℝ, 1 < r_pos ∧ r_pos < (3 : ℝ) / 2 ∧ r_pos ^ n = r_pos + 1 := by
  let f : ℝ → ℝ := fun t => t ^ n - t - 1
  have hf_cont : ContinuousOn f (Set.Icc 1 ((3 : ℝ) / 2)) := by
    apply Continuous.continuousOn
    exact ((continuous_id.pow n).sub continuous_id).sub continuous_const
  have hf1 : f 1 < 0 := by
    dsimp [f]
    rw [one_pow]
    norm_num
  have hf32 : 0 < f ((3 : ℝ) / 2) := by
    dsimp [f]
    have hpow : ((3 : ℝ) / 2) ^ 3 ≤ ((3 : ℝ) / 2) ^ n :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hn
    linarith [show ((3 : ℝ) / 2) ^ 3 = (27 : ℝ) / 8 by norm_num]
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f ((3 : ℝ) / 2)) := ⟨hf1.le, hf32.le⟩
  obtain ⟨r_pos, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 3 / 2) hf_cont hmem
  rcases hr_mem with ⟨h1_le, hle_32⟩
  have h1_lt : 1 < r_pos := by
    apply lt_of_le_of_ne h1_le
    intro heq
    rw [← heq] at hr_eq
    linarith
  have hlt_32 : r_pos < (3 : ℝ) / 2 := by
    apply lt_of_le_of_ne hle_32
    intro heq
    rw [heq] at hr_eq
    linarith
  exact ⟨r_pos, h1_lt, hlt_32, by dsimp [f] at hr_eq; linarith⟩

/-- Every complex zero `z` of `z^n - z - 1 = 0` (`n ≥ 3`) lies in the shifted closed disk
`‖z - c‖ ≤ r_+ - c` where `c = 4 / (25 * n)` and `r_+ ∈ (1, 3 / 2)` satisfies `r_+^n = r_+ + 1`. -/
theorem trinomial_complex_root_shifted_disk {n : ℕ} (hn : 3 ≤ n)
    {r_pos : ℝ} (hr1 : 1 < r_pos) (hr32 : r_pos < (3 : ℝ) / 2) (hr_eq : r_pos ^ n = r_pos + 1)
    {z : ℂ} (hz : z ^ n = z + 1) :
    ‖z - (((4 : ℝ) / (25 * (n : ℝ)) : ℝ) : ℂ)‖ ≤ r_pos - (4 : ℝ) / (25 * (n : ℝ)) := by
  let r : ℝ := ‖z‖
  have hr_nn : 0 ≤ r := norm_nonneg z
  have hrn_le : r ^ n ≤ r + 1 := by
    calc
      r ^ n = ‖z ^ n‖ := (norm_pow z n).symm
      _ = ‖z + 1‖ := by rw [hz]
      _ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_add_le z 1
      _ = r + 1 := by simp [r]
  -- Step 1: r ≤ r_pos
  have hr_le : r ≤ r_pos := by
    by_contra hgt
    push Not at hgt
    have hsum_gt : (1 : ℝ) < ∑ k ∈ Finset.range n, r ^ k * r_pos ^ (n - 1 - k) := by
      have hterm_ge : ∀ k ∈ Finset.range n, (1 : ℝ) ≤ r ^ k * r_pos ^ (n - 1 - k) := by
        intro k _
        have h1 : (1 : ℝ) ≤ r ^ k := one_le_pow₀ (by linarith)
        have h2 : (1 : ℝ) ≤ r_pos ^ (n - 1 - k) := one_le_pow₀ hr1.le
        nlinarith
      have hle_sum : (n : ℝ) ≤ ∑ k ∈ Finset.range n, r ^ k * r_pos ^ (n - 1 - k) := by
        have := Finset.sum_le_sum hterm_ge
        simpa [Finset.sum_const, nsmul_eq_mul] using this
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hdiff := pow_sub_pow_eq_sub_mul_sum r r_pos n
    have hgt_sub : r - r_pos < r ^ n - r_pos ^ n := by
      rw [hdiff]
      nlinarith
    linarith
  -- Step 2: 2 * z.re = r^(2n) - r^2 - 1
  have h2re : 2 * z.re = (r ^ 2) ^ n - r ^ 2 - 1 := by
    have hns1 : Complex.normSq (z + 1) = r ^ 2 + 2 * z.re + 1 := by
      have hr2 : r ^ 2 = z.re * z.re + z.im * z.im := by
        dsimp [r]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      linarith
    have hns2 : Complex.normSq (z + 1) = (r ^ 2) ^ n := by
      rw [← hz, Complex.normSq_eq_norm_sq, norm_pow]
      dsimp [r]
      ring
    linarith
  have h2rpos : 2 * r_pos = (r_pos ^ 2) ^ n - r_pos ^ 2 - 1 := by
    have hsq : (r_pos ^ 2) ^ n = (r_pos ^ n) ^ 2 := by ring
    rw [hsq, hr_eq]
    ring
  -- Step 3: shifted norm squared comparison
  let c : ℝ := (4 : ℝ) / (25 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := by positivity
  have hc_lt1 : c < 1 := by
    dsimp [c]
    rw [div_lt_one (by positivity)]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrc_pos : 0 < r_pos - c := by linarith
  have hnorm_sq : ‖z - (c : ℂ)‖ ^ 2 = r ^ 2 - c * (2 * z.re) + c ^ 2 := by
    have hr2 : r ^ 2 = z.re * z.re + z.im * z.im := by
      dsimp [r]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    linarith
  have hdiff_sq :
      (r_pos - c) ^ 2 - ‖z - (c : ℂ)‖ ^ 2 =
        (r_pos ^ 2 - r ^ 2) *
          (1 + c - c * ∑ k ∈ Finset.range n, (r ^ 2) ^ k * (r_pos ^ 2) ^ (n - 1 - k)) := by
    rw [hnorm_sq, h2re]
    have hpow_diff := pow_sub_pow_eq_sub_mul_sum (r_pos ^ 2) (r ^ 2) n
    have hsum_symm :
        ∑ k ∈ Finset.range n, (r_pos ^ 2) ^ k * (r ^ 2) ^ (n - 1 - k) =
          ∑ k ∈ Finset.range n, (r ^ 2) ^ k * (r_pos ^ 2) ^ (n - 1 - k) := by
      rw [← Finset.sum_range_reflect (fun k => (r ^ 2) ^ k * (r_pos ^ 2) ^ (n - 1 - k)) n]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hidx : n - 1 - (n - 1 - k) = k := by omega
      rw [hidx, mul_comm]
    rw [hsum_symm] at hpow_diff
    linear_combination -c * h2rpos - c * hpow_diff
  have hr2_le : r ^ 2 ≤ r_pos ^ 2 := by nlinarith
  have hrpos2_ge1 : 1 ≤ r_pos ^ 2 := by nlinarith
  have hrpos2n_le : (r_pos ^ 2) ^ n ≤ (25 : ℝ) / 4 := by
    have hsq : (r_pos ^ 2) ^ n = (r_pos ^ n) ^ 2 := by ring
    rw [hsq, hr_eq]
    nlinarith
  have hgeom_ub :
      c * ∑ k ∈ Finset.range n, (r ^ 2) ^ k * (r_pos ^ 2) ^ (n - 1 - k) ≤ 1 := by
    have hterm :
        ∀ k ∈ Finset.range n,
          (r ^ 2) ^ k * (r_pos ^ 2) ^ (n - 1 - k) ≤ (25 : ℝ) / 4 := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h1 : (r ^ 2) ^ k ≤ (r_pos ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg r) hr2_le k
      have h2 : (r_pos ^ 2) ^ k * (r_pos ^ 2) ^ (n - 1 - k) = (r_pos ^ 2) ^ (n - 1) := by
        rw [← pow_add, show k + (n - 1 - k) = n - 1 by omega]
      have h3 : (r_pos ^ 2) ^ (n - 1) ≤ (r_pos ^ 2) ^ n :=
        pow_le_pow_right₀ hrpos2_ge1 (by omega)
      have hmul : (r ^ 2) ^ k * (r_pos ^ 2) ^ (n - 1 - k) ≤
          (r_pos ^ 2) ^ k * (r_pos ^ 2) ^ (n - 1 - k) :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (sq_nonneg r_pos) _)
      linarith
    have hsum_le :
        ∑ k ∈ Finset.range n, (r ^ 2) ^ k * (r_pos ^ 2) ^ (n - 1 - k) ≤
          (n : ℝ) * ((25 : ℝ) / 4) := by
      have := Finset.sum_le_sum hterm
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    calc
      c * ∑ k ∈ Finset.range n, (r ^ 2) ^ k * (r_pos ^ 2) ^ (n - 1 - k) ≤
          c * ((n : ℝ) * ((25 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hsum_le hc_pos.le
      _ = 1 := by
        dsimp [c]
        field_simp [hn_pos.ne']
  have hdiff_nn : 0 ≤ (r_pos - c) ^ 2 - ‖z - (c : ℂ)‖ ^ 2 := by
    rw [hdiff_sq]
    exact mul_nonneg (by linarith) (by linarith)
  nlinarith [norm_nonneg (z - (c : ℂ))]

/-- For every `s ≥ 2` and `n > s`, there exists an explicit degree-`n` unit-disk polynomial `P`
with `P.IsRoot 1` whose `s`-th derivative has a unique root `ζ_*` (of multiplicity `n - s`),
satisfying `1 + 8 / (75 * n) < ‖1 - ζ_*‖ = minHigherDerivDist s P 1`. -/
theorem exists_shifted_trinomial_lower_bound {n s : ℕ} (hs2 : 2 ≤ s) (hsn : s < n) :
    ∃ P : ℂ[X], IsUnitDiskPoly n P ∧ P.IsRoot 1 ∧
      (∃ ζ_star : ℂ,
        (∀ ζ : ℂ, (higherDeriv s P).IsRoot ζ ↔ ζ = ζ_star) ∧
        1 + (8 : ℝ) / (75 * (n : ℝ)) < ‖(1 : ℂ) - ζ_star‖) ∧
      1 + (8 : ℝ) / (75 * (n : ℝ)) < minHigherDerivDist s P 1 := by
  have hn3 : 3 ≤ n := by omega
  obtain ⟨r_pos, hr1, hr32, hr_eq⟩ := exists_trinomial_positive_root hn3
  let c : ℝ := (4 : ℝ) / (25 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := by positivity
  have hc_lt1 : c < 1 := by
    dsimp [c]
    rw [div_lt_one (by positivity)]
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hrc_pos : 0 < r_pos - c := by linarith
  let u : ℂ := ((r_pos - c : ℝ) : ℂ)
  let cC : ℂ := (c : ℂ)
  have hu_ne : u ≠ 0 := Complex.ofReal_ne_zero.mpr hrc_pos.ne'
  have hu_norm : ‖u‖ = r_pos - c := by
    dsimp [u]
    rw [Complex.norm_real, Real.norm_of_nonneg hrc_pos.le]
  let T : ℂ[X] := X ^ n - X - 1
  have hT_deg : T.natDegree = n := by
    dsimp [T]
    rw [show (1 : ℂ[X]) = C 1 from C_1.symm, natDegree_sub_C]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; omega),
      natDegree_X_pow]
  let P : ℂ[X] := T.comp (C u * X + C cC)
  have hP_deg : P.natDegree = n := by
    dsimp [P]
    rw [natDegree_comp, natDegree_add_C, natDegree_C_mul hu_ne, natDegree_X, mul_one, hT_deg]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hP_deg
    omega
  have hP_unit : IsUnitDiskPoly n P := by
    refine ⟨hP_ne, hP_deg, ?_⟩
    intro w hw
    have hTw : (u * w + cC) ^ n = (u * w + cC) + 1 := by
      have h0 : eval (u * w + cC) T = 0 := by
        simpa [P, IsRoot.def, eval_comp, eval_add, eval_mul, eval_C, eval_X] using hw
      dsimp [T] at h0
      simp only [eval_sub, eval_pow, eval_X, eval_one] at h0
      exact sub_eq_zero.mp (by linear_combination h0)
    have hdisk := trinomial_complex_root_shifted_disk hn3 hr1 hr32 hr_eq hTw
    have hsub : (u * w + cC) - cC = u * w := by ring
    rw [show (((4 : ℝ) / (25 * (n : ℝ)) : ℝ) : ℂ) = cC from rfl, hsub, norm_mul, hu_norm] at hdisk
    exact le_of_mul_le_mul_left (by simpa using hdisk) hrc_pos
  have hP_root1 : P.IsRoot 1 := by
    rw [IsRoot.def]
    dsimp [P, T]
    simp only [eval_comp, eval_sub, eval_pow, eval_add, eval_mul, eval_C, eval_X, eval_one, mul_one]
    have huc : u + cC = (r_pos : ℂ) := by
      dsimp [u, cC]
      push_cast
      ring
    rw [huc]
    have hrc : (r_pos : ℂ) ^ n - (r_pos : ℂ) - 1 = (((r_pos ^ n - r_pos - 1 : ℝ) : ℂ)) := by
      push_cast
      rfl
    rw [hrc, show r_pos ^ n - r_pos - 1 = 0 by linarith, Complex.ofReal_zero]
  -- Higher derivative of T for s ≥ 2 vanishes only at 0
  have hderiv_X : higherDeriv s (X : ℂ[X]) = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs2
    rw [show k + 2 = (k + 1) + 1 by omega, higherDeriv_succ', derivative_X, ← C_1,
      higherDeriv_C (by omega)]
  have hderiv_T :
      higherDeriv s T = C (∏ k ∈ Finset.range s, ((n - k : ℕ) : ℂ)) * X ^ (n - s) := by
    dsimp [T]
    rw [show (1 : ℂ[X]) = C 1 from C_1.symm, higherDeriv_sub, higherDeriv_sub,
      higherDeriv_X_pow n (Nat.le_of_lt hsn), hderiv_X, higherDeriv_C (by omega),
      sub_zero, sub_zero]
  have hprod_ne : (∏ k ∈ Finset.range s, ((n - k : ℕ) : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    rw [Finset.mem_range] at hk
    exact_mod_cast (by omega : n - k ≠ 0)
  let ζ_star : ℂ := -cC / u
  have hroot_P_iff : ∀ ζ : ℂ, (higherDeriv s P).IsRoot ζ ↔ ζ = ζ_star := by
    intro ζ
    dsimp [P]
    rw [higherDeriv_comp_C_mul_X_add_C, hderiv_T, IsRoot.def]
    simp only [eval_mul, eval_C, eval_comp, eval_pow, eval_add, eval_X]
    rw [mul_eq_zero, or_iff_right (pow_ne_zero s hu_ne), mul_eq_zero, or_iff_right hprod_ne,
      pow_eq_zero_iff (by omega : n - s ≠ 0)]
    constructor
    · intro h0
      dsimp [ζ_star]
      rw [eq_div_iff hu_ne]
      linear_combination h0
    · rintro rfl
      dsimp [ζ_star]
      field_simp [hu_ne]
      ring
  have hdist_eq : ‖(1 : ℂ) - ζ_star‖ = r_pos / (r_pos - c) := by
    have hreal : (1 : ℝ) - (-c / (r_pos - c)) = r_pos / (r_pos - c) := by
      field_simp [hrc_pos.ne']
      ring
    have hval : (1 : ℂ) - ζ_star = (((r_pos / (r_pos - c) : ℝ) : ℂ)) := by
      rw [← hreal]
      dsimp [ζ_star, u, cC]
      push_cast
      rfl
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hdist_gt : 1 + (8 : ℝ) / (75 * (n : ℝ)) < ‖(1 : ℂ) - ζ_star‖ := by
    rw [hdist_eq]
    have hsplit : r_pos / (r_pos - c) = 1 + c / (r_pos - c) := by
      field_simp [hrc_pos.ne']
      ring
    rw [hsplit]
    have hlt_denom : r_pos - c < (3 : ℝ) / 2 := by linarith
    have hdiv_gt : c / ((3 : ℝ) / 2) < c / (r_pos - c) :=
      div_lt_div_of_pos_left hc_pos hrc_pos hlt_denom
    have hc32 : c / ((3 : ℝ) / 2) = (8 : ℝ) / (75 * (n : ℝ)) := by
      dsimp [c]
      ring
    linarith
  have hmin_eq : minHigherDerivDist s P 1 = ‖(1 : ℂ) - ζ_star‖ := by
    have hset :
        {d : ℝ | ∃ ζ : ℂ, (higherDeriv s P).IsRoot ζ ∧ d = ‖(1 : ℂ) - ζ‖} =
          {‖(1 : ℂ) - ζ_star‖} := by
      ext d
      simp only [Set.mem_singleton_iff]
      change (∃ ζ : ℂ, (higherDeriv s P).IsRoot ζ ∧ d = ‖(1 : ℂ) - ζ‖) ↔ d = ‖(1 : ℂ) - ζ_star‖
      simp only [hroot_P_iff]
      constructor
      · rintro ⟨ζ, rfl, rfl⟩
        rfl
      · rintro rfl
        exact ⟨ζ_star, rfl, rfl⟩
    unfold minHigherDerivDist
    rw [hset, csInf_singleton]
  refine ⟨P, hP_unit, hP_root1, ⟨ζ_star, hroot_P_iff, hdist_gt⟩, ?_⟩
  rwa [hmin_eq]

/-- **Explicit `1 + 8 / (75 n)` Lower Bound for `higherDerivSendovRadius`** (quantifying Sendov 2002,
Theorem 6): for every `s ≥ 2` and `n > s`, `1 + 8 / (75 * n) < higherDerivSendovRadius n s`. -/
theorem one_add_inv_linear_lt_higherDerivSendovRadius {n s : ℕ} (hs2 : 2 ≤ s) (hsn : s < n) :
    1 + (8 : ℝ) / (75 * (n : ℝ)) < higherDerivSendovRadius n s := by
  obtain ⟨P, hP_unit, hP_root1, _, hgt⟩ := exists_shifted_trinomial_lower_bound hs2 hsn
  refine lt_of_lt_of_le hgt ?_
  apply le_csSup (bddAbove_higherDerivSendovSet n s hsn)
  exact ⟨P, 1, hP_unit, hP_root1, rfl⟩

/-- **Explicit `1 + 8 / (75 n)` Lower Bound for `sendovNormalizedRadius`** (quantifying Sendov 2002,
Theorem 6): for every `s ≥ 2` and `n > s`, `1 + 8 / (75 * n) < sendovNormalizedRadius n s`. -/
theorem one_add_inv_linear_lt_sendovNormalizedRadius {n s : ℕ} (hs2 : 2 ≤ s) (hsn : s < n) :
    1 + (8 : ℝ) / (75 * (n : ℝ)) < sendovNormalizedRadius n s := by
  rw [sendovNormalizedRadius_eq_higherDerivSendovRadius (by omega) hsn]
  exact one_add_inv_linear_lt_higherDerivSendovRadius hs2 hsn

end TruthMines.Analysis.PolynomialDerivativeZeros
