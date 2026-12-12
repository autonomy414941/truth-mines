import TruthMines.LonelyRunnerSpectralGap.TrigIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false

/-!
# Supercritical Riesz-Weight Surplus, Loneliness Threshold Surplus, and Lacunary Measure Bounds

For all `k = m + 1 ≥ 3` ordered positive integer speeds `0 < v₀ < v₁ < ⋯ < v_m` without odd signed
relations, real trigonometric minorants supported on `{-1, 0, 1}^k` have maximum constant term
`2^{-k} max(1 - W, 0)` where `W = ∑_{i < k} tan²(π δ_i)` (Yi–Gill–Kim–Bu, `arXiv:2610.40694v3`,
Proposition 18.1), vanishing at the critical baseline `δ₀(k) = (1 / π) arctan(1 / √k)` (`W = 1`):

* Yi–Gill–Kim–Bu (`arXiv:2610.40694v3`, Theorem 18.2, Dec 2026) crossed `W = 1` on integer orbits,
  proving `|Ω(v, δ)| ≥ c_k - (W - 1)` and `ML(v) ≥ (1 / π) arctan √((1 + c_k) / k)` with
  `c_k = (h_k / (2k + 1)) sin^{2k-2}(π a_k) = Θ(8^{-k} k^{-3k + 3/2})`.
* Jung (`doi:10.5281/zenodo.24979345`, Dec 2026) retained the `2^{-k}` Riesz factor on `W - 1`,
  obtaining `ML(v) ≥ (1 / π) arctan √((1 + 2^k C_k) / k)` with
  `2^k C_k ≤ h_k (9 / 32)^{k-1} / (2k + 1) = O(k^{-1/2} (9 / 32)^k)`.

By combining support-`2` exclusion (`signed_relation_even_card_ge_four`, so every nonzero
`{-1, 0, 1}`-relation has even support `|S| ≥ 4`) with an explicit period-`1 / (k - 1)` cubic
trigonometric minorant `cubicGapPoly` on the fastest-runner indicator gap `1_{Ω} - Φ_w`, whose
harmonics `k - 1, 2(k - 1), 3(k - 1)` lie strictly inside `fastest_runner_spectral_gap`, this
module proves and sharply separates the three asymptotic scales:

1. **Supercritical Riesz-Weight Surplus `ΔW = Θ(k^{-3})` (`weightSurplus_tan_sq_sub_one`,
   `weightSurplus_max_loneliness`)**:
   At `δ = weightSurplusLonelinessThreshold (k - 1) = (1 / π) arctan √((1 + 1 / (16 k (k - 1)²)) / k)`,
   the total Riesz weight exceeds `1` by `ΔW = k tan²(π δ) - 1 = 1 / (16 k (k - 1)²)`, yet
   `|goodTimesOpen v δ| > 0`, improving the `W - 1` surplus from `Θ(8^{-k} k^{-3k + 3/2})`
   (Yi–Gill–Kim–Bu) and `O(k^{-1/2} (9 / 32)^k)` (Jung) to `Θ(k^{-3})`.
2. **Simultaneous Loneliness Threshold Surplus `Δδ = Θ(k^{-7/2})`
   (`weightSurplusLonelinessThreshold_sub_baseline_bounds`)**:
   Because `(d / dW) ((1 / π) arctan √(W / k))|_{W = 1} = √k / (2π (k + 1)) = Θ(k^{-1/2})`, the
   resulting gain in `δ` itself over `baselineLonelinessThreshold k = (1 / π) arctan(1 / √k)` is
   strictly smaller than `k^{-3}`, bounded on both sides by
   `1 / (96 π k (k - 1)² √k) ≤ Δδ ≤ 1 / (32 π k (k - 1)² √k)`.
3. **Actual Good-Times Lebesgue Measure: `2^{-k}` Riesz Lower Bound vs. Lacunary Dyadic
   Exponential Upper Bound (`cubicGap_good_times_measure_bound`, `baseline_good_times_measure_ge`,
   `dyadicLacunarySpeeds_goodTimesOpen_measure_le`, `exists_dissociated_goodTimesOpen_measure_le_exp`)**:
   The measure lower bound `|goodTimesOpen v δ| ≥ 2^{-k} (2 q₀(k - 1, δ) - (k tan²(π δ) - 1))`
   carries the exponential factor `2^{-k}` (giving `≥ 2^{-k} / (16 k (k - 1)²)` at `W = 1`). No
   polynomial-in-`k` lower bound for `|goodTimesOpen v δ|` can hold at `δ asymp 1 / √k`: for
   lacunary dyadic speeds `v_j = 2^{h j}` (`h = ⌈log₂(1 / δ)⌉`), which are dissociated (no signed
   relations at all), avoiding all-zero and all-one disjoint `h`-bit blocks forces
   `|goodTimesOpen v δ| ≤ (1 - 2 · 2^{-h})^k ≤ (1 - δ)^k ≤ exp(-k δ)` (at most
   `exp(-√k / (2π))` at `δ₀(k)`).
-/

namespace TruthMines.LonelyRunnerSpectralGap

open scoped BigOperators
open MeasureTheory Set

/-! ### Elementary multiple-angle sine bound and period-`1 / m` cubic indicator-gap minorant -/

lemma abs_sin_nat_mul_le (M : ℕ) (θ : ℝ) :
    |Real.sin ((M : ℝ) * θ)| ≤ (M : ℝ) * |Real.sin θ| := by
  induction M with
  | zero => simp
  | succ M ih =>
    have harg : ((M + 1 : ℕ) : ℝ) * θ = (M : ℝ) * θ + θ := by push_cast; ring
    rw [harg, Real.sin_add]
    calc
      |Real.sin ((M : ℝ) * θ) * Real.cos θ + Real.cos ((M : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((M : ℝ) * θ) * Real.cos θ| + |Real.cos ((M : ℝ) * θ) * Real.sin θ| :=
          abs_add_le _ _
      _ = |Real.sin ((M : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((M : ℝ) * θ)| * |Real.sin θ| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((M : ℝ) * θ)| * 1 + 1 * |Real.sin θ| :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ ≤ ((M : ℝ) * |Real.sin θ|) * 1 + 1 * |Real.sin θ| := by linarith
      _ = ((M + 1 : ℕ) : ℝ) * |Real.sin θ| := by push_cast; ring

lemma neg_one_pow_sq (m : ℕ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ (-1 : ℝ) m, mul_pow]
    linear_combination ih

lemma abs_neg_one_pow_mul_cos_le_one (m : ℕ) (θ : ℝ) :
    |(-1 : ℝ) ^ m * Real.cos θ| ≤ 1 := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact Real.abs_cos_le_one θ

/-- Period-`1 / m` cubic cosine minorant of the fastest-runner indicator-gap envelope:
`Q_m(δ, y) = (tan²(π δ) / (8 m²)) (cos(2π m y) - cos(2π m δ))² (1 - (-1)^m cos(2π m y))`. -/
noncomputable def cubicGapPoly (m : ℕ) (δ y : ℝ) : ℝ :=
  (Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) *
    (Real.cos (2 * Real.pi * (m : ℝ) * y) - Real.cos (2 * Real.pi * (m : ℝ) * δ)) ^ 2 *
    (1 - (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * y))

/-- Constant Fourier term `q₀(m, δ) = ∫₀¹ Q_m(δ, y) dy`. -/
noncomputable def cubicGapMean (m : ℕ) (δ : ℝ) : ℝ :=
  (Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) *
    ((Real.cos (2 * Real.pi * (m : ℝ) * δ) + (-1 : ℝ) ^ m / 2) ^ 2 + 1 / 4)

lemma cubicGapPoly_nonneg (m : ℕ) (δ y : ℝ) : 0 ≤ cubicGapPoly m δ y := by
  unfold cubicGapPoly
  have h1 : 0 ≤ Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have h2 : 0 ≤ 1 - (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * y) := by
    have habs := abs_neg_one_pow_mul_cos_le_one m (2 * Real.pi * (m : ℝ) * y)
    linarith [(abs_le.mp habs).2]
  exact mul_nonneg (mul_nonneg h1 (sq_nonneg _)) h2

lemma two_mul_cubicGapMean_ge {m : ℕ} (hm : 1 ≤ m) (δ : ℝ) :
    Real.tan (Real.pi * δ) ^ 2 / (16 * (m : ℝ) ^ 2) ≤ 2 * cubicGapMean m δ := by
  unfold cubicGapMean
  have hm_pos : 0 < (m : ℝ) ^ 2 := by positivity
  have hsq : 0 ≤ (Real.cos (2 * Real.pi * (m : ℝ) * δ) + (-1 : ℝ) ^ m / 2) ^ 2 := sq_nonneg _
  have hw_nn : 0 ≤ Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hstep :
      2 * ((Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) * (1 / 4)) ≤
        2 * ((Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) *
          ((Real.cos (2 * Real.pi * (m : ℝ) * δ) + (-1 : ℝ) ^ m / 2) ^ 2 + 1 / 4)) := by
    nlinarith
  have heq :
      2 * ((Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) * (1 / 4)) =
        Real.tan (Real.pi * δ) ^ 2 / (16 * (m : ℝ) ^ 2) := by
    ring
  linarith

lemma cos_two_pi_nat_mul_eq_distInt (m : ℕ) (y : ℝ) :
    Real.cos (2 * Real.pi * (m : ℝ) * y) = Real.cos (2 * Real.pi * (m : ℝ) * distInt y) := by
  rcases exists_abs_sub_int_eq_distInt y with ⟨z, hz⟩
  have hshift :
      Real.cos (2 * Real.pi * (m : ℝ) * y) =
        Real.cos (2 * Real.pi * (m : ℝ) * (y - (z : ℝ))) := by
    have harg :
        2 * Real.pi * (m : ℝ) * y =
          2 * Real.pi * (m : ℝ) * (y - (z : ℝ)) + ((m : ℤ) * z : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  rw [hshift, ← hz]
  rcases le_total 0 (y - (z : ℝ)) with hpos | hneg
  · rw [abs_of_nonneg hpos]
  · rw [abs_of_nonpos hneg]
    have hneg_arg :
        2 * Real.pi * (m : ℝ) * -(y - (z : ℝ)) = -(2 * Real.pi * (m : ℝ) * (y - (z : ℝ))) := by
      ring
    rw [hneg_arg, Real.cos_neg]

/-- Global envelope inequality `Q_m(δ, y) ≤ tan²(π δ) cos²(π y)` valid for all `y : ℝ`. -/
lemma cubicGapPoly_le_tan_sq_mul_cos_sq {m : ℕ} (hm : 1 ≤ m) (δ y : ℝ) :
    cubicGapPoly m δ y ≤ Real.tan (Real.pi * δ) ^ 2 * Real.cos (Real.pi * y) ^ 2 := by
  unfold cubicGapPoly
  let z : ℝ := y - 1 / 2
  have hcos_y : Real.cos (Real.pi * y) ^ 2 = Real.sin (Real.pi * z) ^ 2 := by
    have harg : Real.pi * y = Real.pi * z + Real.pi / 2 := by dsimp [z]; ring
    rw [harg, Real.cos_add_pi_div_two, neg_sq]
  have hfactor :
      1 - (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * y) =
        2 * Real.sin ((m : ℝ) * (Real.pi * z)) ^ 2 := by
    have harg :
        2 * Real.pi * (m : ℝ) * y =
          2 * ((m : ℝ) * (Real.pi * z)) + ((m : ℤ) : ℝ) * Real.pi := by
      dsimp [z]; push_cast; ring
    rw [harg, Real.cos_add_int_mul_pi]
    have hzp : (-1 : ℝ) ^ (m : ℤ) = (-1 : ℝ) ^ m := zpow_natCast (-1 : ℝ) m
    rw [hzp, ← mul_assoc, ← sq, neg_one_pow_sq m, one_mul, Real.cos_two_mul]
    linear_combination -2 * Real.sin_sq_add_cos_sq ((m : ℝ) * (Real.pi * z))
  have hsin_mul_sq :
      Real.sin ((m : ℝ) * (Real.pi * z)) ^ 2 ≤ (m : ℝ) ^ 2 * Real.sin (Real.pi * z) ^ 2 := by
    have habs := abs_sin_nat_mul_le m (Real.pi * z)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [mul_pow, sq_abs] using hsq
  have hdiff_sq :
      (Real.cos (2 * Real.pi * (m : ℝ) * y) - Real.cos (2 * Real.pi * (m : ℝ) * δ)) ^ 2 ≤ 4 := by
    have h1 := Real.neg_one_le_cos (2 * Real.pi * (m : ℝ) * y)
    have h2 := Real.cos_le_one (2 * Real.pi * (m : ℝ) * y)
    have h3 := Real.neg_one_le_cos (2 * Real.pi * (m : ℝ) * δ)
    have h4 := Real.cos_le_one (2 * Real.pi * (m : ℝ) * δ)
    nlinarith
  have hprod_le :
      (Real.cos (2 * Real.pi * (m : ℝ) * y) - Real.cos (2 * Real.pi * (m : ℝ) * δ)) ^ 2 *
        (1 - (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * y)) ≤
      8 * (m : ℝ) ^ 2 * Real.cos (Real.pi * y) ^ 2 := by
    rw [hfactor, hcos_y]
    have h2sin_nn : 0 ≤ 2 * Real.sin ((m : ℝ) * (Real.pi * z)) ^ 2 := by positivity
    calc
      (Real.cos (2 * Real.pi * (m : ℝ) * y) - Real.cos (2 * Real.pi * (m : ℝ) * δ)) ^ 2 *
          (2 * Real.sin ((m : ℝ) * (Real.pi * z)) ^ 2)
        ≤ 4 * (2 * Real.sin ((m : ℝ) * (Real.pi * z)) ^ 2) :=
          mul_le_mul_of_nonneg_right hdiff_sq h2sin_nn
      _ ≤ 4 * (2 * ((m : ℝ) ^ 2 * Real.sin (Real.pi * z) ^ 2)) := by linarith
      _ = 8 * (m : ℝ) ^ 2 * Real.sin (Real.pi * z) ^ 2 := by ring
  have hm_ne : (8 * (m : ℝ) ^ 2) ≠ 0 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  have hw_nn : 0 ≤ Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2) :=
    div_nonneg (sq_nonneg _) (by positivity)
  calc
    (Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) *
        (Real.cos (2 * Real.pi * (m : ℝ) * y) - Real.cos (2 * Real.pi * (m : ℝ) * δ)) ^ 2 *
        (1 - (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * y))
      = (Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) *
          ((Real.cos (2 * Real.pi * (m : ℝ) * y) - Real.cos (2 * Real.pi * (m : ℝ) * δ)) ^ 2 *
            (1 - (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * y))) := by ring
    _ ≤ (Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) *
          (8 * (m : ℝ) ^ 2 * Real.cos (Real.pi * y) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod_le hw_nn
    _ = Real.tan (Real.pi * δ) ^ 2 * Real.cos (Real.pi * y) ^ 2 := by
        rw [← mul_assoc, div_mul_cancel₀ _ hm_ne]

lemma cos_two_mul_sub_cos_two_mul (A B : ℝ) :
    Real.cos (2 * A) - Real.cos (2 * B) = 2 * Real.sin (B - A) * Real.sin (B + A) := by
  rw [Real.cos_two_mul, Real.cos_two_mul, Real.sin_sub, Real.sin_add]
  linear_combination
    2 * Real.cos B ^ 2 * Real.sin_sq_add_cos_sq A -
    2 * Real.cos A ^ 2 * Real.sin_sq_add_cos_sq B

/-- Near-origin envelope inequality `Q_m(δ, y) ≤ tan²(π δ) cos²(π y) - sin²(π y)` valid whenever
`1 ≤ m`, `0 ≤ δ ≤ 1 / 4`, and `distInt y ≤ δ`. -/
lemma cubicGapPoly_le_tan_sq_mul_cos_sq_sub_sin_sq {m : ℕ} (hm : 1 ≤ m)
    {δ y : ℝ} (hδ : δ ≤ 1 / 4) (hy : distInt y ≤ δ) :
    cubicGapPoly m δ y ≤
      Real.tan (Real.pi * δ) ^ 2 * Real.cos (Real.pi * y) ^ 2 - Real.sin (Real.pi * y) ^ 2 := by
  let t : ℝ := distInt y
  have ht0 : 0 ≤ t := distInt_nonneg y
  have htδ : t ≤ δ := hy
  have hδ0 : 0 ≤ δ := le_trans ht0 htδ
  have hQ_eq : cubicGapPoly m δ y = cubicGapPoly m δ t := by
    unfold cubicGapPoly
    rw [cos_two_pi_nat_mul_eq_distInt m y]
  rw [hQ_eq, cos_sq_pi_eq_cos_sq_pi_distInt y, sin_sq_pi_eq_sin_sq_pi_distInt y]
  change cubicGapPoly m δ t ≤
    Real.tan (Real.pi * δ) ^ 2 * Real.cos (Real.pi * t) ^ 2 - Real.sin (Real.pi * t) ^ 2
  unfold cubicGapPoly
  -- Bound `(cos(2π m t) - cos(2π m δ))²` by `4 m sin(π (δ - t))`
  have hdiff_id :
      Real.cos (2 * Real.pi * (m : ℝ) * t) - Real.cos (2 * Real.pi * (m : ℝ) * δ) =
        2 * Real.sin ((m : ℝ) * (Real.pi * (δ - t))) *
          Real.sin ((m : ℝ) * (Real.pi * (δ + t))) := by
    have h1 : 2 * Real.pi * (m : ℝ) * t = 2 * ((m : ℝ) * Real.pi * t) := by ring
    have h2 : 2 * Real.pi * (m : ℝ) * δ = 2 * ((m : ℝ) * Real.pi * δ) := by ring
    have hsub : (m : ℝ) * Real.pi * δ - (m : ℝ) * Real.pi * t = (m : ℝ) * (Real.pi * (δ - t)) := by
      ring
    have hadd : (m : ℝ) * Real.pi * δ + (m : ℝ) * Real.pi * t = (m : ℝ) * (Real.pi * (δ + t)) := by
      ring
    rw [h1, h2, cos_two_mul_sub_cos_two_mul, hsub, hadd]
  have hsin_sub_nn : 0 ≤ Real.sin (Real.pi * (δ - t)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have habs1 :
      |Real.cos (2 * Real.pi * (m : ℝ) * t) - Real.cos (2 * Real.pi * (m : ℝ) * δ)| ≤
        2 * (m : ℝ) * Real.sin (Real.pi * (δ - t)) := by
    rw [hdiff_id, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      2 * |Real.sin ((m : ℝ) * (Real.pi * (δ - t)))| *
          |Real.sin ((m : ℝ) * (Real.pi * (δ + t)))|
        ≤ 2 * |Real.sin ((m : ℝ) * (Real.pi * (δ - t)))| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ = 2 * |Real.sin ((m : ℝ) * (Real.pi * (δ - t)))| := mul_one _
      _ ≤ 2 * ((m : ℝ) * |Real.sin (Real.pi * (δ - t))|) :=
          mul_le_mul_of_nonneg_left (abs_sin_nat_mul_le m _) (by norm_num)
      _ = 2 * (m : ℝ) * Real.sin (Real.pi * (δ - t)) := by
          rw [abs_of_nonneg hsin_sub_nn]; ring
  have habs2 :
      |Real.cos (2 * Real.pi * (m : ℝ) * t) - Real.cos (2 * Real.pi * (m : ℝ) * δ)| ≤ 2 := by
    rw [hdiff_id, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      2 * |Real.sin ((m : ℝ) * (Real.pi * (δ - t)))| *
          |Real.sin ((m : ℝ) * (Real.pi * (δ + t)))|
        ≤ 2 * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num))
            (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
      _ = 2 := by ring
  have hsq_le :
      (Real.cos (2 * Real.pi * (m : ℝ) * t) - Real.cos (2 * Real.pi * (m : ℝ) * δ)) ^ 2 ≤
        4 * (m : ℝ) * Real.sin (Real.pi * (δ - t)) := by
    rw [← sq_abs, sq]
    calc
      |Real.cos (2 * Real.pi * (m : ℝ) * t) - Real.cos (2 * Real.pi * (m : ℝ) * δ)| *
          |Real.cos (2 * Real.pi * (m : ℝ) * t) - Real.cos (2 * Real.pi * (m : ℝ) * δ)|
        ≤ (2 * (m : ℝ) * Real.sin (Real.pi * (δ - t))) * 2 :=
          mul_le_mul habs1 habs2 (abs_nonneg _) (mul_nonneg (by positivity) hsin_sub_nn)
      _ = 4 * (m : ℝ) * Real.sin (Real.pi * (δ - t)) := by ring
  have h1mu_le : 1 - (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * t) ≤ 2 := by
    have habs := abs_neg_one_pow_mul_cos_le_one m (2 * Real.pi * (m : ℝ) * t)
    linarith [(abs_le.mp habs).1]
  have h1mu_nn : 0 ≤ 1 - (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * t) := by
    have habs := abs_neg_one_pow_mul_cos_le_one m (2 * Real.pi * (m : ℝ) * t)
    linarith [(abs_le.mp habs).2]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hQ_mid :
      (Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) *
        (Real.cos (2 * Real.pi * (m : ℝ) * t) - Real.cos (2 * Real.pi * (m : ℝ) * δ)) ^ 2 *
        (1 - (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * t)) ≤
      (Real.tan (Real.pi * δ) ^ 2 / (m : ℝ)) * Real.sin (Real.pi * (δ - t)) := by
    have hprod :
        (Real.cos (2 * Real.pi * (m : ℝ) * t) - Real.cos (2 * Real.pi * (m : ℝ) * δ)) ^ 2 *
          (1 - (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * t)) ≤
        8 * (m : ℝ) * Real.sin (Real.pi * (δ - t)) := by
      calc
        (Real.cos (2 * Real.pi * (m : ℝ) * t) - Real.cos (2 * Real.pi * (m : ℝ) * δ)) ^ 2 *
            (1 - (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * t))
          ≤ (4 * (m : ℝ) * Real.sin (Real.pi * (δ - t))) * 2 :=
            mul_le_mul hsq_le h1mu_le h1mu_nn (mul_nonneg (by positivity) hsin_sub_nn)
        _ = 8 * (m : ℝ) * Real.sin (Real.pi * (δ - t)) := by ring
    have hw_nn : 0 ≤ Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2) :=
      div_nonneg (sq_nonneg _) (by positivity)
    calc
      (Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) *
          (Real.cos (2 * Real.pi * (m : ℝ) * t) - Real.cos (2 * Real.pi * (m : ℝ) * δ)) ^ 2 *
          (1 - (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * t))
        = (Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) *
            ((Real.cos (2 * Real.pi * (m : ℝ) * t) - Real.cos (2 * Real.pi * (m : ℝ) * δ)) ^ 2 *
              (1 - (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * t))) := by ring
      _ ≤ (Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) *
            (8 * (m : ℝ) * Real.sin (Real.pi * (δ - t))) :=
          mul_le_mul_of_nonneg_left hprod hw_nn
      _ = (Real.tan (Real.pi * δ) ^ 2 / (m : ℝ)) * Real.sin (Real.pi * (δ - t)) := by
          field_simp [hm_ne]
  -- Compare `(tan²(π δ) / m) sin(π (δ - t))` against `tan²(π δ) cos²(π t) - sin²(π t)`
  have hcosδ_pos : 0 < Real.cos (Real.pi * δ) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  have hcosδ_ne : Real.cos (Real.pi * δ) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hcosδ_pos)
  have hrhs_id :
      Real.tan (Real.pi * δ) ^ 2 * Real.cos (Real.pi * t) ^ 2 - Real.sin (Real.pi * t) ^ 2 =
        (Real.sin (Real.pi * (δ + t)) / Real.cos (Real.pi * δ) ^ 2) *
          Real.sin (Real.pi * (δ - t)) := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have hnum :
        Real.sin (Real.pi * δ) ^ 2 * Real.cos (Real.pi * t) ^ 2 -
            Real.cos (Real.pi * δ) ^ 2 * Real.sin (Real.pi * t) ^ 2 =
          Real.sin (Real.pi * (δ + t)) * Real.sin (Real.pi * (δ - t)) := by
      have hp : Real.pi * (δ + t) = Real.pi * δ + Real.pi * t := by ring
      have hm_arg : Real.pi * (δ - t) = Real.pi * δ - Real.pi * t := by ring
      rw [hp, hm_arg, Real.sin_add, Real.sin_sub]
      ring
    field_simp [hcosδ_ne]
    exact hnum
  have hsinδ_nn : 0 ≤ Real.sin (Real.pi * δ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hsinδ_le_add : Real.sin (Real.pi * δ) ≤ Real.sin (Real.pi * (δ + t)) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsinδ_div_m : Real.sin (Real.pi * δ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm_pos]
    exact le_trans (Real.sin_le_one _) hm_ge_one
  have hcoeff_le :
      Real.tan (Real.pi * δ) ^ 2 / (m : ℝ) ≤
        Real.sin (Real.pi * (δ + t)) / Real.cos (Real.pi * δ) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have hsplit :
        Real.sin (Real.pi * δ) ^ 2 / Real.cos (Real.pi * δ) ^ 2 / (m : ℝ) =
          (Real.sin (Real.pi * δ) / (m : ℝ)) *
            (Real.sin (Real.pi * δ) / Real.cos (Real.pi * δ) ^ 2) := by
      ring
    rw [hsplit]
    calc
      (Real.sin (Real.pi * δ) / (m : ℝ)) *
          (Real.sin (Real.pi * δ) / Real.cos (Real.pi * δ) ^ 2)
        ≤ 1 * (Real.sin (Real.pi * δ) / Real.cos (Real.pi * δ) ^ 2) :=
          mul_le_mul_of_nonneg_right hsinδ_div_m (div_nonneg hsinδ_nn (sq_nonneg _))
      _ = Real.sin (Real.pi * δ) / Real.cos (Real.pi * δ) ^ 2 := one_mul _
      _ ≤ Real.sin (Real.pi * (δ + t)) / Real.cos (Real.pi * δ) ^ 2 :=
          div_le_div_of_nonneg_right hsinδ_le_add (sq_nonneg _)
  rw [hrhs_id]
  exact le_trans hQ_mid (mul_le_mul_of_nonneg_right hcoeff_le hsin_sub_nn)

/-- Exact four-harmonic cosine expansion of `cubicGapPoly m δ y` at frequencies `0, m, 2m, 3m`. -/
lemma cubicGapPoly_eq_cos_sum (m : ℕ) (δ y : ℝ) :
    cubicGapPoly m δ y =
      cubicGapMean m δ +
        ((Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) *
          (-(3 * (-1 : ℝ) ^ m / 4) - 2 * Real.cos (2 * Real.pi * (m : ℝ) * δ) -
            (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * δ) ^ 2)) *
          Real.cos (2 * Real.pi * ((m : ℤ) : ℝ) * y) +
        ((Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) *
          (1 / 2 + (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * δ))) *
          Real.cos (2 * Real.pi * ((2 * (m : ℤ) : ℤ) : ℝ) * y) +
        ((Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) * (-((-1 : ℝ) ^ m) / 4)) *
          Real.cos (2 * Real.pi * ((3 * (m : ℤ) : ℤ) : ℝ) * y) := by
  unfold cubicGapPoly cubicGapMean
  let θ : ℝ := 2 * Real.pi * (m : ℝ) * y
  have h1 : 2 * Real.pi * ((m : ℤ) : ℝ) * y = θ := by dsimp [θ]; push_cast; ring
  have h2 : 2 * Real.pi * ((2 * (m : ℤ) : ℤ) : ℝ) * y = 2 * θ := by dsimp [θ]; push_cast; ring
  have h3 : 2 * Real.pi * ((3 * (m : ℤ) : ℤ) : ℝ) * y = 3 * θ := by dsimp [θ]; push_cast; ring
  rw [h1, h2, h3]
  change (Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) *
      (Real.cos θ - Real.cos (2 * Real.pi * (m : ℝ) * δ)) ^ 2 *
      (1 - (-1 : ℝ) ^ m * Real.cos θ) = _
  rw [Real.cos_two_mul, Real.cos_three_mul]
  linear_combination
    -(Real.tan (Real.pi * δ) ^ 2 / (32 * (m : ℝ) ^ 2)) * neg_one_pow_sq m

/-! ### Pointwise indicator-gap inequality and `[0, 1]` orbit integral -/

/-- Pointwise lower bound `(goodTimesOpen v δ).indicator 1 t ≥ Φ_w(t v) + Q_m(δ, t v_m) ∏_{j < m} sin²(π t v_j)`. -/
lemma rieszPoly_add_cubicGapPoly_le_indicator {m : ℕ} (hm : 1 ≤ m)
    {v : Fin (m + 1) → ℤ} {δ : ℝ} (hδ : δ ≤ 1 / 4)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    rieszPoly (fun _ : Fin (m + 1) ↦ Real.tan (Real.pi * δ) ^ 2) (fun i ↦ t * (v i : ℝ)) +
      (∏ j : Fin m, Real.sin (Real.pi * (t * (v (Fin.castSucc j) : ℝ))) ^ 2) *
        cubicGapPoly m δ (t * (v (Fin.last m) : ℝ)) ≤
      (goodTimesOpen v (fun _ ↦ δ)).indicator (fun _ ↦ (1 : ℝ)) t := by
  let x : Fin (m + 1) → ℝ := fun i ↦ t * (v i : ℝ)
  let w : ℝ := Real.tan (Real.pi * δ) ^ 2
  let P_m : ℝ := ∏ j : Fin m, Real.sin (Real.pi * x (Fin.castSucc j)) ^ 2
  have hw_nn : 0 ≤ w := sq_nonneg _
  have hPm_nn : 0 ≤ P_m := Finset.prod_nonneg fun j _ ↦ sq_nonneg _
  have hPfull_eq : (∏ i : Fin (m + 1), Real.sin (Real.pi * x i) ^ 2) =
      P_m * Real.sin (Real.pi * x (Fin.last m)) ^ 2 :=
    Fin.prod_univ_castSucc _
  have herase_last :
      (∏ j ∈ Finset.univ.erase (Fin.last m), Real.sin (Real.pi * x j) ^ 2) = P_m := by
    have hset : (Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m) =
        (Finset.univ : Finset (Fin m)).map Fin.castSuccEmb := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
        Fin.castSuccEmb_apply]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [Fin.castSucc_ne_last]
      · simp [Fin.castSucc_ne_last]
    rw [hset, Finset.prod_map]
    rfl
  have hsum_split :
      (∑ i : Fin (m + 1), w *
        (Real.cos (Real.pi * x i) ^ 2 *
          ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * x j) ^ 2)) =
      (∑ i : Fin m, w *
        (Real.cos (Real.pi * x (Fin.castSucc i)) ^ 2 *
          ∏ j ∈ Finset.univ.erase (Fin.castSucc i), Real.sin (Real.pi * x j) ^ 2)) +
      w * Real.cos (Real.pi * x (Fin.last m)) ^ 2 * P_m := by
    rw [Fin.sum_univ_castSucc, herase_last]
    ring
  have hsub_sum_nn :
      0 ≤ ∑ i : Fin m, w *
        (Real.cos (Real.pi * x (Fin.castSucc i)) ^ 2 *
          ∏ j ∈ Finset.univ.erase (Fin.castSucc i), Real.sin (Real.pi * x j) ^ 2) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg hw_nn (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ ↦ sq_nonneg _))
  change rieszPoly (fun _ : Fin (m + 1) ↦ w) x + P_m * cubicGapPoly m δ (x (Fin.last m)) ≤
    (goodTimesOpen v (fun _ ↦ δ)).indicator (fun _ ↦ (1 : ℝ)) t
  unfold rieszPoly
  rw [hPfull_eq, hsum_split]
  by_cases hgood : t ∈ goodTimesOpen v (fun _ ↦ δ)
  · rw [Set.indicator_of_mem hgood]
    have hQ_le : cubicGapPoly m δ (x (Fin.last m)) ≤ w * Real.cos (Real.pi * x (Fin.last m)) ^ 2 :=
      cubicGapPoly_le_tan_sq_mul_cos_sq hm δ (x (Fin.last m))
    have hPm_le : P_m ≤ 1 :=
      prod_sin_sq_le_one (fun j ↦ Real.pi * x (Fin.castSucc j))
    have hPfull_le : P_m * Real.sin (Real.pi * x (Fin.last m)) ^ 2 ≤ 1 :=
      by nlinarith [hPm_le, hPm_nn, sq_nonneg (Real.sin (Real.pi * x (Fin.last m))), Real.sin_sq_le_one (Real.pi * x (Fin.last m))]
    have hgap_nonpos :
        P_m * (cubicGapPoly m δ (x (Fin.last m)) - w * Real.cos (Real.pi * x (Fin.last m)) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hPm_nn (by linarith)
    linarith
  · rw [Set.indicator_of_notMem hgood]
    by_cases hlast_bad : distInt (x (Fin.last m)) ≤ δ
    · have hQ_le :
          cubicGapPoly m δ (x (Fin.last m)) ≤
            w * Real.cos (Real.pi * x (Fin.last m)) ^ 2 -
              Real.sin (Real.pi * x (Fin.last m)) ^ 2 :=
        cubicGapPoly_le_tan_sq_mul_cos_sq_sub_sin_sq hm hδ hlast_bad
      have hgap_nonpos :
          P_m * (cubicGapPoly m δ (x (Fin.last m)) -
            (w * Real.cos (Real.pi * x (Fin.last m)) ^ 2 -
              Real.sin (Real.pi * x (Fin.last m)) ^ 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hPm_nn (by linarith)
      linarith
    · -- `δ < distInt (x (Fin.last m))`, so some slower runner `i₀ : Fin m` has `distInt ≤ δ`
      have hlast_gt : δ < distInt (x (Fin.last m)) := not_le.mp hlast_bad
      have hex_slow : ∃ i₀ : Fin m, distInt (x (Fin.castSucc i₀)) ≤ δ := by
        by_contra hno_slow
        refine hgood ⟨ht, fun i ↦ ?_⟩
        refine Fin.lastCases hlast_gt (fun j ↦ ?_) i
        exact lt_of_not_ge fun hle ↦ hno_slow ⟨j, hle⟩
      rcases hex_slow with ⟨i₀, hi₀⟩
      have hδ_lt_half : δ < 1 / 2 := by linarith
      have hsin_le :
          Real.sin (Real.pi * x (Fin.castSucc i₀)) ^ 2 ≤
            w * Real.cos (Real.pi * x (Fin.castSucc i₀)) ^ 2 :=
        sin_sq_le_tan_sq_mul_cos_sq_of_distInt_le hδ_lt_half hi₀
      have hPfull_le_term :
          P_m * Real.sin (Real.pi * x (Fin.last m)) ^ 2 ≤
            w * (Real.cos (Real.pi * x (Fin.castSucc i₀)) ^ 2 *
              ∏ j ∈ Finset.univ.erase (Fin.castSucc i₀), Real.sin (Real.pi * x j) ^ 2) := by
        rw [← hPfull_eq,
          ← Finset.mul_prod_erase Finset.univ
            (fun j : Fin (m + 1) ↦ Real.sin (Real.pi * x j) ^ 2)
            (Finset.mem_univ (Fin.castSucc i₀))]
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right hsin_le (Finset.prod_nonneg fun j _ ↦ sq_nonneg _)
      have hterm_le_sum :
          w * (Real.cos (Real.pi * x (Fin.castSucc i₀)) ^ 2 *
            ∏ j ∈ Finset.univ.erase (Fin.castSucc i₀), Real.sin (Real.pi * x j) ^ 2) ≤
          ∑ i : Fin m, w *
            (Real.cos (Real.pi * x (Fin.castSucc i)) ^ 2 *
              ∏ j ∈ Finset.univ.erase (Fin.castSucc i), Real.sin (Real.pi * x j) ^ 2) :=
        Finset.single_le_sum
          (f := fun i ↦ w * (Real.cos (Real.pi * x (Fin.castSucc i)) ^ 2 *
            ∏ j ∈ Finset.univ.erase (Fin.castSucc i), Real.sin (Real.pi * x j) ^ 2))
          (fun i _ ↦ mul_nonneg hw_nn
            (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ ↦ sq_nonneg _)))
          (Finset.mem_univ i₀)
      have hQ_le :
          cubicGapPoly m δ (x (Fin.last m)) ≤ w * Real.cos (Real.pi * x (Fin.last m)) ^ 2 :=
        cubicGapPoly_le_tan_sq_mul_cos_sq hm δ (x (Fin.last m))
      have hgap_nonpos :
          P_m * (cubicGapPoly m δ (x (Fin.last m)) - w * Real.cos (Real.pi * x (Fin.last m)) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hPm_nn (by linarith)
      linarith

/-- `[0, 1]` orbit integral of `(∏_{j < m} sin²(π t v_j)) * Q_m(δ, t v_m)` is at least
`2^{-m} q₀(m, δ)` for every `1 ≤ m` and ordered positive speed tuple `0 < v₀ < ⋯ < v_m` without
odd signed relations. -/
lemma integral_prod_sin_sq_mul_cubicGapPoly {m : ℕ} (hm : 1 ≤ m)
    {v : Fin (m + 1) → ℤ} (hv : IsPositiveStrictMono v) (hno : NoOddSignedRelation v) (δ : ℝ) :
    (2 : ℝ)⁻¹ ^ m * cubicGapMean m δ ≤
      ∫ t in (0 : ℝ)..1,
        (∏ j : Fin m, Real.sin (Real.pi * (t * (v (Fin.castSucc j) : ℝ))) ^ 2) *
          cubicGapPoly m δ (t * (v (Fin.last m) : ℝ)) := by
  let P_sin : ℝ → ℝ := fun t ↦
    ∏ j : Fin m, Real.sin (Real.pi * (t * (v (Fin.castSucc j) : ℝ))) ^ 2
  let c₁ : ℝ := (Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) *
    (-(3 * (-1 : ℝ) ^ m / 4) - 2 * Real.cos (2 * Real.pi * (m : ℝ) * δ) -
      (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * δ) ^ 2)
  let c₂ : ℝ := (Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) *
    (1 / 2 + (-1 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * δ))
  let c₃ : ℝ := (Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) * (-((-1 : ℝ) ^ m) / 4)
  have hcont_P : Continuous P_sin :=
    continuous_finsetProd Finset.univ fun j _ ↦
      (Real.continuous_sin.comp (continuous_const.mul (continuous_id.mul continuous_const))).pow 2
  have hhigh : ∀ (r : ℤ), (m : ℤ) ≤ |r| →
      (∫ t in (0 : ℝ)..1,
        P_sin t * Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ)))) = 0 := by
    intro r hr
    have hexp :
        (fun t : ℝ ↦ P_sin t * Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ)))) =
        fun t : ℝ ↦
          (∑ ε : Fin m → Fin 3,
            ((2 : ℝ)⁻¹ ^ m * (-1 / 2 : ℝ) ^ (signedSupport (signVec ε)).card) *
              Real.cos (2 * Real.pi *
                ∑ j : Fin m, (signVec ε j : ℝ) * (t * (v (Fin.castSucc j) : ℝ)))) *
            Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ))) := by
      ext t
      dsimp [P_sin]
      rw [prod_sin_sq_pi, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ε _ ↦ by ring
    rw [hexp]
    exact integral_signedCosSum_mul_high_mode_eq_zero hm hv _ hr
  have hsplit :
      (fun t : ℝ ↦ P_sin t * cubicGapPoly m δ (t * (v (Fin.last m) : ℝ))) =
      fun t : ℝ ↦
        cubicGapMean m δ * P_sin t +
        (c₁ * (P_sin t * Real.cos (2 * Real.pi * ((m : ℤ) : ℝ) * (t * (v (Fin.last m) : ℝ)))) +
         (c₂ * (P_sin t * Real.cos (2 * Real.pi * ((2 * (m : ℤ) : ℤ) : ℝ) * (t * (v (Fin.last m) : ℝ)))) +
          c₃ * (P_sin t * Real.cos (2 * Real.pi * ((3 * (m : ℤ) : ℤ) : ℝ) * (t * (v (Fin.last m) : ℝ)))))) := by
    ext t
    rw [cubicGapPoly_eq_cos_sum]
    dsimp [c₁, c₂, c₃]
    ring
  have hint_cos : ∀ r : ℤ,
      IntervalIntegrable
        (fun t : ℝ ↦ P_sin t * Real.cos (2 * Real.pi * (r : ℝ) * (t * (v (Fin.last m) : ℝ))))
        volume 0 1 :=
    fun r ↦ (hcont_P.mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_id.mul continuous_const)))).intervalIntegrable 0 1
  rw [hsplit, intervalIntegral.integral_add ((hcont_P.const_mul (cubicGapMean m δ)).intervalIntegrable 0 1)]
  · rw [intervalIntegral.integral_add ((hint_cos _).const_mul c₁)
        (((hint_cos _).const_mul c₂).add ((hint_cos _).const_mul c₃)),
      intervalIntegral.integral_add ((hint_cos _).const_mul c₂) ((hint_cos _).const_mul c₃),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hr1 : (m : ℤ) ≤ |(m : ℤ)| := le_abs_self _
    have hr2 : (m : ℤ) ≤ |2 * (m : ℤ)| := by
      have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
      rw [abs_of_nonneg (by omega)]; omega
    have hr3 : (m : ℤ) ≤ |3 * (m : ℤ)| := by
      have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
      rw [abs_of_nonneg (by omega)]; omega
    rw [hhigh (m : ℤ) hr1, hhigh (2 * (m : ℤ)) hr2, hhigh (3 * (m : ℤ)) hr3]
    simp only [mul_zero, add_zero]
    have hP_ge : (2 : ℝ)⁻¹ ^ m ≤ ∫ t in (0 : ℝ)..1, P_sin t := by
      have hP_eq : P_sin = fun t ↦
          asymmetricMinorant (fun _ : Fin m ↦ 0) (fun _ ↦ 1) 0 (fun i ↦ t * (v i : ℝ)) := by
        ext t; unfold P_sin asymmetricMinorant; simp
      rw [hP_eq]
      have hbase := integral_asymmetricMinorant_ge hm hv hno
        (w := fun _ : Fin m ↦ (0 : ℝ)) (fun _ ↦ le_rfl)
        (ε₀ := 0) (h₁ := 0) le_rfl (by simp) le_rfl
        (R := ∅) (fun _ hr ↦ (Finset.notMem_empty _ hr).elim) (fun _ ↦ 0)
        (h := fun _ ↦ 1) (fun _ ↦ by simp)
      simpa using hbase
    have hmean_nn : 0 ≤ cubicGapMean m δ := by
      unfold cubicGapMean
      positivity
    calc
      (2 : ℝ)⁻¹ ^ m * cubicGapMean m δ = cubicGapMean m δ * (2 : ℝ)⁻¹ ^ m := mul_comm _ _
      _ ≤ cubicGapMean m δ * (∫ t in (0 : ℝ)..1, P_sin t) :=
          mul_le_mul_of_nonneg_left hP_ge hmean_nn
  · exact (((hint_cos _).const_mul c₁).add
      (((hint_cos _).const_mul c₂).add ((hint_cos _).const_mul c₃)))

/-- Using support-`2` exclusion (`|S| ≥ 4` even), `[0, 1]` orbit integral of uniform-weight
`rieszPoly` is at least `2^{-k} (1 - k w)` throughout the wide supercritical window
`((k : ℝ) - 8) * w ≤ 1` (`∀ w ≥ 0` when `k ≤ 8`, and `W = k w ≤ k / (k - 8)` when `k ≥ 9`). -/
lemma integral_rieszPoly_const_ge {k : ℕ} {v : Fin k → ℤ}
    (hv : IsPositiveStrictMono v) (hno : NoOddSignedRelation v)
    {w : ℝ} (hw : 0 ≤ w) (hw_cap : ((k : ℝ) - 8) * w ≤ 1) :
    (2 : ℝ)⁻¹ ^ k * (1 - (k : ℝ) * w) ≤
      ∫ t in (0 : ℝ)..1, rieszPoly (fun _ : Fin k ↦ w) (fun i ↦ t * (v i : ℝ)) := by
  let coeff : (Fin k → Fin 3) → ℝ := fun ε ↦
    (-1 / 2 : ℝ) ^ (signedSupport (signVec ε)).card *
      (1 - ∑ i : Fin k, if i ∈ signedSupport (signVec ε) then -w else w)
  have hexp :
      (fun t : ℝ ↦ rieszPoly (fun _ : Fin k ↦ w) (fun i ↦ t * (v i : ℝ))) =
      fun t : ℝ ↦ (2 : ℝ)⁻¹ ^ k * ∑ ε : Fin k → Fin 3,
        coeff ε * Real.cos (2 * Real.pi * ((∑ j : Fin k, signVec ε j * v j : ℤ) : ℝ) * t) := by
    ext t
    rw [rieszPoly_eq_sum_cos]
    congr 1
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    dsimp [coeff]
    congr 1
    congr 1
    push_cast
    rw [mul_assoc (2 * Real.pi), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k → Fin 3))]
    have h0 :
        (∫ t in (0 : ℝ)..1,
          coeff 0 * Real.cos (2 * Real.pi *
            ((∑ j : Fin k, signVec (0 : Fin k → Fin 3) j * v j : ℤ) : ℝ) * t)) =
        1 - (k : ℝ) * w := by
      have hsupp0 : signedSupport (0 : Fin k → ℤ) = ∅ := by
        ext i; simp [signedSupport]
      simp [coeff, hsupp0]
    rw [h0]
    have hrest_nn :
        0 ≤ ∑ ε ∈ Finset.univ.erase (0 : Fin k → Fin 3),
          ∫ t in (0 : ℝ)..1,
            coeff ε * Real.cos (2 * Real.pi * ((∑ j : Fin k, signVec ε j * v j : ℤ) : ℝ) * t) := by
      apply Finset.sum_nonneg
      intro ε hε_mem
      have hε_ne : ε ≠ 0 := (Finset.mem_erase.mp hε_mem).1
      rw [intervalIntegral.integral_const_mul, integral_cos_two_pi_int_mul]
      by_cases hrel0 : (∑ j : Fin k, signVec ε j * v j) = 0
      · simp only [hrel0, ↓reduceIte, mul_one]
        have hrel : IsSignedRelation v (signVec ε) :=
          ⟨isSignedVec_signVec ε, (signVec_ne_zero_iff ε).mpr hε_ne, hrel0⟩
        rcases signed_relation_even_card_ge_four hv hno hrel with ⟨heven, hge4⟩
        dsimp [coeff]
        have hpow_nn : 0 ≤ (-1 / 2 : ℝ) ^ (signedSupport (signVec ε)).card :=
          Even.pow_nonneg heven _
        have hsum_w :
            (∑ i : Fin k, if i ∈ signedSupport (signVec ε) then -w else w) =
              (k : ℝ) * w - 2 * ((signedSupport (signVec ε)).card : ℝ) * w := by
          have hsw := sum_signed_weights_eq (fun _ : Fin k ↦ w) (signedSupport (signVec ε))
          simpa [mul_assoc] using hsw
        have hcard_ge4 : (4 : ℝ) ≤ ((signedSupport (signVec ε)).card : ℝ) := by
          exact_mod_cast hge4
        have hfactor_nn :
            0 ≤ 1 - ∑ i : Fin k, if i ∈ signedSupport (signVec ε) then -w else w := by
          rw [hsum_w]
          nlinarith
        exact mul_nonneg hpow_nn hfactor_nn
      · simp only [hrel0, ↓reduceIte, mul_zero]; exact le_rfl
    have hpow_nn : 0 ≤ (2 : ℝ)⁻¹ ^ k := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hpow_nn
  · intro ε _
    exact (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1

/-! ### Supercritical Good-Times Measure Bound with `2^{-k}` Factor and Riesz-Weight Surplus -/

/-- **Cubic-Gap Good-Times Measure Bound (with `2^{-(m + 1)}` Riesz Factor)**:
for any `k = m + 1 ≥ 3`, ordered positive integer speeds `0 < v₀ < ⋯ < v_m` without odd signed
relations, and threshold `0 ≤ δ ≤ 1 / 4` satisfying `((m + 1 : ℝ) - 8) * tan²(π δ) ≤ 1`,
`|goodTimesOpen v δ| ≥ 2^{-(m + 1)} (2 q₀(m, δ) - ((m + 1) tan²(π δ) - 1))`, where
`2 q₀(m, δ) ≥ tan²(π δ) / (16 m²)` inside the `2^{-(m + 1)}`-scaled parenthesis. -/
theorem cubicGap_good_times_measure_bound {m : ℕ} (hm : 2 ≤ m)
    {v : Fin (m + 1) → ℤ} (hv : IsPositiveStrictMono v) (hno : NoOddSignedRelation v)
    {δ : ℝ} (hδ : δ ≤ 1 / 4)
    (hcap : (((m + 1 : ℕ) : ℝ) - 8) * Real.tan (Real.pi * δ) ^ 2 ≤ 1) :
    (2 : ℝ)⁻¹ ^ (m + 1) *
        (2 * cubicGapMean m δ - (((m + 1 : ℕ) : ℝ) * Real.tan (Real.pi * δ) ^ 2 - 1)) ≤
      (volume (goodTimesOpen v (fun _ ↦ δ))).toReal := by
  have hm1 : 1 ≤ m := by omega
  let Φ_fn : ℝ → ℝ := fun t ↦
    rieszPoly (fun _ : Fin (m + 1) ↦ Real.tan (Real.pi * δ) ^ 2) (fun i ↦ t * (v i : ℝ))
  let Q_fn : ℝ → ℝ := fun t ↦
    (∏ j : Fin m, Real.sin (Real.pi * (t * (v (Fin.castSucc j) : ℝ))) ^ 2) *
      cubicGapPoly m δ (t * (v (Fin.last m) : ℝ))
  have hcont_Φ : Continuous Φ_fn := by
    unfold Φ_fn rieszPoly
    have hsin : ∀ i : Fin (m + 1),
        Continuous (fun t : ℝ ↦ Real.sin (Real.pi * (t * (v i : ℝ))) ^ 2) :=
      fun i ↦ (Real.continuous_sin.comp
        (continuous_const.mul (continuous_id.mul continuous_const))).pow 2
    have hcos : ∀ i : Fin (m + 1),
        Continuous (fun t : ℝ ↦ Real.cos (Real.pi * (t * (v i : ℝ))) ^ 2) :=
      fun i ↦ (Real.continuous_cos.comp
        (continuous_const.mul (continuous_id.mul continuous_const))).pow 2
    refine Continuous.sub (continuous_finsetProd Finset.univ fun i _ ↦ hsin i) ?_
    refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul ?_
    exact (hcos i).mul (continuous_finsetProd (Finset.univ.erase i) fun j _ ↦ hsin j)
  have hcont_Q : Continuous Q_fn := by
    unfold Q_fn cubicGapPoly
    have hsin : ∀ j : Fin m,
        Continuous (fun t : ℝ ↦ Real.sin (Real.pi * (t * (v (Fin.castSucc j) : ℝ))) ^ 2) :=
      fun j ↦ (Real.continuous_sin.comp
        (continuous_const.mul (continuous_id.mul continuous_const))).pow 2
    have hcos_m : Continuous (fun t : ℝ ↦
        Real.cos (2 * Real.pi * (m : ℝ) * (t * (v (Fin.last m) : ℝ)))) :=
      Real.continuous_cos.comp
        (continuous_const.mul (continuous_id.mul continuous_const))
    refine (continuous_finsetProd Finset.univ fun j _ ↦ hsin j).mul ?_
    exact (continuous_const.mul ((hcos_m.sub continuous_const).pow 2)).mul
      (continuous_const.sub (continuous_const.mul hcos_m))
  have hbridge :=
    integral_le_mul_volume_goodTimesOpen (Ψ := fun t ↦ Φ_fn t + Q_fn t) (M := 1)
      (hcont_Φ.add hcont_Q)
      (fun t ht ↦ rieszPoly_add_cubicGapPoly_le_indicator hm1 hδ ht)
  rw [one_mul] at hbridge
  rw [intervalIntegral.integral_add (hcont_Φ.intervalIntegrable 0 1)
    (hcont_Q.intervalIntegrable 0 1)] at hbridge
  have hΦ_ge := integral_rieszPoly_const_ge hv hno (sq_nonneg _) hcap
  have hQ_ge := integral_prod_sin_sq_mul_cubicGapPoly hm1 hv hno δ
  have hpow : (2 : ℝ)⁻¹ ^ m * cubicGapMean m δ =
      (2 : ℝ)⁻¹ ^ (m + 1) * (2 * cubicGapMean m δ) := by
    rw [pow_succ]; ring
  linarith

/-- Critical `{-1, 0, 1}^k` baseline threshold `δ₀(k) = (1 / π) arctan(1 / √k)` where
`k tan²(π δ₀(k)) = 1` (Yi–Gill–Kim–Bu `arXiv:2610.40694v3`, Corollary 1.16(a) and
Proposition 18.1). -/
noncomputable def baselineLonelinessThreshold (k : ℕ) : ℝ :=
  (1 / Real.pi) * Real.arctan (1 / Real.sqrt (k : ℝ))

/-- Supercritical loneliness threshold for `k = m + 1 ≥ 3` runners without odd signed relations,
attaining total Riesz weight `k tan²(π δ) = 1 + 1 / (16 k (k - 1)²)` (an order-`k^{-3}` surplus
in `k tan²(π δ)`, which translates to a strictly smaller order-`k^{-7/2}` surplus in `δ` over
`baselineLonelinessThreshold k`). -/
noncomputable def weightSurplusLonelinessThreshold (m : ℕ) : ℝ :=
  (1 / Real.pi) * Real.arctan (Real.sqrt
    ((1 + 1 / (16 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2)) / ((m + 1 : ℕ) : ℝ)))

/-- **Supercritical Riesz-Weight-Surplus Simultaneous Loneliness Theorem**:
every `k = m + 1 ≥ 3` ordered positive integer speeds `0 < v₀ < ⋯ < v_m` without odd signed
relations admit a positive-measure set of times `t ∈ [0, 1)` where every runner strictly exceeds
`weightSurplusLonelinessThreshold m = (1 / π) arctan √((1 + 1 / (16 k (k - 1)²)) / k)` (with
explicit measure lower bound `≥ 2^{-k} / (256 k² (k - 1)⁴)`), improving the total Riesz-weight
surplus `k tan²(π δ) - 1` from `Θ(8^{-k} k^{-3k + 3/2})` (Yi–Gill–Kim–Bu Theorem 18.2) and
`O(k^{-1/2} (9 / 32)^k)` (Jung `doi:10.5281/zenodo.24979345`) to `1 / (16 k (k - 1)²)`. -/
theorem weightSurplus_good_times_pos {m : ℕ} (hm : 2 ≤ m)
    {v : Fin (m + 1) → ℤ} (hv : IsPositiveStrictMono v) (hno : NoOddSignedRelation v) :
    0 < (volume (goodTimesOpen v (fun _ ↦ weightSurplusLonelinessThreshold m))).toReal := by
  let kR : ℝ := ((m + 1 : ℕ) : ℝ)
  let mR : ℝ := (m : ℝ)
  have hmR_ge2 : (2 : ℝ) ≤ mR := by dsimp [mR]; exact_mod_cast hm
  have hkR_eq : kR = mR + 1 := by dsimp [kR, mR]; push_cast; ring
  have hkR_ge3 : (3 : ℝ) ≤ kR := by linarith
  let w₀ : ℝ := (1 + 1 / (16 * kR * mR ^ 2)) / kR
  have hw₀_pos : 0 < w₀ := by dsimp [w₀]; positivity
  have hw₀_le1 : w₀ ≤ 1 := by
    dsimp [w₀]
    rw [div_le_one (by linarith)]
    have hden_ge1 : (1 : ℝ) ≤ 16 * kR * mR ^ 2 := by nlinarith
    have hfrac_le1 : 1 / (16 * kR * mR ^ 2) ≤ 1 := div_le_one_of_le₀ hden_ge1 (by positivity)
    linarith
  let δ : ℝ := weightSurplusLonelinessThreshold m
  have hδ_quarter : δ ≤ 1 / 4 := by
    unfold δ weightSurplusLonelinessThreshold
    change (1 / Real.pi) * Real.arctan (Real.sqrt w₀) ≤ 1 / 4
    have hsqrt_le1 : Real.sqrt w₀ ≤ 1 := Real.sqrt_le_one.mpr hw₀_le1
    have harctan_le : Real.arctan (Real.sqrt w₀) ≤ Real.pi / 4 := by
      rw [← Real.arctan_one]
      exact Real.arctan_mono hsqrt_le1
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    calc
      (1 / Real.pi) * Real.arctan (Real.sqrt w₀)
        ≤ (1 / Real.pi) * (Real.pi / 4) :=
          mul_le_mul_of_nonneg_left harctan_le (by positivity)
      _ = 1 / 4 := by field_simp [ne_of_gt hpi_pos]
  have htan_sq : Real.tan (Real.pi * δ) ^ 2 = w₀ := by
    have harg : Real.pi * δ = Real.arctan (Real.sqrt w₀) := by
      unfold δ weightSurplusLonelinessThreshold
      change Real.pi * ((1 / Real.pi) * Real.arctan (Real.sqrt w₀)) = _
      field_simp [ne_of_gt Real.pi_pos]
    rw [harg, Real.tan_arctan, Real.sq_sqrt (le_of_lt hw₀_pos)]
  have hcap : (kR - 8) * Real.tan (Real.pi * δ) ^ 2 ≤ 1 := by
    rw [htan_sq]
    dsimp [w₀]
    rw [mul_div_assoc', div_le_one (by linarith)]
    have hden_pos : 0 < 16 * kR * mR ^ 2 := by positivity
    have hsub_le : (kR - 8) / (16 * kR * mR ^ 2) ≤ 1 := by
      rw [div_le_one hden_pos]
      nlinarith
    have hexp_k : (kR - 8) * (1 + 1 / (16 * kR * mR ^ 2)) =
        kR - 8 + (kR - 8) / (16 * kR * mR ^ 2) := by ring
    linarith
  have hmeas := cubicGap_good_times_measure_bound hm hv hno hδ_quarter hcap
  have h2q : w₀ / (16 * mR ^ 2) ≤ 2 * cubicGapMean m δ := by
    have hq := two_mul_cubicGapMean_ge (by omega : 1 ≤ m) δ
    rwa [htan_sq] at hq
  have hw₀_gt : 1 / kR < w₀ := by
    dsimp [w₀]
    apply div_lt_div_of_pos_right _ (by linarith)
    have hpos : 0 < 1 / (16 * kR * mR ^ 2) := by positivity
    linarith
  have hsurplus_pos :
      0 < 2 * cubicGapMean m δ - (kR * Real.tan (Real.pi * δ) ^ 2 - 1) := by
    rw [htan_sq]
    have hkR_ne : kR ≠ 0 := by linarith
    have hkw : kR * w₀ - 1 = 1 / (16 * kR * mR ^ 2) := by
      dsimp [w₀]
      rw [mul_div_cancel₀ _ hkR_ne]
      ring
    rw [hkw]
    have hstrict : 1 / (16 * kR * mR ^ 2) < w₀ / (16 * mR ^ 2) := by
      have hrew : 1 / (16 * kR * mR ^ 2) = (1 / kR) / (16 * mR ^ 2) := by ring
      rw [hrew]
      exact div_lt_div_of_pos_right hw₀_gt (by positivity)
    linarith
  have hlhs_pos :
      0 < (2 : ℝ)⁻¹ ^ (m + 1) *
        (2 * cubicGapMean m δ - (kR * Real.tan (Real.pi * δ) ^ 2 - 1)) :=
    mul_pos (by positivity) hsurplus_pos
  exact lt_of_lt_of_le hlhs_pos hmeas

theorem weightSurplus_max_loneliness {m : ℕ} (hm : 2 ≤ m)
    {v : Fin (m + 1) → ℤ} (hv : IsPositiveStrictMono v) (hno : NoOddSignedRelation v) :
    HasStrictLonelyTime v (fun _ ↦ weightSurplusLonelinessThreshold m) ∧
      ¬ MaxLonelinessAtMost v (weightSurplusLonelinessThreshold m) := by
  have hlt := hasStrictLonelyTime_of_volume_pos (weightSurplus_good_times_pos hm hv hno)
  exact ⟨hlt, not_maxLonelinessAtMost_of_hasStrictLonelyTime hlt⟩

/-! ### Quantitative Separation of the `k^{-3}`, `k^{-7/2}`, and `2^{-k}` Scales -/

lemma baselineLonelinessThreshold_le_quarter {k : ℕ} (hk : 1 ≤ k) :
    baselineLonelinessThreshold k ≤ 1 / 4 := by
  unfold baselineLonelinessThreshold
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    simpa using Real.sqrt_le_sqrt hk1
  have hdiv_le1 : 1 / Real.sqrt (k : ℝ) ≤ 1 := div_le_one_of_le₀ hsqrt_ge1 (by positivity)
  have harctan_le : Real.arctan (1 / Real.sqrt (k : ℝ)) ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_mono hdiv_le1
  calc
    (1 / Real.pi) * Real.arctan (1 / Real.sqrt (k : ℝ))
      ≤ (1 / Real.pi) * (Real.pi / 4) :=
        mul_le_mul_of_nonneg_left harctan_le (by positivity)
    _ = 1 / 4 := by field_simp [ne_of_gt Real.pi_pos]

/-- At the symmetric-cube baseline `δ₀(k) = (1 / π) arctan(1 / √k)`, total Riesz weight equals `1`. -/
theorem baselineLonelinessThreshold_tan_sq {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * Real.tan (Real.pi * baselineLonelinessThreshold k) ^ 2 = 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have harg : Real.pi * baselineLonelinessThreshold k = Real.arctan (1 / Real.sqrt (k : ℝ)) := by
    unfold baselineLonelinessThreshold
    field_simp [ne_of_gt Real.pi_pos]
  rw [harg, Real.tan_arctan, div_pow, one_pow, Real.sq_sqrt (le_of_lt hk_pos)]
  exact mul_one_div_cancel (ne_of_gt hk_pos)

/-- Exact inverse-cubic surplus `ΔW = 1 / (16 k (k - 1)²)` in total Riesz weight `W = k tan²(π δ)`
at `δ = weightSurplusLonelinessThreshold (k - 1)`. -/
theorem weightSurplus_tan_sq_sub_one {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) * Real.tan (Real.pi * weightSurplusLonelinessThreshold m) ^ 2 - 1 =
      1 / (16 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) := by
  let kR : ℝ := ((m + 1 : ℕ) : ℝ)
  let mR : ℝ := (m : ℝ)
  have hm_pos : (0 : ℝ) < mR := by dsimp [mR]; exact_mod_cast hm
  have hk_pos : (0 : ℝ) < kR := by dsimp [kR]; positivity
  let w₀ : ℝ := (1 + 1 / (16 * kR * mR ^ 2)) / kR
  have hw₀_pos : 0 < w₀ := by dsimp [w₀]; positivity
  have harg : Real.pi * weightSurplusLonelinessThreshold m = Real.arctan (Real.sqrt w₀) := by
    unfold weightSurplusLonelinessThreshold
    change Real.pi * ((1 / Real.pi) * Real.arctan (Real.sqrt w₀)) = _
    field_simp [ne_of_gt Real.pi_pos]
  change kR * Real.tan (Real.pi * weightSurplusLonelinessThreshold m) ^ 2 - 1 =
    1 / (16 * kR * mR ^ 2)
  rw [harg, Real.tan_arctan, Real.sq_sqrt (le_of_lt hw₀_pos)]
  dsimp [w₀]
  rw [mul_div_cancel₀ _ (ne_of_gt hk_pos)]
  ring

/-- At the critical baseline `δ₀(k) = baselineLonelinessThreshold k` (`W = 1`, where every
`{-1, 0, 1}^k` minorant has nonpositive mean), the open good-times set has Lebesgue measure at
least `2^{-k} / (16 k (k - 1)²)` (carrying the explicit exponential factor `2^{-k}`). -/
theorem baseline_good_times_measure_ge {m : ℕ} (hm : 2 ≤ m)
    {v : Fin (m + 1) → ℤ} (hv : IsPositiveStrictMono v) (hno : NoOddSignedRelation v) :
    (2 : ℝ)⁻¹ ^ (m + 1) / (16 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) ≤
      (volume (goodTimesOpen v (fun _ ↦ baselineLonelinessThreshold (m + 1)))).toReal := by
  have hk1 : 1 ≤ m + 1 := by omega
  let kR : ℝ := ((m + 1 : ℕ) : ℝ)
  let δ₀ : ℝ := baselineLonelinessThreshold (m + 1)
  have hδ₀_quarter : δ₀ ≤ 1 / 4 := baselineLonelinessThreshold_le_quarter hk1
  have hkw : kR * Real.tan (Real.pi * δ₀) ^ 2 = 1 := baselineLonelinessThreshold_tan_sq hk1
  have htan_sq : Real.tan (Real.pi * δ₀) ^ 2 = 1 / kR := by
    have hk_pos : (0 : ℝ) < kR := by dsimp [kR]; positivity
    exact (eq_one_div_of_mul_eq_one_right hkw)
  have hcap : (kR - 8) * Real.tan (Real.pi * δ₀) ^ 2 ≤ 1 := by
    have hnn : 0 ≤ Real.tan (Real.pi * δ₀) ^ 2 := sq_nonneg _
    nlinarith
  have hmeas := cubicGap_good_times_measure_bound hm hv hno hδ₀_quarter hcap
  have h2q := two_mul_cubicGapMean_ge (by omega : 1 ≤ m) δ₀
  rw [hkw, sub_self, sub_zero] at hmeas
  rw [htan_sq] at h2q
  have hrew :
      (2 : ℝ)⁻¹ ^ (m + 1) * ((1 / kR) / (16 * (m : ℝ) ^ 2)) =
        (2 : ℝ)⁻¹ ^ (m + 1) / (16 * kR * (m : ℝ) ^ 2) := by
    ring
  calc
    (2 : ℝ)⁻¹ ^ (m + 1) / (16 * kR * (m : ℝ) ^ 2)
      = (2 : ℝ)⁻¹ ^ (m + 1) * ((1 / kR) / (16 * (m : ℝ) ^ 2)) := hrew.symm
    _ ≤ (2 : ℝ)⁻¹ ^ (m + 1) * (2 * cubicGapMean m δ₀) :=
        mul_le_mul_of_nonneg_left h2q (by positivity)
    _ ≤ (volume (goodTimesOpen v (fun _ ↦ δ₀))).toReal := hmeas

/-- Two-sided derivative bounds `(b - a) / 2 ≤ arctan b - arctan a ≤ b - a` on `[0, 1]`. -/
lemma arctan_sub_arctan_bounds_on_unit {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (b - a) / 2 ≤ Real.arctan b - Real.arctan a ∧
      Real.arctan b - Real.arctan a ≤ b - a := by
  constructor
  · let g : ℝ → ℝ := fun x ↦ Real.arctan x - (1 / 2 : ℝ) * x
    have hg_hasDeriv : ∀ x : ℝ, HasDerivAt g (1 / (1 + x ^ 2) - (1 / 2 : ℝ) * 1) x :=
      fun x ↦ (Real.hasDerivAt_arctan x).sub ((hasDerivAt_id x).const_mul (1 / 2 : ℝ))
    have hg_cont : Continuous g :=
      continuous_iff_continuousAt.mpr fun x ↦ (hg_hasDeriv x).continuousAt
    have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont.continuousOn
        (fun x _ ↦ (hg_hasDeriv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
      rw [(hg_hasDeriv x).deriv]
      have hx_sq : x ^ 2 ≤ 1 := by nlinarith [hx_mem.1, hx_mem.2]
      have hdiv : (1 / 2 : ℝ) ≤ 1 / (1 + x ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      linarith
    have hga_le : g a ≤ g b :=
      hg_mono ⟨ha, le_trans hab hb⟩ ⟨le_trans ha hab, hb⟩ hab
    dsimp [g] at hga_le
    linarith
  · let f : ℝ → ℝ := fun x ↦ x - Real.arctan x
    have hf_hasDeriv : ∀ x : ℝ, HasDerivAt f (1 - 1 / (1 + x ^ 2)) x :=
      fun x ↦ (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
    have hf_cont : Continuous f :=
      continuous_iff_continuousAt.mpr fun x ↦ (hf_hasDeriv x).continuousAt
    have hf_mono : MonotoneOn f (Set.Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hf_cont.continuousOn
        (fun x _ ↦ (hf_hasDeriv x).differentiableAt.differentiableWithinAt) ?_
      intro x _
      rw [(hf_hasDeriv x).deriv]
      have hdiv : 1 / (1 + x ^ 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [sq_nonneg x]) (by positivity)
      linarith
    have hfa_le : f a ≤ f b :=
      hf_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    dsimp [f] at hfa_le
    linarith

lemma baselineLonelinessThreshold_ge {k : ℕ} (hk : 1 ≤ k) :
    1 / (2 * Real.pi * Real.sqrt (k : ℝ)) ≤ baselineLonelinessThreshold k := by
  unfold baselineLonelinessThreshold
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := by positivity
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by simpa using Real.sqrt_le_sqrt hk1
  have hdiv_nn : 0 ≤ 1 / Real.sqrt (k : ℝ) := by positivity
  have hdiv_le1 : 1 / Real.sqrt (k : ℝ) ≤ 1 := div_le_one_of_le₀ hsqrt_ge1 (by positivity)
  have harctan_ge : (1 / Real.sqrt (k : ℝ)) / 2 ≤ Real.arctan (1 / Real.sqrt (k : ℝ)) := by
    have hb := (arctan_sub_arctan_bounds_on_unit le_rfl hdiv_nn hdiv_le1).1
    simpa [Real.arctan_zero] using hb
  calc
    1 / (2 * Real.pi * Real.sqrt (k : ℝ))
      = (1 / Real.pi) * ((1 / Real.sqrt (k : ℝ)) / 2) := by ring
    _ ≤ (1 / Real.pi) * Real.arctan (1 / Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_left harctan_ge (by positivity)

lemma baselineLonelinessThreshold_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < baselineLonelinessThreshold k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlow_pos : 0 < 1 / (2 * Real.pi * Real.sqrt (k : ℝ)) := by positivity
  exact lt_of_lt_of_le hlow_pos (baselineLonelinessThreshold_ge hk)

/-- **Two-Sided `Θ(k^{-7/2})` Threshold Surplus Bounds**:
for `k = m + 1 ≥ 3`, although `weightSurplusLonelinessThreshold m` achieves an order-`k^{-3}`
surplus in `k tan²(π δ)`, its surplus in `δ` itself over `baselineLonelinessThreshold (m + 1)` is
strictly smaller of exact order `Θ(k^{-7/2})`:
`1 / (96 π k (k - 1)² √k) ≤ δ(m) - δ₀(k) ≤ 1 / (32 π k (k - 1)² √k)`. -/
theorem weightSurplusLonelinessThreshold_sub_baseline_bounds {m : ℕ} (hm : 2 ≤ m) :
    1 / (96 * Real.pi * ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
        weightSurplusLonelinessThreshold m - baselineLonelinessThreshold (m + 1) ∧
      weightSurplusLonelinessThreshold m - baselineLonelinessThreshold (m + 1) ≤
        1 / (32 * Real.pi * ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
  let kR : ℝ := ((m + 1 : ℕ) : ℝ)
  let mR : ℝ := (m : ℝ)
  have hmR_ge2 : (2 : ℝ) ≤ mR := by dsimp [mR]; exact_mod_cast hm
  have hkR_eq : kR = mR + 1 := by dsimp [kR, mR]; push_cast; ring
  have hkR_ge3 : (3 : ℝ) ≤ kR := by linarith
  have hkR_pos : 0 < kR := by linarith
  have hsqrt_k_pos : 0 < Real.sqrt kR := Real.sqrt_pos.mpr hkR_pos
  let ΔW : ℝ := 1 / (16 * kR * mR ^ 2)
  have hΔW_pos : 0 < ΔW := by dsimp [ΔW]; positivity
  have hΔW_le1 : ΔW ≤ 1 := by
    dsimp [ΔW]
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  let a : ℝ := 1 / Real.sqrt kR
  let b : ℝ := Real.sqrt ((1 + ΔW) / kR)
  have ha_eq_sqrt : a = Real.sqrt (1 / kR) := by
    dsimp [a]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := by
    rw [ha_eq_sqrt]
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hkR_pos)
  have hb_le1 : b ≤ 1 := by
    dsimp [b]
    rw [Real.sqrt_le_one, div_le_one hkR_pos]
    linarith
  have hba_pos : 0 < b + a := by
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hb_nn : 0 ≤ b := le_trans ha_nn hab
    linarith
  have hba_diff : b - a = (ΔW / kR) / (b + a) := by
    apply eq_div_of_mul_eq (ne_of_gt hba_pos)
    have hb_sq : b ^ 2 = (1 + ΔW) / kR :=
      Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hkR_pos))
    have ha_sq : a ^ 2 = 1 / kR := by
      rw [ha_eq_sqrt, Real.sq_sqrt (by positivity)]
    calc
      (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
      _ = (1 + ΔW) / kR - 1 / kR := by rw [hb_sq, ha_sq]
      _ = ΔW / kR := by ring
  have hb_le_2a : b ≤ 2 * a := by
    have h4 : (1 + ΔW) / kR ≤ 4 / kR :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hkR_pos)
    calc
      b = Real.sqrt ((1 + ΔW) / kR) := rfl
      _ ≤ Real.sqrt (4 / kR) := Real.sqrt_le_sqrt h4
      _ = Real.sqrt 4 / Real.sqrt kR := Real.sqrt_div (by norm_num) _
      _ = 2 * a := by
        dsimp [a]
        have hsqrt4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsqrt4]
        ring
  have hsum_le : b + a ≤ 3 / Real.sqrt kR := by
    have h3a : 2 * a + a = 3 / Real.sqrt kR := by dsimp [a]; ring
    linarith
  have hsum_ge : 2 / Real.sqrt kR ≤ b + a := by
    have h2a : a + a = 2 / Real.sqrt kR := by dsimp [a]; ring
    linarith
  have harctan := arctan_sub_arctan_bounds_on_unit ha_nn hab hb_le1
  have hdiff_eq :
      weightSurplusLonelinessThreshold m - baselineLonelinessThreshold (m + 1) =
        (1 / Real.pi) * (Real.arctan b - Real.arctan a) := by
    unfold weightSurplusLonelinessThreshold baselineLonelinessThreshold
    dsimp [a, b, ΔW, kR, mR]
    ring
  rw [hdiff_eq]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hk_ne : kR ≠ 0 := ne_of_gt hkR_pos
  have hm_ne : mR ≠ 0 := by linarith
  have hsk_ne : Real.sqrt kR ≠ 0 := ne_of_gt hsqrt_k_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  constructor
  · have hba_ge : ΔW / (3 * kR / Real.sqrt kR) ≤ b - a := by
      rw [hba_diff]
      calc
        ΔW / (3 * kR / Real.sqrt kR)
          = (ΔW / kR) / (3 / Real.sqrt kR) := by
              field_simp [hk_ne, hsk_ne]
        _ ≤ (ΔW / kR) / (b + a) :=
            div_le_div_of_nonneg_left (by positivity) hba_pos hsum_le
    have h1 : (1 / Real.pi) * ((ΔW / (3 * kR / Real.sqrt kR)) / 2) ≤
        (1 / Real.pi) * (Real.arctan b - Real.arctan a) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (div_le_div_of_nonneg_right hba_ge (by norm_num)) harctan.1
    have hident :
        (1 / Real.pi) * ((ΔW / (3 * kR / Real.sqrt kR)) / 2) =
          1 / (96 * Real.pi * kR * mR ^ 2 * Real.sqrt kR) := by
      dsimp [ΔW]
      have hsq : Real.sqrt kR ^ 2 = kR := Real.sq_sqrt (le_of_lt hkR_pos)
      field_simp [hpi_ne, hk_ne, hm_ne, hsk_ne]
      rw [hsq]
      ring
    change 1 / (96 * Real.pi * kR * mR ^ 2 * Real.sqrt kR) ≤ _
    rwa [← hident]
  · have hba_le : b - a ≤ (ΔW / kR) / (2 / Real.sqrt kR) := by
      rw [hba_diff]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsum_ge
    have h2 : (1 / Real.pi) * (Real.arctan b - Real.arctan a) ≤
        (1 / Real.pi) * ((ΔW / kR) / (2 / Real.sqrt kR)) :=
      mul_le_mul_of_nonneg_left (le_trans harctan.2 hba_le) (by positivity)
    have hident2 :
        (1 / Real.pi) * ((ΔW / kR) / (2 / Real.sqrt kR)) =
          1 / (32 * Real.pi * kR * mR ^ 2 * Real.sqrt kR) := by
      dsimp [ΔW]
      have hsq : Real.sqrt kR ^ 2 = kR := Real.sq_sqrt (le_of_lt hkR_pos)
      field_simp [hpi_ne, hk_ne, hm_ne, hsk_ne]
      rw [hsq]
      ring
    change _ ≤ 1 / (32 * Real.pi * kR * mR ^ 2 * Real.sqrt kR)
    rwa [← hident2]

/-! ### Lacunary Dyadic Obstruction to Polynomial Good-Times Measure Lower Bounds -/

lemma sum_geom_lt_pow {B : ℕ} (hB : 2 ≤ B) (n : ℕ) :
    (∑ l ∈ Finset.range n, B ^ l) < B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hmul : B ^ n * 2 ≤ B ^ n * B := Nat.mul_le_mul_left (B ^ n) hB
    omega

/-- Any superincreasing positive integer speed tuple (`∑_{j < i} v_j < v_i` for every `i`) is
dissociated (`IsDissociated v`, having no nonzero `{-1, 0, 1}`-linear relations). -/
lemma isDissociated_of_superincreasing {k : ℕ} {v : Fin k → ℤ}
    (hpos : ∀ i : Fin k, 0 < v i)
    (hsup : ∀ i : Fin k, (∑ j ∈ Finset.univ.filter (· < i), v j) < v i) :
    IsDissociated v := by
  intro m ⟨hm_vec, hm_ne, hsum⟩
  have hS_ne : (signedSupport m).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hm_ne
    ext i
    by_contra hmi
    have hmem : i ∈ signedSupport m := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmi⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty i hmem
  let i_max : Fin k := (signedSupport m).max' hS_ne
  have hi_mem : i_max ∈ signedSupport m := Finset.max'_mem (signedSupport m) hS_ne
  have hmi_nz : m i_max ≠ 0 := (Finset.mem_filter.mp hi_mem).2
  have hmi_abs : |m i_max| = 1 := by
    rcases hm_vec i_max with h | h | h
    · simp [h]
    · exact (hmi_nz h).elim
    · simp [h]
  have hsum_split :
      (∑ j : Fin k, m j * v j) =
        m i_max * v i_max + ∑ j ∈ Finset.univ.filter (· < i_max), m j * v j := by
    have hsub :
        (∑ j : Fin k, m j * v j) =
          ∑ j ∈ insert i_max (Finset.univ.filter (· < i_max)), m j * v j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj_not
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hj_not
      have hmj_zero : m j = 0 := by
        by_contra hmj_nz
        have hj_mem : j ∈ signedSupport m := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmj_nz⟩
        have hj_le : j ≤ i_max := Finset.le_max' (signedSupport m) j hj_mem
        exact hj_not.2 (lt_of_le_of_ne hj_le hj_not.1)
      simp [hmj_zero]
    rw [hsub, Finset.sum_insert]
    simp
  have hlow_eq :
      (∑ j ∈ Finset.univ.filter (· < i_max), m j * v j) = -(m i_max * v i_max) := by
    linarith
  have hvi_pos : 0 < v i_max := hpos i_max
  have hmain_abs : |m i_max * v i_max| = v i_max := by
    rw [abs_mul, hmi_abs, one_mul, abs_of_pos hvi_pos]
  have hlow_abs :
      |∑ j ∈ Finset.univ.filter (· < i_max), m j * v j| < v i_max := by
    calc
      |∑ j ∈ Finset.univ.filter (· < i_max), m j * v j|
        ≤ ∑ j ∈ Finset.univ.filter (· < i_max), |m j * v j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (· < i_max), v j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hvj_pos : 0 < v j := hpos j
          rw [abs_mul, abs_of_pos hvj_pos]
          calc
            |m j| * v j ≤ 1 * v j :=
              Int.mul_le_mul_of_nonneg_right (abs_le_one_of_isSignedVec hm_vec j) (le_of_lt hvj_pos)
            _ = v j := one_mul _
      _ < v i_max := hsup i_max
  rw [hlow_eq, abs_neg, hmain_abs] at hlow_abs
  exact lt_irrefl _ hlow_abs

/-- Lacunary dyadic integer speeds `v_j = 2^{h j}` (`j = 0, …, k - 1`). -/
def dyadicLacunarySpeeds (k h : ℕ) (j : Fin k) : ℤ :=
  ((2 ^ (h * (j : ℕ)) : ℕ) : ℤ)

theorem isPositiveStrictMono_dyadicLacunarySpeeds (k : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    IsPositiveStrictMono (dyadicLacunarySpeeds k h) := by
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · unfold dyadicLacunarySpeeds
    exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  · unfold dyadicLacunarySpeeds
    have hexp_lt : h * (i : ℕ) < h * (j : ℕ) :=
      Nat.mul_lt_mul_of_pos_left hij (by omega)
    exact_mod_cast Nat.pow_lt_pow_right (by norm_num) hexp_lt

/-- For `h ≥ 1`, the lacunary dyadic speeds `v_j = 2^{h j}` are dissociated (have no nonzero
`{-1, 0, 1}`-linear relations). -/
theorem isDissociated_dyadicLacunarySpeeds (k : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    IsDissociated (dyadicLacunarySpeeds k h) := by
  let B : ℕ := 2 ^ h
  have hB2 : 2 ≤ B := by
    dsimp [B]
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have hv_eq : ∀ j : Fin k, dyadicLacunarySpeeds k h j = ((B ^ (j : ℕ) : ℕ) : ℤ) := by
    intro j
    unfold dyadicLacunarySpeeds
    dsimp [B]
    rw [← pow_mul]
  apply isDissociated_of_superincreasing (isPositiveStrictMono_dyadicLacunarySpeeds k hh).1
  intro i
  have himg : (Finset.univ.filter (· < i)).image (fun j : Fin k ↦ (j : ℕ)) =
      Finset.range (i : ℕ) := by
    ext l
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hl
      exact ⟨⟨l, lt_trans hl i.isLt⟩, hl, rfl⟩
  have hsum_eq :
      (∑ j ∈ Finset.univ.filter (· < i), dyadicLacunarySpeeds k h j) =
        ∑ l ∈ Finset.range (i : ℕ), ((B ^ l : ℕ) : ℤ) := by
    rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h)]
    refine Finset.sum_congr rfl fun j _ ↦ hv_eq j
  rw [hsum_eq, hv_eq i]
  exact_mod_cast sum_geom_lt_pow hB2 (i : ℕ)

theorem noOddSignedRelation_dyadicLacunarySpeeds (k : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    NoOddSignedRelation (dyadicLacunarySpeeds k h) :=
  noOddSignedRelation_of_isDissociated (isDissociated_dyadicLacunarySpeeds k hh)

/-- Non-extremal base-`B` digits `{1, …, B - 2}` avoiding the all-zero digit `0` and all-one
digit `B - 1` (when `B = 2^h`). -/
def admissibleDigits (B : ℕ) : Finset ℕ :=
  Finset.Ico 1 (B - 1)

/-- Base-`B` integer prefixes of length `n` all of whose `n` digits lie in `{1, …, B - 2}`. -/
def admissiblePrefixes (B : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 =>
      ((admissiblePrefixes B n) ×ˢ (admissibleDigits B)).image (fun p ↦ p.1 * B + p.2)

lemma card_admissiblePrefixes_le {B : ℕ} (hB : 2 ≤ B) (n : ℕ) :
    (admissiblePrefixes B n).card ≤ (B - 2) ^ n := by
  induction n with
  | zero => simp [admissiblePrefixes]
  | succ n ih =>
    unfold admissiblePrefixes
    have hdig : (admissibleDigits B).card = B - 2 := by
      unfold admissibleDigits
      rw [Nat.card_Ico]
      omega
    calc
      (((admissiblePrefixes B n) ×ˢ (admissibleDigits B)).image (fun p ↦ p.1 * B + p.2)).card
        ≤ ((admissiblePrefixes B n) ×ˢ (admissibleDigits B)).card := Finset.card_image_le
      _ = (admissiblePrefixes B n).card * (admissibleDigits B).card := Finset.card_product _ _
      _ ≤ (B - 2) ^ n * (B - 2) := by
          rw [hdig]
          exact Nat.mul_le_mul_right (B - 2) ih
      _ = (B - 2) ^ (n + 1) := (pow_succ (B - 2) n).symm

lemma floor_mul_pow_mem_admissiblePrefixes {B : ℕ} (hB : 2 ≤ B)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) {δ : ℝ} (hBδ : ((B : ℝ))⁻¹ ≤ δ) :
    ∀ (n : ℕ), (∀ l : ℕ, l < n → δ < distInt (t * ((B : ℝ) ^ l))) →
      ⌊t * ((B : ℝ) ^ n)⌋.toNat ∈ admissiblePrefixes B n := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  intro n
  induction n with
  | zero =>
    intro _
    have hfl : ⌊t⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using ht.1, by simpa using ht.2⟩
    rw [pow_zero, mul_one, hfl]
    simp [admissiblePrefixes]
  | succ n ih =>
    intro hgood
    have ha_mem : ⌊t * ((B : ℝ) ^ n)⌋.toNat ∈ admissiblePrefixes B n :=
      ih fun l hl ↦ hgood l (Nat.lt_succ_of_lt hl)
    let a : ℕ := ⌊t * ((B : ℝ) ^ n)⌋.toNat
    let a' : ℕ := ⌊t * ((B : ℝ) ^ (n + 1))⌋.toNat
    have htn_nn : 0 ≤ t * ((B : ℝ) ^ n) := mul_nonneg ht.1 (by positivity)
    have htn1_nn : 0 ≤ t * ((B : ℝ) ^ (n + 1)) := mul_nonneg ht.1 (by positivity)
    have ha_int : ((a : ℕ) : ℤ) = ⌊t * ((B : ℝ) ^ n)⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr htn_nn)
    have ha'_int : ((a' : ℕ) : ℤ) = ⌊t * ((B : ℝ) ^ (n + 1))⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr htn1_nn)
    have ha_le : (a : ℝ) ≤ t * ((B : ℝ) ^ n) := by
      have h := Int.floor_le (t * ((B : ℝ) ^ n))
      rwa [← ha_int, Int.cast_natCast] at h
    have ha_lt : t * ((B : ℝ) ^ n) < (a : ℝ) + 1 := by
      have h := Int.lt_floor_add_one (t * ((B : ℝ) ^ n))
      rwa [← ha_int, Int.cast_natCast] at h
    have ha'_le : (a' : ℝ) ≤ t * ((B : ℝ) ^ (n + 1)) := by
      have h := Int.floor_le (t * ((B : ℝ) ^ (n + 1)))
      rwa [← ha'_int, Int.cast_natCast] at h
    have ha'_lt : t * ((B : ℝ) ^ (n + 1)) < (a' : ℝ) + 1 := by
      have h := Int.lt_floor_add_one (t * ((B : ℝ) ^ (n + 1)))
      rwa [← ha'_int, Int.cast_natCast] at h
    have hpow_step : t * ((B : ℝ) ^ (n + 1)) = (t * ((B : ℝ) ^ n)) * (B : ℝ) := by
      rw [pow_succ]; ring
    have haB_le_a' : a * B ≤ a' := by
      have hltR : ((a * B : ℕ) : ℝ) < ((a' + 1 : ℕ) : ℝ) := by
        push_cast
        have hmul : (a : ℝ) * (B : ℝ) ≤ (t * ((B : ℝ) ^ n)) * (B : ℝ) :=
          mul_le_mul_of_nonneg_right ha_le (le_of_lt hB_pos)
        linarith
      have hltN : a * B < a' + 1 := by exact_mod_cast hltR
      omega
    have ha'_lt_next : a' < a * B + B := by
      have hltR : (a' : ℝ) < ((a * B + B : ℕ) : ℝ) := by
        push_cast
        have hmul : (t * ((B : ℝ) ^ n)) * (B : ℝ) < ((a : ℝ) + 1) * (B : ℝ) :=
          mul_lt_mul_of_pos_right ha_lt hB_pos
        linarith
      exact_mod_cast hltR
    let d : ℕ := a' - a * B
    have hd_eq : a * B + d = a' := by dsimp [d]; omega
    have hd_lt_B : d < B := by dsimp [d]; omega
    have hn_good : δ < distInt (t * ((B : ℝ) ^ n)) := hgood n (Nat.lt_succ_self n)
    have hd_ge1 : 1 ≤ d := by
      by_contra hd0
      have hd_zero : d = 0 := by omega
      have ha'_eq : (a' : ℝ) = (a : ℝ) * (B : ℝ) := by
        have hnat : a' = a * B := by omega
        exact_mod_cast hnat
      have hupper : t * ((B : ℝ) ^ n) - (a : ℝ) < ((B : ℝ))⁻¹ := by
        rw [inv_eq_one_div, lt_div_iff₀ hB_pos]
        linarith
      have hdist : distInt (t * ((B : ℝ) ^ n)) ≤ t * ((B : ℝ) ^ n) - (a : ℝ) := by
        have h := distInt_le_abs_sub_int (t * ((B : ℝ) ^ n)) (a : ℤ)
        have habs : |t * ((B : ℝ) ^ n) - ((a : ℤ) : ℝ)| = t * ((B : ℝ) ^ n) - (a : ℝ) := by
          push_cast
          exact abs_of_nonneg (by linarith)
        rwa [habs] at h
      linarith
    have hd_lt_Bm1 : d < B - 1 := by
      by_contra hnot_lt
      have hd_eq_Bm1 : d = B - 1 := by omega
      have hnat : a' + 1 = (a + 1) * B := by
        calc
          a' + 1 = a * B + ((B - 1) + 1) := by omega
          _ = a * B + B := by rw [Nat.sub_add_cancel (by omega)]
          _ = (a + 1) * B := by ring
      have ha'_eq : (a' : ℝ) + 1 = ((a : ℝ) + 1) * (B : ℝ) := by exact_mod_cast hnat
      have hupper : ((a : ℝ) + 1) - t * ((B : ℝ) ^ n) ≤ ((B : ℝ))⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hB_pos]
        linarith
      have hdist : distInt (t * ((B : ℝ) ^ n)) ≤ ((a : ℝ) + 1) - t * ((B : ℝ) ^ n) := by
        have h := distInt_le_abs_sub_int (t * ((B : ℝ) ^ n)) ((a + 1 : ℕ) : ℤ)
        have habs : |t * ((B : ℝ) ^ n) - (((a + 1 : ℕ) : ℤ) : ℝ)| =
            ((a : ℝ) + 1) - t * ((B : ℝ) ^ n) := by
          push_cast
          rw [abs_of_neg (by linarith)]
          ring
        rwa [habs] at h
      linarith
    have hd_mem : d ∈ admissibleDigits B :=
      Finset.mem_Ico.mpr ⟨hd_ge1, hd_lt_Bm1⟩
    unfold admissiblePrefixes
    exact Finset.mem_image.mpr ⟨(a, d), Finset.mem_product.mpr ⟨ha_mem, hd_mem⟩, hd_eq⟩

/-- **Lacunary Dyadic Good-Times Measure Upper Bound**:
for `h ≥ 1` and `2^{-h} ≤ δ`, every good time for the dissociated speeds `v_j = 2^{h j}`
(`j < k`) must avoid both the all-zero and all-one disjoint `h`-bit blocks in each of the first `k`
base-`2^h` digits, forcing `|goodTimesOpen v δ| ≤ (1 - 2 · 2^{-h})^k`. -/
theorem dyadicLacunarySpeeds_goodTimesOpen_measure_le (k : ℕ) {h : ℕ} (hh : 1 ≤ h)
    {δ : ℝ} (hδ : (2 : ℝ)⁻¹ ^ h ≤ δ) :
    (volume (goodTimesOpen (dyadicLacunarySpeeds k h) (fun _ ↦ δ))).toReal ≤
      (1 - 2 * (2 : ℝ)⁻¹ ^ h) ^ k := by
  let B : ℕ := 2 ^ h
  have hB2 : 2 ≤ B := by
    dsimp [B]
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have hBR : (B : ℝ) = (2 : ℝ) ^ h := by dsimp [B]; push_cast; rfl
  have hB_pos : (0 : ℝ) < (B : ℝ) := by rw [hBR]; positivity
  have hBk_pos : (0 : ℝ) < (B : ℝ) ^ k := by positivity
  have hBinv : ((B : ℝ))⁻¹ = (2 : ℝ)⁻¹ ^ h := by rw [hBR, inv_pow]
  have hBδ : ((B : ℝ))⁻¹ ≤ δ := by rwa [hBinv]
  let S : Set ℝ := goodTimesOpen (dyadicLacunarySpeeds k h) (fun _ ↦ δ)
  let U : Set ℝ :=
    ⋃ a ∈ admissiblePrefixes B k,
      Set.Ico ((a : ℝ) / ((B : ℝ) ^ k)) (((a + 1 : ℕ) : ℝ) / ((B : ℝ) ^ k))
  have hsub : S ⊆ U := by
    intro t ht
    have ht_Ico : t ∈ Set.Ico (0 : ℝ) 1 := ht.1
    have hgood : ∀ l : ℕ, l < k → δ < distInt (t * ((B : ℝ) ^ l)) := by
      intro l hl
      have hj := ht.2 ⟨l, hl⟩
      have hv_cast : ((dyadicLacunarySpeeds k h ⟨l, hl⟩ : ℤ) : ℝ) = (B : ℝ) ^ l := by
        unfold dyadicLacunarySpeeds
        rw [hBR, ← pow_mul]
        push_cast
        rfl
      rwa [hv_cast] at hj
    have ha_mem : ⌊t * ((B : ℝ) ^ k)⌋.toNat ∈ admissiblePrefixes B k :=
      floor_mul_pow_mem_admissiblePrefixes hB2 ht_Ico hBδ k hgood
    let a : ℕ := ⌊t * ((B : ℝ) ^ k)⌋.toNat
    have htk_nn : 0 ≤ t * ((B : ℝ) ^ k) := mul_nonneg ht_Ico.1 (le_of_lt hBk_pos)
    have ha_int : ((a : ℕ) : ℤ) = ⌊t * ((B : ℝ) ^ k)⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr htk_nn)
    have ha_le : (a : ℝ) ≤ t * ((B : ℝ) ^ k) := by
      have h := Int.floor_le (t * ((B : ℝ) ^ k))
      rwa [← ha_int, Int.cast_natCast] at h
    have ha_lt : t * ((B : ℝ) ^ k) < ((a + 1 : ℕ) : ℝ) := by
      have h := Int.lt_floor_add_one (t * ((B : ℝ) ^ k))
      rw [← ha_int] at h
      push_cast at h ⊢
      exact h
    have ht_bin : t ∈ Set.Ico ((a : ℝ) / ((B : ℝ) ^ k)) (((a + 1 : ℕ) : ℝ) / ((B : ℝ) ^ k)) :=
      ⟨(div_le_iff₀ hBk_pos).mpr ha_le, (lt_div_iff₀ hBk_pos).mpr ha_lt⟩
    exact Set.mem_biUnion ha_mem ht_bin
  have hvol_le :
      volume S ≤ (((B - 2) ^ k : ℕ) : ENNReal) * ENNReal.ofReal (1 / ((B : ℝ) ^ k)) := by
    calc
      volume S ≤ volume U := measure_mono hsub
      _ ≤ ∑ a ∈ admissiblePrefixes B k,
            volume (Set.Ico ((a : ℝ) / ((B : ℝ) ^ k)) (((a + 1 : ℕ) : ℝ) / ((B : ℝ) ^ k))) :=
          measure_biUnion_finset_le _ _
      _ = ∑ _a ∈ admissiblePrefixes B k, ENNReal.ofReal (1 / ((B : ℝ) ^ k)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Real.volume_Ico]
          congr 1
          push_cast
          ring
      _ = ((admissiblePrefixes B k).card : ENNReal) * ENNReal.ofReal (1 / ((B : ℝ) ^ k)) := by
          simp
      _ ≤ (((B - 2) ^ k : ℕ) : ENNReal) * ENNReal.ofReal (1 / ((B : ℝ) ^ k)) := by
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_admissiblePrefixes_le hB2 k))
            zero_le
  have hrhs_ne_top :
      (((B - 2) ^ k : ℕ) : ENNReal) * ENNReal.ofReal (1 / ((B : ℝ) ^ k)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have htoReal := ENNReal.toReal_mono hrhs_ne_top hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / ((B : ℝ) ^ k))] at htoReal
  have hrhs_eq :
      (((B - 2) ^ k : ℕ) : ℝ) * (1 / ((B : ℝ) ^ k)) = (1 - 2 * (2 : ℝ)⁻¹ ^ h) ^ k := by
    push_cast
    rw [Nat.cast_sub hB2]
    have hbase : ((B : ℝ) - 2) / (B : ℝ) = 1 - 2 * (2 : ℝ)⁻¹ ^ h := by
      rw [← hBinv]
      field_simp [ne_of_gt hB_pos]
    calc
      ((B : ℝ) - 2) ^ k * (1 / (B : ℝ) ^ k)
        = (((B : ℝ) - 2) / (B : ℝ)) ^ k := by rw [div_pow]; ring
      _ = (1 - 2 * (2 : ℝ)⁻¹ ^ h) ^ k := by rw [hbase]
  rwa [hrhs_eq] at htoReal

lemma exists_dyadic_step_for_threshold {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    ∃ h : ℕ, 1 ≤ h ∧ (2 : ℝ)⁻¹ ^ h ≤ δ ∧ δ ≤ 2 * (2 : ℝ)⁻¹ ^ h := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ n ∧ (2 : ℝ)⁻¹ ^ n ≤ δ := by
    rcases exists_nat_gt (1 / δ) with ⟨M, hM⟩
    refine ⟨M + 1, by omega, ?_⟩
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (M + 1) := by positivity
    have hpow_gt : (M + 1 : ℝ) ≤ (2 : ℝ) ^ (M + 1) := by
      exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := M + 1))
    have hgt : 1 / δ < (2 : ℝ) ^ (M + 1) := by
      have hM1 : (M : ℝ) < (M + 1 : ℝ) := by linarith
      exact lt_of_lt_of_le (lt_trans hM hM1) hpow_gt
    have hmul : (1 : ℝ) < (2 : ℝ) ^ (M + 1) * δ := (div_lt_iff₀ hδ0).mp hgt
    rw [inv_pow, inv_eq_one_div]
    exact le_of_lt ((div_lt_iff₀ hpow_pos).mpr (by linarith))
  let h : ℕ := Nat.find hex
  have hh_spec : 1 ≤ h ∧ (2 : ℝ)⁻¹ ^ h ≤ δ := Nat.find_spec hex
  refine ⟨h, hh_spec.1, hh_spec.2, ?_⟩
  by_cases hh1 : h = 1
  · rw [hh1]
    norm_num
    linarith
  · have hh_ge2 : 2 ≤ h := by omega
    have hmin := Nat.find_min hex (m := h - 1) (by omega)
    have hnot_le : ¬ ((2 : ℝ)⁻¹ ^ (h - 1) ≤ δ) := fun hle ↦ hmin ⟨by omega, hle⟩
    have hlt : δ < (2 : ℝ)⁻¹ ^ (h - 1) := not_le.mp hnot_le
    have hpow_eq : (2 : ℝ)⁻¹ ^ (h - 1) = 2 * (2 : ℝ)⁻¹ ^ h := by
      have hsub : h = (h - 1) + 1 := by omega
      nth_rw 2 [hsub]
      rw [pow_succ]
      ring
    linarith

/-- **Exponential Upper Bound on Actual Good-Times Measure for Dissociated Speeds**:
for every `k : ℕ` and `δ ∈ (0, 1 / 2]`, choosing `h = ⌈log₂(1 / δ)⌉ ≥ 1` and `v_j = 2^{h j}`
yields positive strictly increasing dissociated speeds (`IsDissociated v`, hence
`NoOddSignedRelation v`) whose good-times Lebesgue measure satisfies
`|goodTimesOpen v δ| ≤ (1 - 2 · 2^{-h})^k ≤ (1 - δ)^k ≤ exp(-k δ)`. -/
theorem exists_dissociated_goodTimesOpen_measure_le_exp (k : ℕ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    ∃ h : ℕ, 1 ≤ h ∧
      IsPositiveStrictMono (dyadicLacunarySpeeds k h) ∧
      IsDissociated (dyadicLacunarySpeeds k h) ∧
      (volume (goodTimesOpen (dyadicLacunarySpeeds k h) (fun _ ↦ δ))).toReal ≤
        (1 - 2 * (2 : ℝ)⁻¹ ^ h) ^ k ∧
      (1 - 2 * (2 : ℝ)⁻¹ ^ h) ^ k ≤ (1 - δ) ^ k ∧
      (1 - δ) ^ k ≤ Real.exp (-(k : ℝ) * δ) := by
  rcases exists_dyadic_step_for_threshold hδ0 hδ_half with ⟨h, hh1, hlow, hhigh⟩
  refine ⟨h, hh1,
    isPositiveStrictMono_dyadicLacunarySpeeds k hh1,
    isDissociated_dyadicLacunarySpeeds k hh1,
    dyadicLacunarySpeeds_goodTimesOpen_measure_le k hh1 hlow, ?_, ?_⟩
  · have hbase_nn : 0 ≤ 1 - 2 * (2 : ℝ)⁻¹ ^ h := by
      have hpow_le : (2 : ℝ)⁻¹ ^ h ≤ (2 : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hh1
      norm_num at hpow_le
      linarith
    exact pow_le_pow_left₀ hbase_nn (by linarith) k
  · have h1mδ_nn : 0 ≤ 1 - δ := by linarith
    have hexp1 : 1 - δ ≤ Real.exp (-δ) := by
      have h := Real.add_one_le_exp (-δ)
      linarith
    calc
      (1 - δ) ^ k ≤ (Real.exp (-δ)) ^ k := pow_le_pow_left₀ h1mδ_nn hexp1 k
      _ = Real.exp ((k : ℝ) * (-δ)) := (Real.exp_nat_mul (-δ) k).symm
      _ = Real.exp (-(k : ℝ) * δ) := by ring_nf

/-- At the critical baseline `δ₀(k) = (1 / π) arctan(1 / √k)` (`k ≥ 1`), there exist dissociated
ordered positive integer speeds whose good-times Lebesgue measure is at most
`exp(-√k / (2π))`, ruling out any polynomial-in-`k` lower bound on actual good-times measure. -/
theorem exists_dissociated_baseline_goodTimesOpen_measure_le_exp {k : ℕ} (hk : 1 ≤ k) :
    ∃ v : Fin k → ℤ,
      IsPositiveStrictMono v ∧
      IsDissociated v ∧
      (volume (goodTimesOpen v (fun _ ↦ baselineLonelinessThreshold k))).toReal ≤
        Real.exp (-Real.sqrt (k : ℝ) / (2 * Real.pi)) := by
  let δ₀ : ℝ := baselineLonelinessThreshold k
  have hδ₀_pos : 0 < δ₀ := baselineLonelinessThreshold_pos hk
  have hδ₀_half : δ₀ ≤ 1 / 2 := le_trans (baselineLonelinessThreshold_le_quarter hk) (by norm_num)
  rcases exists_dissociated_goodTimesOpen_measure_le_exp k hδ₀_pos hδ₀_half with
    ⟨h, _, hmono, hdiss, hmeas1, hmeas2, hmeas3⟩
  refine ⟨dyadicLacunarySpeeds k h, hmono, hdiss, ?_⟩
  have hmeas_exp :
      (volume (goodTimesOpen (dyadicLacunarySpeeds k h) (fun _ ↦ δ₀))).toReal ≤
        Real.exp (-(k : ℝ) * δ₀) :=
    le_trans hmeas1 (le_trans hmeas2 hmeas3)
  have hδ₀_ge : 1 / (2 * Real.pi * Real.sqrt (k : ℝ)) ≤ δ₀ :=
    baselineLonelinessThreshold_ge hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsk_ne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk_pos)
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hkδ_ge : Real.sqrt (k : ℝ) / (2 * Real.pi) ≤ (k : ℝ) * δ₀ := by
    have hmul : (k : ℝ) * (1 / (2 * Real.pi * Real.sqrt (k : ℝ))) ≤ (k : ℝ) * δ₀ :=
      mul_le_mul_of_nonneg_left hδ₀_ge (le_of_lt hk_pos)
    have hident : (k : ℝ) * (1 / (2 * Real.pi * Real.sqrt (k : ℝ))) =
        Real.sqrt (k : ℝ) / (2 * Real.pi) := by
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hk_pos)
      field_simp [hpi_ne, hsk_ne]
      linear_combination hsq.symm
    rwa [hident] at hmul
  have hexp_le :
      Real.exp (-(k : ℝ) * δ₀) ≤ Real.exp (-Real.sqrt (k : ℝ) / (2 * Real.pi)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_div]
    exact neg_le_neg hkδ_ge
  exact le_trans hmeas_exp hexp_le

end TruthMines.LonelyRunnerSpectralGap
