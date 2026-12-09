import TruthMines.RealGrothendieckConstant.MehlerKernelSeries

/-!
# Algebraic Odd-Index Tail Inequalities, Convex Energy Interpolation, and Midpoint DFT Bounds

This module provides the analytic-to-algebraic bridge from unit-circle regularity and
first-quadrant midpoint sampling to the `headErr` and `tailBound` hypotheses of
`realGrothendieckConstant_lt_of_mixtureBudgets`:

1. **Pure-Algebraic Telescoping Odd-Index Power Sums** (`tsum_inv_odd_pow_le`,
   `tsum_inv_odd_pow_eight_le`):
   For every `p ≥ 1` and `N ≥ 1`,
   `∑' j : ℕ, 1 / ((N + 2 * j + 2 : ℝ) ^ (p + 1)) ≤ 1 / (2 * p * (N : ℝ) ^ p)`,
   proved without integration via `(x + 2)^p - x^p = 2 ∑_{k < p} (x + 2)^{p - 1 - k} x^k`.
   In particular, for `p = 7`, `∑' j, 1 / (N + 2j + 2)^8 ≤ 1 / (14 * N^7)`.

2. **Weighted `ℓ²` Cauchy-Schwarz Odd-Tail Theorem** (`odd_tail_le_of_weighted_sq_le`):
   If `c : ℕ → ℝ` vanishes on even indices and satisfies
   `∀ M, ∑ k ∈ Finset.range M, ((k : ℝ) ^ (2 * m)) * (c k)^2 ≤ C^2` (`m ≥ 1`), then for odd `N ≥ 1`,
   `∑' k : ℕ, |c (k + N + 2)| ≤ C / √(2 * (2 * m - 1) * N^(2 * m - 1))`.

3. **Monotonicity and Convex Linear Interpolation of Nonnegative Power Series**
   (`nonnegPowerSeries_mono`, `nonnegPowerSeries_le_interp`):
   Any nonnegative series `S(r) = ∑' i, w_i * r^(e_i)` (`w_i ≥ 0`) is nondecreasing and convex on
   `[0, ∞)`, satisfying `S(r) ≤ ((r₁ - r)/(r₁ - r₀)) E₀ + ((r - r₀)/(r₁ - r₀)) E₁` on `[r₀, r₁]`.

4. **First-Quadrant Midpoint DFT Aliasing Bound for Odd Analytic Series**
   (`sum_abs_sub_firstQuadrantMidpointDFT_le_tail`):
   For an odd real series `H(z) = ∑_{n odd} c_n z^n` (`∑ |c_n| < ∞`) sampled at the `K`
   first-quadrant midpoint angles `θ_r = (2r + 1) π / (2K)`, negative-frequency modes vanish
   identically so all odd degrees `1 ≤ n < 2K` suffer zero conjugate aliasing and satisfy
   `∑_{1 ≤ n < 2K, n odd} |c_n - cHat_K(n)| ≤ ∑_{m ≥ 4K + 1} |c_m|`.
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

open Filter Topology
open scoped Real

noncomputable section

/-! ## Pure-Algebraic Telescoping Odd-Index Power Sums -/

private lemma two_mul_pow_le_add_two_pow_sub {x : ℝ} (hx : 0 ≤ x) :
    ∀ q : ℕ, 2 * ((q + 1 : ℕ) : ℝ) * x ^ q ≤ (x + 2) ^ (q + 1) - x ^ (q + 1)
  | 0 => by simp
  | q + 1 => by
      have ih := two_mul_pow_le_add_two_pow_sub hx q
      have hsplit : (x + 2) ^ (q + 2) - x ^ (q + 2) =
          (x + 2) * ((x + 2) ^ (q + 1) - x ^ (q + 1)) + 2 * x ^ (q + 1) := by ring
      have hmul : x * (2 * ((q + 1 : ℕ) : ℝ) * x ^ q) ≤
          (x + 2) * ((x + 2) ^ (q + 1) - x ^ (q + 1)) := by
        have hstep1 : x * (2 * ((q + 1 : ℕ) : ℝ) * x ^ q) ≤
            (x + 2) * (2 * ((q + 1 : ℕ) : ℝ) * x ^ q) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hstep2 : (x + 2) * (2 * ((q + 1 : ℕ) : ℝ) * x ^ q) ≤
            (x + 2) * ((x + 2) ^ (q + 1) - x ^ (q + 1)) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
        exact hstep1.trans hstep2
      rw [hsplit]
      push_cast at hmul ⊢
      have hlhs : (2 : ℝ) * ((q : ℝ) + 1 + 1) * x ^ (q + 1) =
          x * (2 * ((q : ℝ) + 1) * x ^ q) + 2 * x ^ (q + 1) := by ring
      linarith

private lemma inv_add_two_pow_le_telescope {x : ℝ} (hx : 0 < x) (q : ℕ) :
    1 / (x + 2) ^ (q + 2) ≤
      1 / (2 * ((q + 1 : ℕ) : ℝ) * x ^ (q + 1)) -
        1 / (2 * ((q + 1 : ℕ) : ℝ) * (x + 2) ^ (q + 1)) := by
  have hx2 : 0 < x + 2 := by linarith
  have hq : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos q)
  have hd1 : (0 : ℝ) < 2 * ((q + 1 : ℕ) : ℝ) * x ^ (q + 1) := by positivity
  have hd2 : (0 : ℝ) < 2 * ((q + 1 : ℕ) : ℝ) * (x + 2) ^ (q + 1) := by positivity
  have hdiff :
      1 / (2 * ((q + 1 : ℕ) : ℝ) * x ^ (q + 1)) -
        1 / (2 * ((q + 1 : ℕ) : ℝ) * (x + 2) ^ (q + 1)) =
      ((x + 2) ^ (q + 1) - x ^ (q + 1)) /
        (2 * ((q + 1 : ℕ) : ℝ) * x ^ (q + 1) * (x + 2) ^ (q + 1)) := by
    field_simp [ne_of_gt hq, ne_of_gt (pow_pos hx (q + 1)), ne_of_gt (pow_pos hx2 (q + 1))]
  rw [hdiff]
  calc
    1 / (x + 2) ^ (q + 2)
        ≤ 1 / (x * (x + 2) ^ (q + 1)) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          calc
            x * (x + 2) ^ (q + 1) ≤ (x + 2) * (x + 2) ^ (q + 1) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (x + 2) ^ (q + 2) := by ring
    _ = (2 * ((q + 1 : ℕ) : ℝ) * x ^ q) /
          (2 * ((q + 1 : ℕ) : ℝ) * x ^ (q + 1) * (x + 2) ^ (q + 1)) := by
          have hxp : x ^ (q + 1) = x * x ^ q := by ring
          rw [hxp]
          field_simp [ne_of_gt hq, ne_of_gt hx, ne_of_gt (pow_pos hx q),
            ne_of_gt (pow_pos hx2 (q + 1))]
    _ ≤ ((x + 2) ^ (q + 1) - x ^ (q + 1)) /
          (2 * ((q + 1 : ℕ) : ℝ) * x ^ (q + 1) * (x + 2) ^ (q + 1)) :=
          div_le_div_of_nonneg_right
            (two_mul_pow_le_add_two_pow_sub (le_of_lt hx) q) (by positivity)

private lemma sum_range_sub_telescope (f : ℕ → ℝ) :
    ∀ M : ℕ, (∑ j ∈ Finset.range M, (f j - f (j + 1))) = f 0 - f M
  | 0 => by simp
  | M + 1 => by
      rw [Finset.sum_range_succ, sum_range_sub_telescope f M]
      ring

/-- **Pure-Algebraic Telescoping Odd-Index Tail Sum Bound**:
For every `N ≥ 1` and `q : ℕ`, the shifted inverse `(q + 2)`-th power sum satisfies
`∑' j : ℕ, 1 / ((N + 2 * j + 2 : ℝ) ^ (q + 2)) ≤ 1 / (2 * (q + 1) * (N : ℝ) ^ (q + 1))`. -/
theorem tsum_inv_odd_pow_le {N : ℕ} (hN : 1 ≤ N) (q : ℕ) :
    Summable (fun j : ℕ => 1 / (((N + 2 * j + 2 : ℕ) : ℝ) ^ (q + 2))) ∧
    (∑' j : ℕ, 1 / (((N + 2 * j + 2 : ℕ) : ℝ) ^ (q + 2))) ≤
      1 / (2 * ((q + 1 : ℕ) : ℝ) * (N : ℝ) ^ (q + 1)) := by
  let tele : ℕ → ℝ := fun j =>
    1 / (2 * ((q + 1 : ℕ) : ℝ) * (((N + 2 * j : ℕ) : ℝ) ^ (q + 1)))
  have hpart : ∀ M : ℕ,
      (∑ j ∈ Finset.range M, 1 / (((N + 2 * j + 2 : ℕ) : ℝ) ^ (q + 2))) ≤
        1 / (2 * ((q + 1 : ℕ) : ℝ) * (N : ℝ) ^ (q + 1)) := by
    intro M
    calc
      (∑ j ∈ Finset.range M, 1 / (((N + 2 * j + 2 : ℕ) : ℝ) ^ (q + 2)))
          ≤ ∑ j ∈ Finset.range M, (tele j - tele (j + 1)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hpos : (0 : ℝ) < ((N + 2 * j : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (by omega)
            have hstep := inv_add_two_pow_le_telescope hpos q
            have hcast1 : (((N + 2 * j : ℕ) : ℝ) + 2) = ((N + 2 * j + 2 : ℕ) : ℝ) := by
              push_cast; ring
            have hcast2 : ((N + 2 * (j + 1) : ℕ) : ℝ) = ((N + 2 * j + 2 : ℕ) : ℝ) := by
              rfl
            dsimp [tele]
            rwa [hcast1, ← hcast2] at hstep
      _ = tele 0 - tele M := sum_range_sub_telescope tele M
      _ ≤ tele 0 := by
            have hnn : 0 ≤ tele M := by
              dsimp [tele]; positivity
            linarith
      _ = 1 / (2 * ((q + 1 : ℕ) : ℝ) * (N : ℝ) ^ (q + 1)) := by simp [tele]
  have hnn : ∀ j : ℕ, (0 : ℝ) ≤ 1 / (((N + 2 * j + 2 : ℕ) : ℝ) ^ (q + 2)) :=
    fun _ => by positivity
  have hsum : Summable (fun j : ℕ => 1 / (((N + 2 * j + 2 : ℕ) : ℝ) ^ (q + 2))) :=
    summable_of_sum_range_le hnn hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

/-- Eighth-power specialization (`q = 6`):
`∑' j : ℕ, 1 / (N + 2j + 2)^8 ≤ 1 / (14 * N^7)`. -/
theorem tsum_inv_odd_pow_eight_le {N : ℕ} (hN : 1 ≤ N) :
    (∑' j : ℕ, 1 / (((N + 2 * j + 2 : ℕ) : ℝ) ^ 8)) ≤ 1 / (14 * (N : ℝ) ^ 7) := by
  have h := (tsum_inv_odd_pow_le hN 6).2
  norm_num at h ⊢
  exact h

/-! ## Weighted `ℓ²` Cauchy-Schwarz Odd-Index Tail Theorem -/

private lemma sum_odd_step_eq_sum_range_two_mul {c : ℕ → ℝ}
    (heven : ∀ k, Even k → c k = 0) {N : ℕ} (hoddN : Odd N) :
    ∀ M : ℕ,
      (∑ j ∈ Finset.range M, |c (N + 2 * j + 2)|) =
        ∑ k ∈ Finset.range (2 * M), |c (k + N + 2)|
  | 0 => by simp
  | M + 1 => by
      have h2 : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
      rw [Finset.sum_range_succ, sum_odd_step_eq_sum_range_two_mul heven hoddN M,
        h2, Finset.sum_range_succ, Finset.sum_range_succ]
      have hidx1 : 2 * M + N + 2 = N + 2 * M + 2 := by omega
      have hev2 : Even (2 * M + 1 + N + 2) := by
        rcases hoddN with ⟨m, hm⟩
        exact ⟨M + m + 2, by omega⟩
      rw [hidx1, heven _ hev2, abs_zero, add_zero]

private lemma sum_weighted_odd_step_le_range (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (N : ℕ) :
    ∀ M : ℕ,
      (∑ j ∈ Finset.range M, w (N + 2 * j + 2)) ≤
        ∑ k ∈ Finset.range (N + 2 * M + 2), w k
  | 0 => Finset.sum_nonneg fun k _ => hw k
  | M + 1 => by
      rw [Finset.sum_range_succ]
      have hlen : N + 2 * (M + 1) + 2 = (N + 2 * M + 2) + 1 + 1 := by omega
      rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ]
      have ih := sum_weighted_odd_step_le_range w hw N M
      have hextra : 0 ≤ w ((N + 2 * M + 2) + 1) := hw _
      linarith

private lemma summable_shift_tail {f : ℕ → ℝ} (hf : Summable f) (M : ℕ) :
    Summable (fun k : ℕ => f (k + M)) :=
  (summable_nat_add_iff M).mpr hf

/-- **Weighted `ℓ²` Cauchy-Schwarz Odd-Tail Theorem** (rational comparison form directly
compatible with `realGrothendieckConstant_lt_of_mixtureBudgets`):
If `c : ℕ → ℝ` vanishes on even degrees and its `(2r + 2)`-weighted partial `ℓ²` sums are
bounded by `C^2`, then for any odd `N` and any `T ≥ 0` with
`C^2 ≤ 2 * (2r + 1) * N^(2r + 1) * T^2`, the infinite tail satisfies
`∑' k : ℕ, |c (k + N + 2)| ≤ T`. -/
theorem odd_tail_le_of_weighted_sq_le {c : ℕ → ℝ}
    (heven : ∀ k, Even k → c k = 0)
    (hsum : Summable (fun k : ℕ => |c k|))
    (r : ℕ) {C : ℝ}
    (hC_sq : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, ((k : ℝ) ^ (2 * r + 2)) * (c k) ^ 2) ≤ C ^ 2)
    {N : ℕ} (hoddN : Odd N) {T : ℝ} (hT : 0 ≤ T)
    (hcmp : C ^ 2 ≤ 2 * ((2 * r + 1 : ℕ) : ℝ) * (N : ℝ) ^ (2 * r + 1) * T ^ 2) :
    (∑' k : ℕ, |c (k + N + 2)|) ≤ T := by
  have hN1 : 1 ≤ N := by rcases hoddN with ⟨m, rfl⟩; omega
  have hshift' : Summable (fun k : ℕ => |c (k + N + 2)|) :=
    (summable_shift_tail hsum (N + 2)).congr fun k => by rw [Nat.add_assoc]
  refine hshift'.tsum_le_of_sum_range_le fun K => ?_
  have hsub_le :
      (∑ k ∈ Finset.range K, |c (k + N + 2)|) ≤
        ∑ k ∈ Finset.range (2 * K), |c (k + N + 2)| :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun _ _ _ => abs_nonneg _)
  refine hsub_le.trans ?_
  rw [← sum_odd_step_eq_sum_range_two_mul heven hoddN K]
  let a : ℕ → ℝ := fun j =>
    (((N + 2 * j + 2 : ℕ) : ℝ) ^ (r + 1)) * |c (N + 2 * j + 2)|
  let b : ℕ → ℝ := fun j =>
    1 / (((N + 2 * j + 2 : ℕ) : ℝ) ^ (r + 1))
  have hab : ∀ j : ℕ, a j * b j = |c (N + 2 * j + 2)| := by
    intro j
    dsimp [a, b]
    have hpos : (0 : ℝ) < (((N + 2 * j + 2 : ℕ) : ℝ) ^ (r + 1)) :=
      pow_pos (Nat.cast_pos.mpr (by omega)) _
    rw [mul_comm _ |c (N + 2 * j + 2)|, mul_assoc, mul_one_div_cancel (ne_of_gt hpos), mul_one]
  have hcs :
      (∑ j ∈ Finset.range K, |c (N + 2 * j + 2)|) ^ 2 ≤
        (∑ j ∈ Finset.range K, a j ^ 2) * (∑ j ∈ Finset.range K, b j ^ 2) := by
    simpa only [hab] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K) a b
  have ha_le : (∑ j ∈ Finset.range K, a j ^ 2) ≤ C ^ 2 := by
    have ha_eq : (∑ j ∈ Finset.range K, a j ^ 2) =
        ∑ j ∈ Finset.range K,
          (((N + 2 * j + 2 : ℕ) : ℝ) ^ (2 * r + 2)) * (c (N + 2 * j + 2)) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [a]
      rw [mul_pow, sq_abs, ← pow_mul]
      have hexp : (r + 1) * 2 = 2 * r + 2 := by omega
      rw [hexp]
    rw [ha_eq]
    exact (sum_weighted_odd_step_le_range
      (fun k => ((k : ℝ) ^ (2 * r + 2)) * (c k) ^ 2)
      (fun k => mul_nonneg (pow_nonneg (Nat.cast_nonneg k) _) (sq_nonneg _)) N K).trans
      (hC_sq (N + 2 * K + 2))
  let D : ℝ := 2 * ((2 * r + 1 : ℕ) : ℝ) * (N : ℝ) ^ (2 * r + 1)
  have hD_pos : 0 < D :=
    mul_pos (mul_pos two_pos (Nat.cast_pos.mpr (Nat.succ_pos _)))
      (pow_pos (Nat.cast_pos.mpr hN1) _)
  have hb_le : (∑ j ∈ Finset.range K, b j ^ 2) ≤ 1 / D := by
    have hb_eq : (∑ j ∈ Finset.range K, b j ^ 2) =
        ∑ j ∈ Finset.range K, 1 / (((N + 2 * j + 2 : ℕ) : ℝ) ^ (2 * r + 2)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [b]
      rw [div_pow, one_pow, ← pow_mul]
      have hexp : (r + 1) * 2 = 2 * r + 2 := by omega
      rw [hexp]
    rw [hb_eq]
    have htele := tsum_inv_odd_pow_le hN1 (2 * r)
    exact (htele.1.sum_le_tsum (Finset.range K)
      fun _ _ => one_div_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)).trans htele.2
  have hsq_le : (∑ j ∈ Finset.range K, |c (N + 2 * j + 2)|) ^ 2 ≤ T ^ 2 := by
    calc
      (∑ j ∈ Finset.range K, |c (N + 2 * j + 2)|) ^ 2
          ≤ (∑ j ∈ Finset.range K, a j ^ 2) * (∑ j ∈ Finset.range K, b j ^ 2) := hcs
      _ ≤ C ^ 2 * (1 / D) :=
          mul_le_mul ha_le hb_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) ha_le)
      _ ≤ (D * T ^ 2) * (1 / D) :=
          mul_le_mul_of_nonneg_right hcmp (one_div_nonneg.mpr (le_of_lt hD_pos))
      _ = T ^ 2 := by
          rw [mul_comm D (T ^ 2), mul_assoc, mul_one_div_cancel (ne_of_gt hD_pos), mul_one]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K, |c (N + 2 * j + 2)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [← Real.sqrt_sq hsum_nn, ← Real.sqrt_sq hT]
  exact Real.sqrt_le_sqrt hsq_le

/-! ## Monotonicity and Convex Linear Interpolation of Nonnegative Power Series -/

private lemma pow_le_secant_of_mem_Icc {r₀ r₁ r : ℝ}
    (hr₀ : 0 ≤ r₀) (h0 : r₀ ≤ r) (h1 : r ≤ r₁) (hlt : r₀ < r₁) (e : ℕ) :
    r ^ e ≤ ((r₁ - r) / (r₁ - r₀)) * r₀ ^ e + ((r - r₀) / (r₁ - r₀)) * r₁ ^ e := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ e) := convexOn_pow e
  have ha : 0 ≤ (r₁ - r) / (r₁ - r₀) := div_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ (r - r₀) / (r₁ - r₀) := div_nonneg (by linarith) (by linarith)
  have hab : (r₁ - r) / (r₁ - r₀) + (r - r₀) / (r₁ - r₀) = 1 := by
    field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
  have hcomb : ((r₁ - r) / (r₁ - r₀)) * r₀ + ((r - r₀) / (r₁ - r₀)) * r₁ = r := by
    field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
  have hres := hconv.2 hr₀ (le_trans hr₀ (le_of_lt hlt)) ha hb hab
  simp only [smul_eq_mul] at hres
  rwa [hcomb] at hres

/-- Monotonicity of a nonnegative power series `∑' i, w i * r^(deg i)` on `[0, r₀]`. -/
theorem nonnegPowerSeries_mono {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (deg : ι → ℕ) {r r₀ E₀ : ℝ} (hr : 0 ≤ r) (hle : r ≤ r₀)
    (hsum₀ : Summable (fun i : ι => w i * r₀ ^ deg i))
    (hE₀ : (∑' i : ι, w i * r₀ ^ deg i) ≤ E₀) :
    Summable (fun i : ι => w i * r ^ deg i) ∧
    (∑' i : ι, w i * r ^ deg i) ≤ E₀ := by
  have hterm : ∀ i : ι, w i * r ^ deg i ≤ w i * r₀ ^ deg i :=
    fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hle (deg i)) (hw i)
  have hsum : Summable (fun i : ι => w i * r ^ deg i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (pow_nonneg hr _)) hterm hsum₀
  exact ⟨hsum, (hsum.tsum_le_tsum hterm hsum₀).trans hE₀⟩

/-- Convex secant interpolation for any nonnegative power series `∑' i, w i * r^(deg i)`
on `[r₀, r₁]`. -/
theorem nonnegPowerSeries_le_interp {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (deg : ι → ℕ) {r₀ r₁ r E₀ E₁ : ℝ}
    (hr₀ : 0 ≤ r₀) (h0 : r₀ ≤ r) (h1 : r ≤ r₁) (hlt : r₀ < r₁)
    (hsum₁ : Summable (fun i : ι => w i * r₁ ^ deg i))
    (hE₀ : (∑' i : ι, w i * r₀ ^ deg i) ≤ E₀)
    (hE₁ : (∑' i : ι, w i * r₁ ^ deg i) ≤ E₁) :
    Summable (fun i : ι => w i * r ^ deg i) ∧
    (∑' i : ι, w i * r ^ deg i) ≤
      ((r₁ - r) / (r₁ - r₀)) * E₀ + ((r - r₀) / (r₁ - r₀)) * E₁ := by
  have hsum₀ : Summable (fun i : ι => w i * r₀ ^ deg i) :=
    (nonnegPowerSeries_mono hw deg hr₀ (le_of_lt hlt) hsum₁ le_rfl).1
  have hsum : Summable (fun i : ι => w i * r ^ deg i) :=
    (nonnegPowerSeries_mono hw deg (le_trans hr₀ h0) h1 hsum₁ le_rfl).1
  refine ⟨hsum, ?_⟩
  let α := (r₁ - r) / (r₁ - r₀)
  let β := (r - r₀) / (r₁ - r₀)
  have hα : 0 ≤ α := div_nonneg (by linarith) (by linarith)
  have hβ : 0 ≤ β := div_nonneg (by linarith) (by linarith)
  have hdom : Summable (fun i : ι => α * (w i * r₀ ^ deg i) + β * (w i * r₁ ^ deg i)) :=
    (hsum₀.mul_left α).add (hsum₁.mul_left β)
  have hterm : ∀ i : ι,
      w i * r ^ deg i ≤ α * (w i * r₀ ^ deg i) + β * (w i * r₁ ^ deg i) := by
    intro i
    have hsec := pow_le_secant_of_mem_Icc hr₀ h0 h1 hlt (deg i)
    calc
      w i * r ^ deg i ≤ w i * (α * r₀ ^ deg i + β * r₁ ^ deg i) :=
        mul_le_mul_of_nonneg_left hsec (hw i)
      _ = α * (w i * r₀ ^ deg i) + β * (w i * r₁ ^ deg i) := by ring
  calc
    (∑' i : ι, w i * r ^ deg i)
        ≤ ∑' i : ι, (α * (w i * r₀ ^ deg i) + β * (w i * r₁ ^ deg i)) :=
          hsum.tsum_le_tsum hterm hdom
    _ = α * (∑' i : ι, w i * r₀ ^ deg i) + β * (∑' i : ι, w i * r₁ ^ deg i) := by
          rw [(hsum₀.mul_left α).tsum_add (hsum₁.mul_left β),
            hsum₀.tsum_mul_left α, hsum₁.tsum_mul_left β]
    _ ≤ α * E₀ + β * E₁ :=
          add_le_add (mul_le_mul_of_nonneg_left hE₀ hα) (mul_le_mul_of_nonneg_left hE₁ hβ)

/-! ## First-Quadrant Midpoint Cosine Orthogonality and Analytic DFT Aliasing Bound -/

/-- First-quadrant midpoint angle `θ_{K, r} = (2r + 1) π / (4K)` for `0 ≤ r < K`. -/
def firstQuadrantMidpointAngle (K r : ℕ) : ℝ :=
  ((2 * r + 1 : ℕ) : ℝ) * π / (4 * (K : ℝ))

private lemma sum_cos_firstQuadrantMidpoint_eq_zero {K : ℕ} (hK : 1 ≤ K)
    {d : ℤ} (hndiv : ¬((2 * (K : ℤ)) ∣ d)) :
    (∑ r ∈ Finset.range K,
      Real.cos ((2 * (d : ℝ)) * firstQuadrantMidpointAngle K r)) = 0 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
  let α : ℝ := (d : ℝ) * π / (2 * (K : ℝ))
  have hsin_ne : Real.sin α ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    rcases h0 with ⟨q, hq⟩
    apply hndiv
    refine ⟨q, ?_⟩
    have hpi_ne : (π : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
    have h1 : (d : ℝ) = (q : ℝ) * (2 * (K : ℝ)) := by
      dsimp [α] at hq
      have hmul : (q : ℝ) * π * (2 * (K : ℝ)) = (d : ℝ) * π := by
        rw [hq]; field_simp [hK_ne]
      exact mul_right_cancel₀ hpi_ne (by linarith)
    have hcast : ((d : ℤ) : ℝ) = (((2 * (K : ℤ) * q : ℤ)) : ℝ) := by
      push_cast; linarith
    exact Int.cast_injective hcast
  have htele : ∀ r : ℕ,
      2 * Real.sin α * Real.cos ((2 * (d : ℝ)) * firstQuadrantMidpointAngle K r) =
        Real.sin (((r + 1 : ℕ) : ℝ) * ((d : ℝ) * π / (K : ℝ))) -
          Real.sin ((r : ℝ) * ((d : ℝ) * π / (K : ℝ))) := by
    intro r
    have hsub := Real.sin_sub_sin
      (((r + 1 : ℕ) : ℝ) * ((d : ℝ) * π / (K : ℝ)))
      ((r : ℝ) * ((d : ℝ) * π / (K : ℝ)))
    have harg1 :
        (((r + 1 : ℕ) : ℝ) * ((d : ℝ) * π / (K : ℝ)) +
          (r : ℝ) * ((d : ℝ) * π / (K : ℝ))) / 2 =
        (2 * (d : ℝ)) * firstQuadrantMidpointAngle K r := by
      unfold firstQuadrantMidpointAngle
      push_cast
      field_simp [hK_ne]
      ring
    have harg2 :
        (((r + 1 : ℕ) : ℝ) * ((d : ℝ) * π / (K : ℝ)) -
          (r : ℝ) * ((d : ℝ) * π / (K : ℝ))) / 2 = α := by
      dsimp [α]
      push_cast
      field_simp [hK_ne]
      ring
    rw [harg1, harg2] at hsub
    linarith
  have hmul_sum :
      (2 * Real.sin α) *
        (∑ r ∈ Finset.range K,
          Real.cos ((2 * (d : ℝ)) * firstQuadrantMidpointAngle K r)) = 0 := by
    rw [Finset.mul_sum]
    have hcongr :
        (∑ r ∈ Finset.range K,
          (2 * Real.sin α) * Real.cos ((2 * (d : ℝ)) * firstQuadrantMidpointAngle K r)) =
        ∑ r ∈ Finset.range K,
          (Real.sin (((r + 1 : ℕ) : ℝ) * ((d : ℝ) * π / (K : ℝ))) -
            Real.sin ((r : ℝ) * ((d : ℝ) * π / (K : ℝ)))) :=
      Finset.sum_congr rfl fun r _ => htele r
    rw [hcongr]
    have hneg := sum_range_sub_telescope
      (fun r : ℕ => -Real.sin ((r : ℝ) * ((d : ℝ) * π / (K : ℝ)))) K
    have hrew :
        (∑ r ∈ Finset.range K,
          (Real.sin (((r + 1 : ℕ) : ℝ) * ((d : ℝ) * π / (K : ℝ))) -
            Real.sin ((r : ℝ) * ((d : ℝ) * π / (K : ℝ))))) =
        ∑ r ∈ Finset.range K,
          ((-Real.sin ((r : ℝ) * ((d : ℝ) * π / (K : ℝ)))) -
            (-Real.sin (((r + 1 : ℕ) : ℝ) * ((d : ℝ) * π / (K : ℝ))))) :=
      Finset.sum_congr rfl fun r _ => by ring
    rw [hrew, hneg]
    simp only [Nat.cast_zero, zero_mul, Real.sin_zero, neg_zero, zero_sub, neg_neg]
    have hK_cancel : (K : ℝ) * ((d : ℝ) * π / (K : ℝ)) = (d : ℝ) * π := by
      field_simp [hK_ne]
    rw [hK_cancel]
    exact Real.sin_int_mul_pi d
  exact (mul_eq_zero.mp hmul_sum).resolve_left (mul_ne_zero two_ne_zero hsin_ne)

private lemma sum_cos_firstQuadrantMidpoint_self {K : ℕ} (n : ℕ) :
    (∑ r ∈ Finset.range K,
      Real.cos (((n : ℝ) - (n : ℝ)) * firstQuadrantMidpointAngle K r)) = (K : ℝ) := by
  simp

/-- Exact first-quadrant `K`-point midpoint DFT estimator for an odd real series
`H(e^{iθ}) = ∑'_{m} c_m e^{i m θ}`: zero on even `n`, and
`(1 / K) ∑_{r < K} ∑'_m c_m cos((m - n) θ_{K, r})` on odd `n`. -/
def firstQuadrantMidpointDFT (c : ℕ → ℝ) (K n : ℕ) : ℝ :=
  if n % 2 = 1 then
    (1 / (K : ℝ)) * ∑ r ∈ Finset.range K,
      ∑' m : ℕ, c m * Real.cos (((m : ℝ) - (n : ℝ)) * firstQuadrantMidpointAngle K r)
  else 0

private lemma finset_sum_tsum_real {α : Type*} (s : Finset α) (f : α → ℕ → ℝ)
    (hf : ∀ a ∈ s, Summable (f a)) :
    (∑ a ∈ s, ∑' m : ℕ, f a m) = ∑' m : ℕ, ∑ a ∈ s, f a m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a₀ s hnot ih =>
      have hf₀ : Summable (f a₀) := hf a₀ (Finset.mem_insert_self a₀ s)
      have hfs : ∀ a ∈ s, Summable (f a) :=
        fun a ha => hf a (Finset.mem_insert_of_mem ha)
      have hsum_s : Summable (fun m : ℕ => ∑ a ∈ s, f a m) :=
        summable_sum hfs
      rw [Finset.sum_insert hnot, ih hfs, ← hf₀.tsum_add hsum_s]
      refine tsum_congr fun m => by rw [Finset.sum_insert hnot]

private lemma abs_firstQuadrantMidpoint_weight_le_one {K : ℕ} (hK : 1 ≤ K) (θ_mult : ℝ) :
    |(1 / (K : ℝ)) * ∑ r ∈ Finset.range K,
      Real.cos (θ_mult * firstQuadrantMidpointAngle K r)| ≤ 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hK_pos)]
  calc
    (1 / (K : ℝ)) * |∑ r ∈ Finset.range K,
        Real.cos (θ_mult * firstQuadrantMidpointAngle K r)|
        ≤ (1 / (K : ℝ)) * ∑ r ∈ Finset.range K,
            |Real.cos (θ_mult * firstQuadrantMidpointAngle K r)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (K : ℝ)) * ∑ _r ∈ Finset.range K, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _) (by positivity)
    _ = 1 := by simp [ne_of_gt hK_pos]

/-- Pointwise aliasing bound for the first-quadrant `K`-point midpoint DFT on `1 ≤ n < 2K`:
every mode `m < 4K` with `m ≠ n` cancels identically, leaving only modes `m ≥ 4K + 1` with
`m % (4K) = n`. -/
theorem abs_sub_firstQuadrantMidpointDFT_le {c : ℕ → ℝ}
    (heven : ∀ m, Even m → c m = 0)
    (hsum : Summable (fun m : ℕ => |c m|))
    {K : ℕ} (hK : 1 ≤ K) {n : ℕ} (hn1 : 1 ≤ n) (hn_lt : n < 2 * K) :
    |c n - firstQuadrantMidpointDFT c K n| ≤
      ∑' m : ℕ, if 4 * K + 1 ≤ m ∧ m % (4 * K) = n then |c m| else 0 := by
  by_cases hmod : n % 2 = 1
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
    let w : ℕ → ℝ := fun m =>
      (1 / (K : ℝ)) * ∑ r ∈ Finset.range K,
        Real.cos (((m : ℝ) - (n : ℝ)) * firstQuadrantMidpointAngle K r)
    have hrow_sum : ∀ r ∈ Finset.range K,
        Summable (fun m : ℕ => c m *
          Real.cos (((m : ℝ) - (n : ℝ)) * firstQuadrantMidpointAngle K r)) := by
      intro r _
      refine Summable.of_norm_bounded (g := fun m => |c m|) hsum fun m => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hdft_eq : firstQuadrantMidpointDFT c K n = ∑' m : ℕ, c m * w m := by
      unfold firstQuadrantMidpointDFT
      rw [ite_eq_left hmod, finset_sum_tsum_real (Finset.range K) _ hrow_sum]
      have hsum_inner : Summable (fun m : ℕ => ∑ r ∈ Finset.range K,
          c m * Real.cos (((m : ℝ) - (n : ℝ)) * firstQuadrantMidpointAngle K r)) :=
        summable_sum hrow_sum
      rw [← hsum_inner.tsum_mul_left (1 / (K : ℝ))]
      refine tsum_congr fun m => ?_
      dsimp [w]
      rw [← Finset.mul_sum]
      ring
    have hwn : w n = 1 := by
      dsimp [w]
      rw [sum_cos_firstQuadrantMidpoint_self n]
      field_simp [hK_ne]
    have hcw_sum : Summable (fun m : ℕ => c m * w m) := by
      refine Summable.of_norm_bounded (g := fun m => |c m|) hsum fun m => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_firstQuadrantMidpoint_weight_le_one hK ((m : ℝ) - (n : ℝ)))
    have hcn_tsum : c n = ∑' m : ℕ, if m = n then c n else 0 := by
      rw [tsum_ite_eq]
    have hite_sum : Summable (fun m : ℕ => if m = n then c n else 0) :=
      summable_of_ne_finset_zero (s := {n}) fun m hm => by
        rw [Finset.mem_singleton] at hm; exact ite_eq_right hm
    rw [hdft_eq, abs_sub_comm]
    have hsub_tsum :
        (∑' m : ℕ, c m * w m) - c n =
          ∑' m : ℕ, (c m * w m - if m = n then c n else 0) := by
      conv_lhs => arg 2; rw [hcn_tsum]
      exact (hcw_sum.tsum_sub hite_sum).symm
    rw [hsub_tsum]
    have hdom_alias : Summable
        (fun m : ℕ => if 4 * K + 1 ≤ m ∧ m % (4 * K) = n then |c m| else 0) := by
      refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
        (fun m => by split_ifs <;> simp [abs_nonneg]) hsum
    have hterm_bound : ∀ m : ℕ,
        ‖c m * w m - if m = n then c n else 0‖ ≤
          (if 4 * K + 1 ≤ m ∧ m % (4 * K) = n then |c m| else 0) := by
      intro m
      rw [Real.norm_eq_abs]
      by_cases hmn : m = n
      · subst hmn
        have hnot : ¬(4 * K + 1 ≤ m ∧ m % (4 * K) = m) := by omega
        rw [ite_eq_left rfl, hwn, mul_one, sub_self, abs_zero, ite_eq_right hnot]
      · rw [ite_eq_right hmn, sub_zero]
        rcases Nat.even_or_odd m with hem | hom
        · rw [heven m hem, zero_mul, abs_zero]
          split_ifs <;> positivity
        · have hodd_n : Odd n := Nat.odd_iff.mpr hmod
          rcases hom with ⟨km, hkm⟩
          rcases hodd_n with ⟨kn, hkn⟩
          let d : ℤ := (km : ℤ) - (kn : ℤ)
          have h2d : ((m : ℝ) - (n : ℝ)) = 2 * (d : ℝ) := by
            dsimp [d]; subst hkm hkn; push_cast; ring
          by_cases hdiv : (2 * (K : ℤ)) ∣ d
          · rcases hdiv with ⟨q, hq⟩
            have hmn_int : (m : ℤ) - (n : ℤ) = (4 * (K : ℤ)) * q := by
              have : (m : ℤ) - (n : ℤ) = 2 * d := by dsimp [d]; omega
              rw [this, hq]; ring
            have hq_pos : 1 ≤ q := by
              by_contra hq_le
              have hq0 : q ≤ 0 := by omega
              rcases lt_or_eq_of_le hq0 with hq_neg | rfl
              · have : (m : ℤ) - (n : ℤ) ≤ -(4 * (K : ℤ)) := by nlinarith
                omega
              · have : (m : ℤ) = (n : ℤ) := by omega
                exact hmn (Int.ofNat.inj this)
            have hm_ge : 4 * K + 1 ≤ m := by nlinarith
            have hm_mod : m % (4 * K) = n := by
              have hq_nat : ∃ qn : ℕ, q = (qn : ℤ) := Int.eq_ofNat_of_zero_le (by omega)
              rcases hq_nat with ⟨qn, rfl⟩
              have hm_int : (m : ℤ) = ((n + (4 * K) * qn : ℕ) : ℤ) := by
                push_cast at hmn_int ⊢
                linarith
              have hm_eq : m = n + (4 * K) * qn := Int.ofNat.inj hm_int
              rw [hm_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            rw [ite_eq_left ⟨hm_ge, hm_mod⟩, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (abs_firstQuadrantMidpoint_weight_le_one hK ((m : ℝ) - (n : ℝ)))
          · have hw0 : w m = 0 := by
              dsimp [w]
              rw [h2d, sum_cos_firstQuadrantMidpoint_eq_zero hK hdiv, mul_zero]
            rw [hw0, mul_zero, abs_zero]
            split_ifs <;> positivity
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (hcw_sum.sub hite_sum).norm).trans
      ((hcw_sum.sub hite_sum).norm.tsum_le_tsum hterm_bound hdom_alias)
  · have hev : Even n := by
      rw [Nat.even_iff]; omega
    unfold firstQuadrantMidpointDFT
    rw [ite_eq_right hmod, heven n hev, sub_zero, abs_zero]
    exact tsum_nonneg fun m => by split_ifs <;> positivity

/-- **Total `ℓ¹` Head Aliasing Theorem for First-Quadrant Midpoint DFT**:
For any odd series `c : ℕ → ℝ` (`c_{2k} = 0`, `∑ |c_m| < ∞`) and any `N + 1 < 2K`,
summing the midpoint DFT aliasing errors across all degrees `1, …, N + 1` is bounded by the
remote odd tail starting at `4K + 1 = (4K - 1) + 2`:
`∑ k ∈ Finset.range (N + 1), |c (k + 1) - firstQuadrantMidpointDFT c K (k + 1)| ≤
  ∑' j : ℕ, |c (j + (4 * K - 1) + 2)|`. -/
theorem sum_abs_sub_firstQuadrantMidpointDFT_le_tail {c : ℕ → ℝ}
    (heven : ∀ m, Even m → c m = 0)
    (hsum : Summable (fun m : ℕ => |c m|))
    {K N : ℕ} (hK : 1 ≤ K) (hNK : N + 1 < 2 * K) :
    (∑ k ∈ Finset.range (N + 1),
      |c (k + 1) - firstQuadrantMidpointDFT c K (k + 1)|) ≤
      ∑' j : ℕ, |c (j + (4 * K - 1) + 2)| := by
  let f : ℕ → ℕ → ℝ := fun k m =>
    if 4 * K + 1 ≤ m ∧ m % (4 * K) = k + 1 then |c m| else 0
  have hf_sum : ∀ k ∈ Finset.range (N + 1), Summable (f k) := by
    intro k _
    refine Summable.of_nonneg_of_le (fun m => by dsimp [f]; split_ifs <;> positivity)
      (fun m => by dsimp [f]; split_ifs <;> simp [abs_nonneg]) hsum
  have hstep1 :
      (∑ k ∈ Finset.range (N + 1),
        |c (k + 1) - firstQuadrantMidpointDFT c K (k + 1)|) ≤
        ∑ k ∈ Finset.range (N + 1), ∑' m : ℕ, f k m := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    exact abs_sub_firstQuadrantMidpointDFT_le heven hsum hK (by omega) (by omega)
  rw [finset_sum_tsum_real (Finset.range (N + 1)) f hf_sum] at hstep1
  have hcol_le : ∀ m : ℕ,
      (∑ k ∈ Finset.range (N + 1), f k m) ≤ if 4 * K + 1 ≤ m then |c m| else 0 := by
    intro m
    by_cases hm : 4 * K + 1 ≤ m
    · rw [ite_eq_left hm]
      by_cases hhit : m % (4 * K) ≥ 1 ∧ m % (4 * K) - 1 < N + 1
      · let k₀ := m % (4 * K) - 1
        have hsum_eq : (∑ k ∈ Finset.range (N + 1), f k m) = f k₀ m := by
          refine Finset.sum_eq_single k₀ (fun k _ hne => ?_) (fun hnot => ?_)
          · dsimp [f]
            have hneq : ¬(4 * K + 1 ≤ m ∧ m % (4 * K) = k + 1) := by
              rintro ⟨_, hmod⟩; apply hne; dsimp [k₀]; omega
            rw [ite_eq_right hneq]
          · exact False.elim (hnot (Finset.mem_range.mpr hhit.2))
        rw [hsum_eq]
        dsimp [f, k₀]
        split_ifs <;> simp [abs_nonneg]
      · have hzero : (∑ k ∈ Finset.range (N + 1), f k m) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finset.mem_range] at hk
          dsimp [f]
          have hneq : ¬(4 * K + 1 ≤ m ∧ m % (4 * K) = k + 1) := by
            rintro ⟨_, hmod⟩; apply hhit; omega
          rw [ite_eq_right hneq]
        rw [hzero]; exact abs_nonneg _
    · rw [ite_eq_right hm]
      have hzero : (∑ k ∈ Finset.range (N + 1), f k m) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        dsimp [f]
        have hneq : ¬(4 * K + 1 ≤ m ∧ m % (4 * K) = k + 1) := fun h => hm h.1
        rw [ite_eq_right hneq]
      rw [hzero]
  have hite_tail_sum : Summable (fun m : ℕ => if 4 * K + 1 ≤ m then |c m| else 0) :=
    Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
      (fun m => by split_ifs <;> simp [abs_nonneg]) hsum
  have hstep2 :
      (∑' m : ℕ, ∑ k ∈ Finset.range (N + 1), f k m) ≤
        ∑' m : ℕ, if 4 * K + 1 ≤ m then |c m| else 0 :=
    (summable_sum hf_sum).tsum_le_tsum hcol_le hite_tail_sum
  have hshift_eq :
      (∑' m : ℕ, if 4 * K + 1 ≤ m then |c m| else 0) =
        ∑' j : ℕ, |c (j + (4 * K - 1) + 2)| := by
    have hsp := (hite_tail_sum.sum_add_tsum_nat_add (4 * K + 1)).symm
    have hfront :
        (∑ m ∈ Finset.range (4 * K + 1), if 4 * K + 1 ≤ m then |c m| else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_range] at hm
      exact ite_eq_right (by omega)
    rw [hfront, zero_add] at hsp
    rw [hsp]
    refine tsum_congr fun j => ?_
    have hge : 4 * K + 1 ≤ j + (4 * K + 1) := by omega
    rw [ite_eq_left hge]
    congr 2
    omega
  exact hstep1.trans (hstep2.trans (le_of_eq hshift_eq))

end

end TruthMines.RealGrothendieckConstant
