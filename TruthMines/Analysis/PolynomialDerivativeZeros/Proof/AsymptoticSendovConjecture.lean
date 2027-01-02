module

public import TruthMines.Analysis.PolynomialDerivativeZeros.Statement

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TruthMines.Analysis.PolynomialDerivativeZeros.Proof.HigherDerivativeRadius
import TruthMines.Analysis.PolynomialDerivativeZeros.Proof.ShiftedTrinomialLowerBound
import TruthMines.Analysis.PolynomialDerivativeZeros.Proof.WeightedOriginKernel

/-!
# Asymptotic Resolution of Sendov's Conjecture 5 and Two-Sided Quantitative Bounds

Blagovest Sendov (*Serdica Math. J.* **28** (2002), Conjecture 5, p. 288) conjectured that for
every fixed derivative order `s ≥ 1`, the extremal higher-derivative Sendov radius `ρ_{n, s}`
satisfies `lim_{n → ∞} ρ_{n, s} = 1`. While Ismoilov, Li, Rakhimov, and Tan (`arXiv:2611.23039`,
Nov 2026) proved Sendov's degree-independent bound `ρ_{n, s} ≤ 2s / (s + 1)` (Conjecture 3), the
asymptotic limit `lim_{n → ∞} ρ_{n, s} = 1` for `s ≥ 2` and explicit degree-decaying upper bounds
approaching `1` remained open.

This module proves:

1. **Explicit fixed-tolerance degree threshold** (`higherDerivSendovRadius_le_inv_of_large_degree`):
   for every `s ≥ 1` and `k ∈ (0, 1)`, an explicit closed-form threshold `R₀(s, 1 - k^2)` beyond
   which `sendovNormalizedRadius n s = higherDerivSendovRadius n s ≤ 1 / k`.
2. **Resolution of the limit part of Sendov's Conjecture 5**
   (`tendsto_sendovNormalizedRadius_one`, `tendsto_higherDerivSendovRadius_one`):
   for every `s ≥ 1`, `lim_{n → ∞} ρ_{n, s} = 1`.
3. **Explicit power-saving upper bound** (`higherDerivSendovRadius_le_algebraic_rate` and
   `sendovNormalizedRadius_two_sided_sandwich` for `s ≥ 2`): for `d = max (s + 1) 3` (`d = s + 1`
   for all `s ≥ 2`), whenever `n - s ≥ max (6 ^ d) (8 * (2s + 1) * (d^2)!)`,
   `ρ_{n, s} ≤ (1 - 25 (n - s)^{-2 / d})^{-1 / 2}`, sandwiching `ρ_{n, s}` between
   `1 + 8 / (75 n)` and `(1 - 25 (n - s)^{-2 / (s + 1)})^{-1 / 2}` for every `s ≥ 2`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TruthMines.Analysis.PolynomialDerivativeZeros

open Filter Topology

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x ^ m / (m.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (m + 1)
  have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have hsingle : x ^ m / (m.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), x ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) hmem
  exact le_trans hsingle hsum

private lemma sum_weighted_geom_12_25_exact :
    ∀ s : ℕ,
      ∑ m ∈ Finset.range s, ((m : ℝ) + 1) * ((12 : ℝ) / 25) ^ (m + 2) =
        ((144 : ℝ) - (13 * (s : ℝ) + 25) * 25 * ((12 : ℝ) / 25) ^ (s + 2)) / 169
  | 0 => by simp; norm_num
  | s + 1 => by
      rw [Finset.sum_range_succ, sum_weighted_geom_12_25_exact s, Nat.cast_add, Nat.cast_one]
      have hpow : ((12 : ℝ) / 25) ^ (s + 1 + 2) = ((12 : ℝ) / 25) * ((12 : ℝ) / 25) ^ (s + 2) := by
        rw [show s + 1 + 2 = (s + 2) + 1 by omega, pow_succ]
        ring
      rw [hpow]
      ring

private lemma sum_weighted_geom_12_25_le (s : ℕ) :
    ∑ m ∈ Finset.range s, ((m : ℝ) + 1) * ((12 : ℝ) / 25) ^ (m + 2) ≤ (144 : ℝ) / 169 := by
  rw [sum_weighted_geom_12_25_exact s]
  have hnn : 0 ≤ (13 * (s : ℝ) + 25) * 25 * ((12 : ℝ) / 25) ^ (s + 2) := by positivity
  linarith

/-- Explicit degree threshold for `higherDerivSendovRadius n s ≤ 1 / k` at any `0 < k < 1`. -/
theorem higherDerivSendovRadius_le_inv_of_large_degree {n s : ℕ} {k : ℝ}
    (hs1 : 1 ≤ s) (hr2 : 2 ≤ n - s) (hk_pos : 0 < k) (hk_lt : k < 1)
    (hlarge :
      let ε : ℝ := 1 - k ^ 2
      let C_head : ℝ := ∑ m ∈ Finset.range s, ((m : ℝ) + 1) * (4 / Real.sqrt ε) ^ (m + 2)
      let C_tail : ℝ := (2 * (s : ℝ) + 1) * ((s + 1).factorial : ℝ) / ((3 * ε / 16) ^ (s + 1))
      2 * (C_head + C_tail) + 1 ≤ ((n - s : ℕ) : ℝ)) :
    higherDerivSendovRadius n s ≤ 1 / k := by
  apply higherDerivSendovRadius_le_of_master_lt_one hs1 hr2 hk_pos hk_lt
  dsimp only at hlarge ⊢
  let r : ℕ := n - s
  let ε : ℝ := 1 - k ^ 2
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hε_pos : 0 < ε := by dsimp [ε]; nlinarith
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  let C_head : ℝ := ∑ m ∈ Finset.range s, ((m : ℝ) + 1) * (4 / Real.sqrt ε) ^ (m + 2)
  let C_tail : ℝ := (2 * (s : ℝ) + 1) * ((s + 1).factorial : ℝ) / ((3 * ε / 16) ^ (s + 1))
  have hC_head_nn : 0 ≤ C_head := Finset.sum_nonneg (fun _ _ => by positivity)
  have hC_tail_nn : 0 ≤ C_tail := by positivity
  have hhead :
      (1 / (r : ℝ)) *
          ∑ m ∈ Finset.range s,
            ((m : ℝ) + 1) * ((2 * (r : ℝ)) / (((r : ℝ) - 1) * Real.sqrt ε)) ^ (m + 2) ≤
        C_head / (r : ℝ) := by
    rw [one_div_mul_eq_div]
    apply div_le_div_of_nonneg_right _ hr_pos.le
    apply Finset.sum_le_sum
    intro m _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (mul_pos hr1_pos hsqrt_pos) hsqrt_pos]
    nlinarith
  have htail :
      (2 * (s : ℝ) + 1) * (r : ℝ) ^ s * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) ≤
        C_tail / (r : ℝ) := by
    let X_arg : ℝ := (3 : ℝ) * ((r : ℝ) - 1) * ε / 8
    have hX_lb : (3 * ε / 16) * (r : ℝ) ≤ X_arg := by
      dsimp [X_arg]
      nlinarith
    have hX_nn : 0 ≤ X_arg := le_trans (by positivity) hX_lb
    have hexp_lb :
        ((3 * ε / 16) * (r : ℝ)) ^ (s + 1) / ((s + 1).factorial : ℝ) ≤ Real.exp X_arg := by
      refine le_trans ?_ (pow_div_factorial_le_exp hX_nn (s + 1))
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (by positivity) hX_lb (s + 1)
    rw [Real.exp_neg, ← div_eq_mul_inv]
    rw [div_le_iff₀ (Real.exp_pos X_arg)]
    have hfac_pos : (0 : ℝ) < ((s + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (s + 1))
    have hc_pos : 0 < (3 * ε / 16) ^ (s + 1) := by positivity
    have hEq :
        (C_tail / (r : ℝ)) * (((3 * ε / 16) * (r : ℝ)) ^ (s + 1) / ((s + 1).factorial : ℝ)) =
          (2 * (s : ℝ) + 1) * (r : ℝ) ^ s := by
      dsimp [C_tail]
      rw [mul_pow, pow_succ (r : ℝ) s]
      field_simp [hr_pos.ne', hfac_pos.ne', hc_pos.ne']
    calc
      (2 * (s : ℝ) + 1) * (r : ℝ) ^ s
          = (C_tail / (r : ℝ)) *
              (((3 * ε / 16) * (r : ℝ)) ^ (s + 1) / ((s + 1).factorial : ℝ)) := hEq.symm
      _ ≤ (C_tail / (r : ℝ)) * Real.exp X_arg :=
            mul_le_mul_of_nonneg_left hexp_lb (div_nonneg hC_tail_nn hr_pos.le)
  have hsum_lt : (C_tail + C_head) / (r : ℝ) < 1 := by
    rw [div_lt_one hr_pos]
    change 2 * (C_head + C_tail) + 1 ≤ (r : ℝ) at hlarge
    linarith
  linarith [hhead, htail, hsum_lt, add_div C_tail C_head (r : ℝ)]

/-- **Resolution of Sendov's Conjecture 5 (Limit Part, Unnormalized Form)**:
For every fixed derivative order `s ≥ 1`, `lim_{n → ∞} higherDerivSendovRadius n s = 1`. -/
theorem tendsto_higherDerivSendovRadius_one {s : ℕ} (hs1 : 1 ≤ s) :
    Tendsto (fun n : ℕ => higherDerivSendovRadius n s) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let k : ℝ := 1 / (1 + δ / 2)
  have hk_pos : 0 < k := by positivity
  have hk_lt : k < 1 := by
    dsimp [k]
    rw [div_lt_one (by linarith)]
    linarith
  have hinv_k : 1 / k = 1 + δ / 2 := by
    dsimp [k]
    field_simp [show (1 : ℝ) + δ / 2 ≠ 0 by linarith]
  let ε : ℝ := 1 - k ^ 2
  let C_head : ℝ := ∑ m ∈ Finset.range s, ((m : ℝ) + 1) * (4 / Real.sqrt ε) ^ (m + 2)
  let C_tail : ℝ := (2 * (s : ℝ) + 1) * ((s + 1).factorial : ℝ) / ((3 * ε / 16) ^ (s + 1))
  let R_thresh : ℕ := max 2 (Nat.ceil (2 * (C_head + C_tail) + 1))
  refine ⟨s + R_thresh, ?_⟩
  intro n hn
  have hsn : s < n := by
    have : 2 ≤ R_thresh := le_max_left _ _
    omega
  have hr2 : 2 ≤ n - s := by
    have : 2 ≤ R_thresh := le_max_left _ _
    omega
  have hlarge : 2 * (C_head + C_tail) + 1 ≤ ((n - s : ℕ) : ℝ) := by
    have hceil_le : Nat.ceil (2 * (C_head + C_tail) + 1) ≤ n - s := by
      have : Nat.ceil (2 * (C_head + C_tail) + 1) ≤ R_thresh := le_max_right _ _
      omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil_le)
  have hub := higherDerivSendovRadius_le_inv_of_large_degree hs1 hr2 hk_pos hk_lt hlarge
  rw [hinv_k] at hub
  have hlb : 1 ≤ higherDerivSendovRadius n s := by
    rw [← sendovNormalizedRadius_eq_higherDerivSendovRadius hs1 hsn]
    exact one_le_sendovNormalizedRadius hs1 hsn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Resolution of Sendov's Conjecture 5 (Limit Part, Sendov's Minimal-Disk Form)**:
For every fixed derivative order `s ≥ 1`, `lim_{n → ∞} sendovNormalizedRadius n s = 1`
(Bl. Sendov, *Serdica Math. J.* **28** (2002), Conjecture 5, p. 288). -/
theorem tendsto_sendovNormalizedRadius_one {s : ℕ} (hs1 : 1 ≤ s) :
    Tendsto (fun n : ℕ => sendovNormalizedRadius n s) atTop (𝓝 1) := by
  refine (tendsto_higherDerivSendovRadius_one hs1).congr' ?_
  exact Filter.eventually_atTop.mpr
    ⟨s + 1, fun _ hn => (sendovNormalizedRadius_eq_higherDerivSendovRadius hs1 (by omega)).symm⟩

/-- **Quantitative Power-Saving Upper Bound**:
Let `d = max (s + 1) 3` (so `d = s + 1` for all `s ≥ 2`, and `d = 3` for `s = 1`). Whenever
`n - s ≥ max (6 ^ d) (8 * (2 * s + 1) * (d * d).factorial)`,
`higherDerivSendovRadius n s ≤ 1 / √(1 - 25 * (n - s)^{-2 / d})`. -/
theorem higherDerivSendovRadius_le_algebraic_rate {n s : ℕ} (hs1 : 1 ≤ s)
    (hr_6d : 6 ^ (max (s + 1) 3) ≤ n - s)
    (hr_fac : 8 * (2 * s + 1) * ((max (s + 1) 3) * (max (s + 1) 3)).factorial ≤ n - s) :
    let d : ℕ := max (s + 1) 3
    let r : ℝ := ((n - s : ℕ) : ℝ)
    higherDerivSendovRadius n s ≤ 1 / Real.sqrt (1 - 25 / (r ^ ((1 : ℝ) / (d : ℝ))) ^ 2) := by
  intro d r_real
  have hd3 : 3 ≤ d := le_max_right (s + 1) 3
  have hsd : s + 1 ≤ d := le_max_left (s + 1) 3
  have hr_216 : 216 ≤ n - s := by
    have h6 : 216 ≤ 6 ^ d := by
      calc
        216 = 6 ^ 3 := by norm_num
        _ ≤ 6 ^ d := Nat.pow_le_pow_right (by norm_num) hd3
    exact le_trans h6 hr_6d
  have hr2 : 2 ≤ n - s := le_trans (by norm_num) hr_216
  have hr_pos : 0 < r_real := by
    dsimp [r_real]
    exact Nat.cast_pos.mpr (by omega)
  let u : ℝ := r_real ^ ((1 : ℝ) / (d : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hr_pos _
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu_pow : u ^ d = r_real := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, one_div_mul_cancel hd_ne, Real.rpow_one]
  have hu_ge6 : (6 : ℝ) ≤ u := by
    by_contra hlt
    push Not at hlt
    have hpow_lt : u ^ d < (6 : ℝ) ^ d := pow_lt_pow_left₀ hlt hu_pos.le (by omega)
    have h6_le : (6 : ℝ) ^ d ≤ r_real := by
      dsimp [d, r_real]
      exact_mod_cast hr_6d
    linarith
  have hu_ge1 : (1 : ℝ) ≤ u := by linarith
  let ε : ℝ := 25 / u ^ 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := by
    dsimp [ε]
    rw [div_lt_one (sq_pos_of_pos hu_pos)]
    nlinarith
  let k : ℝ := Real.sqrt (1 - ε)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have hk_lt : k < 1 := by
    dsimp [k]
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    linarith
  have hk_eps : 1 - k ^ 2 = ε := by
    dsimp [k]
    rw [Real.sq_sqrt (by linarith)]
    ring
  apply higherDerivSendovRadius_le_of_master_lt_one hs1 hr2 hk_pos hk_lt
  dsimp only
  change (2 * (s : ℝ) + 1) * r_real ^ s * Real.exp (-((3 : ℝ) * (r_real - 1) * (1 - k ^ 2) / 8)) +
      (1 / r_real) *
        ∑ m ∈ Finset.range s,
          ((m : ℝ) + 1) * ((2 * r_real) / ((r_real - 1) * Real.sqrt (1 - k ^ 2))) ^ (m + 2) < 1
  rw [hk_eps]
  have hsqrt_eps : Real.sqrt ε = 5 / u := by
    dsimp [ε]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 25),
      show (25 : ℝ) = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5),
      Real.sqrt_sq hu_pos.le]
  have hr216_real : (216 : ℝ) ≤ r_real := by
    dsimp [r_real]
    exact_mod_cast hr_216
  have hr1_pos : 0 < r_real - 1 := by linarith
  have hhead_le :
      (1 / r_real) *
          ∑ m ∈ Finset.range s,
            ((m : ℝ) + 1) * ((2 * r_real) / ((r_real - 1) * Real.sqrt ε)) ^ (m + 2) ≤
        (144 : ℝ) / 169 := by
    have hbase : (2 * r_real) / ((r_real - 1) * Real.sqrt ε) ≤ ((12 : ℝ) / 25) * u := by
      rw [hsqrt_eps]
      have hdenom_pos : 0 < (r_real - 1) * (5 / u) := mul_pos hr1_pos (by positivity)
      rw [div_le_iff₀ hdenom_pos]
      have hsimp :
          ((12 : ℝ) / 25 * u) * ((r_real - 1) * (5 / u)) = ((12 : ℝ) / 5) * (r_real - 1) := by
        field_simp [hu_pos.ne']
        ring
      rw [hsimp]
      linarith
    have hsum_r :
        ∑ m ∈ Finset.range s,
            ((m : ℝ) + 1) * ((2 * r_real) / ((r_real - 1) * Real.sqrt ε)) ^ (m + 2) ≤
          r_real * ∑ m ∈ Finset.range s, ((m : ℝ) + 1) * ((12 : ℝ) / 25) ^ (m + 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m hm
      rw [Finset.mem_range] at hm
      have h1 :
          ((2 * r_real) / ((r_real - 1) * Real.sqrt ε)) ^ (m + 2) ≤
            (((12 : ℝ) / 25) * u) ^ (m + 2) :=
        pow_le_pow_left₀ (by positivity) hbase (m + 2)
      have h2 : u ^ (m + 2) ≤ r_real := by
        rw [← hu_pow]
        exact pow_le_pow_right₀ hu_ge1 (by omega : m + 2 ≤ d)
      have h3 : (((12 : ℝ) / 25) * u) ^ (m + 2) ≤ ((12 : ℝ) / 25) ^ (m + 2) * r_real := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 := le_trans h1 h3
      have hm_nn : 0 ≤ (m : ℝ) + 1 := by positivity
      calc
        ((m : ℝ) + 1) * ((2 * r_real) / ((r_real - 1) * Real.sqrt ε)) ^ (m + 2)
            ≤ ((m : ℝ) + 1) * (((12 : ℝ) / 25) ^ (m + 2) * r_real) :=
              mul_le_mul_of_nonneg_left h4 hm_nn
        _ = r_real * (((m : ℝ) + 1) * ((12 : ℝ) / 25) ^ (m + 2)) := by ring
    calc
      (1 / r_real) *
          ∑ m ∈ Finset.range s,
            ((m : ℝ) + 1) * ((2 * r_real) / ((r_real - 1) * Real.sqrt ε)) ^ (m + 2)
          ≤ (1 / r_real) *
              (r_real * ∑ m ∈ Finset.range s, ((m : ℝ) + 1) * ((12 : ℝ) / 25) ^ (m + 2)) :=
            mul_le_mul_of_nonneg_left hsum_r (by positivity)
      _ = ∑ m ∈ Finset.range s, ((m : ℝ) + 1) * ((12 : ℝ) / 25) ^ (m + 2) := by
            field_simp [hr_pos.ne']
      _ ≤ (144 : ℝ) / 169 := sum_weighted_geom_12_25_le s
  have htail_le :
      (2 * (s : ℝ) + 1) * r_real ^ s * Real.exp (-((3 : ℝ) * (r_real - 1) * ε / 8)) ≤
        (1 : ℝ) / 8 := by
    have hr_eps : 25 * u ≤ r_real * ε := by
      dsimp [ε]
      rw [← hu_pow]
      have hd_split : u ^ d = u ^ (d - 2) * u ^ 2 := by
        rw [← pow_add, show d - 2 + 2 = d by omega]
      have hcancel : u ^ d * (25 / u ^ 2) = 25 * u ^ (d - 2) := by
        rw [hd_split]
        field_simp [hu_pos.ne']
      rw [hcancel]
      have hu_d2 : u ^ 1 ≤ u ^ (d - 2) := pow_le_pow_right₀ hu_ge1 (by omega)
      rw [pow_one] at hu_d2
      linarith
    have harg_ge_u : u ≤ (3 : ℝ) * (r_real - 1) * ε / 8 := by
      have hr1_ge : (5 : ℝ) / 6 * r_real ≤ r_real - 1 := by linarith
      have h1 : (5 : ℝ) / 6 * (r_real * ε) ≤ (r_real - 1) * ε := by nlinarith
      nlinarith
    let X_arg : ℝ := (3 : ℝ) * (r_real - 1) * ε / 8
    have hX_nn : 0 ≤ X_arg := le_trans hu_pos.le harg_ge_u
    have hud_dd : r_real ^ s * r_real ≤ u ^ (d * d) := by
      have h1 : r_real ^ s * r_real = u ^ (d * (s + 1)) := by
        rw [← pow_succ, ← hu_pow, ← pow_mul]
      rw [h1]
      exact pow_le_pow_right₀ hu_ge1 (Nat.mul_le_mul_left d hsd)
    have hexp_lb :
        (r_real ^ s * r_real) / (((d * d).factorial : ℕ) : ℝ) ≤ Real.exp X_arg := by
      have h1 : u ^ (d * d) ≤ X_arg ^ (d * d) := pow_le_pow_left₀ hu_pos.le harg_ge_u (d * d)
      have h2 : (r_real ^ s * r_real) / (((d * d).factorial : ℕ) : ℝ) ≤
          X_arg ^ (d * d) / (((d * d).factorial : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (le_trans hud_dd h1) (Nat.cast_nonneg _)
      exact le_trans h2 (pow_div_factorial_le_exp hX_nn (d * d))
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos X_arg)]
    have hfac_le : (8 : ℝ) * (2 * (s : ℝ) + 1) * (((d * d).factorial : ℕ) : ℝ) ≤ r_real := by
      dsimp [d, r_real]
      exact_mod_cast hr_fac
    have hfac_pos : (0 : ℝ) < (((d * d).factorial : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hdenom_pos : (0 : ℝ) < 8 * (((d * d).factorial : ℕ) : ℝ) := by positivity
    have hstep :
        (2 * (s : ℝ) + 1) * r_real ^ s ≤
          ((1 : ℝ) / 8) * ((r_real ^ s * r_real) / (((d * d).factorial : ℕ) : ℝ)) := by
      have hrhs_eq :
          ((1 : ℝ) / 8) * ((r_real ^ s * r_real) / (((d * d).factorial : ℕ) : ℝ)) =
            (r_real ^ s * r_real) / (8 * (((d * d).factorial : ℕ) : ℝ)) := by ring
      rw [hrhs_eq, le_div_iff₀ hdenom_pos]
      have hmul := mul_le_mul_of_nonneg_right hfac_le (pow_nonneg hr_pos.le s)
      linarith [show (8 : ℝ) * (2 * (s : ℝ) + 1) * (((d * d).factorial : ℕ) : ℝ) * r_real ^ s =
        (2 * (s : ℝ) + 1) * r_real ^ s * (8 * (((d * d).factorial : ℕ) : ℝ)) by ring,
        show r_real * r_real ^ s = r_real ^ s * r_real by ring]
    exact le_trans hstep (mul_le_mul_of_nonneg_left hexp_lb (by norm_num))
  linarith [hhead_le, htail_le]

/-- **Two-Sided Quantitative Sandwich for Higher-Derivative Sendov Radii (`s ≥ 2`)**:
For every fixed `s ≥ 2` and every `n ≥ s + max (6 ^ (s + 1)) (8 * (2 * s + 1) * ((s + 1)^2)!)`,
Sendov's extremal radius `sendovNormalizedRadius n s` (`= higherDerivSendovRadius n s`) satisfies
`1 + 8 / (75 * n) < sendovNormalizedRadius n s ≤ 1 / √(1 - 25 * (n - s)^{-2 / (s + 1)})`. -/
theorem sendovNormalizedRadius_two_sided_sandwich {n s : ℕ} (hs2 : 2 ≤ s)
    (hr_6 : 6 ^ (s + 1) ≤ n - s)
    (hr_fac : 8 * (2 * s + 1) * ((s + 1) * (s + 1)).factorial ≤ n - s) :
    1 + (8 : ℝ) / (75 * (n : ℝ)) < sendovNormalizedRadius n s ∧
      sendovNormalizedRadius n s ≤
        1 / Real.sqrt (1 - 25 / (((n - s : ℕ) : ℝ) ^ ((1 : ℝ) / ((s : ℝ) + 1))) ^ 2) := by
  have hd_eq : max (s + 1) 3 = s + 1 := max_eq_left (by omega)
  have hsn : s < n := by
    have : 1 ≤ 6 ^ (s + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  refine ⟨one_add_inv_linear_lt_sendovNormalizedRadius hs2 hsn, ?_⟩
  rw [sendovNormalizedRadius_eq_higherDerivSendovRadius (by omega) hsn]
  have hub := higherDerivSendovRadius_le_algebraic_rate (n := n) (s := s) (by omega)
    (by rwa [hd_eq]) (by rwa [hd_eq])
  dsimp only at hub
  rw [hd_eq] at hub
  simpa [Nat.cast_add, Nat.cast_one] using hub

end TruthMines.Analysis.PolynomialDerivativeZeros
