import TruthMines.UnitDistanceDensity5D.HypermetricProfile
import TruthMines.UnitDistanceDensity5D.HypermetricGrid

/-!
# Verification of the radial samples

For either requested sign, round each signed power down after selecting the appropriate
endpoint of the root enclosure. The resulting integer sum bounds the profile in millionths.
-/

namespace TruthMines.UnitDistanceDensity5D.Hypermetric

open Finset

private def term (s : ℤ) (z k : ℕ) : ℤ :=
  let sign := s * (-1)^k
  let y : ℤ := if 0 ≤ sign then 57634591968 else 57634591970
  (sign * 3 * (y^2 * z)^k * 100000000) /
    ((10000000000^2 * 900)^k * (Nat.factorial (2*k+1) : ℤ) * (2*k+3))

private def total (s : ℤ) (z : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => total s z n + term s z n

private def lower (s : ℤ) (z n : ℕ) (v : ℤ) : Bool :=
  decide (100000000 * (v - s*42235 + 3) ≤ 490125 * total s z n)

noncomputable section

private theorem term_le (s : ℤ) (z k : ℕ) :
    (term s z k : ℝ) ≤ s * 100000000 * ((-1 : ℝ)^k * 3 *
      ((besselRoot5D * Real.sqrt (z / 900))^2)^k /
      ((Nat.factorial (2*k+1) : ℝ) * (2*(k : ℝ)+3))) := by
  let sign := s * (-1)^k
  let y : ℤ := if 0 ≤ sign then 57634591968 else 57634591970
  let den : ℤ := (10000000000^2 * 900)^k * (Nat.factorial (2*k+1) : ℤ) * (2*k+3)
  let num : ℤ := sign * 3 * (y^2 * z)^k * 100000000
  have hd : 0 < den := by dsimp [den]; positivity
  have hc : (term s z k : ℝ) * (den : ℝ) ≤ (num : ℝ) := by
    exact_mod_cast Int.ediv_mul_le num hd.ne'
  have hy : (sign : ℝ) * ((y : ℝ)^2 * z)^k ≤
      (sign : ℝ) * ((besselRoot5D * 10000000000)^2 * z)^k := by
    have hr := besselRoot5D_pos
    by_cases h : 0 ≤ sign
    · refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast h)
      have h₁ : (0 : ℝ) ≤ y := by simp [y, h]
      have h₂ : (y : ℝ) ≤ besselRoot5D * 10000000000 := by
        simp [y, h]; linarith [besselRoot5D_gt_rat]
      gcongr
    · refine mul_le_mul_of_nonpos_left ?_ (by exact_mod_cast (not_le.mp h).le)
      have h₂ : besselRoot5D * 10000000000 ≤ (y : ℝ) := by
        simp [y, h]; linarith [besselRoot5D_lt_rat]
      gcongr
  refine le_of_mul_le_mul_right (hc.trans ?_) (show 0 < (den : ℝ) by exact_mod_cast hd)
  dsimp [num, den, sign] at *
  push_cast at hy ⊢
  rw [mul_pow besselRoot5D, Real.sq_sqrt (by positivity)]
  have hf : 0 < (Nat.factorial (2*k+1) : ℝ) := by positivity
  simp only [mul_pow, div_pow] at hy ⊢
  field_simp
  rw [show (90000000000000000000000 : ℝ) = 10000000000^2 * 900 by norm_num, mul_pow (10000000000^2 : ℝ)]
  linarith only [mul_le_mul_of_nonneg_right hy (show (0 : ℝ) ≤ 900^k by positivity)]

private theorem total_le (s : ℤ) (z n : ℕ) :
    (total s z n : ℝ) ≤ s * 100000000 *
      series n ((besselRoot5D * Real.sqrt (z / 900))^2) := by
  unfold series
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Int.cast_add, sum_range_succ, mul_add]
    exact add_le_add ih (term_le s z n)

private theorem lower_sound {s : ℤ} {z n : ℕ} {v : ℤ}
    (hs : s = (-1 : ℤ)^(n+1)) (h : lower s z (n+1) v = true) :
    (v : ℝ) / 1000000 ≤ s * value (z / 900) := by
  let x := besselRoot5D * Real.sqrt (z / 900)
  have he : (s : ℝ) = (-1 : ℝ)^(n+1) := by exact_mod_cast hs
  have hb : (s : ℝ) * series (n+1) (x^2) ≤ s * omega5 x := by
    rw [he]
    have := besselRoot5D_pos
    linarith only [series_bound n (x := x) (by dsimp [x]; positivity)]
  have ht := total_le s z (n+1)
  have hs' : |(s : ℝ)| = 1 := by rw [he, abs_pow]; simp
  have hw : |dualWeightShell - 490125/10^6| ≤ 1/10^6 := by
    rw [abs_le]; constructor <;> linarith [shell_bounds.1, shell_bounds.2]
  have hw' : |dualWeightZero - 42235/10^6| ≤ 1/10^6 := by
    unfold dualWeightZero
    rw [abs_le]; constructor <;> linarith [besselDualOpt_lt_rat, besselDualOpt_gt_rat]
  have h₁ := mul_le_mul (le_of_eq hs') hw' (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul (mul_le_mul (le_of_eq hs') hw (abs_nonneg _) zero_le_one)
    (abs_omega5_le_one x) (abs_nonneg _) (by norm_num)
  rw [← abs_mul, abs_le] at h₁
  rw [← abs_mul, ← abs_mul, abs_le] at h₂
  have hv : (100000000 : ℝ) * (v - (s : ℝ)*42235 + 3) ≤ 490125 * (total s z (n+1) : ℝ) := by
    exact_mod_cast of_decide_eq_true h
  change _ ≤ (s : ℝ) * (dualWeightZero + dualWeightShell * omega5 x)
  dsimp [x] at *
  linarith only [hv, ht, hb, h₁.1, h₂.1]

set_option maxHeartbeats 0 in
private theorem samples :
    ((List.range 98).all fun k => lower 1 (30*k) 20 (floorAt k)) = true ∧
    ((List.range 60).all fun i => lower (-1) (i^2) 21 (-(row i).hi) &&
      lower 1 (i^2) 20 (row i).lo) = true := by
  decide +kernel

theorem floor_le (k : ℕ) : (floorAt k : ℝ)/1000000 ≤ value ((30*k : ℕ) / 900 : ℝ) := by
  by_cases hk : k < 98
  · have h := List.all_eq_true.mp samples.1 k (List.mem_range.mpr hk)
    simpa using lower_sound (n := 19) (by decide) h
  · have he : floorAt k = 26000 := by
      unfold floorAt
      rw [List.getElem?_eq_none (by rw [show floors.length = 98 by decide]; omega)]
      rfl
    have hk' : (2940 : ℝ) ≤ (↑(30*k : ℕ) : ℝ) := by exact_mod_cast (show 2940 ≤ 30*k by omega)
    rw [he]
    have h := (tail (r := Real.sqrt ((30*k : ℕ) / 900 : ℝ))
      (Real.le_sqrt_of_sq_le (by linarith))).1
    unfold value
    norm_num at *
    linarith

theorem square_le (i : ℕ) :
    ((if i ≤ 60 then (row i).lo else 26000 : ℤ) : ℝ) / 1000000 ≤ value ((i^2 : ℕ) / 900 : ℝ) := by
  by_cases hi : i < 60
  · have h := (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp samples.2 i (List.mem_range.mpr hi))).2
    simp only [hi.le, ↓reduceIte]
    simpa using lower_sound (n := 19) (by decide) h
  · have hi' : (60 : ℝ) ≤ i := by exact_mod_cast le_of_not_gt hi
    have he : (if i ≤ 60 then (row i).lo else 26000 : ℤ) = 26000 := by
      split
      · have : i = 60 := by omega
        subst i
        decide
      · rfl
    rw [he]
    have h := (tail (r := Real.sqrt ((i^2 : ℕ) / 900 : ℝ))
      (Real.le_sqrt_of_sq_le (by push_cast; nlinarith))).1
    unfold value
    norm_num at *
    linarith

theorem smooth_le_hi (i : ℕ) (hi : i < 60) : smooth (i/30) ≤ (row i).hi / (1000000 : ℝ) := by
  have h := (Bool.and_eq_true _ _ |>.mp
    (List.all_eq_true.mp samples.2 i (List.mem_range.mpr hi))).1
  have he := lower_sound (n := 20) (by decide) h
  unfold value at he
  rw [show (↑(i^2 : ℕ) : ℝ) / 900 = ((i : ℝ)/30)^2 by push_cast; ring,
    Real.sqrt_sq (by positivity)] at he
  push_cast at he
  linarith

end

end TruthMines.UnitDistanceDensity5D.Hypermetric
