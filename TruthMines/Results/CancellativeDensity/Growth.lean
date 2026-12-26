module

public import TruthMines.Results.CancellativeDensity.Maximum
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Growth rate of uniform cancellative pairs

For k/n tending to p with 2k≤n, the maximum product
has logarithm (2h(p)−2p ln 2)n + o(n), with h in nats.
The error at the actual density k/n is at most 2 ln(4(n+1)).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Density

open Finset Real
open scoped Classical

open Filter Topology

variable {n k : ℕ}

private theorem log_mass (hn : 0 < n) (hk : 2*k ≤ n) :
    let p := (k:ℝ)/n
    let r := 2^k * (p^k * (1-p)^(n-k))
    0 < r ∧ log r = n * (p*log 2 - binEntropy p) := by
  let p := (k:ℝ)/n
  have hp : (0:ℝ) < n := by positivity
  have he : n*p = k := mul_div_cancel₀ _ hp.ne'
  have hu : 0 ≤ p ∧ 2*p ≤ 1 := ⟨(mode hk).1,(mode hk).2.1⟩
  have h₁ : 0 < 1-p := by linarith
  have h₂ : 0 < p^k := by
    rcases Nat.eq_zero_or_pos k with rfl|h
    · simp
    exact pow_pos (show 0 < p by unfold p; positivity) _
  change 0 < 2^k * (p^k * (1-p)^(n-k)) ∧
    log (2^k * (p^k * (1-p)^(n-k))) = n * (p*log 2 - binEntropy p)
  refine ⟨by positivity,?_⟩
  rw [log_mul (by positivity) (by positivity),log_mul h₂.ne' (by positivity),
    log_pow,log_pow,log_pow,Nat.cast_sub (show k ≤ n by omega),
    binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  rw [← he]
  ring

theorem finite_bounds (hn : 0 < n) (hk : 2*k ≤ n) :
    let p := (k:ℝ)/n
    let R := 2 * (binEntropy p - p*log 2)
    R - 2*log (4*((n:ℝ)+1))/n ≤ log (maximum n k)/n ∧ log (maximum n k)/n ≤ R := by
  obtain ⟨hr,he⟩ := log_mass hn hk
  obtain ⟨hl,hu⟩ := sandwich hk
  have hm := Nat.cast_pos (α := ℝ) |>.mpr (maximum_pos (show k ≤ n by omega))
  have hp : (0:ℝ) < n := by positivity
  have h₁ := log_le_log zero_lt_one hl
  have h₂ := log_le_log (by positivity) hu
  rw [log_one,log_mul (by positivity) (by positivity),log_mul (by positivity) hm.ne',
    log_pow,log_pow,he] at h₁
  rw [log_mul hm.ne' (by positivity),log_pow,log_one,he] at h₂
  dsimp only
  constructor
  · rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    push_cast at h₁
    linarith only [h₁]
  rw [div_le_iff₀ hp]
  push_cast at h₂
  linarith only [h₂]

theorem negligible :
    Tendsto (fun n : ℕ ↦ 2*log (4*((n:ℝ)+1))/n) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_atTop_add_const_right _ 1 hu)
  have he := (hh.mul ((hu.const_div_atTop 1).const_add 1)).add (hu.const_div_atTop (log 4))
  have he' := he.const_mul 2
  simp only [Function.comp_def,id_eq,zero_mul,zero_add,mul_zero] at he'
  apply he'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [log_mul (by norm_num) (by positivity)]
  have hp : (0:ℝ) < n := by positivity
  field_simp
  ring

/-- Sharp exponential rate of the maximum product. -/
theorem uniform_rate (k : ℕ → ℕ) {p : ℝ} (hk : ∀ᶠ n in atTop, 2*k n ≤ n)
    (hp : Tendsto (fun n ↦ (k n : ℝ)/n) atTop (𝓝 p)) :
    Tendsto (fun n ↦ log (maximum n (k n))/n) atTop
      (𝓝 (2*(binEntropy p - p*log 2))) := by
  have hh := (((binEntropy_continuous.tendsto p).comp hp).sub (hp.mul_const (log 2))).const_mul 2
  have hl := hh.sub negligible
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · filter_upwards [eventually_gt_atTop 0,hk] with n hn h using (finite_bounds hn h).1
  filter_upwards [eventually_gt_atTop 0,hk] with n hn h using (finite_bounds hn h).2


end TruthMines.Cancellative.Density
