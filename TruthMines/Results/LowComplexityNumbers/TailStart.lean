module

public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Rational
public import TruthMines.Results.LowComplexityNumbers.Separation
public import TruthMines.Results.IndependentBases.Rescale

/-!
# Choosing a digit tail at the scale of a rational approximation

The first m digits may be much longer than the block budget allows.
After removing the rational approximation, the new initial condition
has controlled denominator and absolute value at most two.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.LowComplexityNumbers

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

open Core.Combinatorics.Words TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion

variable {a p n K : ℕ} {x D : ℝ} {r : ℚ}

theorem suffix_words (ha : 1 < a) (x : ℝ) (i n : ℕ) :
    words (fun k => digit a x (i+k)) n ≤ complexity a x n := by
  apply Set.ncard_le_ncard _ (finite_blocks (finite_digits ha x) n)
  rintro _ ⟨j,rfl⟩
  exact ⟨i+j,by funext k; simp [block,Nat.add_assoc]⟩

def start (a : ℕ) (D : ℝ) (n : ℕ) := ⌊D * n / log a⌋₊

theorem start_size (ha : 1 < a) (hD : 0 < D) (n : ℕ) :
    (a:ℝ)^(start a D n) * scale (-D) n ≤ 1 := by
  have hh := log_base ha
  have h := (le_div_iff₀ hh).mp (Nat.floor_le (by positivity : 0 ≤ D * n / log a))
  rw [← exp_log (by positivity : 0 < (a:ℝ)^_),log_pow,scale,← exp_add,exp_le_one_iff]
  unfold start
  linarith

private theorem height_bound {q : ℚ} (hq : |(q:ℝ)| ≤ 2) (hd : q.den ∣ r.den) :
    height q ≤ log 2 + height r := by
  have h := Nat.le_of_dvd r.den_pos hd
  have hp := q.den_pos
  have hr := r.den_pos
  rw [Rat.cast_def,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.den),div_le_iff₀ (by positivity)] at hq
  rw [← Int.cast_abs,← Int.natCast_natAbs] at hq
  have he : q.num.natAbs ≤ 2 * q.den := by exact_mod_cast hq
  have hm : max q.num.natAbs q.den ≤ 2 * max r.num.natAbs r.den := by omega
  rw [height_rat_eq_log_max,height_rat_eq_log_max,← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (by exact_mod_cast hm)

theorem shadow_height (ha : 1 < a) (hD : 0 < D) (hr : |x - (r:ℝ)| ≤ scale (-D) n) :
    height (shadow a x r (start a D n)) ≤ log 2 + height r := by
  let m := start a D n
  apply height_bound
  · have hh : |(shadow a x r m:ℝ) - tail a x m| ≤ 1 := by
      rw [shadow,tail_eq,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
        Rat.cast_intCast,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by positivity),
        abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans (start_size ha hD n)
    exact abs_le.mpr (by
      rcases abs_le.mp hh with ⟨h₁,h₂⟩
      change -(2:ℝ) ≤ (shadow a x r m:ℝ) ∧ (shadow a x r m:ℝ) ≤ 2
      constructor <;> linarith [(tail_bounds a x m).1,(tail_bounds a x m).2])
  · unfold shadow
    refine (Rat.sub_den_dvd _ _).trans ?_
    simpa [Rat.den_pow] using Rat.mul_den_dvd ((a:ℚ)^m) r

/-- The rates of a family of powers extending past a given digit. -/
def ray (c D u v : ℝ) := u ≤ -D ∧ line c u v

variable [Sampling] [Fact p.Prime]

def firstPower (a : ℕ) (D : ℝ) (n : ℕ) := (a:ℚ)⁻¹ ^ start a D n

omit [Fact p.Prime] in
theorem firstPower_mem (ha : 1 < a) (hD : 0 < D) :
    firstPower a D ∈ powers (a:ℚ)⁻¹ := by
  have hh := log_base ha
  obtain ⟨B,hB⟩ := exists_nat_gt (D / log a)
  refine mem_powers (by positivity) (B := B) (.of_forall fun n => ?_)
  have h := Nat.floor_le (by positivity : 0 ≤ D * n / log a)
  nth_rw 2 [mul_div_right_comm] at h
  unfold start
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_right hB.le (Nat.cast_nonneg n))

theorem firstPower_ray (ha : 1 < a) (hD : 0 < D) :
    InBand (primePlace p) (ray (direction p a) D) (value (firstPower a D)) := by
  have h := firstPower_mem ha hD
  refine ⟨_,Submodule.subset_span ⟨h.1,?_,inv_power_rate ha h⟩,rfl⟩
  have ht := (scale_tendsto.const_div_atTop (log a)).const_add (-D)
  rw [add_zero] at ht
  apply le_of_tendsto_of_tendsto (rate_limit realPlace h.1.1) ht
  filter_upwards [scale_tendsto.eventually (eventually_gt_atTop 0)] with n hn
  change log (realPlace.abv (firstPower a D n)) / n ≤ -D + log a / n
  rw [firstPower,map_pow,map_inv₀,real_nat,log_pow,log_inv,div_le_iff₀ hn,
    add_mul,div_mul_cancel₀ _ hn.ne']
  have hh := (div_lt_iff₀ (log_base ha)).mp (Nat.lt_floor_add_one (D*n/log a))
  unfold start
  linarith

theorem power_ray (ha : 1 < a) {f : ℕ → ℚ} (h : f ∈ powers (a:ℚ)⁻¹) :
    ray (direction p a) 0 (rate realPlace f) (rate (primePlace p) f) := by
  refine ⟨?_,inv_power_rate ha h⟩
  rw [neg_zero]
  apply le_of_tendsto (rate_limit realPlace h.1.1)
  filter_upwards with n
  obtain ⟨k,hk⟩ := h.2 n
  change log (realPlace.abv (f n)) / n ≤ 0
  rw [hk,map_pow,map_inv₀,real_nat,log_pow,log_inv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (log_base ha).le))
    (by positivity)

end TruthMines.LowComplexityNumbers
