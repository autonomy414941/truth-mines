module

public import TruthMines.Results.AbcDensity.Budget

/-!
# The secondary scale

Here x denotes the logarithm of the height. The useful number of prime
factors in a block is proportional to √(x/log x). This is large enough
to dominate logarithmic errors while the product of those primes still
costs only o(x) in logarithmic height.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting
open scoped Topology

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {x X b B A d σ c η r : ℝ}

def scale (x : ℝ) := √(x/log x)
def steps (c x : ℝ) := ⌊c * scale x⌋₊

lemma scale_pos (hx : 1 < x) : 0 < scale x := by
  have := log_pos hx
  have := zero_lt_one.trans hx
  unfold scale
  positivity

lemma scale_square (hx : 1 < x) : (scale x)^2 = x/log x :=
  sq_sqrt (div_nonneg (zero_le_one.trans hx.le) (log_pos hx).le)

lemma steps_le (hc : 0 ≤ c) (x : ℝ) : (steps c x:ℝ) ≤ c * scale x :=
  Nat.floor_le (mul_nonneg hc (sqrt_nonneg _))

lemma steps_sqrt (hc : 0 ≤ c) (hc' : c ≤ 2) (hp : 1 < x) (hx : 1 ≤ log x) :
    (steps c x:ℝ) ≤ 2 * √x := by
  apply (steps_le hc x).trans
  unfold scale
  gcongr
  exact div_le_self (zero_le_one.trans hp.le) hx

lemma log_power_small (r : ℝ) (hσ : 0 < σ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (log x)^r ≤ η * x^σ := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop r hσ).bound hη,
    eventually_gt_atTop (1:ℝ)] with x he hx
  have := log_pos hx
  have := zero_lt_one.trans hx
  simpa only [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (log x)^r),
    abs_of_pos (by positivity : 0 < x^σ)] using he

lemma little_log (hη : 0 < η) : ∀ᶠ x : ℝ in atTop, log x ≤ η * scale x := by
  filter_upwards [log_power_small 3 (by norm_num : (0:ℝ) < 1) (pow_pos hη 2),
    eventually_gt_atTop (1:ℝ)] with x he hx
  have hl := log_pos hx
  have := scale_pos hx
  rw [rpow_one,rpow_ofNat] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,scale_square hx,← mul_div_assoc,le_div_iff₀ hl]
  exact (pow_succ (log x) 2).ge.trans he

lemma little_support (hB : 0 < B) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, 2 * √x * (B * log x) ≤ η * x := by
  filter_upwards [log_power_small 1 (by norm_num : (0:ℝ) < 1/2)
    (div_pos hη (by positivity : 0 < 2*B)),eventually_gt_atTop (1:ℝ)] with x hx hp
  have ht := zero_lt_one.trans hp
  rw [rpow_one,← Real.sqrt_eq_rpow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hx
  have h := mul_le_mul_of_nonneg_left hx (sqrt_nonneg x)
  rw [mul_left_comm (√x) η,← sq,sq_sqrt ht.le] at h
  linarith

theorem pool_at_scale (hb : 1/2 < b) (hb' : b ≤ 1) (hB : b < B)
    (hd : 0 < d) (hd' : d < 1) (hA : A < d/b - d/B) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ 6 * √x →
      Pool (primes (x^b) (x^B)) n (B*log x) (A/log x) (x^B*x) := by
  have hb₀ : 0 < b := by linarith
  have hB₀ := hb₀.trans hB
  filter_upwards [ample_supply hb hB hd hd' hA, eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hb₀).eventually (eventually_ge_atTop (108:ℝ)),
    (small_ratio hb).eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/1000))]
    with x hr hx hy he
  intro n hn
  have hx' := zero_lt_one.trans hx
  have hu : ∀ p ∈ primes (x^b) (x^B), p.Prime ∧ x^b < p ∧ (p:ℝ) ≤ x^B :=
    fun _ hp => prime_bounds (by positivity) (by positivity) hp
  refine ⟨?_,?_,hr n hn,?_⟩
  · intro p hp
    obtain ⟨hp',_,hl⟩ := hu p hp
    exact ⟨hp',(log_le_log (Nat.cast_pos.mpr hp'.pos) hl).trans_eq (log_rpow hx' B)⟩
  · intro p hp
    have := (by norm_num : (107:ℝ) < 108).trans (hy.trans_lt (hu p hp).2.1)
    exact_mod_cast this
  · intro S hs hs'
    have hc : 2 ≤ ⌈x^b⌉₊ := by
      exact_mod_cast (show (2:ℝ) ≤ ⌈x^b⌉₊ from (by linarith : 2 ≤ x^b).trans (Nat.le_ceil _))
    apply (tests_cost (by positivity) hc
      (fun p hp => Nat.ceil_le.mpr (hu p hp).2.1.le) hs hs' (prime_size (by positivity) _)).trans
    apply (sieve_bound hx.le hb' (by linarith) (one_le_rpow hx.le hB₀.le) hn).trans
    linarith

end TruthMines.Results.AbcDensity
