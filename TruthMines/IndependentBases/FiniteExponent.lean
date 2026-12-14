module

public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.Topology.Instances.Irrational
public import TruthMines.IndependentBases.Ordinary
public import TruthMines.MahlerPeriods.LinearComplexity

/-!
# Two bases for non-Liouville numbers

If the sum of the two complexities is only linear along a common
subsequence, an irrational number must be Liouville.
-/

@[expose] public section
noncomputable section

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open MahlerPeriods.Digits

variable {a b : ℕ} {x : ℝ}

section
variable [Sampling] {u : ℕ → ℚ}

theorem denominator_grows (hx : Irrational x) (h : allOrders (algebraMap ℚ ℝ) x u) :
    Tendsto (fun n => (u n).den) along atTop := by
  have ht : Tendsto (fun n : ℕ => exp (-(n : ℝ))) along (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp scale_tendsto)
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [ht.eventually (hx.eventually_forall_le_dist_cast_rat_of_den_le N),
    h.2 (-2),scale_tendsto.eventually (eventually_gt_atTop 0)] with n hn hn' hp
  by_contra! hlt
  specialize hn (u n) hlt.le
  rw [dist_comm,dist_eq_norm] at hn
  rw [eq_ratCast,scale] at hn'
  exact (exp_lt_exp.mpr (by linarith only [hp] : -2 * n < -(n : ℝ))).not_ge (hn.trans hn')

theorem denominator_bound (h : Moderate u) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in along, log (u n).den ≤ B * n := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with n hn
  rw [height_eq,Module.finrank_self,Nat.cast_one,div_one,Rat.logHeight₁_eq_log_max] at hn
  exact (log_le_log (by have := (u n).den_pos; positivity)
    (Nat.cast_le.mpr (le_max_right ..))).trans hn

theorem liouville_of_allOrders (hx : Irrational x)
    (h : allOrders (algebraMap ℚ ℝ) x u) : Liouville x := by
  obtain ⟨B,hB,hb⟩ := denominator_bound h.1
  intro k
  obtain ⟨n,hn,h₁,h₂,h₃⟩ := ((h.2 (-(k*B+1))).and (hb.and
    (((denominator_grows hx h).eventually (eventually_gt_atTop 1)).and
      (scale_tendsto.eventually (eventually_gt_atTop 0))))).exists
  refine ⟨(u n).num,(u n).den,by exact_mod_cast h₂, hx.ne_rational _ _,?_⟩
  rw [Int.cast_natCast,← Rat.cast_def,abs_sub_comm,← Real.norm_eq_abs]
  rw [eq_ratCast,scale] at hn
  refine hn.trans_lt ?_
  have hd : (0 : ℝ) < (u n).den := by exact_mod_cast zero_lt_one.trans h₂
  rw [one_div, ← exp_log (pow_pos hd k), ← exp_neg, exp_lt_exp, log_pow]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k), h₃]

end

private theorem simultaneous_scales (ha : 1 < a) (hb : 1 < b)
    (h : ¬ Tendsto (fun n : ℕ => ((complexity a x n : ℝ) + complexity b x n) / n)
      atTop atTop) :
    ∃ B : ℕ, ∃ᶠ n in atTop, complexity a x (4*n) ≤ B*n ∧ complexity b x (4*n) ≤ B*n := by
  rw [tendsto_atTop,not_forall] at h
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := exists_nat_gt C
  refine ⟨D*8,frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨n,hn,hh⟩ := frequently_atTop.mp (not_eventually.mp hC) (4*(N+1))
  have hn' : 0 < n := by omega
  have ht := (div_lt_iff₀ (by positivity : 0 < (n : ℝ))).mp ((lt_of_not_ge hh).trans hD)
  have he : complexity a x n + complexity b x n ≤ D*n := by exact_mod_cast ht.le
  have he' := he.trans (Nat.mul_le_mul_left D (show n ≤ 8*(n/4) by omega))
  rw [← mul_assoc] at he'
  have step (c : ℕ) (hc : 1 < c) : complexity c x (4*(n/4)) ≤ complexity c x n :=
    words_mono (finite_digits hc x) (by omega)
  exact ⟨n/4,by omega,(step a ha).trans ((Nat.le_add_right ..).trans he'),
    (step b hb).trans ((Nat.le_add_left ..).trans he')⟩

/-- For an irrational non-Liouville number, the sum of the two block
counts divided by block length tends to infinity. -/
theorem finite_exponent (ha : 1 < a) (hb : 1 < b) (hi : Independent a b)
    (hx : Irrational x) (hl : ¬ Liouville x) :
    Tendsto (fun n : ℕ => ((complexity a x n : ℝ) + complexity b x n) / n)
      atTop atTop := by
  by_contra h
  obtain ⟨B,hB⟩ := simultaneous_scales ha hb h
  obtain ⟨s,hs⟩ := sampling_of_frequently hB
  obtain ⟨u,hu⟩ := simultaneous ha hb hi (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)
  exact hl (liouville_of_allOrders hx hu)

end TruthMines.IndependentBases
