module

public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Rational
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.Topology.Instances.Irrational
public import TruthMines.Results.IndependentBases.Ordinary
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity

/-!
# Two bases for non-Liouville numbers

If the sum of the two complexities is only linear along a common
subsequence, an irrational number must be Liouville.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

open Core.Combinatorics.Words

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
  obtain ⟨B,hB,h⟩ := moderate_iff.mp h
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with n hn
  exact (log_le_iff_le_exp (by exact_mod_cast (u n).den_pos)).mpr
    ((height_rat_num_den_bounds (u n)).2.trans (exp_le_exp.mpr hn))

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
  let f (n : ℕ) := complexity a x n + complexity b x n
  have hf : Monotone f := fun _ _ hle => Nat.add_le_add (words_mono (finite_digits ha x) hle)
    (words_mono (finite_digits hb x) hle)
  obtain ⟨B,hB⟩ := few_at_multiples_of_four hf (by simpa only [f,Nat.cast_add] using h)
  exact ⟨B,hB.mono fun _ hn => ⟨(Nat.le_add_right ..).trans hn,(Nat.le_add_left ..).trans hn⟩⟩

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
