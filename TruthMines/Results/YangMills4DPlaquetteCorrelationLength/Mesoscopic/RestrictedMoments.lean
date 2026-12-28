module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Theorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing the entire stationary component

A small decay rate inferred from positive correlations could come from
a nonzero plateau. Restrict the original measure to transfer parameters
strictly below one. Its moments decay and are still log-convex.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

/-- The complement of the stationary transfer value. -/
def moving : Set unitInterval := {t | t.val < 1}

theorem measurable_moving : MeasurableSet moving :=
  measurableSet_lt measurable_subtype_coe measurable_const

def decaying (ν : Measure unitInterval) (n : ℕ) :=
  ∫ t in moving, t.val ^ n ∂ν

section

variable (ν : Measure unitInterval) [IsFiniteMeasure ν]

private theorem power_int (n : ℕ) : Integrable (fun t : unitInterval => t.val ^ n) ν :=
  (continuous_subtype_val.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem split_moment (n : ℕ) :
    (∫ t, t.val ^ n ∂ν) = decaying ν n + ν.real {1} := by
  have he : movingᶜ = ({1} : Set unitInterval) := by
    ext t
    simp only [moving, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_singleton_iff]
    exact ⟨fun h => Subtype.ext (le_antisymm t.property.2 h), fun h => by subst t; exact le_rfl⟩
  rw [← integral_add_compl measurable_moving (power_int ν n), he]
  have hs : Set.EqOn (fun t : unitInterval => t.val ^ n) (fun _ => (1 : ℝ)) {1} := by
    intro t ht
    rw [Set.mem_singleton_iff] at ht
    simp [ht]
  rw [setIntegral_congr_fun (measurableSet_singleton _) hs, setIntegral_const]
  simp [decaying]

theorem tending_to_zero : Tendsto (decaying ν) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := ν.restrict moving)
    (F := fun n : ℕ => fun t : unitInterval => t.val ^ n) (f := fun _ => (0 : ℝ))
    (fun _ => (1 : ℝ))
    (fun n => (power_int _ n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (pow_nonneg t.property.1 _)]
      exact pow_le_one₀ t.property.1 t.property.2)
    (by
      filter_upwards [ae_restrict_mem measurable_moving] with t ht
      exact tendsto_pow_atTop_nhds_zero_of_lt_one t.property.1 ht)
  rw [integral_zero] at h
  exact h

theorem decay_antitone (n : ℕ) : decaying ν (n + 1) ≤ decaying ν n := by
  apply integral_mono (power_int _ _) (power_int _ _)
  intro t
  dsimp only
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg t.property.1 n) t.property.2

private theorem square_integral (n : ℕ) (a b : ℝ) :
    0 ≤ a ^ 2 * decaying ν (n + 2) - 2 * a * b * decaying ν (n + 1) + b ^ 2 * decaying ν n := by
  let P := ν.restrict moving
  have hi : Integrable (fun t : unitInterval => a ^ 2 * t.val ^ (n + 2) -
      2 * a * b * t.val ^ (n + 1)) P :=
    ((power_int P _).const_mul _).sub ((power_int P _).const_mul _)
  unfold decaying
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((power_int P _).const_mul _) ((power_int P _).const_mul _),
    ← integral_add hi ((power_int P _).const_mul _)]
  refine integral_nonneg fun t => ?_
  have ht := mul_nonneg (pow_nonneg t.property.1 n) (sq_nonneg (a * t.val - b))
  dsimp only
  change (0 : ℝ) ≤ _
  rw [pow_add t.val n 2, pow_succ t.val n]
  linarith only [ht]

theorem decay_log_convex (hp : ∀ n, 0 < decaying ν n) (n : ℕ) (hn : 1 ≤ n) :
    decaying ν n ^ 2 ≤ decaying ν (n - 1) * decaying ν (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one]
  apply le_of_mul_le_mul_left _ (hp k)
  have hs := square_integral ν k (decaying ν k) (decaying ν (k + 1))
  simp only [Nat.succ_eq_add_one]
  linarith only [hs]

theorem band_lower (r n : ℕ) :
    ν.real (band r 0 1) * Real.exp (-1 / (r : ℝ)) ^ n ≤ decaying ν n := by
  let E := band r 0 1
  have hs : MeasurableSet E :=
    (measurableSet_le measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have he : E ⊆ moving := fun t ht => by
    change t.val < 1
    simpa using ht.2
  rw [← smul_eq_mul, ← setIntegral_const]
  refine le_trans ?_ (setIntegral_mono_set (s := E) (t := moving) (power_int ν n).integrableOn
    (Eventually.of_forall fun t => pow_nonneg t.property.1 _) (Eventually.of_forall he))
  exact setIntegral_mono_on (integrableOn_const (by simp)) (power_int ν n).integrableOn hs
    fun t ht => pow_le_pow_left₀ (Real.exp_pos _).le ht.1 _

end

/-!
## A bound on the decay rate after plateau subtraction

Every positive band of weight w at energy at most 1/r contributes
at least w exp(−n/r) at time n. Here r is fixed while n tends to
infinity. The resulting rate bound is independent of w.
-/

section

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {ν : Measure unitInterval} [IsFiniteMeasure ν] {r : ℕ}

private theorem rate_le (hp : 0 < ν.real (band r 0 1)) {M : ℝ}
    (ht : Tendsto (fun n : ℕ => -Real.log (decaying ν n) / n) atTop (𝓝 M)) :
    M ≤ 1 / (r : ℝ) := by
  let w := ν.real (band r 0 1)
  have hg : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hv := (tendsto_const_nhds (x := -Real.log w) |>.div_atTop hg).add_const (1 / (r : ℝ))
  rw [zero_add] at hv
  apply le_of_tendsto_of_tendsto ht hv
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb := Real.log_le_log (mul_pos hp (pow_pos (Real.exp_pos _) n)) (band_lower ν r n)
  rw [Real.log_mul hp.ne' (by positivity), Real.log_pow, Real.log_exp, neg_div] at hb
  change _ ≤ -Real.log w / n + 1 / (r : ℝ)
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  unfold w
  linarith only [hb]

theorem decay_rate_of_band (hp : 0 < ν.real (band r 0 1)) :
    (∀ n, 0 < decaying ν n) ∧ ∃ M : ℝ, 0 ≤ M ∧ M ≤ 1 / r ∧
      Tendsto (fun n : ℕ => -Real.log (decaying ν n) / n) atTop (𝓝 M) := by
  have hpos (n : ℕ) : 0 < decaying ν n :=
    (mul_pos hp (pow_pos (Real.exp_pos _) n)).trans_le (band_lower ν r n)
  obtain ⟨_, _, q, hq, hq1, _, ht, _⟩ := logConvex_antitone_pos_and_rate_le
    (decay_antitone ν) (decay_log_convex ν hpos) le_rfl (hpos 1)
  exact ⟨hpos, -Real.log q, neg_nonneg.mpr (Real.log_nonpos hq.le hq1), rate_le hp ht, ht⟩

end

/-!
## A lower bound at every time

Use the band of radius min(R, j+n). Below R the band resolves the
polynomial signal, while above R it contributes an exponential tail.
-/

variable {ν : Measure unitInterval} [IsFiniteMeasure ν]
  {j R : ℕ} {B c : ℝ}

private theorem time_control (hj : 0 < j) (hR : j ≤ R)
    (hB : 1 / (R : ℝ) ≤ B) (n : ℕ) :
    Real.exp (-1) * Real.exp (-(n : ℝ) * B) ≤
      Real.exp (-1 / (min R (j + n) : ℕ)) ^ n := by
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr (hj.trans_le hR)
  have hB' : 0 ≤ B := le_trans (by positivity) hB
  have hn : 0 ≤ (n : ℝ) := by positivity
  rw [← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp, neg_div]
  rcases le_total R (j + n) with hr | hr
  · rw [min_eq_left hr]
    linarith only [mul_le_mul_of_nonneg_left hB hn]
  · rw [min_eq_right hr, Nat.cast_add]
    have hs : (n : ℝ) * (1 / ((j : ℝ) + n)) ≤ 1 := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      linarith only [Nat.cast_nonneg (α := ℝ) j]
    linarith only [hs, mul_nonneg hn hB']

theorem all_time_lower (hj : 0 < j) (hR : j ≤ R)
    (hB : 1 / (R : ℝ) ≤ B) (hc : 0 ≤ c)
    (hw : ∀ r : ℕ, j ≤ r → r ≤ R → c ≤ (r : ℝ) ^ 8 * ν.real (band r 0 1))
    (n : ℕ) :
    c * Real.exp (-1) / (j : ℝ) ^ 8 * Real.exp (-(n : ℝ) * B) ≤
      ((n : ℝ) + 1) ^ 8 * decaying ν n := by
  let r := min R (j + n)
  have h1 : j ≤ r := le_min hR (Nat.le_add_right _ _)
  have h2 : (r : ℝ) ≤ j * ((n : ℝ) + 1) := by
    have hp : (1 : ℝ) ≤ j := by exact_mod_cast hj
    refine (Nat.cast_le.mpr (min_le_right R (j + n))).trans ?_
    rw [Nat.cast_add]
    linarith only [le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) n) hp]
  have hh : c ≤ ((j : ℝ) * (n + 1)) ^ 8 * ν.real (band r 0 1) :=
    (hw r h1 (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 _) measureReal_nonneg)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc c]
  refine (mul_le_mul hh (time_control hj hR hB n) (by positivity) (hc.trans hh)).trans ?_
  have hl := mul_le_mul_of_nonneg_left (band_lower ν r n)
    (pow_nonneg (by positivity : 0 ≤ (j : ℝ) * (n + 1)) 8)
  rw [mul_assoc]
  refine hl.trans (le_of_eq ?_)
  rw [mul_pow]
  ring

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
