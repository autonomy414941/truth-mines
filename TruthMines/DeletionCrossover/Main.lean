module

public import TruthMines.DeletionCrossover.Converse
public import TruthMines.DeletionCrossover.Lower

/-!
# The crossover law for large-alphabet deletion capacity

In nats per survivor the gain above the full deletion-mask benchmark is
the integer envelope at (1-d) log q, up to an error tending uniformly to
zero for d in (0,1).
-/

@[expose] public section

namespace TruthMines.DeletionCrossover

noncomputable section

open Finset Real LargeAlphabetDeletion

variable {q k n : ℕ} {d : ℝ}

open Filter Topology

/-- An explicit finite-alphabet error bound, simultaneous in d. -/
theorem crossover_bounds (hq : 2 ≤ q) (hL : 4 ≤ log q) (hl : 1 ≤ log (log q))
    (ht : 132*log (log q) ≤ log q) (hd : 0 < d) (hd' : d < 1) :
    |(capacity q d - benchmark q d)/(1-d) - envelope ((1-d)*log q)| ≤
      142*log (log q)/log q := by
  have h := capacity_lower hq hd hd' hL
  have hu := capacity_upper hq hd hd' (by linarith) hl ht
  have e : 6/log q ≤ 142*log (log q)/log q :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  exact abs_le.mpr ⟨by linarith only [h,e], by linarith only [hu]⟩

lemma log_alphabet : Tendsto (fun q : ℕ => log q) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma error_limit (c : ℝ) :
    Tendsto (fun q : ℕ => c * log (log q)/log q) atTop (𝓝 0) := by
  have small : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa only [rpow_one] using
      (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  simpa only [Function.comp_def, mul_div_assoc, mul_zero] using
    (small.comp log_alphabet).const_mul c

/-- The alphabet threshold is independent of the survival probability. -/
theorem capacity_crossover {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ d : ℝ, 0 < d → d < 1 →
      |(capacity q d - benchmark q d)/(1-d) - envelope ((1-d)*log q)| < ε := by
  filter_upwards [eventually_ge_atTop 2, log_alphabet.eventually (eventually_ge_atTop 4),
    (tendsto_log_atTop.comp log_alphabet).eventually (eventually_ge_atTop 1),
    (error_limit 132).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    (error_limit 142).eventually (gt_mem_nhds hε)] with q hq hL hl ht he
  intro d hd hd'
  have h : 0 < log q := by linarith
  apply lt_of_le_of_lt _ he
  exact crossover_bounds hq hL hl ((div_lt_one h).mp ht).le hd hd'

/-- The nontrivial interpolation at survival probability A / log q. -/
theorem crossover_limit {A : ℝ} (hA : 0 < A) :
    Tendsto (fun q : ℕ => (capacity q (1-A/log q) - benchmark q (1-A/log q))/(A/log q))
      atTop (𝓝 (envelope A)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [capacity_crossover hε, log_alphabet.eventually (eventually_gt_atTop A)]
    with q hq hL
  have h : 0 < log q := hA.trans hL
  have hd : 0 < 1-A/log q := sub_pos.mpr ((div_lt_one h).mpr hL)
  have he := hq (1-A/log q) hd (sub_lt_self _ (by positivity))
  rw [sub_sub_cancel, div_mul_cancel₀ _ h.ne'] at he
  rw [Real.dist_eq]
  exact he

end

end TruthMines.DeletionCrossover
