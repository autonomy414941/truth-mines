module

public import TruthMines.Results.DeletionCrossover.Statement
import TruthMines.Results.DeletionCrossover.Converse
import TruthMines.Results.DeletionCrossover.Lower

/-!
# Proofs for the crossover law for large-alphabet deletion capacity
-/

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words

namespace TruthMines.Results.DeletionCrossover

open Finset Real LargeAlphabetDeletion Filter Topology

/-- An explicit finite-alphabet error bound, simultaneous in d. -/
public theorem crossover_bounds : Claim.crossover_bounds := by
  intro q d hq hL hl ht hd hd'
  have h := capacity_lower hq hd hd' hL
  have hu := capacity_upper hq hd hd' (by linarith) hl ht
  have e : 6/log q ≤ 142*log (log q)/log q :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  exact abs_le.mpr ⟨by linarith only [h,e], by linarith only [hu]⟩

private lemma log_alphabet : Tendsto (fun q : ℕ => log q) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma error_limit (c : ℝ) :
    Tendsto (fun q : ℕ => c * log (log q)/log q) atTop (𝓝 0) := by
  have small : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa only [rpow_one] using
      (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  simpa only [Function.comp_def, mul_div_assoc, mul_zero] using
    (small.comp log_alphabet).const_mul c

/-- The alphabet threshold is independent of the survival probability. -/
public theorem capacity_crossover : Claim.capacity_crossover := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 2, log_alphabet.eventually (eventually_ge_atTop 4),
    (tendsto_log_atTop.comp log_alphabet).eventually (eventually_ge_atTop 1),
    (error_limit 132).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    (error_limit 142).eventually (gt_mem_nhds hε)] with q hq hL hl ht he
  intro d hd hd'
  have h : 0 < log q := by linarith
  apply lt_of_le_of_lt _ he
  exact crossover_bounds hq hL hl ((div_lt_one h).mp ht).le hd hd'

/-- The nontrivial interpolation at survival probability A / log q. -/
public theorem crossover_limit : Claim.crossover_limit := by
  intro A hA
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

end TruthMines.Results.DeletionCrossover
