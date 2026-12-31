module

public import TruthMines.Core.Probability.Martingale.PartitionLimit
import all TruthMines.Core.Probability.Martingale.PartitionLimit
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continuous deterministic clocks

The clock is nondecreasing by the derived conditional second moment,
and continuity on the compact interval makes the sum of the squared
clock increments vanish along uniform partitions. No Lipschitz
assumption or quantitative mesh estimate is used.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace TruthMines.Core.Probability.Martingale

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration ℝ mΩ} {M : ℝ → Ω → ℝ} {v : ℝ → ℝ}

theorem clock_increment_nonneg (hM : Martingale M F μ) (h4 : ∀ t, MemLp (M t) 4 μ)
    {a b s t : ℝ} (hQV : HasDeterministicQuadraticVariation M μ v a b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    0 ≤ v t-v s := by
  rw [← mean_increment_sq_of_deterministicQV hM h4 hQV hs ht hst]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Uniform continuity of the deterministic clock gives vanishing
squared clock increments over every sequence of uniform meshes. -/
theorem clock_square_sum_tendsto {a b s t : ℝ}
    (hcont : ContinuousOn v (Icc a b)) (hmono : MonotoneOn v (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n+1),
      (v (uniformGrid s t n (i+1))-v (uniformGrid s t n i))^2) atTop (𝓝 0) := by
  let D := v t-v s
  have hD : 0 ≤ D := sub_nonneg.mpr (hmono hs ht hst)
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (D+1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ,hδ,hδprop⟩ := Metric.uniformContinuousOn_iff.mp hUC η hη
  have hmesh : Tendsto (fun n : ℕ ↦ (t-s)/((n:ℝ)+1)) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ ↦ 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hh := hi.const_mul (t-s)
    simpa only [mul_zero, mul_one_div] using hh
  filter_upwards [hmesh.eventually (eventually_lt_nhds hδ)] with n hn
  let g := uniformGrid s t n
  have hb (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      (v (g (i+1))-v (g i))^2 ≤ η*(v (g (i+1))-v (g i)) := by
    have hi' := Finset.mem_range.mp hi
    have hgi := uniformGrid_mem_Icc hs ht hst hi'.le
    have hgj := uniformGrid_mem_Icc hs ht hst (show i+1 ≤ n+1 by omega)
    have hgij := uniformGrid_monotone hst n (Nat.le_succ i)
    have hnonneg : 0 ≤ v (g (i+1))-v (g i) := sub_nonneg.mpr (hmono hgi hgj hgij)
    have hd : dist (g (i+1)) (g i) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgij), uniformGrid_step]
      exact hn
    have hv := hδprop (g (i+1)) hgj (g i) hgi hd
    rw [Real.dist_eq, abs_of_nonneg hnonneg] at hv
    nlinarith [mul_le_mul_of_nonneg_right hv.le hnonneg]
  have hsum := Finset.sum_le_sum hb
  rw [← Finset.mul_sum, sum_clock_diff v s t n (n+1), uniformGrid_end] at hsum
  change dist (∑ i ∈ Finset.range (n+1), (v (g (i+1))-v (g i))^2) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine hsum.trans_lt ?_
  change η * D < ε
  dsimp [η]
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (show 0 < D+1 by positivity)).mpr
  nlinarith

end TruthMines.Core.Probability.Martingale
