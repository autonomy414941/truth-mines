module

public import TruthMines.WeakSlicing.ScaleCharge
public import TruthMines.WeakSlicing.Profiles

/-!
# Charging all scales against one budget
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar

open TruthMines.Core.TransportDual Finset

namespace Slab

variable {d n : ℕ} [NeZero d] (A : Slab d n)
  (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (B : Profile (2*n+1)) (hb : 0 < B.budget) (E : Envelope d (2*n+1) (B.gauge hb))

omit [NeZero d] in
lemma total (N : ℕ) :
    (∑ i ∈ range (N+1), A.bill μ ν (B.gauge hb) (i+1)) ≤
      A.coefficient μ ν (B.gauge hb) * B.budget := by
  simp only [bill, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (A.coefficient_nn ..)
  have he := B.total ⟨n,rfl⟩ (N+1)
  rw [sum_range_succ'] at he
  exact (le_add_of_nonneg_right
    (div_nonneg (B.cost_nn (scale_pos 0).le) (pow_nonneg (scale_pos _).le _))).trans he

lemma total_bound (N : ℕ) :
    delta μ ν (A.averages.interpolant E N) ≤
      3 * (A.coefficient μ ν (B.gauge hb) * B.budget) := by
  rw [A.decompose, map_add,map_sum]
  have hp : 2*n+1+1 ≤ (B.gauge hb).p := by change 2*n+1+1 ≤ 2*n+1+2; omega
  have he := Finset.sum_le_sum (s := range (N+1)) (fun i _ => A.pay_centered μ ν E hp N i)
  rw [← Finset.mul_sum] at he
  have he' := A.total μ ν B hb 0
  simp only [zero_add,range_one,sum_singleton] at he'
  have hg := A.pay_base μ ν E hp
  linarith [A.total μ ν B hb N]

theorem envelope_bound :
    (∫ x, E.u x ∂μ) - (∫ x, E.v x ∂ν) ≤
      3 * (A.coefficient μ ν (B.gauge hb) * B.budget) := by
  have h (N : ℕ) := integrated_bound μ ν E.u E.v
    (F := fun x => A.averages.interpolant E N x.val) (by fun_prop)
    (A.total_bound μ ν B hb E N)
    (fun x => (A.averages.sandwich E N x).1) (fun x => (A.averages.sandwich E N x).2)
  have he := le_of_tendsto_of_tendsto
    tendsto_const_nhds (tendsto_const_nhds.add ((Averages.error_limit (B.gauge hb)).const_mul 2))
      (Eventually.of_forall h)
  simpa only [mul_zero,add_zero] using he

def uniformCost := 3 * scaleConstant^2

lemma uniformCost_ge : 1 ≤ uniformCost :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ scale_ge)

omit [NeZero d] in
lemma absorption (n : ℕ) : 3 * scaleConstant^(2*n+1+2) ≤ uniformCost^(2*n+1+1) := by
  rw [uniformCost,mul_pow,← pow_mul]
  have he : (3:ℝ) ≤ 3^(2*n+1+1) :=
    by
      simpa using pow_le_pow_right₀ (a := (3:ℝ)) (by norm_num)
        (by omega : 1 ≤ 2*n+1+1)
  exact mul_le_mul he (pow_le_pow_right₀ scale_ge (by omega))
    (pow_nonneg (zero_le_one.trans scale_ge) _) (by positivity)

include hb in
theorem odd_bound (u v : C(Disk d,ℝ)) (h : ∀ x y, u x + v y ≤ B.cost (dist x y)) :
    (∫ x, u x ∂μ) + (∫ x, v x ∂ν) ≤
      B.budget * (uniformCost^(2*n+1+1) * sliced μ ν A.V) := by
  obtain ⟨E,he⟩ := normalize_cost μ ν (2*n+1) (B.gauge hb) u v h
  rw [he]
  refine (A.envelope_bound μ ν B hb E).trans ?_
  have h' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (absorption n) (sliced_nn μ ν A.V)) hb.le
  unfold coefficient
  change 3 * (scaleConstant^(2*n+1+2) * sliced μ ν A.V * B.budget) ≤ _
  linarith

end Slab

end TruthMines.WeakSlicing
