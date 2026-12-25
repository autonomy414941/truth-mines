module

public import TruthMines.Results.PlanarSlicing.Dual

/-!
# Comparing sliced costs by comparing the underlying charges
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

variable (μ ν : Measure Disk) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {c e : Charge} {A B : ℝ}

lemma projectionCost_compare (hA : 0 < A)
    (h : ∀ d ∈ Icc (0:ℝ) 2, c.fee d ≤ B + A * e.fee d) (z : ℂ) :
    projectionCost μ ν c z ≤ B + A * projectionCost μ ν e z := by
  apply ciSup_le
  intro p
  let q : Potentials Segment e := {
    left := ⟨fun u => (p.left u - B)/A, by fun_prop⟩
    right := ⟨fun v => p.right v/A, by fun_prop⟩
    feasible := fun u v => by
      simp only [ContinuousMap.coe_mk]
      rw [← add_div, div_le_iff₀ hA]
      linarith only [(p.feasible u v).trans (h _ ⟨dist_nonneg, segment_diam u v⟩)] }
  have hi : Integrable (fun x => p.left (project z x)) μ :=
    disk_int (p.left.continuous.comp
      (project_continuous.comp (continuous_const.prodMk continuous_id)))
  have H : payoff μ ν (project z) q ≤ projectionCost μ ν e z :=
    le_ciSup (projectionCost_bdd μ ν e z) q
  simp only [payoff, q, ContinuousMap.coe_mk, integral_div] at H
  rw [integral_sub hi (integrable_const B), integral_const, probReal_univ, one_smul,
    ← add_div, div_le_iff₀ hA] at H
  unfold payoff
  linarith only [H]

theorem slicedCost_compare (hA : 0 < A)
    (h : ∀ d ∈ Icc (0:ℝ) 2, c.fee d ≤ B + A * e.fee d) :
    slicedCost μ ν c ≤ B + A * slicedCost μ ν e := by
  have H := integral_mono (projectionCost_int μ ν c)
    ((integrable_const B).add ((projectionCost_int μ ν e).const_mul A))
    (projectionCost_compare μ ν hA h)
  rw [integral_add' (integrable_const _) ((projectionCost_int μ ν e).const_mul A),
    integral_const, probReal_univ, one_smul, integral_const_mul] at H
  exact H

end TruthMines.Results.PlanarSlicing
