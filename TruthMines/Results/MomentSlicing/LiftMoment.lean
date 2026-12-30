module

public import TruthMines.Results.MomentSlicing.Resampled

/-!
# Strong moment of the coupling after restoring the tails
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

variable {d : ℕ} [NeZero d] {s q L : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {γ : Measure (Disk d × Disk d)} [IsProbabilityMeasure γ]

lemma resumed_cost (hL : 0 < L) (s : ℝ) (z : Batch d) :
    dist (resume L z).1 (resume L z).2 ^ s ≤
      L^s * dist z.1.1 z.1.2 ^ s + resampled L z ^ s := by
  by_cases hz : z.1 ∈ marked d
  · rw [resampled,ite_eq_left hz]
    exact le_add_of_nonneg_left (by positivity)
  have he : z.1.1 ≠ mark d ∧ z.1.2 ≠ mark d := not_or.mp hz
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right
    (Real.rpow_nonneg (resampled_nn L z) s))
  simp only [resume,restore,ite_eq_right he.1,ite_eq_right he.2,dist_smul₀,Real.norm_of_nonneg hL.le,
    Real.mul_rpow hL.le dist_nonneg]
  rfl

theorem lift_from_resampling {C : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hcost : let ρ := γ.prod ((revive μ L).prod (revive ν L))
      Integrable (fun z => resampled L z ^ s) ρ ∧
        ∫ z, resampled L z ^ s ∂ρ ≤ C) :
    Integrable (fun z => dist z.1 z.2 ^ s) (liftPlan μ ν L γ) ∧
    ∫ z, dist z.1 z.2 ^ s ∂liftPlan μ ν L γ ≤
      L^s * (∫ z, dist z.1 z.2 ^ s ∂γ) + C := by
  let ρ := (revive μ L).prod (revive ν L)
  have hc : Continuous (fun z : Disk d × Disk d => dist z.1 z.2 ^ s) := by fun_prop
  have hi := (hc.integrable_of_hasCompactSupport (μ := γ)
    (HasCompactSupport.of_compactSpace _)).comp_fst ρ
  obtain ⟨hj,hb⟩ := hcost
  have ha := (hi.const_mul (L^s)).add hj
  have hm : Integrable (fun z => dist (resume L z).1 (resume L z).2 ^ s) (γ.prod ρ) := by
    refine ha.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact resumed_cost hL s z
  rw [liftPlan,integrable_map_measure (by fun_prop) (measurable_resume _).aemeasurable,
    integral_map (measurable_resume _).aemeasurable (by fun_prop)]
  refine ⟨hm,(integral_mono hm ha (resumed_cost hL s)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul (L^s)) hj,integral_const_mul,
    integral_fun_fst (fun z : Disk d × Disk d => dist z.1 z.2 ^ s),probReal_univ,one_smul]
  exact add_le_add le_rfl hb

theorem lift_moment (hL : 0 < L) (hs : 0 < s) (hq : s < q)
    (hμ : Tails μ q 1) (hν : Tails ν q 1)
    (hl : γ.fst = trunc μ L) (hr : γ.snd = trunc ν L) :
    Integrable (fun z => dist z.1 z.2 ^ s) (liftPlan μ ν L γ) ∧
    ∫ z, dist z.1 z.2 ^ s ∂liftPlan μ ν L γ ≤
      L^s * (∫ z, dist z.1 z.2 ^ s ∂γ) + tailFactor s q * L^(s-q) := by
  exact lift_from_resampling hL hs (resampled_cost hL hs hq hμ hν hl hr)

end TruthMines.MomentSlicing
