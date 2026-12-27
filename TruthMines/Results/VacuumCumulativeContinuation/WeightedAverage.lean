module

public import TruthMines.Results.VacuumCumulativeContinuation.TrialOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A half-power loss in the energy costs only an eighth-power loss in the integral -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
  {R Λ t : ℝ} {Φ : V → M} {g : Sym2Field4} {p : V}

variable {r s a : ℝ} {x : Vec3}

private theorem spread (ht : t < 0) (hs : 0 < s) :
    (-(t-s)) ^ (-1/2:ℝ) ≤ (-t)^(-1/8:ℝ) * s^(-3/8:ℝ) := by
  have hp := neg_pos.mpr ht
  have hu : -t ≤ -(t-s) := by linarith
  have hv : s ≤ -(t-s) := by linarith
  have hx := Real.rpow_le_rpow_of_nonpos hp hu (by norm_num : (-1:ℝ)/8 ≤ 0)
  have hy := Real.rpow_le_rpow_of_nonpos hs hv (by norm_num : (-3:ℝ)/8 ≤ 0)
  rw [show (-1:ℝ)/2 = (-1:ℝ)/8 + -3/8 by norm_num,Real.rpow_add (hp.trans_le hu)]
  exact mul_le_mul hx hy (Real.rpow_nonneg (hp.le.trans hu) _) (Real.rpow_nonneg hp.le _)

theorem gather_cap (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (hr : Reach R t r)
    {j : ℕ} (ha : energy (dev.pullbackMetric Φ) j (t-s) ≤ a) (hx : x ∈ ballAt t)
    (hs : s ∈ Ioc 0 r) :
    gather (dev.pullbackMetric Φ) j t s x ≤ averageCost * (Λ*a) * s ^ (-3/2:ℝ) := by
  have ht := hr.time (Ioc_subset_Icc_self hs)
  exact sample_bound hs.1 (curv_cont W ht j) ((unweighted hΛ W ht j).trans
    (mul_le_mul_of_nonneg_left ha (by linarith))) hx

private theorem delay_product (hs : 0 < s) (A B C : ℝ) :
    s * (A * (B * (C * s ^ (-3/8:ℝ))) * s ^ (-3/2:ℝ)) =
      A * B * C * s ^ (-7/8:ℝ) := by
  have he : s * s ^ (-3/8:ℝ) * s ^ (-3/2:ℝ) = s ^ (-7/8:ℝ) := by
    calc
      _ = s ^ (1:ℝ) * s ^ (-3/8:ℝ) * s ^ (-3/2:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs,← Real.rpow_add hs];norm_num
  rw [← he]
  ring

theorem gather_integral (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hr : Reach R t r) {j : ℕ} (ha : Trial R (energy (dev.pullbackMetric Φ) j) a t)
    (ha' : 0 ≤ a) (hx : x ∈ ballAt t) :
    (∫ s in (0:ℝ)..r, s * gather (dev.pullbackMetric Φ) j t s x)
      ≤ averageCost * (Λ*a) * (-t)^(-1/8:ℝ) * (r ^ (1/8:ℝ) / (1/8)) := by
  have h := kernel_bound hr.radius
    (show ContinuousOn (fun s => s * gather (dev.pullbackMetric Φ) j t s x) (Icc 0 r)
      from continuousOn_id.mul (gather_fixed W hr j hx)) (by norm_num : (-1:ℝ) < -7/8)
    (c := averageCost * (Λ*a) * (-t)^(-1/8:ℝ)) (fun s hs => by
      have he := ha _ ⟨(hr.time (Ioo_subset_Icc_self hs)).1,sub_le_self _ hs.1.le⟩
      have hf := he.trans (mul_le_mul_of_nonneg_left (spread hr.tip hs.1) ha')
      refine (mul_le_mul_of_nonneg_left (gather_cap hΛ W hr hf hx ⟨hs.1,hs.2.le⟩) hs.1.le).trans_eq ?_
      rw [← mul_assoc Λ a]
      exact delay_product hs.1 _ _ _)
  rwa [show (-7/8:ℝ)+1 = 1/8 by norm_num] at h

end TruthMines.Results.VacuumCumulativeContinuation
