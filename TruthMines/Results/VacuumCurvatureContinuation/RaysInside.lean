module

public import TruthMines.Results.VacuumCurvatureContinuation.Truncated
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # Recovering the entire cone without an endpoint of the flow -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Radial

def aim (x : Space) (m : V) := (m 0)⁻¹ • (x-space m)

theorem aim_continuous (x : Space) {m : V} (hm : m 0 ≠ 0) :
    ContinuousAt (aim x) m :=
  ((EuclideanSpace.proj 0).continuous.continuousAt.inv₀ hm).smul
    (continuousAt_const.sub spatialMap.continuous.continuousAt)

theorem aim_track (x : Space) {m : V} (hm : m 0 ≠ 0) :
    track (aim x m) m = x := by
  rw [track_eq,aim,smul_inv_smul₀ hm,add_sub_cancel]

variable {g : Tensor} {E : Tetrad} {R Λ M r t : ℝ} {x : Space}

theorem terminal_limit (c : Control g E R Λ M) (ht : t ∈ Time.span R) :
    Tendsto (fun b => remaining g E b t) (𝓝[<] (0:ℝ)) (𝓝 (remaining g E 0 t)) := by
  have he := intervalIntegral.continuousOn_primitive_interval'
    (tangent_int c ht.1 ht.2.le le_rfl) left_mem_uIcc
  exact (he 0 right_mem_uIcc).tendsto.mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT ht.2)
      (Ioo_subset_Icc_self.trans Icc_subset_uIcc)))

theorem retarget (c : Control g E R Λ M) (h : Facing g E R Λ)
    (ht : t ∈ Time.span R) (hr : 0 < r)
    (hx : ‖x - space (remaining g E 0 t)‖ ≤ (1+r/2) * remaining g E 0 t 0) :
    ∃ b ∈ Ioo t 0, ∃ v : Space, ‖v‖ ≤ 1+r ∧ launch g E b v t = event t x := by
  have hp := remaining_pos c h ht
  have he : ‖aim x (remaining g E 0 t)‖ < 1+r := by
    rw [aim,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_lt_iff₀ hp]
    nlinarith
  have hy := (aim_continuous x hp.ne').tendsto.comp (terminal_limit c ht)
  obtain ⟨b,hb,hq⟩ := ((show ∀ᶠ b in 𝓝[<] (0:ℝ), b ∈ Ioo t 0 from Ioo_mem_nhdsLT ht.2).and
    (hy.norm.eventually (gt_mem_nhds he))).exists
  have hk : 0 < remaining g E b t 0 :=
    lt_of_lt_of_le (mul_pos (inv_pos.mpr (clock_positive c.data.positive)) (sub_pos.mpr hb.1))
      (remaining_time c h ht.1 hb.1.le hb.2.le)
  exact ⟨b,hb,aim x (remaining g E b t),hq.le,by rw [launch_eq,aim_track x hk.ne']⟩

theorem inside (a : Small R Λ M r) (c : Control g E R Λ M) (l : Facing g E R Λ)
    (ht : t ∈ Time.span r)
    (hx : ‖x - space (remaining g E 0 t)‖ ≤ (1+r/2) * remaining g E 0 t 0) :
    ‖shot (event t x)‖ ≤ 6*M*(-t) ∧ short M (event t x) ∧
      ∃ f : Family g E, Safe f R (event t x) := by
  obtain ⟨b,hb,v,hv,he⟩ := retarget c l (Time.restrict a.lt.le ht) a.pos hx
  rw [← he]
  exact ⟨launch_le c (Time.restrict a.lt.le ht).1 hb.1.le hb.2.le (a.le_two hv),
    a.shoots c (a.bound c ht.1 hb.1.le hb.2 hv),
    truncated a c l ht.1 hb.1.le hb.2 hv⟩

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
