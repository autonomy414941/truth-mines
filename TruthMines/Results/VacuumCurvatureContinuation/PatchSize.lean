module

public import TruthMines.Results.VacuumCurvatureContinuation.ColumnsRate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The patch enters any prescribed late subcone -/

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
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

def positionCost (Λ M : ℝ) := (1 + 2*M*(6*M))*(2*Λ^2)

theorem cone_wall {p : V} {R : ℝ} (hp : p ∈ interior (cone R)) :
    ‖space p‖ < -p 0 := by
  let line := fun t : ℝ => p + center t
  have hc : Continuous line := continuous_const.add center.continuous
  have ho : line 0 ∈ interior (cone R) := by simpa [line] using hp
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), line t ∈ cone R :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (mem_interior_iff_mem_nhds.mp ho)
  obtain ⟨t,ht,he⟩ := (h1.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
  have h := ht.2.2
  unfold line at h
  rw [← spatialMap_apply,map_add,spatialMap_apply,spatialMap_apply,center_eq,space_event,
    add_zero,show (p + event t 0) 0 = p 0 + t from rfl] at h
  linarith

namespace Setup
variable {g : Tensor} {E : Tetrad} {R Λ M r d T A : ℝ} {q : V} (c : Setup g E R Λ M r)

include c in
theorem pos_cost : 0 < positionCost Λ M := by
  have hm := c.ctrl.positive
  have hl := c.ctrl.data.positive
  unfold positionCost
  positivity

theorem patch_size (hd : dilation r d) (hq : q ∈ wedge (extent g E r) r) :
    ‖c.patch d q‖ ≤ positionCost Λ M*(-q 0) := by
  obtain ⟨hs,_,f,hf⟩ := c.seeds hd hq
  have ht := c.back_mem (stamp hq)
  have hm := c.ctrl.positive
  have he := (hf.drift_pos c.ctrl (right_mem_Icc.mpr zero_le_one)).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [c.seed_origin] at he
  have hh : ‖center (c.grounds q)‖ = -c.grounds q := by
    change ‖c.back (q 0) • timeUnit‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_neg ht.2,show ‖timeUnit‖ = 1 from d_len 0,mul_one]
    rfl
  rw [patch,Function.comp_apply,Family.radial_eq hf.ok]
  refine (norm_le_norm_sub_add _ (center (c.grounds q))).trans ?_
  rw [hh]
  have hc : -c.grounds q ≤ (2*Λ^2)*(-q 0) := c.elapsed (stamp hq)
  change ‖f.pos (1,c.seed d q) - center (c.grounds q)‖ + _ ≤ _
  unfold positionCost
  linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*M*(6*M) by positivity)]

theorem patch_deep (hd : dilation r d) (ht : T ≤ extent g E r)
    (ha : positionCost Λ M * T < A) (hq : q ∈ wedge T r) :
    c.patch d q ∈ deeper A 0 := by
  have hh := wedge_mono ht _ hq
  have he := c.patch_at hd hh
  have hw := (time_le _).trans (c.patch_size hd hh)
  refine ⟨?_,(interior_subset he).2.1,cone_wall he⟩
  have hl := mul_lt_mul_of_pos_left (show -q 0 < T by linarith [hq.1]) c.pos_cost
  linarith [(abs_le.mp hw).1]

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
