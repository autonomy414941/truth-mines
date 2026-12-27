module

public import TruthMines.Results.VacuumCurvatureContinuation.Wall
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith

/-! # Velocity of the central time line in the parallel coframe -/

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

def center : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight timeUnit
def tangent (g : Tensor) (E : Tetrad) (t : ℝ) : V :=
  if t < 0 then localize g E (center t) timeUnit else timeUnit

def remaining (g : Tensor) (E : Tetrad) (b t : ℝ) := ∫ s in t..b, tangent g E s

variable {g : Tensor} {E : Tetrad} {R Λ M t b : ℝ}

theorem center_eq (t : ℝ) : center t = event t 0 := by
  rw [event_sum,map_zero,add_zero]
  rfl

theorem center_mem (ht : t ∈ Time.span R) : center t ∈ cone R := by
  rw [center_eq]
  exact ⟨ht.1,ht.2,by simpa using (neg_pos.mpr ht.2).le⟩

theorem tangent_smooth (h : Data g E R Λ) (ht : t ∈ Time.span R) :
    ContDiffAt ℝ ∞ (tangent g E) t := by
  have hh := (co_smooth h (center_mem ht)).comp t center.contDiff.contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun s => localize g E (center s) timeUnit) t :=
    vec.contDiff.contDiffAt.comp _ (hh.clm_apply contDiffAt_const)
  apply hv.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds ht.2] with s hs
  simp [tangent,hs]

theorem tangent_bound (c : Control g E R Λ M) (ht : t ∈ Icc (-R) 0) :
    ‖tangent g E t‖ ≤ 2*M := by
  have he : ‖timeUnit‖ = 1 := d_len 0
  rw [tangent]
  split_ifs with hh
  · exact (vec_le _).trans (mul_le_mul_of_nonneg_left
      ((op_le (c.dual _ (center_mem ⟨ht.1,hh⟩)) he.le).trans_eq (mul_one _)) (by norm_num))
  linarith [c.one]

theorem tangent_min (h : Data g E R Λ) (b : Facing g E R Λ) (ht : t ∈ Icc (-R) 0) :
    (2*Λ^2)⁻¹ ≤ tangent g E t 0 := by
  rw [tangent]
  split_ifs with hh
  · exact (b.vertical h (center_mem ⟨ht.1,hh⟩) (by simp [center_eq])).2
  have he : timeUnit 0 = 1 := (d_at 0 0).trans (ite_eq_left rfl)
  rw [he]
  exact inv_le_one_of_one_le₀ (by nlinarith [h.larg])

theorem tangent_int (c : Control g E R Λ M) (ht : -R ≤ t) (htb : t ≤ b) (hb : b ≤ 0) :
    IntervalIntegrable (tangent g E) volume t b := by
  have hs : Ioo t b ⊆ Time.span R := fun _ h => ⟨ht.trans h.1.le,h.2.trans_le hb⟩
  have hc : ContinuousOn (tangent g E) (Ioo t b) :=
    fun _ h => (tangent_smooth c.data (hs h)).continuousAt.continuousWithinAt
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le htb]
  exact IntegrableOn.of_bound (measure_Ioo_lt_top)
    (hc.aestronglyMeasurable measurableSet_Ioo) (2*M)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ h =>
      tangent_bound c ⟨(hs h).1,(hs h).2.le⟩)

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
