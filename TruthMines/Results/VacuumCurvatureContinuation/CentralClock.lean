module

public import TruthMines.Results.VacuumCurvatureContinuation.CoordinateChange
import Mathlib.Tactic.Linarith

/-! # A smooth monotone central clock with finite remaining time -/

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

def clock (g : Tensor) (E : Tetrad) (t : ℝ) := -remaining g E 0 t 0

@[simp] theorem clock_zero (g : Tensor) (E : Tetrad) : clock g E 0 = 0 := by
  simp [clock,remaining]

variable {g : Tensor} {E : Tetrad} {R Λ M r t : ℝ}

theorem clock_negative (c : Control g E R Λ M) (l : Facing g E R Λ)
    (ht : t ∈ Time.span R) : clock g E t < 0 :=
  neg_neg_of_pos (remaining_pos c l ht)

theorem clock_smooth (c : Control g E R Λ M) (ht : t ∈ Ioo (-R) 0) :
    ContDiffAt ℝ ∞ (clock g E) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0:Idx)).contDiff.contDiffAt.comp _
    ((remaining_smooth c).contDiffAt (isOpen_Ioo.mem_nhds ht))).neg

theorem clock_rate (c : Control g E R Λ M) (ht : t ∈ Ioo (-R) 0) :
    HasDerivAt (clock g E) (tangent g E t 0) t := by
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0:Idx)).hasFDerivAt.comp_hasDerivAt t
    (remaining_rate c ht ht.2.le le_rfl)
  rw [map_neg] at hd
  have he := hd.neg
  rw [neg_neg] at he
  exact he

theorem clock_deriv_pos (c : Control g E R Λ M) (l : Facing g E R Λ) (ht : t ∈ Ioo (-R) 0) :
    0 < tangent g E t 0 :=
  (inv_pos.mpr (clock_positive c.data.positive)).trans_le (tangent_min c.data l ⟨ht.1.le,ht.2.le⟩)

theorem clock_closed (c : Control g E R Λ M) (hr : 0 < r) (hh : r ≤ R) :
    ContinuousOn (clock g E) (Icc (-r) 0) := by
  have he := neg_neg_of_pos hr
  have hi : IntegrableOn (tangent g E) (Set.uIcc (-r) 0) volume := by
    rw [← intervalIntegrable_iff']
    exact tangent_int c (neg_le_neg hh) he.le le_rfl
  have hc := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [Set.uIcc_of_le he.le] at hc
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0:Idx)).continuous.comp_continuousOn hc).neg

theorem clock_change (c : Control g E R Λ M) (l : Facing g E R Λ) :
    Change (Ioo (-R) 0) (clock g E) := by
  refine ⟨isOpen_Ioo,?_,fun _ ht => clock_smooth c ht,?_⟩
  · apply StrictMonoOn.injOn
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun _ ht =>
      (clock_smooth c ht).continuousAt.continuousWithinAt)
    intro s hs
    rw [(clock_rate c (interior_subset hs)).deriv]
    exact clock_deriv_pos c l (interior_subset hs)
  intro s hs x y he
  have hp := clock_deriv_pos c l hs
  rw [(clock_rate c hs).hasFDerivAt.fderiv] at he
  exact mul_right_cancel₀ hp.ne' (show x * tangent g E s 0 = y * tangent g E s 0 from he)

theorem clock_range (a : Small R Λ M r) (c : Control g E R Λ M) {s : ℝ}
    (hs : s ∈ Ioo (clock g E (-r)) 0) :
    ∃ t ∈ Ioo (-r) 0, clock g E t = s := by
  have hr := neg_neg_of_pos a.pos
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hr.le (clock_closed c a.pos a.lt.le)
    (show s ∈ Icc (clock g E (-r)) (clock g E 0) by rw [clock_zero]; exact ⟨hs.1.le,hs.2.le⟩)
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,he⟩
  · rintro rfl
    exact hs.1.ne he
  rintro rfl
  rw [clock_zero] at he
  exact hs.2.ne' he

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
