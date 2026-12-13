module

public import TruthMines.EvenSlicing.Approximation

/-!
# Integration on a fiber makes a Lipschitz projected test
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.OrthogonalHaar
open scoped InnerProductSpace

variable {d : ℕ}

def proj (V : Submodule ℝ (Space d)) (g : Orth d) (x : Disk d) : Disk d :=
  ⟨project V g x.val, mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact (project_bound _ _ _).trans (disk_bound x))⟩

@[fun_prop] lemma proj_cont {X : Type*} [TopologicalSpace X] {g : X → Orth d}
    {x : X → Disk d} (V : Submodule ℝ (Space d)) (hg : Continuous g) (hx : Continuous x) :
    Continuous (fun t => proj V (g t) (x t)) :=
  (Vᗮ.starProjection.continuous.comp (back_cont hg (continuous_subtype_val.comp hx))).subtype_mk _

/-- All projected tests use an ambient copy of the ball. -/
def plane (V : Submodule ℝ (Space d)) (f : Test d) (g : Orth d) (x : Disk d) : ℝ :=
  ∫ z : V in closedBall 0 5, f (turn g ((z:Space d)+x.val))

@[fun_prop] lemma plane_cont {X : Type*} [TopologicalSpace X] {g : X → Orth d}
    {x : X → Disk d} (V : Submodule ℝ (Space d)) (f : Test d)
    (hg : Continuous g) (hx : Continuous x) :
    Continuous (fun t => plane V f (g t) (x t)) := by
  have he : Continuous (Function.uncurry (plane V f)) := by
    apply continuous_parametric_integral_of_continuous _ (isCompact_closedBall _ _)
    unfold Function.uncurry
    fun_prop
  have u := he.comp (hg.prodMk hx)
  exact u

lemma plane_eq (V : Submodule ℝ (Space d)) {f : Test d} (hf : vanishes f 4)
    (g : Orth d) (x : Disk d) :
    plane V f g (proj V g x) = ∫ z : V, f (x.val + turn g (z:Space d)) := by
  have ht := translate_plane V (back g x.val) (fun u => f (turn g u))
  simp only [map_add, turn_back, add_comm _ x.val] at ht
  rw [ht]
  simp only [← map_add]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  simp only [mem_closedBall, dist_zero_right, not_le] at hz
  apply hf
  rw [(turn _).norm_map]
  have h := norm_sub_le ((z:Space d) + (proj V g x).val) (proj V g x).val
  rw [add_sub_cancel_right] at h
  change ‖z‖ ≤ _ at h
  linarith [disk_bound (proj V g x)]

lemma plane_average (V : Submodule ℝ (Space d)) {f : Test d} (hf : vanishes f 4)
    (x : Disk d) :
    (∫ g, plane V f g (proj V g x) ∂orthHaar d) = fiber V f x.val := by
  simp_rw [plane_eq _ hf]
  exact (fiber_double _ hf _).symm

namespace Slice

variable {j : ℕ} [NeZero d] (A : Slice d j) (E : Envelope d (2*j))

def comparisonConstant := 5 * localCost

lemma comparisonConstant_pos : 0 < comparisonConstant := mul_pos (by norm_num) localCost_pos

theorem plane_lip (N : ℕ) (g : Orth d) (x y : Disk d) :
    |plane A.V (A.synthesis E N) g x - plane A.V (A.synthesis E N) g y| ≤
      comparisonConstant^(2*j+1) * dist x y := by
  let f (b : Disk d) (z : A.V) := A.synthesis E N (turn g ((z:Space d)+b.val))
  have hi (b : Disk d) : IntegrableOn (f b) (closedBall 0 5) volume :=
    (show Continuous (f b) by unfold f; fun_prop).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have he := unitVolume_pos A.V
  rw [plane, plane, ← integral_sub (hi x) (hi y), ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (isCompact_closedBall _ _).measure_lt_top
    (C := localCost^(2*j+1) * dist x y / unitVolume A.V) ?_).trans ?_
  · intro z _
    rw [Real.norm_eq_abs, le_div_iff₀ he, mul_comm]
    unfold f
    refine (A.synthesis_lip E N _ _).trans_eq ?_
    rw [(turn _).dist_map, dist_add_left, Subtype.dist_eq]
  rw [Measure.addHaar_real_closedBall _ _ (by norm_num), A.hv, ← unitVolume,
    mul_left_comm, div_mul_cancel₀ _ he.ne', comparisonConstant, mul_pow]
  have hp := localCost_pos
  rw [← mul_assoc]
  gcongr <;> norm_num

end Slice

end TruthMines.EvenSlicing
