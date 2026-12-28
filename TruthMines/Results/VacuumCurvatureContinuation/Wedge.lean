module

public import TruthMines.Results.VacuumCurvatureContinuation.BackTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Open convex neighborhoods of the new cone -/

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

def wedge (T r : ℝ) := {q : V | -T < q 0 ∧ q 0 < 0 ∧
  ‖space q‖ < (1+r/8)*(-q 0)}

def dilation (r d : ℝ) := |d| = 1 + r/4

variable {T S r d : ℝ} {q : V}

theorem wedge_open (T r : ℝ) : IsOpen (wedge T r) := by
  have ht : Continuous (fun q : V => q 0) := (EuclideanSpace.proj 0).continuous
  exact (isOpen_lt continuous_const ht).inter ((isOpen_lt ht continuous_const).inter
    (isOpen_lt spatialMap.continuous.norm (continuous_const.mul ht.neg)))

theorem wedge_convex (T r : ℝ) : Convex ℝ (wedge T r) := by
  intro p hp q hq a b ha hb hab
  have he : (a • p + b • q) 0 = a*p 0 + b*q 0 := rfl
  have hlt {x y z w : ℝ} (h : x < y) (k : z < w) : a*x+b*z < a*y+b*w := by
    rcases ha.eq_or_lt with h0|h0
    · have h1 : b = 1 := by linarith
      simpa [← h0,h1] using k
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h h0)
      (mul_le_mul_of_nonneg_left k.le hb)
  refine ⟨?_,?_,?_⟩
  · rw [he]
    linarith [hlt hp.1 hq.1,congrArg (fun x => x*(-T)) hab]
  · rw [he]
    simpa using hlt hp.2.1 hq.2.1
  rw [← spatialMap_apply,map_add,map_smul,map_smul,he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg hb,spatialMap_apply,spatialMap_apply]
  exact (hlt hp.2.2 hq.2.2).trans_eq (by ring)

theorem wedge_mono (h : S ≤ T) (r : ℝ) : wedge S r ⊆ wedge T r :=
  fun _ hp => ⟨(neg_le_neg h).trans_lt hp.1,hp.2⟩

theorem cone_wedge (h : S < T) (hr : 0 < r) : cone S ⊆ wedge T r := by
  intro q hq
  exact ⟨(neg_lt_neg h).trans_le hq.1,hq.2.1,hq.2.2.trans_lt (lt_mul_of_one_lt_left
    (neg_pos.mpr hq.2.1) (by linarith))⟩

theorem base_wedge (hs : 0 < S) (h : S < T) (hr : 0 < r) :
    foot S (r*S/16) ⊆ wedge T r := by
  intro p hp
  refine ⟨by rw [hp.1]; exact neg_lt_neg h,by rw [hp.1]; exact neg_neg_of_pos hs,?_⟩
  rw [hp.1,neg_neg]
  exact hp.2.trans_lt (by linarith [mul_pos hr hs])

theorem dilated (hr' : 0 < r) (hr : r < 1) (hd : dilation r d) (hq : q ∈ wedge T r) :
    ‖d • space q‖ ≤ (1+r/2)*(-q 0) := by
  rw [norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hq.2.2.le (abs_nonneg d)).trans ?_
  rw [← mul_assoc,show |d| = 1+r/4 from hd]
  refine mul_le_mul_of_nonneg_right ?_ (neg_pos.mpr hq.2.1).le
  nlinarith

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
