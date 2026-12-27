module

public import TruthMines.Results.VacuumPastContinuation.RayMap
public import TruthMines.Results.VacuumCurvatureContinuation.AtlasChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Centering the normal labels in spacetime -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open Travel
namespace Tube

def join : (ℝ × Space) →L[ℝ] V := LinearMap.toContinuousLinearMap {
  toFun := fun p => event p.1 p.2
  map_add' := fun p q => vec_ext (by simp) fun i => by simp
  map_smul' := fun c p => vec_ext (by simp) fun i => by simp }

@[simp] theorem join_apply (s : ℝ) (x : Space) : join (s,x) = event s x := rfl

def localMap := (-timeProj).prod spatialMap

theorem localMap_apply (q : V) : localMap q = (-q 0,space q) := rfl

def label (z : Space) (q : V) := (-q 0,space q-z)

theorem label_eq (z : Space) : label z = fun q => localMap q - (0,z) := by
  ext q <;> simp [label,localMap_apply]

theorem label_d (z : Space) (q : V) : HasFDerivAt (label z) localMap q := by
  rw [label_eq]
  exact (localMap.hasFDerivAt.sub_const _)

theorem label_smooth (z : Space) : ContDiff ℝ ∞ (label z) := by
  rw [label_eq]
  exact localMap.contDiff.sub contDiff_const

variable {O : Optics} (S : Stage O)

def tube (z : Space) := {q : V | q 0 < 0 ∧ ‖space q-z‖ < S.span}

theorem opens (z : Space) : IsOpen (tube S z) :=
  (isOpen_lt timeProj.continuous continuous_const).inter
    (isOpen_lt (spatialMap.continuous.sub continuous_const).norm continuous_const)

theorem segment (z : Space) : Convex ℝ (tube S z) := by
  have he : tube S z = timeProj ⁻¹' Iio 0 ∩ spatialMap ⁻¹' Metric.ball z S.span := by
    ext q
    simp only [mem_inter_iff,mem_preimage,mem_Iio,Metric.mem_ball,dist_eq_norm]
    rfl
  rw [he]
  exact ((convex_Iio (0:ℝ)).linear_preimage timeProj.toLinearMap).inter
    ((convex_ball z _).linear_preimage spatialMap.toLinearMap)

theorem axis (z : Space) : event (-1) z ∈ tube S z := by
  exact ⟨by simp,by simpa only [space_event,sub_self,norm_zero] using S.span_pos⟩

end Tube

end TruthMines.Results.VacuumPastContinuation
