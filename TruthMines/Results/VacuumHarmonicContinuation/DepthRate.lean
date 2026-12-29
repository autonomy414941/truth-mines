module

public import TruthMines.Results.VacuumHarmonicContinuation.Depth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Pointwise escape margin for the distance weight -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s : ℝ} {x y : Vec3}
def radialDot (p : V) (v : Direction) := ∑ i : J, 2*p i.succ * v i.succ

def depthTime (p : V) := -1 - 1/4 * (p 0)⁻¹^2 * radiusSq p

theorem depth_repr (p : V) (v : Direction) :
    depthRate p v = v 0 * depthTime p + 1/4 * (p 0)⁻¹ * radialDot p v := by
  unfold depthRate depthTime radialDot
  ring

theorem depth_slope (h : Region g U) (hp : p ∈ U) (ht : p 0 < 0) (v : Direction) :
    slope v depth p = depthRate p v := by
  have he (i : Idx) : (∑ j, frameVec g p v j * adapted g p j i) = v i :=
    (h.recover hp v i).symm
  have hr : (∑ i, frameVec g p v i * radialDot p (adapted g p i)) = radialDot p v := by
    unfold radialDot
    simp_rw [Finset.mul_sum,mul_left_comm (frameVec g p v _)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,he]
  rw [slope_frame h hp]
  simp_rw [fun i => (depth_rate g ht i).rate,depth_repr,mul_add,Finset.sum_add_distrib,
    ← mul_assoc (frameVec g p v _) (adapted g p _ 0),
    mul_left_comm (frameVec g p v _) (1/4*(p 0)⁻¹)]
  rw [← Finset.sum_mul,← Finset.mul_sum,he,hr]

theorem radial_bound (p : V) (v : Direction) :
    |radialDot p v| ≤ 2*‖space p‖*‖velocity v‖ := by
  have he : |∑ i : J, space p i * velocity v i| ≤ ‖space p‖*‖velocity v‖ := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,← vec_sq,← vec_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  unfold radialDot
  simp only [mul_assoc,← Finset.mul_sum]
  exact bound_mul (by norm_num) he

theorem depth_inward (ht : p 0 < 0) {v : Direction} (hv : ‖velocity v‖ ≤ v 0) :
    depthRate p v ≤ -(3/4)*v 0 := by
  have hn := (norm_nonneg _).trans hv
  have hr := (radial_bound p v).trans (mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 2*‖space p‖ by positivity))
  have he : 4*p 0^2 * depthRate p v =
      -(4*p 0^2 + ‖space p‖^2)*v 0 + p 0 * radialDot p v := by
    rw [depth_repr,depthTime,radius_eq]
    have hh := ht.ne
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (show 0 < 4*p 0^2 by
    have := ht.ne
    positivity)
  rw [he]
  linarith only [mul_le_mul_of_nonpos_left (abs_le.mp hr).1 ht.le,
    mul_nonneg (sq_nonneg (p 0 + ‖space p‖)) hn]

theorem Patch.depth_escape (a : Patch g U R Λ) (hp : p ∈ outer R)
    {v : Direction} (hv : causal (g p) v) : slope v depth p ≤ -(3/4)*v 0 := by
  rw [depth_slope a.geo (a.mem hp) hp.2.1]
  exact depth_inward hp.2.1 (a.margin.fast _ hp v hv)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
