module

public import TruthMines.Results.VacuumHarmonicContinuation.VerticalAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Distance weight vanishing on the larger conical face -/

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
def radiusSq (p : V) := ∑ i : J, p i.succ ^ 2

def depth (p : V) := -p 0 + 1/4 * (p 0)⁻¹ * radiusSq p

theorem coord_rate (g : Sym2Field4) (p : V) (d μ : Idx) :
    Rate g p d (fun q => q μ) (adapted g p d μ) := by
  refine ⟨(coordCLM4 μ).contDiff.contDiffAt,?_⟩
  simp [derivAlong,pderivE4_coord_self]

theorem radius_rate (g : Sym2Field4) (p : V) (d : Idx) :
    Rate g p d radiusSq (∑ i : J, 2*p i.succ*adapted g p d i.succ) := by
  refine (Rate.sum fun i : J => along_pow (coord_rate g p d i.succ) 2).congr ?_
  simp

def depthRate (p : V) (v : Direction) :=
  -v 0 + (1/4 * (-(p 0)⁻¹^2*v 0) * radiusSq p +
    1/4 * (p 0)⁻¹ * (∑ i : J, 2*p i.succ*v i.succ))

theorem depth_rate (g : Sym2Field4) (ht : p 0 < 0) (d : Idx) :
    Rate g p d depth (depthRate p (adapted g p d)) :=
  (coord_rate g p d 0).neg.add (((along_inv (coord_rate g p d 0) ht.ne).scale (1/4)).mul
    (radius_rate g p d))

theorem radius_eq (p : V) : radiusSq p = ‖space p‖^2 := vec_sq (space p)

theorem depth_eq (ht : p 0 < 0) :
    4*(-p 0)*depth p = 4*(-p 0)^2 - ‖space p‖^2 := by
  rw [depth,radius_eq]
  have he := ht.ne
  field_simp
  ring

theorem depth_upper (hp : p ∈ outer R) : depth p ≤ -p 0 := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*(-p 0) by linarith only [hp.2.1])
  linarith only [depth_eq hp.2.1,sq_nonneg ‖space p‖]

theorem depth_nonneg (hp : p ∈ outer R) : 0 ≤ depth p := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*(-p 0) by linarith only [hp.2.1])
  rw [depth_eq hp.2.1]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hp.2.2 2]

theorem depth_pos (ht : t < 0) (hx : x ∈ openBall t) : 0 < depth (point t x) := by
  have he := depth_eq (p := point t x) ht
  rw [point_space] at he
  have hn : ‖x‖ < 2*(-t) := by simpa using hx
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*(-point t x 0) by
    change 0 ≤ 4*(-t)
    linarith)
  rw [he]
  change 0 < 4*(-t)^2 - ‖x‖^2
  linarith only [pow_lt_pow_left₀ hn (norm_nonneg _) (by decide : 2 ≠ 0)]

theorem depth_rim (ht : t < 0) (om : Sphere) : depth (rim t om) = 0 := by
  have he := depth_eq (p := rim t om) ht
  rw [rim_norm ht] at he
  have hh : (rim t om) 0 = t := rfl
  rw [hh] at he
  apply mul_left_cancel₀ (show (4:ℝ)*(-t) ≠ 0 by linarith)
  linarith only [he]

theorem depth_inner (hp : p ∈ cone R) : 3/4*(-p 0) ≤ depth p := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*(-p 0) by linarith only [hp.2.1])
  linarith only [depth_eq hp.2.1,pow_le_pow_left₀ (norm_nonneg _) hp.2.2 2]

theorem depth_cont (R : ℝ) : ContinuousOn depth (outer R) :=
  fun _ hp => (depth_rate 0 hp.2.1 0).diff.continuousAt.continuousWithinAt

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
