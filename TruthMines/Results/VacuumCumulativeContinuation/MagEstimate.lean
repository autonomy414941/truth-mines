module

public import TruthMines.Results.VacuumCumulativeContinuation.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Scale and errors of the spatial flux -/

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

variable {g : Sym2Field4} {U : Set V} {p : V}

def magneticSize (g : Sym2Field4) (p : V) := magnitude (magneticPart g p)

theorem cap.magnitude_le {B : A3} {x : ℝ} (hb : cap B x) : magnitude B ≤ 3*x := by
  have hx := hb.nonneg
  have he : magnitude B ^ 2 ≤ (3*x)^2 := by
    rw [mag_squared]
    exact ((le_abs_self _).trans (hb.inn_le hb)).trans_eq (by ring)
  exact le_of_sq_le_sq he (by positivity)

theorem Region.magnetic_le (h : Region g U) (hp : p ∈ U) :
    magneticSize g p ≤ 3*curvNorm4 g 0 p :=
  (h.cap_X hp).right.magnitude_le

theorem Region.magFlux_le (h : Region g U) (hp : p ∈ U) (i : J) :
    |magFlux (magneticPart g p) (spatialShape g p) i| ≤
      6 * observerDeformationNorm4 g p * magneticSize g p ^ 3 := by
  have hk : cap (spatialShape g p) (observerDeformationNorm4 g p) :=
    fun _ _ => h.shape_le hp _ _
  have hb := cap_magnitude (magneticPart g p)
  unfold magFlux magneticSize
  rw [← mag_squared]
  exact (bound_mul (le_of_eq (abs_of_nonneg (sq_nonneg _))) (hb.comm_le hk i)).trans_eq (by ring)

theorem Region.magSlope_le (h : Region g U) (hp : p ∈ U) (a : Idx) :
    cap (magSlope g p a) (curvNorm4 g 1 p +
      4 * observerDeformationNorm4 g p * curvNorm4 g 0 p) :=
  fun i j => bound_sub ((h.cap_D hp a).right i j)
    ((h.cap_X hp).left.spin_le (h.push_le hp a) i j)

theorem Region.vary_le (h : Region g U) (hp : p ∈ U) (i : J) :
    let H := observerDeformationNorm4 g p
    let X := curvNorm4 g 0 p
    let D := curvNorm4 g 1 p
    let B := magneticSize g p
    |varyMag (magneticPart g p) (spatialShape g p) (magSlope g p i.succ)
        (shapeTilt (pushAt g p i.succ) (shape g p)) i| ≤
      114 * H * B^2 * (D + 4*H*X) + 6 * H^2 * B^3 := by
  intro H X D B
  have hk : cap (spatialShape g p) H := fun _ _ => h.shape_le hp _ _
  have hb : cap (magneticPart g p) B := cap_magnitude _
  have hz : cap (shapeTilt (pushAt g p i.succ) (shape g p)) (H*H) :=
    fun j k => bound_mul (h.push_le hp _ j) (h.shape_le hp 0 k.succ)
  have hy := h.magSlope_le hp i.succ
  have he : |mag2 (magneticPart g p)| ≤ B^2 := by
    rw [← mag_squared,abs_of_nonneg (sq_nonneg _)]
    exact le_rfl
  refine (bound_add
    (bound_mul (bound_mul (le_of_eq (by norm_num : |(2:ℝ)| = 2)) (hb.inn_le hy))
      (hb.comm_le hk i))
    (bound_mul he (bound_add (hy.comm_le hk i) (hb.comm_le hz i)))).trans_eq ?_
  unfold H X D
  ring

theorem Region.magError_le (h : Region g U) (hp : p ∈ U) :
    let H := observerDeformationNorm4 g p
    let X := curvNorm4 g 0 p
    let D := curvNorm4 g 1 p
    let B := magneticSize g p
    |magError g p| ≤ 342 * H * B^2 * D + 1476 * H^2 * B^2 * X := by
  intro H X D B
  unfold magError
  refine (bound_add (sum_abs3 fun i => bound_mul (h.push_le hp 0 i) (h.magFlux_le hp i))
    (sum_abs3 (h.vary_le hp))).trans ?_
  have hl := mul_le_mul_of_nonneg_left (h.magnetic_le hp)
    (mul_nonneg (sq_nonneg H) (sq_nonneg B))
  dsimp [H,X,D,B] at hl ⊢
  linarith only [hl]

end TruthMines.Results.VacuumCumulativeContinuation
