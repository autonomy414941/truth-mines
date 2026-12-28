module

public import TruthMines.Results.VacuumHarmonicContinuation.MiddleAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The middle energy on each open ball and the zero boundary flux -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s r B T' A k C : ℝ}
  {x y : Vec3} {f : ℝ → ℝ}

def middleD (g : Sym2Field4) :=
  Ddiv g (attach (fun p => depth p^3) (spatialFlow g 3))

def middlePair (g : Sym2Field4) (p : V) := mag g 3 p * (depth p^3 * mag g 5 p)

def middleK (Λ C : ℝ) := midLoss C (energyK Λ) (trackK Λ) Λ

def middleL (Λ : ℝ) := 4*energyK Λ^2*trackK Λ

theorem middleK_nn (hc : 0 < C) : 0 ≤ middleK Λ C := by
  unfold middleK midLoss
  positivity

theorem middleL_nn (hl : 0 < Λ) : 0 ≤ middleL Λ := by
  have hk := zero_le_one.trans (track_big hl).1
  unfold middleL
  positivity

namespace Patch
variable (b : Patch g U R Λ)
include b

theorem middle_cancel (ht : t ∈ times R) : Cancels t (middleD g) :=
  cancel_weight (k := fun p => depth p^3) b ht
    (fun _ hx => SmoothAt.from_step (spatial_step b.geo (b.mem (point_outer ht hx)) 3 0))
    (fun p => spatial_zero g p 3) (fun _ hx =>
      (depth_rate g (point_outer ht hx).2.1 0).regular.pow 3)
    (fun om => by simp [depth_rim ht.2])

theorem cube_depth (hp : p ∈ outer R) (i : J) :
    |derivAlong g p i.succ (fun p => depth p^3)| ≤ 3*depth p^2*Λ := by
  have hu : Rate g p i.succ depth (derivAlong g p i.succ depth) :=
    ⟨(depth_rate g hp.2.1 i.succ).regular,rfl⟩
  rw [(along_pow hu 3).rate]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub]
  exact bound_mul (held (by positivity)) (b.depth_space hp i)

theorem middle_point (hp : p ∈ outer R)
    (h : Profile C A (depth p) (mag g 2 p) (mag g 3 p)) :
    depth p^3 * mag g 4 p^2 ≤
      Λ^3*(4*energyK Λ^2)*middleD g p + Λ^6*
        (middleK Λ C * (A^2 * mag g 3 p^2) + middleL Λ * middlePair g p) := by
  have hk := zero_le_one.trans (track_big b.pos).1
  have hm := b.mem hp
  have hd := h.depth
  have h₁ := middleK_nn (Λ := Λ) (zero_lt_one.trans_le h.big)
  have h₂ := middleL_nn b.pos
  have h₃ := h.next
  have h₄ := mag_nn g 5 p
  unfold middleD Ddiv middlePair
  apply density_remove b.pos (b.spacetime_vol hp) (by positivity) (by positivity)
  rw [← show divergenceW g (fun q => depth q^3) (spatialFlow g 3) p =
      divergence g (vector g (attach (fun q => depth q^3) (spatialFlow g 3))) p from rfl,
    spatial_product b.geo hm (spatial_step b.geo hm 3) (spatial_zero g p 3)
      ((depth_rate g hp.2.1 0).regular.pow 3)]
  exact h.middle b.pos hk (mag_nn _ _ _) (recover_time b.geo hm (b.lapse_pos hp)
    (b.upper hp) b.wave) (b.high_spatial hp) (sum_abs3 fun i =>
      bound_mul (b.cube_depth hp i) ((spatial_bound _ _ _ _).trans
        (mul_le_mul_of_nonneg_left (side_le _) h.next)))

end Patch

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
