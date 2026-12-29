module
public import TruthMines.Results.MyersPerryRigidity.SurfaceGravity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalized horizon data with a smooth stationary extension to an open set. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
open Congruence
open LC
namespace Surface
/-- Identities imposed on the horizon only. The ambient field need not be Killing. -/
structure Seed (m : Sym2Field5) (U : Set Vec5) (V : VecField5) : Prop where
  patch : Patch m U
  contains : horizon ⊆ U
  smooth : ContDiffOn ℝ ∞ V U
  stat : stationaryOn V U
  pos : ∀ x ∈ horizon, 0 < V x 0
  normal : ∀ x ∈ horizon, ∃ b : ℝ, 0 < b ∧ V x = b • MyersPerryRigidity.normal m x
  tangent : ∀ x ∈ horizon, fderiv ℝ radius x (V x) = 0
  gravity : ∀ x ∈ horizon, nabla m V x (V x) = V x
  geodesic : ∀ x ∈ horizon, ∀ u v, fderiv ℝ radius x u = 0 → fderiv ℝ radius x v = 0 →
    bilinForm5 (m x) (nabla m V x u) v = 0

variable {g : MetricField} {G : Set E}

theorem normalized (h : StationaryVacuum g G) (hi : Comparison.horizonInput (g ∘ coords)) :
    Seed (g ∘ coords) (region G) (generator (g ∘ coords)) := by
  refine ⟨region_patch h,covers h,smooth_generator h hi,generator_stationary h hi,?_,
    fun _ hx => ⟨_,factor_pos h hi hx,rfl⟩,(field h hi).tangent,fun _ hx => unit h hi hx,?_⟩
  · intro y hy
    rw [generator,PiLp.smul_apply,smul_eq_mul]
    exact mul_pos (factor_pos h hi hy) (hi _ hy).1
  intro y hy u v hu hv
  have hd := ((smooth_normal h).contDiffAt
    ((region_patch h).ho.mem_nhds (covers h hy))).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ (factor (g ∘ coords)) y :=
    ((data h hi).smooth.contDiffAt (Ref.open_ref.mem_nhds (Cylinder.sphere_mem hy))).differentiableAt
      (by simp)
  have hr : bilinForm5 ((g ∘ coords) y) (normal (g ∘ coords) y) v = 0 :=
    (recover (region_patch h) (covers h hy) radius v).trans hv
  unfold generator
  rw [LC.scale _ ha hd,bilinForm5_add_left,bilinForm5_smul_left,bilinForm5_smul_left,hr,
    normal_pair h hi hy hu hv,mul_zero,mul_zero,add_zero]

end Surface

end TruthMines.Results.MyersPerryRigidity
