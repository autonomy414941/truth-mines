module
public import TruthMines.Results.MyersPerryRigidity.ProductAction
public import TruthMines.Results.MyersPerryRigidity.NullTransverse
public import TruthMines.Results.MyersPerryRigidity.HorizonConstraint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The normalized product flow before any isometry of the spacetime has been proved. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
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
namespace Surface.Seed
variable {m : Sym2Field5} {G : Set E} {V : VecField5} {U : Set Vec5} (d : Seed m U V)
  (T : Tube.Affine m G (transverse m V))

theorem field (d : Seed m U V) : Cylinder.Field V :=
  ⟨d.smooth.mono d.contains,fun _ hx => d.stat _ (d.contains hx),d.tangent⟩

def product (d : Seed m U V) : NormalFlow m (T.extend V) where
  toSignedTube := T.toSignedTube
  N := transverse m V
  smooth_N := d.transverse_smooth
  initial p hp := by
    have he := T.travels p hp 0 ⟨neg_lt_zero.mpr T.pos,T.pos⟩
    rwa [T.zero p hp,T.initial hp] at he
  null _ hp := d.transverse_null hp
  pairing p hp := by rw [T.agrees d.field hp]; exact d.cross_pair hp
  time_pos p hp := by rw [T.agrees d.field hp]; exact d.pos p hp
  tangent p hp := by rw [T.agrees d.field hp]; exact d.tangent p hp
  normal _ hp u hu := by rw [T.agrees d.field hp]; exact (d.tangent_iff hp u).mp hu
  flow := T.action V
  smooth_flow := (T.solves d.field).joint
  flow_zero := (T.solves d.field).initial
  flow_add t u _ hx := (T.solves d.field).add t u hx
  generates := (T.solves d.field).ode
  commutes t u _ hx := T.commutes d.field t u hx
  preserves_horizon t x hx := by
    rw [T.action_face d.field hx]
    exact d.field.horizon_mem t hx
  product t _ hs _ hx := T.product d.field t hs hx

include d

theorem product_normal {x : Vec5} (hx : x ∈ horizon) :
    (∃ b : ℝ, 0 < b ∧ T.extend V x = b • MyersPerryRigidity.normal m x) ∧
      covDerivVec5 m (T.extend V) (T.extend V) x = T.extend V x := by
  have hd := ((T.extend_smooth d.field).contDiffAt
    (T.open_region.mem_nhds (T.contains hx))).differentiableAt (by simp)
  constructor
  · rw [T.agrees d.field hx]
    exact d.normal _ hx
  · rw [covDerivVec5,← LC.along _ hd,T.agrees d.field hx,
      LC.congr _ hx hd (d.at_face hx) (T.agrees d.field) (d.tangent x hx),d.gravity x hx]

end Surface.Seed

end TruthMines.Results.MyersPerryRigidity
