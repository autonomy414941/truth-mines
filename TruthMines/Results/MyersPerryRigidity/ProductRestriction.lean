module
public import TruthMines.Results.MyersPerryRigidity.SignedCoordinates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Restrict the normalized product action to a smaller invariant tube. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
open Optics
namespace SignedTube

variable (T : SignedTube) {a : ℝ}

theorem sub_interval (ha : a ≤ T.width) : Ioo (-a) a ⊆ Ioo (-T.width) T.width :=
  Ioo_subset_Ioo (neg_le_neg ha) ha

def cut (hp : 0 < a) (ha : a ≤ T.width) : SignedTube where
  width := a
  pos := hp
  region := T.part a
  open_region := T.open_part a
  chart := T.chart
  inverse := T.inverse
  smooth_chart := T.smooth_chart.mono (fun _ hx => ⟨T.sub_interval ha hx.1,hx.2⟩)
  smooth_inverse := T.smooth_inverse.mono (fun _ hx => hx.1)
  coordinates := by
    rintro ⟨s,p⟩ ⟨hs,hy⟩
    have hs' := T.sub_interval ha hs
    exact ⟨T.coordinates ⟨hs',hy⟩,by rw [T.read hs' hy]; exact abs_lt.mpr hs⟩
  inverse_mem := fun x hx => ⟨abs_lt.mp hx.2,T.base hx.1⟩
  left := fun _ hx => T.left ⟨T.sub_interval ha hx.1,hx.2⟩
  right := fun _ hx => T.right hx.1
  zero := T.zero
  exterior := fun s hs => T.exterior s (T.sub_interval ha hs)
  time_chart := fun t s hs => T.time_chart t s (T.sub_interval ha hs)

end SignedTube

namespace NormalFlow

variable {m : Sym2Field5} {Z : VecField5} (T : NormalFlow m Z) {a : ℝ}

def cut (hp : 0 < a) (ha : a ≤ T.width) : NormalFlow m Z where
  toSignedTube := T.toSignedTube.cut hp ha
  N := T.N
  smooth_N := T.smooth_N
  initial := T.initial
  null := T.null
  pairing := T.pairing
  time_pos := T.time_pos
  tangent := T.tangent
  normal := T.normal
  flow := T.flow
  smooth_flow := T.smooth_flow.mono (fun _ hx => ⟨hx.1,hx.2.1⟩)
  flow_zero := fun _ hx => T.flow_zero _ hx.1
  flow_add := fun s t _ hx => T.flow_add s t _ hx.1
  generates := fun _ hx => T.generates _ hx.1
  commutes := fun t u _ hx => T.commutes t u _ hx.1
  preserves_horizon := T.preserves_horizon
  product := fun t s hs => T.product t s (T.sub_interval ha hs)

theorem stays (t : ℝ) : MapsTo (T.flow t) T.region T.region := by
  intro x hx
  rw [← T.recover_point hx,T.product t _ (T.valid hx) _ (T.base hx)]
  exact T.coordinates ⟨T.valid hx,T.preserves_horizon t (T.base hx)⟩

theorem param_flow (t : ℝ) {x : Vec5} (hx : x ∈ T.region) :
    T.param (T.flow t x) = T.param x := by
  have he := T.product t _ (T.valid hx) _ (T.base hx)
  rw [T.recover_point hx] at he
  rw [he,T.read (T.valid hx) (T.preserves_horizon t (T.base hx))]

theorem nonnegative (t : ℝ) {x : Vec5} (hx : x ∈ T.region) (hr : 1 ≤ radius x) :
    1 ≤ radius (T.flow t x) := by
  rcases hr.eq_or_lt with h|h
  · exact (show radius (T.flow t x) = 1 from T.preserves_horizon t h.symm).ge
  · refine ((T.side (T.stays t hx)).mpr ?_).le
    rw [T.param_flow t hx]
    exact (T.side hx).mp h

end NormalFlow

end TruthMines.Results.MyersPerryRigidity
