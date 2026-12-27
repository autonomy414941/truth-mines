module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.RouthianSegment
import Mathlib.Tactic

/-! # Spatial Jacobi fields of actual maps in the orbit plane

No Jacobi equation is imposed on an independent comparison field: all four
entries of the slice are computed from the original maps. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian

def spatialSlice (u Y : ℝ×ℝ→ℝ) (x : ℝ) : Slice :=
  ⟨fun s => dyConformal u (s,x),fun s => dyConformal Y (s,x),
   fun s => dxConformal (dyConformal u) (s,x),fun s => dxConformal (dyConformal Y) (s,x)⟩

theorem spatialSlice_regular {O : Set (ℝ×ℝ)} (ho : IsOpen O) {u Y : ℝ×ℝ→ℝ}
    (hu : ContDiffOn ℝ 3 u O) (hY : ContDiffOn ℝ 3 Y O)
    (eu : ∀ b∈O, dxConformal (dxConformal u) b = -Real.exp (-2*u b)*(dxConformal Y b)^2)
    (eY : ∀ b∈O, dxConformal (dxConformal Y) b = 2*(dxConformal u b*dxConformal Y b))
    {s x : ℝ} (i : (s,x)∈O) :
    (spatialSlice u Y x).Regular (fun t => u (t,x))
      (deriv (fun t => u (t,x))) (deriv (fun t => Y (t,x))) s := by
  let b:=(s,x)
  have U : ContDiffAt ℝ 3 u b := hu.contDiffAt (ho.mem_nhds i)
  have W : ContDiffAt ℝ 3 Y b := hY.contDiffAt (ho.mem_nhds i)
  have first {g : ℝ×ℝ→ℝ} (h : ContDiffAt ℝ 3 g b) : ContDiffAt ℝ 2 (dyConformal g) b :=
    directional_contDiffAt (n:=2) (directions 1) h
  have next {g : ℝ×ℝ→ℝ} (h : ContDiffAt ℝ 3 g b) : ContDiffAt ℝ 1 (dxConformal (dyConformal g)) b :=
    directional_contDiffAt (n:=1) (directions 0) (first h)
  have du:=slice_time (U.differentiableAt (by norm_num))
  have dY:=slice_time (W.differentiableAt (by norm_num))
  obtain ⟨left,right⟩:=geodesic_spatial_jacobi ho hu hY eu eY i
  refine ⟨slice_time ((first U).differentiableAt (by norm_num)),
    slice_time ((first W).differentiableAt (by norm_num)),?_,?_⟩
  · apply (slice_time ((next U).differentiableAt (by norm_num))).congr_deriv
    simpa only [spatialSlice,wt,du.deriv,dY.deriv] using left
  · apply (slice_time ((next W).differentiableAt (by norm_num))).congr_deriv
    simpa only [spatialSlice,du.deriv,dY.deriv] using right

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
