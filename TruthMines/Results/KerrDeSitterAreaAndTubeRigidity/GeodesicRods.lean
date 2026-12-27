module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.RodEndpoints
import Mathlib.Tactic

/-! # Ordinary geodesic maps on the two coordinate strips

All Jacobi data, including the spatial derivative of the initial velocity,
are evaluated from the two scalar functions. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian

abbrev strip (a b : ℝ) := Ioo (-1:ℝ) 2 ×ˢ Ioo a b

structure StripGeodesic (u Y : ℝ×ℝ→ℝ) (a b : ℝ) : Prop where
  smoothU : ContDiffOn ℝ 3 u (strip a b)
  smoothY : ContDiffOn ℝ 3 Y (strip a b)
  accelU : ∀ z ∈ strip a b, dxConformal (dxConformal u) z = -Real.exp (-2*u z)*(dxConformal Y z)^2
  accelY : ∀ z ∈ strip a b, dxConformal (dxConformal Y) z = 2*(dxConformal u z*dxConformal Y z)

private theorem time_strip {a b s x : ℝ} (hs : s∈Icc (0:ℝ) 1) (ix : x∈Ioo a b) :
    (s,x)∈strip a b := ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,ix⟩

theorem StripGeodesic.time {u Y : ℝ×ℝ→ℝ} {a b s x : ℝ} (h : StripGeodesic u Y a b)
    (it : s∈Icc (0:ℝ) 1) (ix : x∈Ioo a b) :
    let U:=fun t => u (t,x); let W:=fun t => Y (t,x)
    DifferentiableAt ℝ U s ∧ DifferentiableAt ℝ W s ∧
    HasDerivAt (deriv U) (-wt U s*(deriv W s)^2) s ∧
    (spatialSlice u Y x).Regular U (deriv U) (deriv W) s := by
  dsimp only
  have op : IsOpen (strip a b) := isOpen_Ioo.prod isOpen_Ioo
  have i:=time_strip it ix
  have U := h.smoothU.contDiffAt (op.mem_nhds i)
  have W := h.smoothY.contDiffAt (op.mem_nhds i)
  have du:=slice_time (U.differentiableAt (by norm_num))
  have dw:=slice_time (W.differentiableAt (by norm_num))
  refine ⟨du.differentiableAt,dw.differentiableAt,?_,
    spatialSlice_regular op h.smoothU h.smoothY h.accelU h.accelY i⟩
  have visit : ∀ᶠ t in 𝓝 s, (t,x) ∈ strip a b :=
    (continuous_id.prodMk continuous_const).continuousAt (op.mem_nhds i)
  have d := slice_time ((directional_contDiffAt (n:=2) (directions 0) U).differentiableAt (by norm_num))
  have same : deriv (fun t => u (t,x)) =ᶠ[𝓝 s] fun t => dxConformal u (t,x) :=
    visit.mono fun t j => (slice_time ((h.smoothU.contDiffAt (op.mem_nhds j)).differentiableAt (by norm_num))).deriv
  apply (d.congr_of_eventuallyEq same).congr_deriv
  simpa only [wt,dw.deriv,dxConformal] using h.accelU (s,x) i

/-- The spatial derivative and the spatial derivative of the time velocity
are the actual Fréchet derivatives, with the mixed order obtained by Schwarz. -/
theorem spatial_derivatives {u : ℝ×ℝ→ℝ} {a b s x : ℝ} (h : ContDiffOn ℝ 3 u (strip a b))
    (it : s∈Icc (0:ℝ) 1) (ix : x∈Ioo a b) :
    HasDerivAt (fun z => u (s,z)) (dyConformal u (s,x)) x ∧
    HasDerivAt (fun z => deriv (fun t => u (t,z)) s) (dxConformal (dyConformal u) (s,x)) x := by
  have op : IsOpen (strip a b) := isOpen_Ioo.prod isOpen_Ioo
  have i:=time_strip it ix
  have U:=h.contDiffAt (op.mem_nhds i)
  refine ⟨slice_space (U.differentiableAt (by norm_num)),?_⟩
  have visit : ∀ᶠ z in 𝓝 x, (s,z)∈strip a b :=
    (continuous_const.prodMk continuous_id).continuousAt (op.mem_nhds i)
  have same : (fun z => deriv (fun t => u (t,z)) s) =ᶠ[𝓝 x] fun z => dxConformal u (s,z) :=
    visit.mono fun z j => (slice_time ((h.contDiffAt (op.mem_nhds j)).differentiableAt (by norm_num))).deriv
  have d:=slice_space ((directional_contDiffAt (n:=2) (directions 0) U).differentiableAt (by norm_num))
  exact (d.congr_of_eventuallyEq same).congr_deriv (dir_comm2 (U.of_le (by norm_num)) (directions 1) (directions 0))

abbrev alongX (f : ℝ→OrbitPlane→ℝ) (y : ℝ) (p : ℝ×ℝ) := f p.1 (p.2,y)
abbrev alongY (f : ℝ→OrbitPlane→ℝ) (x : ℝ) (p : ℝ×ℝ) := f p.1 (x,p.2)
abbrev px (u Y : ℝ→OrbitPlane→ℝ) (p : OrbitPlane) := spatialSlice (alongX u p.2) (alongX Y p.2) p.1
abbrev py (u Y : ℝ→OrbitPlane→ℝ) (p : OrbitPlane) := spatialSlice (alongY u p.1) (alongY Y p.1) p.2
abbrev atPoint (f : ℝ→OrbitPlane→ℝ) (p : OrbitPlane) (s : ℝ) := f s p
abbrev speed (f : ℝ→OrbitPlane→ℝ) (s : ℝ) (p : OrbitPlane) := deriv (atPoint f p) s

structure PlaneGeodesic (u Y : ℝ→OrbitPlane→ℝ) (a b c d : ℝ) : Prop where
  horizontal : ∀y∈Ioo c d, StripGeodesic (alongX u y) (alongX Y y) a b
  vertical : ∀x∈Ioo a b, StripGeodesic (alongY u x) (alongY Y x) c d

theorem PlaneGeodesic.slices {u Y : ℝ→OrbitPlane→ℝ} {a b c d s : ℝ} {p : OrbitPlane}
    (h : PlaneGeodesic u Y a b c d) (it : s∈Icc (0:ℝ) 1) (ip : p∈Ioo a b ×ˢ Ioo c d) :
    DifferentiableAt ℝ (atPoint u p) s ∧ DifferentiableAt ℝ (atPoint Y p) s ∧
    HasDerivAt (deriv (atPoint u p)) (-wt (atPoint u p) s*(speed Y s p)^2) s ∧
    (px u Y p).Regular (atPoint u p) (deriv (atPoint u p)) (deriv (atPoint Y p)) s ∧
    (py u Y p).Regular (atPoint u p) (deriv (atPoint u p)) (deriv (atPoint Y p)) s := by
  have i:=(h.horizontal p.2 ip.2).time it ip.1
  have j:=(h.vertical p.1 ip.1).time it ip.2
  exact ⟨i.1,i.2.1,i.2.2.1,i.2.2.2,j.2.2.2⟩

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
