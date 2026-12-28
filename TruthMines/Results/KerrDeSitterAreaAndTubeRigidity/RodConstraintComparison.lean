module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.GeodesicRods
import Mathlib.Tactic

/-! # The spatial expression on the actual endpoints

The values of both kinetic terms and their velocities on the geodesic
are identified with the actual derivatives on the orbit plane. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian

private theorem xValue {a b s : ℝ} {p : OrbitPlane} {f : ℝ→OrbitPlane→ℝ}
    (h : ContDiffOn ℝ 3 (alongX f p.2) (strip a b))
    (hf : DifferentiableAt ℝ (f s) p) (it : s∈Icc (0:ℝ) 1) (ix : p.1∈Ioo a b) :
    dyConformal (alongX f p.2) (s,p.1)=dxConformal (f s) p :=
  (spatial_derivatives h it ix).1.deriv.symm.trans (slice_time hf).deriv

private theorem yValue {c d s : ℝ} {p : OrbitPlane} {f : ℝ→OrbitPlane→ℝ}
    (h : ContDiffOn ℝ 3 (alongY f p.1) (strip c d))
    (hf : DifferentiableAt ℝ (f s) p) (it : s∈Icc (0:ℝ) 1) (iy : p.2∈Ioo c d) :
    dyConformal (alongY f p.1) (s,p.2)=dyConformal (f s) p :=
  (spatial_derivatives h it iy).1.deriv.symm.trans (slice_space hf).deriv

private theorem xSpeed {a b s : ℝ} {p : OrbitPlane} {f : ℝ→OrbitPlane→ℝ}
    (h : ContDiffOn ℝ 3 (alongX f p.2) (strip a b))
    (hf : DifferentiableAt ℝ (speed f s) p) (it : s∈Icc (0:ℝ) 1) (ix : p.1∈Ioo a b) :
    dxConformal (dyConformal (alongX f p.2)) (s,p.1)=dxConformal (speed f s) p :=
  (spatial_derivatives h it ix).2.deriv.symm.trans (slice_time hf).deriv

private theorem ySpeed {c d s : ℝ} {p : OrbitPlane} {f : ℝ→OrbitPlane→ℝ}
    (h : ContDiffOn ℝ 3 (alongY f p.1) (strip c d))
    (hf : DifferentiableAt ℝ (speed f s) p) (it : s∈Icc (0:ℝ) 1) (iy : p.2∈Ioo c d) :
    dxConformal (dyConformal (alongY f p.1)) (s,p.2)=dyConformal (speed f s) p :=
  (spatial_derivatives h it iy).2.deriv.symm.trans (slice_space hf).deriv

/-- Twice the conformal Laplacian is kept separate, making the affine
interpolation of log density transparent. -/
def logTerms (Λ μ k : ℝ) (u Y : OrbitPlane→ℝ) (p : OrbitPlane) :=
  2*Λ*Real.exp (2*k-u p)+(conformalDot μ u u p+Real.exp (-2*u p)*conformalDot μ Y Y p)/2

theorem constraint_fields {a b c d s : ℝ} {p : OrbitPlane} {u Y : ℝ→OrbitPlane→ℝ}
    (h : PlaneGeodesic u Y a b c d) (it : s∈Icc (0:ℝ) 1) (ip : p∈Ioo a b ×ˢ Ioo c d)
    (hu : DifferentiableAt ℝ (u s) p) (hY : DifferentiableAt ℝ (Y s) p)
    (Λ μ B D : ℝ) (k : ℝ→ℝ) :
    constraint Λ μ B D k (atPoint u p) (px u Y p) (py u Y p) s =
      2*(B+D*s)+logTerms Λ μ (k s) (u s) (Y s) p := by
  have hx := h.horizontal p.2 ip.2
  have hy := h.vertical p.1 ip.1
  simp only [constraint,Slice.energy,kinetic,px,py,spatialSlice,wt,atPoint,logTerms,conformalDot]
  rw [xValue hx.smoothU hu it ip.1, xValue hx.smoothY hY it ip.1,
      yValue hy.smoothU hu it ip.2, yValue hy.smoothY hY it ip.2]
  ring

/-- First variation of the constraint, still in the basic logarithmic
variables. No sign and no zero-flux property is a premise. -/
def logRate (Λ μ k δ B : ℝ) (u Y v z : OrbitPlane→ℝ) (p : OrbitPlane) :=
  2*B+2*Λ*Real.exp (2*k-u p)*(2*δ-v p)+conformalDot μ u v p+
     Real.exp (-2*u p)*(conformalDot μ Y z p-v p*conformalDot μ Y Y p)

theorem rate_fields {a b c d s : ℝ} {p : OrbitPlane} {u Y : ℝ→OrbitPlane→ℝ}
    (h : PlaneGeodesic u Y a b c d) (it : s∈Icc (0:ℝ) 1) (ip : p∈Ioo a b ×ˢ Ioo c d)
    (hu : DifferentiableAt ℝ (u s) p) (hY : DifferentiableAt ℝ (Y s) p)
    (hv : DifferentiableAt ℝ (speed u s) p) (hz : DifferentiableAt ℝ (speed Y s) p)
    (Λ μ B k δ : ℝ) :
    rate Λ μ B (fun t => k+δ*t) (atPoint u p) (px u Y p) (py u Y p) s =
    logRate Λ μ (k+δ*s) δ B (u s) (Y s) (speed u s) (speed Y s) p := by
  have hx := h.horizontal p.2 ip.2
  have hy := h.vertical p.1 ip.1
  have D : deriv (fun t : ℝ => k+δ*t) s=δ := by
    simp
  simp only [rate,D,Slice.rate,kineticRate,px,py,spatialSlice,wt,logRate,conformalDot]
  rw [xValue hx.smoothU hu it ip.1,xValue hx.smoothY hY it ip.1,
      yValue hy.smoothU hu it ip.2,yValue hy.smoothY hY it ip.2,
      xSpeed hx.smoothU hv it ip.1,xSpeed hx.smoothY hz it ip.1,
      ySpeed hy.smoothU hv it ip.2,ySpeed hy.smoothY hz it ip.2]
  unfold atPoint speed
  ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
