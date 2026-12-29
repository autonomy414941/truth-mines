module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.GeodesicSmooth
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.GeodesicRods
import Mathlib.Tactic

/-! The physical endpoint fields determine a smooth geodesic family. This
does not require that endpoint values be distinct at any point. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
open Radial

private theorem strip_second {a b s x : ℝ} {f : ℝ×ℝ→ℝ} (h : ContDiffOn ℝ 3 f (strip a b))
    (i : (s,x) ∈ strip a b) :
    deriv (deriv (fun t => f (t,x))) s = dxConformal (dxConformal f) (s,x) := by
  have op : IsOpen (strip a b) := isOpen_Ioo.prod isOpen_Ioo
  have visit : ∀ᶠ t in 𝓝 s, (t,x) ∈ strip a b :=
    (continuous_id.prodMk continuous_const).continuousAt (op.mem_nhds i)
  have eq : deriv (fun t => f (t,x)) =ᶠ[𝓝 s] fun t => dxConformal f (t,x) :=
    visit.mono fun t j => (slice_time ((h.contDiffAt (op.mem_nhds j)).differentiableAt (by norm_num))).deriv
  rw [eq.deriv_eq]
  exact (slice_time ((directional_contDiffAt (n:=2) (directions 0) (h.contDiffAt (op.mem_nhds i))).differentiableAt (by norm_num))).deriv

private theorem strip_from_endpoints {a b : ℝ} {u Y v Z : ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 u (Ioo a b)) (hy : ContDiffOn ℝ 3 Y (Ioo a b))
    (hv : ContDiffOn ℝ 3 v (Ioo a b)) (hz : ContDiffOn ℝ 3 Z (Ioo a b)) :
    StripGeodesic (fun q => arcU (u q.2) (Y q.2) (v q.2) (Z q.2) q.1)
      (fun q => arcY (u q.2) (Y q.2) (v q.2) (Z q.2) q.1) a b := by
  let A := fun q : ℝ×ℝ => arcU (u q.2) (Y q.2) (v q.2) (Z q.2) q.1
  let B := fun q : ℝ×ℝ => arcY (u q.2) (Y q.2) (v q.2) (Z q.2) q.1
  have op : IsOpen (strip a b) := isOpen_Ioo.prod isOpen_Ioo
  have each (q) (i : q∈strip a b) : ContDiffAt ℝ 3 A q ∧ ContDiffAt ℝ 3 B q :=
    arc_smooth ((hu.contDiffAt (isOpen_Ioo.mem_nhds i.2)).comp q contDiffAt_snd)
      ((hy.contDiffAt (isOpen_Ioo.mem_nhds i.2)).comp q contDiffAt_snd)
      ((hv.contDiffAt (isOpen_Ioo.mem_nhds i.2)).comp q contDiffAt_snd)
      ((hz.contDiffAt (isOpen_Ioo.mem_nhds i.2)).comp q contDiffAt_snd) contDiffAt_fst
  have aS : ContDiffOn ℝ 3 A _ := fun q i => (each q i).1.contDiffWithinAt
  have bS : ContDiffOn ℝ 3 B _ := fun q i => (each q i).2.contDiffWithinAt
  have both (q : ℝ×ℝ) (i : q∈strip a b) :
      dxConformal (dxConformal A) q = -Real.exp (-2*A q)*(dxConformal B q)^2 ∧
      dxConformal (dxConformal B) q = 2*(dxConformal A q*dxConformal B q) := by
    obtain ⟨s,x⟩ := q
    have ode := arc_ode (u x) (Y x) (v x) (Z x) s
    have dA := (slice_time ((each (s,x) i).1.differentiableAt (by norm_num))).deriv
    have dB := (slice_time ((each (s,x) i).2.differentiableAt (by norm_num))).deriv
    rw [← strip_second aS i,← strip_second bS i,← dA,← dB]
    exact ⟨ode.1.deriv,ode.2.deriv⟩
  exact ⟨aS,bS,fun q i => (both q i).1,fun q i => (both q i).2⟩

def canonicalU (u Y v Z : OrbitPlane→ℝ) (t : ℝ) (p : OrbitPlane) :=
  arcU (u p) (Y p) (v p) (Z p) t
def canonicalY (u Y v Z : OrbitPlane→ℝ) (t : ℝ) (p : OrbitPlane) :=
  arcY (u p) (Y p) (v p) (Z p) t

theorem canonical_plane_geodesic {a b c d : ℝ} {u Y v Z : OrbitPlane→ℝ}
    (hu : ContDiffOn ℝ 3 u (Ioo a b ×ˢ Ioo c d)) (hy : ContDiffOn ℝ 3 Y (Ioo a b ×ˢ Ioo c d))
    (hv : ContDiffOn ℝ 3 v (Ioo a b ×ˢ Ioo c d)) (hz : ContDiffOn ℝ 3 Z (Ioo a b ×ˢ Ioo c d)) :
    PlaneGeodesic (canonicalU u Y v Z) (canonicalY u Y v Z) a b c d := by
  constructor
  · intro yy ii
    have restrictX (f : OrbitPlane→ℝ) (hf : ContDiffOn ℝ 3 f (Ioo a b ×ˢ Ioo c d)) :
        ContDiffOn ℝ 3 (fun x => f (x,yy)) (Ioo a b) :=
      hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ix => ⟨ix,ii⟩)
    exact strip_from_endpoints (a:=a) (b:=b) (u:=fun x => u (x,yy)) (Y:=fun x => Y (x,yy))
      (v:=fun x => v (x,yy)) (Z:=fun x => Z (x,yy)) (restrictX _ hu) (restrictX _ hy) (restrictX _ hv) (restrictX _ hz)
  · intro xx ii
    have restrictY (f : OrbitPlane→ℝ) (hf : ContDiffOn ℝ 3 f (Ioo a b ×ˢ Ioo c d)) :
        ContDiffOn ℝ 3 (fun y => f (xx,y)) (Ioo c d) :=
      hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ iy => ⟨ii,iy⟩)
    exact strip_from_endpoints (a:=c) (b:=d) (u:=fun y => u (xx,y)) (Y:=fun y => Y (xx,y))
      (v:=fun y => v (xx,y)) (Z:=fun y => Z (xx,y)) (restrictY _ hu) (restrictY _ hy) (restrictY _ hv) (restrictY _ hz)

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
