module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RotatingPulseMemory
public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereIntegration

/-!
# Latitude and radial differentiation in the stereographic chart

The latitude and radial derivative formulas support the local angular
tensor and covector calculus.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness

def latitude (c : Bool) (p : Pt2) := stereoY c p.1 p.2

lemma latitude_smooth (c : Bool) : ContDiff ℝ smoothOrder (latitude c) :=
  (SmoothSphereFn.sphereOmega 2).smooth c

def radial (f : Pt2→ℝ) (p : Pt2) :=
  p.1*pderivX f p+p.2*pderivY f p

lemma radial_deriv {f : Pt2→ℝ} {p : Pt2} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t : ℝ=>f (t•p)) (radial f p) 1 := by
  have hi : HasDerivAt (fun t : ℝ=>t•p) p 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const p
  have h : HasFDerivAt f (fderiv ℝ f p) ((1:ℝ)•p) := by simpa using hf.hasFDerivAt
  change HasDerivAt (f ∘ fun t : ℝ=>t•p) (radial f p) 1
  simpa only [radial,fderiv_pt2_apply] using h.comp_hasDerivAt (1:ℝ) hi

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
