module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.Statement.AreaGeometry
public import Mathlib.Data.Complex.Basic

/-! # Physical unboosted chiral frame-defect coefficients

The complex derivative is half of the oriented orthonormal horizontal
derivative. All coefficients are the unshifted two-current Hermitian
form in physical units (multiply by exp(2a) for flat conformal units).
They depend on actual derivatives, not independent curvature variables.
-/
@[expose] public noncomputable section

open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates

def physicalWirtinger (μ : ℝ) (a f : OrbitPlane → ℝ) (z : OrbitPlane) : ℂ :=
  ⟨Real.exp (-a z)*μ⁻¹*dxConformal f z/2, -(Real.exp (-a z)*dyConformal f z/2)⟩

def physicalWirtingerTwist (μ : ℝ) (F : Fields) (z : OrbitPlane) : ℂ :=
  let w := physicalWirtinger μ F.conformal F.twist z
  ⟨w.re/(F.axial z)^2, w.im/(F.axial z)^2⟩

def unboostedDiagonal (n : ℝ) (S j : ℂ) : ℝ :=
  (3/2)*n-(1/4)*Complex.normSq j-(1/16)*Complex.normSq (S+Complex.I*j)

def unboostedSecond (n : ℝ) (S j : ℂ) : ℝ :=
  unboostedDiagonal n (starRingEnd ℂ S) (starRingEnd ℂ j)

def unboostedCross (L S j : ℂ) : ℂ :=
  (1/2:ℂ)*(L*starRingEnd ℂ S)-(1/4:ℂ)*(Complex.normSq j:ℂ)

end TruthMines.Results.KerrDeSitterAreaMetricEstimates
