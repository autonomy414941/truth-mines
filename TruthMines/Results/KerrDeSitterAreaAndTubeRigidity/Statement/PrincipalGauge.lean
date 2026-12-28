module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.Metric
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.Basic

/-! # Transparent Boyer–Lindquist gauge and its geometric frame coefficients -/
@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace Radial
/-- The radial quartic in the convention ℓ = Λ/3. -/
def delta (l M a r : ℝ) : ℝ := (r^2+a^2)*(1-l*r^2)-2*M*r

def slope (l M a r : ℝ) : ℝ := 2*r*(1-l*r^2)-2*l*r*(r^2+a^2)-2*M
end Radial
namespace Gauge
open Radial Complex TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BoyerLindquist
def dr (l M a r : ℝ) := Real.sqrt (delta l M a r)

def v (u : ℝ) := Real.sqrt (1-u^2)

def w (l a u : ℝ) := Real.sqrt (1+l*a^2*u^2)

def P (l a r u : ℝ) := (r^2+a^2)*w l a u

def E (l M a r u : ℝ) := a*v u*dr l M a r

def G (l M a r u : ℝ) := kdsMetricA (3*l) M a (r,u)

def sig (a r u : ℝ) := kdsSigma a (r,u)

def boost (l M a r u : ℝ) : ℝ := Real.log ((P l a r u-E l M a r u)/(P l a r u+E l M a r u))

def axial (l M a r u : ℝ) := kdsAxialNorm (3*l) M a (r,u)

def twist (l M a r u : ℝ) := kdsTwist (3*l) M a (r,u)

/-- The real principal-frame Coulomb connection computed from the actual
boost and axial twist. Conjugating all fields changes the polar orientation. -/
def coulombConnection (l M a r u : ℝ) : ℂ :=
  ⟨dr l M a r/2 * deriv (fun s => boost l M a s u) r -
      v u*w l a u/2 * (deriv (fun s => twist l M a r s) u/axial l M a r u),
    v u*w l a u/2 * deriv (fun s => boost l M a r s) u +
      dr l M a r/2 * (deriv (fun s => twist l M a s u) r/axial l M a r u)⟩
def rho (l M a r u : ℝ) := dr l M a r*(v u*w l a u)/kdsXi (3*l) a

/-- In the open exterior this is exactly log(X/rho); unlike the latter
expression its radial and angular logarithmic derivatives separate. -/
def shape (l M a r u : ℝ) := Real.log (1-u^2)+Real.log (G l M a r u)-
  Real.log (sig a r u)-Real.log (dr l M a r)-Real.log (v u)-Real.log (w l a u)-
  Real.log (kdsXi (3*l) a)
/-- The two chiral Ernst frame coefficients from ordinary coordinate derivatives. -/
def chiralPair (l M a r u : ℝ) : ℂ × ℂ :=
  let k:=dr l M a r; let q:=v u*w l a u
  let Sᵣ:=k/2*deriv (fun t => shape l M a t u) r
  let Sᵤ:=q/2*deriv (fun t => shape l M a r t) u
  let Yᵣ:=k/2*(deriv (fun t => twist l M a t u) r/axial l M a r u)
  let Yᵤ:=q/2*(deriv (fun t => twist l M a r t) u/axial l M a r u)
  let boostValue:=boost l M a r u
  (⟨Real.exp (-boostValue)*(Sᵣ-Yᵤ),Real.exp (-boostValue)*(Sᵤ+Yᵣ)⟩,
   ⟨Real.exp boostValue*(Sᵣ+Yᵤ),Real.exp boostValue*(-Sᵤ+Yᵣ)⟩)

def physicalL (l M a r u : ℝ) : ℂ :=
  ⟨Radial.slope l M a r/(4*dr l M a r),- (u*(1+l*a^2*(2*u^2-1))/(2*(v u*w l a u)))⟩

/-- Directional derivatives of the actual determinant radius of the two
Killing fields in the isothermal frame. -/
def lapseGradient (l M a r u : ℝ) : ℂ :=
  ⟨dr l M a r/2*deriv (fun t => Real.log (rho l M a t u)) r,
   v u*w l a u/2*deriv (fun t => Real.log (rho l M a r t)) u⟩
/-- The background energy of the rectangular comparison after the actual
coordinate change is |∂ log ρ|² plus the cosmological conformal density. -/
def physicalEnergy (l M a r u : ℝ) := normSq (physicalL l M a r u)+l*sig a r u
end Gauge
end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
