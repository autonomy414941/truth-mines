module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.Chiral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The physical frame defects before eliminating the Weyl scalar

The input consists of the metric potentials, boost and three components
of the curvature, not freely chosen Dirac defects or their derivatives.
All fields use the oriented isothermal rectangle coordinate. -/
@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent
/-- Two positive orbit factors, conformal factor, twist potential, real
boost, and the three complex Weyl components in this frame. -/
structure OrbitFrame where
  U : ℂ→ℝ
  V : ℂ→ℝ
  a : ℂ→ℝ
  Y : ℂ→ℝ
  boost : ℂ→ℝ
  E : ℂ→ℂ
  Np : ℂ→ℂ
  Nm : ℂ→ℂ

namespace OrbitFrame
abbrev realField (f : ℂ→ℝ) (z : ℂ) : ℂ := f z
def logRho (b : OrbitFrame) (z : ℂ) : ℂ := Real.log (b.U z * b.V z)
def logRatio (b : OrbitFrame) (z : ℂ) : ℂ := Real.log (b.V z / b.U z)
def g (b : OrbitFrame) (z : ℂ) : ℂ := Real.exp (2*b.a z)
def H (b : OrbitFrame) (s : ℂ) := d s (fun z => ((2*b.a z:ℝ):ℂ))
def L (b : OrbitFrame) := d (-I) b.logRho
def spin (b : OrbitFrame) (s z : ℂ) := d s (realField b.Y) z / (b.V z:ℂ)^2
def A (b : OrbitFrame) (z : ℂ) := (Real.exp (-(b.boost z)):ℂ)*
  (d (-I) b.logRatio z + I*b.spin (-I) z)
def C (b : OrbitFrame) (z : ℂ) := (Real.exp (b.boost z):ℂ)*
  (d I b.logRatio z + I*b.spin I z)
def B (b : OrbitFrame) (z : ℂ) := I*b.spin (-I) z + d (-I) (realField b.boost) z
def weight (b : OrbitFrame) (z : ℂ) := Real.sqrt (b.U z*b.V z)
def energy (b : OrbitFrame) (Λ : ℝ) (z : ℂ) :=
  Complex.normSq (b.L z)+Λ*Real.exp (2*b.a z)/3
def T (b : OrbitFrame) (z : ℂ) := b.H I z+conj (b.B z)-conj (b.L z)-b.A z
def Udefect (b : OrbitFrame) (z : ℂ) := b.H (-I) z-b.B z-b.L z-b.C z
def Mp (b : OrbitFrame) (z : ℂ) := b.Np z+b.E z
def Mm (b : OrbitFrame) (z : ℂ) := b.Nm z+b.E z
def P (b : OrbitFrame) (z : ℂ) := (3/2:ℂ)*b.g z*b.Mp z-b.A z*b.Udefect z
def Q (b : OrbitFrame) (z : ℂ) := (3/2:ℂ)*b.g z*b.Mm z-b.C z*b.T z
def fields (b : OrbitFrame) (Λ : ℝ) : Fields :=
  ⟨b.weight,b.T,b.Udefect,b.P,b.Q,b.A,b.C,b.L,b.B,b.energy Λ⟩

/-- Reduced stationary curvature equations in oriented isothermal coordinates. The four Weyl transport equations are the contracted Bianchi system. The next four equations are the chiral-frame connection equations; the following pairs are, respectively, the orbit Ricci, connection curl, and Killing-area trace equations. The last equation is the algebraic Gauss relation. These are hypotheses on reduced perturbations, not a formal implication from an arbitrary spacetime chart.
The real parts of the curl equations fix the real boost in the Coulomb gauge, up to a harmonic change. The boundary rates in the theorem further restrict that freedom. No equation of motion for a defect, its first derivative, or its second derivative is assumed. -/
structure Equations (b : OrbitFrame) (Λ : ℝ) (z : ℂ) : Prop where
  eI : d I b.E z=(3/2:ℂ)*(b.Nm z*b.A z-conj (b.L z)*b.E z)
  eM : d (-I) b.E z=(3/2:ℂ)*(b.Np z*b.C z-b.L z*b.E z)
  np : d I b.Np z= -(b.H I z+conj (b.B z))*b.Np z+(b.E z*b.A z-conj (b.L z)*b.Np z)/2
  nm : d (-I) b.Nm z= -(b.H (-I) z-b.B z)*b.Nm z+(b.E z*b.C z-b.L z*b.Nm z)/2
  aM : d (-I) b.A z=(b.H (-I) z-b.B z-b.L z)*b.A z-(3/2:ℂ)*b.g z*b.Np z
  aI : d I b.A z= -conj (b.B z)*b.A z-(conj (b.L z)*b.A z+b.L z*conj (b.A z))/2
  cI : d I b.C z=(b.H I z+conj (b.B z)-conj (b.L z))*b.C z-(3/2:ℂ)*b.g z*b.Nm z
  cM : d (-I) b.C z=b.B z*b.C z-(b.L z*b.C z+conj (b.L z)*conj (b.C z))/2
  ricciI : d (-I) (b.H I) z=b.g z*((b.E z).re-(Λ:ℂ)/3)/2
  ricciM : d I (b.H (-I)) z=b.g z*((b.E z).re-(Λ:ℂ)/3)/2
  curlI : d (-I) (fun x=>conj (b.B x)) z=I*b.g z*(b.E z).im/2
  curlM : d I b.B z= -I*b.g z*(b.E z).im/2
  areaI : d (-I) (fun x=>conj (b.L x)) z= -(Λ:ℂ)*b.g z/2-Complex.normSq (b.L z)
  areaM : d I b.L z= -(Λ:ℂ)*b.g z/2-Complex.normSq (b.L z)
  gauss : b.A z*b.C z=(b.energy Λ z:ℂ)-b.g z*b.E z

structure Regular (b : OrbitFrame) (z : ℂ) : Prop where
  u : DifferentiableAt ℝ b.U z
  v : DifferentiableAt ℝ b.V z
  a : DifferentiableAt ℝ b.a z
  twist : DifferentiableAt ℝ b.Y z
  boost : DifferentiableAt ℝ b.boost z
  frameA : DifferentiableAt ℝ b.A z
  frameC : DifferentiableAt ℝ b.C z
  connection : DifferentiableAt ℝ b.B z
  density : DifferentiableAt ℝ b.L z
  hPlus : DifferentiableAt ℝ (b.H I) z
  hMinus : DifferentiableAt ℝ (b.H (-I)) z
  curvature : DifferentiableAt ℝ b.E z
  plus : DifferentiableAt ℝ b.Np z
  minus : DifferentiableAt ℝ b.Nm z

end OrbitFrame
end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent
