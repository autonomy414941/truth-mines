module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.Curvature
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Zero Lipschitz traces on the four physical rods

The extensions are witnesses: the globally totalized interior formula is
not evaluated on a rod. No bound on the chiral derivatives or on the
normal flux is part of this condition. -/
@[expose] public section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open Set Complex
open scoped NNReal

def HasRodTrace (f : ℂ→ℂ) (a b c d : ℝ) : Prop :=
  ∃ (K:ℝ≥0) (F:ℂ→ℂ), LipschitzOnWith K F (equivRealProdCLM ⁻¹' (Icc a b ×ˢ Icc c d)) ∧
    (∀p∈Ioo a b ×ˢ Ioo c d, F (equivRealProdCLM.symm p)=f (equivRealProdCLM.symm p)) ∧
    ∀p∈Icc a b ×ˢ Icc c d, p.1=a ∨ p.1=b ∨ p.2=c ∨ p.2=d → F (equivRealProdCLM.symm p)=0

/-- Indices for regular first-jet profiles of a rod-normalized boost. -/
inductive RodVariable
  | horizon | axis | horizonSlope | axisSlope | gauge | gaugeX | gaugeY
  | logUX | logUY | logVX | logVY | conformalAxialX | conformalLapseY | twistX | twistY

/-- The first logarithmic derivatives of the positive factors U=h·exp(u),
V=j·exp(v) and of exp(boost)=1+h j B. Here h is radial, j polar.
The data use the uncombined potentials, not either frame defect or current.
The regular differences are conformalAxialX=∂x(a−v), conformalLapseY=∂y(a−u). -/
def RodFirstJets (b:FourCurrent.OrbitFrame) (z:ℂ) (q:RodVariable→ℝ) : Prop :=
  let h:=q .horizon; let j:=q .axis; let hx:=q .horizonSlope; let jy:=q .axisSlope
  let B:=q .gauge; let W:=1+h*j*B
  let ux:=q .logUX; let uy:=q .logUY; let vx:=q .logVX; let vy:=q .logVY
  h≠0 ∧ j≠0 ∧ Real.exp (b.boost z)=W ∧ ∀ s:ℂ,
    b.H s z=((q .conformalAxialX+vx:ℝ):ℂ)+s*((q .conformalLapseY+uy:ℝ):ℂ) ∧
    FourCurrent.d s b.logRho z=(((hx/h+ux+vx:ℝ):ℂ)+s*((jy/j+uy+vy:ℝ):ℂ))/2 ∧
    FourCurrent.d s b.logRatio z=(((vx-ux-hx/h:ℝ):ℂ)+s*((vy-uy+jy/j:ℝ):ℂ))/2 ∧
    FourCurrent.d s (FourCurrent.OrbitFrame.realField b.boost) z=
      ((((hx*j*B+h*j*q .gaugeX)/W:ℝ):ℂ)+s*(((h*jy*B+h*j*q .gaugeY)/W:ℝ):ℂ))/2 ∧
    b.spin s z=((q .twistX:ℂ)+s*(q .twistY:ℂ))/2

/-- A sufficient trace condition on ordinary, uncombined metric jets. All
profiles are C¹ through the corners. On a rod the vanishing factor and
the three regular jet traces are zero; no condition on T,U,P,Q is imposed. -/
def HasRodProfiles (b:FourCurrent.OrbitFrame) (a x c y:ℝ) : Prop :=
  ∃q:RodVariable→ℂ→ℝ,
    (∀i z, z∈equivRealProdCLM ⁻¹' (Icc a x ×ˢ Icc c y) → ContDiffAt ℝ 1 (q i) z) ∧
    (∀z∈equivRealProdCLM ⁻¹' (Icc a x ×ˢ Icc c y), 0<1+q .horizon z*q .axis z*q .gauge z) ∧
    (∀p∈Ioo a x ×ˢ Ioo c y, let z:=equivRealProdCLM.symm p; RodFirstJets b z (fun i=>q i z)) ∧
    ∀p∈Icc a x ×ˢ Icc c y, p.1=a ∨ p.1=x ∨ p.2=c ∨ p.2=y →
      let z:=equivRealProdCLM.symm p
      q .horizon z*q .axis z=0 ∧ q .conformalAxialX z=0 ∧ q .conformalLapseY z=0 ∧ q .twistX z=0

def CollarBounds (b:FourCurrent.OrbitFrame) (N a x c y:ℝ) : Prop :=
  ∀p∈Ioo a x ×ˢ Ioo c y,
    let z:=equivRealProdCLM.symm p;let t:=min (min (p.1-a) (x-p.1)) (min (p.2-c) (y-p.2))
    |b.weight z|≤N ∧ ‖b.P z‖≤N ∧ ‖b.Q z‖≤N ∧ ‖b.T z‖≤N*t ∧ ‖b.Udefect z‖≤N*t ∧
      t*‖b.A z‖≤N ∧ t*‖b.C z‖≤N

/-- Either the field bounds themselves, or zero Lipschitz traces of the
defects together with the usual bounded weight and simple frame poles. -/
def TubeBoundary (b:FourCurrent.OrbitFrame) (N a x c y:ℝ) : Prop :=
  CollarBounds b N a x c y ∨
    ((HasRodTrace b.T a x c y ∧ HasRodTrace b.Udefect a x c y ∨ HasRodProfiles b a x c y) ∧
      ∀p∈Ioo a x ×ˢ Ioo c y,
        let z:=equivRealProdCLM.symm p;let t:=min (min (p.1-a) (x-p.1)) (min (p.2-c) (y-p.2))
        |b.weight z|≤N ∧ t*‖b.A z‖≤N ∧ t*‖b.C z‖≤N)

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
