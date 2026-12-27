module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.PrincipalGauge
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.RodTrace
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Quantitative all-spin rigidity for reduced positive-Λ curvature fields -/
@[expose] public section
noncomputable section
open Set Complex
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open Gauge FourCurrent

def CoerciveOnExterior (l M a rp rc : ℝ) : Prop :=
  ∀ {r u : ℝ}, rp<r → r<rc → |u|<1 →
  let L:=physicalL l M a r u; let B:=coulombConnection l M a r u
  let n:=physicalEnergy l M a r u; let AC:=chiralPair l M a r u
  let K₁:=k₁ n AC.1 AC.2 B;let K₂:=k₂ n AC.1 AC.2 B;let c:=normSq (cross L AC.1 AC.2 B)
  0<K₁ ∧ c<4*K₁*K₂ ∧ 0<K₁-12*(1/128)*n ∧ 0<K₂-5*(1/128)*n ∧
    c<4*(K₁-12*(1/128)*n)*(K₂-5*(1/128)*n)

/-- Relative closeness to the differentiated metric potentials at one
comparison point. The principal curvature itself is not prescribed. -/
def CoefficientClose (l M a r u:ℝ) (b:OrbitFrame) (z:ℂ) : Prop :=
  let n:=Real.sqrt (physicalEnergy l M a r u);let ac:=chiralPair l M a r u
  |b.energy (3*l) z-n^2|≤4*(1/16384:ℝ)*n^2 ∧
  ‖b.L z-physicalL l M a r u‖≤(1/16384:ℝ)*n ∧
  ‖b.A z-ac.1‖≤(1/16384:ℝ)*n ∧ ‖b.C z-ac.2‖≤(1/16384:ℝ)*n ∧
  ‖b.B z-coulombConnection l M a r u‖≤(1/16384:ℝ)*n

/-- The local current inequality before any assumptions about a boundary
or a globally defined comparison map. It bounds the defect density by
ordinary Cartesian divergence at the same point. -/
def InteriorFluxBound (l M a rp rc:ℝ) : Prop :=
  ∀ {r u:ℝ}, rp<r → r<rc → |u|<1 → ∀ (b:OrbitFrame) (p:ℝ×ℝ),
    let z:=equivRealProdCLM.symm p;let f:=b.fields (3*l);let j:=flux f.left f.right
    0<b.U z → 0<b.V z → b.Regular z → b.Equations (3*l) z → CoefficientClose l M a r u b z →
    2*b.weight z*(Real.sqrt (physicalEnergy l M a r u)^2/64*(normSq (b.T z)+normSq (b.Udefect z)))≤
      fderiv ℝ (j 0) p (1,0)+fderiv ℝ (j 1) p (0,1)

def RigidInTube (l M a rp rc : ℝ) : Prop :=
  ∀ {x₀ x₁ y₀ y₁ N : ℝ}
    (_xx : x₀<x₁) (_yy : y₀<y₁) (_hN : 0≤N) (b : OrbitFrame) (r u : ℝ×ℝ→ℝ)
    (_domain : ∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, rp<r p ∧ r p<rc ∧ |u p|<1)
    (_regular : ∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁,
      let z:=equivRealProdCLM.symm p
      0<b.U z ∧ 0<b.V z ∧ b.Regular z ∧ b.Equations (3*l) z)
    (_nearby : ∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁,
      CoefficientClose l M a (r p) (u p) b (equivRealProdCLM.symm p))
    (_currentReg : ∀i, ContDiffOn ℝ 1 (flux (b.fields (3*l)).left (b.fields (3*l)).right i)
        (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁))
    (_edge : TubeBoundary b N x₀ x₁ y₀ y₁),
    (∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, let z:=equivRealProdCLM.symm p
      b.T z=0 ∧ b.Udefect z=0 ∧ b.Np z= -b.E z ∧ b.Nm z= -b.E z) ∧
    (∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, ∀q∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁,
      let z:=equivRealProdCLM.symm p;let w:=equivRealProdCLM.symm q
      Real.exp (6*b.a w)*normSq (b.E w)=Real.exp (6*b.a z)*normSq (b.E z)) ∧
    ((∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, b.E (equivRealProdCLM.symm p)≠0) ∨
      ((∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, b.E (equivRealProdCLM.symm p)=0) ∧
       ¬ (∃p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, u p=0 ∧
          r p*Radial.slope l M a (r p)=4*Radial.delta l M a (r p))))

def RealizedExterior (l M a rp rc : ℝ) : Prop :=
    ∃ X Y N : ℝ, 0<X ∧ 0<Y ∧ 0≤N ∧ ∃ (R U : ℝ→ℝ) (b : OrbitFrame),
    (∀r, rp<r → r<rc → ∃x∈Ioo 0 X, R x=r) ∧
    (∀u, |u|<1 → ∃y∈Ioo 0 Y, U y=u) ∧
    (∃x∈Ioo 0 X, ∃y∈Ioo 0 Y, U y=0 ∧ R x*Radial.slope l M a (R x)=4*Radial.delta l M a (R x)) ∧
    (∀i, ContDiffOn ℝ 1 (flux (b.fields (3*l)).left (b.fields (3*l)).right i) (Ioo 0 X ×ˢ Ioo 0 Y)) ∧
    ∀z : ℂ, z.re∈Ioo 0 X → z.im∈Ioo 0 Y →
      let r:=R z.re;let u:=U z.im
      let t:=min (min z.re (X-z.re)) (min z.im (Y-z.im))
      rp<r ∧ r<rc ∧ |u|<1 ∧ HasDerivAt R (dr l M a r) z.re ∧ HasDerivAt U (-Real.sqrt ((1-u^2)*(1+l*a^2*u^2))) z.im ∧
      0<b.U z ∧ 0<b.V z ∧ b.Regular z ∧ b.Equations (3*l) z ∧
      b.V z=Real.sqrt (axial l M a r u) ∧ b.U z*b.V z=rho l M a r u ∧
      b.a z=Real.log (sig a r u)/2 ∧ b.Y z=twist l M a r u ∧ b.boost z=boost l M a r u ∧
      b.E z=(M:ℂ)/((r:ℂ)+Complex.I*((a:ℂ)*u))^3 ∧ b.E z≠0 ∧
      (b.A z,b.C z)=chiralPair l M a r u ∧ b.B z=coulombConnection l M a r u ∧
      b.L z=physicalL l M a r u ∧ b.energy (3*l) z=physicalEnergy l M a r u ∧
      |b.weight z|≤N ∧ b.T z=0 ∧ b.Udefect z=0 ∧ b.P z=0 ∧ b.Q z=0 ∧
      t*‖b.A z‖≤N ∧ t*‖b.C z‖≤N

/-- Each subextremal background possesses an actual regular orbit frame on
the whole exterior. Its four-current form has a uniform weighted margin,
and all solutions of the unshifted equations in its coefficient tube
with continuously differentiable currents and the specified edge rates have
vanishing transverse defects and a conserved conformal Weyl norm. -/
def Claim.curvatureRigidity : Prop :=
  ∀ {l M a rm rp rc : ℝ}, 0<l → 0≤rm → rm<rp → rp<rc → 0≤a →
    Radial.delta l M a rm=0 → Radial.delta l M a rp=0 → Radial.delta l M a rc=0 →
    RealizedExterior l M a rp rc ∧ CoerciveOnExterior l M a rp rc ∧ InteriorFluxBound l M a rp rc ∧ RigidInTube l M a rp rc

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
