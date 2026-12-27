module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.HorizonModel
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


/-- Matching densities without assuming that the normal lapse derivatives have traces. -/
def MatchedAreaComparison : Prop :=
  ∀ {μ Λ a b c d C : ℝ}, μ ≠ 0 → 0 < Λ → a < b → c < d → 1 ≤ C →
    ∀ {F G : Routhian.VacuumFields},
      F.Solves μ Λ (Routhian.Rect a b c d) → G.Solves μ Λ (Routhian.Rect a b c d) →
      F.ErnstRegular (Routhian.Rect a b c d) → G.ErnstRegular (Routhian.Rect a b c d) →
      Routhian.PhysicalRodData a b c d C F G →
      (∃ s : ℝ, 0 < s ∧ ∀ p ∈ Routhian.Rect a b c d,
        G.axial p = F.axial p ∧ G.twist p = F.twist p ∧
        G.conformal p = F.conformal p ∧ G.lapse p = s * F.lapse p) ∧
      (∀ q ∈ Routhian.Rect a b c d, G.lapse q = F.lapse q →
        ∀ p ∈ Routhian.Rect a b c d, G.axial p = F.axial p ∧ G.twist p = F.twist p ∧
          G.conformal p = F.conformal p ∧ G.lapse p = F.lapse p) ∧
      F.MetricReconstruction G μ (Routhian.Rect a b c d)

/-- Strict comparison in vacuum, including the four reduced equations, all four rods,
the separate horizon traces and their full angular profiles on one marked rectangle. -/
def StrictMarkedRealization : Prop :=
  ∃ X N : ℝ, 0<X ∧ 1≤N ∧ ∃ (F G : Routhian.VacuumFields) (L R : Routhian.HorizonFace),
    let Ω:=Routhian.Rect 0 X 0 Real.pi
    F.Solves 1 (3/7) Ω ∧ G.Solves 1 (3/7) Ω ∧ F.ErnstRegular Ω ∧ G.ErnstRegular Ω ∧
    Routhian.RegularRodPair 0 X 0 Real.pi N F G ∧
    Routhian.HasHorizonTraces 0 X 0 Real.pi N (Routhian.offset F G) F.axial F.lapse L R ∧
    (∀ y, L.offset y=2*Real.log 2 ∧ R.offset y= -(2*Real.log 2) ∧
      L.axial y=Real.sin y ∧ R.axial y=2*Real.sin y ∧ L.lapseNormal y=2/7 ∧ R.lapseNormal y= -(5/14)) ∧
    Routhian.horizonEntropy 1 0 Real.pi L R= -(24/7)*Real.log 2 ∧ Routhian.horizonEntropy 1 0 Real.pi L R<0

/-- Signed two-horizon entropy comparison with common conical and twist data:
no pointwise equality of the two horizon area-density functions is assumed. -/
def Claim.horizonEntropyRigidity : Prop :=
  (∀ {μ Λ a b c d C : ℝ}, μ ≠ 0 → 0 < Λ → a < b → c < d → 1 ≤ C →
  ∀ {F G : Routhian.VacuumFields},
    F.Solves μ Λ (Routhian.Rect a b c d) → G.Solves μ Λ (Routhian.Rect a b c d) →
    F.ErnstRegular (Routhian.Rect a b c d) → G.ErnstRegular (Routhian.Rect a b c d) →
    Routhian.RegularRodPair a b c d C F G → ∀ L R : Routhian.HorizonFace,
    Routhian.HasHorizonTraces a b c d C (Routhian.offset F G) F.axial F.lapse L R →
    Routhian.horizonEntropy μ c d L R ≤ 0 ∧
    (0 ≤ Routhian.horizonEntropy μ c d L R →
      F.MetricReconstruction G μ (Routhian.Rect a b c d)) ∧
    ((∀ y∈Icc c d, 0≤L.offset y ∧ 0≤R.offset y ∧ 0≤L.axial y ∧ 0≤R.axial y ∧
      0≤L.lapseNormal y ∧ R.lapseNormal y≤0) → F.MetricReconstruction G μ (Routhian.Rect a b c d)) ∧
    (Routhian.horizonEntropy μ c d L R = 0 ↔
      ∃ s : ℝ, 0<s ∧ ∀p∈Routhian.Rect a b c d,
        G.axial p=F.axial p ∧ G.twist p=F.twist p ∧ G.conformal p=F.conformal p ∧
        G.lapse p=s*F.lapse p)) ∧ MatchedAreaComparison ∧ StrictMarkedRealization

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
