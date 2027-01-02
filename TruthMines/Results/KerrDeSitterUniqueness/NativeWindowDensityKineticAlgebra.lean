/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxisWindowHBase
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitWindowHigherSourceAlgebra
import Mathlib.Tactic

/-! Literal density normalization and kinetic polynomial on the
actual signed meridian. Neither changes the underlying field. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def normalizedOrbitDensity (q:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=q p/q (0,0)

theorem normalizedOrbitDensity_packed (q:OrbitPlane→ℝ):
    normalizedOrbitDensity q∘euclideanPlane=densityNormalizedAt (q∘euclideanPlane) 0:=rfl

theorem normalizedOrbitDensity_smooth {q:OrbitPlane→ℝ}(qs:ContDiff ℝ ∞ q):
    ContDiff ℝ ∞ (normalizedOrbitDensity q):=qs.div_const _

theorem normalizedOrbitDensity_evenX {q:OrbitPlane→ℝ}(qe:∀x y,q (-x,y)=q (x,y)):
    ∀x y,normalizedOrbitDensity q (-x,y)=normalizedOrbitDensity q (x,y):=by
  intro x y;unfold normalizedOrbitDensity;rw [qe]

theorem normalizedOrbitDensity_evenY {q:OrbitPlane→ℝ}(qe:∀x y,q (x,-y)=q (x,y)):
    ∀x y,normalizedOrbitDensity q (x,-y)=normalizedOrbitDensity q (x,y):=by
  intro x y;unfold normalizedOrbitDensity;rw [qe]

theorem cornerPhysical_normalizedDensity_lift6_equation (S:Space)(T:GlobalTwist S)(right north:Bool)
    {x:Euclidean 6}(hx:x∈cornerPhysicalDensityDomain6 S):
    let q:=normalizedOrbitDensity (cornerPhysicalDensityProfile S right north)
    let σ:=S.a∘cornerPhysicalOrbit S right north
    Δ (lift6 q) x=lift6 (fun p=> -(2*S.Λ*Real.exp (2*σ p))*q p) x:=by
  let q:=cornerPhysicalDensityProfile S right north
  have H:lift6 (normalizedOrbitDensity q)=
      (q (0,0))⁻¹ • cornerPhysicalDensityLift6 S right north:=by
    funext p
    change q (radialPoint6 p)/q (0,0)=(q (0,0))⁻¹*q (radialPoint6 p)
    rw [div_eq_mul_inv,mul_comm]
  change Δ (lift6 (normalizedOrbitDensity q)) x=
    -(2*S.Λ*Real.exp (2*S.a (cornerPhysicalOrbit S right north (radialPoint6 x))))*
      normalizedOrbitDensity q (radialPoint6 x)
  rw [H,InnerProductSpace.laplacian_smul _
    ((cornerPhysicalDensityLift6_smooth S right north).contDiffAt.of_le (by simp)),
    cornerPhysicalDensityLift6_equation S T right north hx]
  change (q (0,0))⁻¹*(-cornerPhysicalDensityPotential S right north (radialPoint6 x)*
    q (radialPoint6 x))=-(cornerPhysicalDensityPotential S right north (radialPoint6 x))*
      (q (radialPoint6 x)/q (0,0))
  rw [div_eq_mul_inv];ring

theorem axisPhysical_normalizedDensity_lift4_equation (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)(x:E₄):
    let q:=normalizedOrbitDensity (axisPhysicalDensityProfile S north c)
    let σ:=S.a∘axisPhysicalOrbit S north c
    Δ (lift4 q) x=lift4 (fun p=> -(2*S.Λ*Real.exp (2*σ p))*q p) x:=by
  let q:=axisPhysicalDensityProfile S north c
  have H:lift4 (normalizedOrbitDensity q)=
      (q (0,0))⁻¹ • axisPhysicalDensityLift4 S north c:=by
    funext p
    change q (radialPoint4 p)/q (0,0)=(q (0,0))⁻¹*q (radialPoint4 p)
    rw [div_eq_mul_inv,mul_comm]
  change Δ (lift4 (normalizedOrbitDensity q)) x=
    -(2*S.Λ*Real.exp (2*S.a (axisPhysicalOrbit S north c (radialPoint4 x))))*
      normalizedOrbitDensity q (radialPoint4 x)
  rw [H,InnerProductSpace.laplacian_smul _
    ((axisPhysicalDensityLift4_smooth S north c).contDiffAt.of_le (by simp)),
    axisPhysicalDensityLift4_equation S T north c x]
  change (q (0,0))⁻¹*(-axisPhysicalDensityPotential S north c (radialPoint4 x)*
    q (radialPoint4 x))=-(axisPhysicalDensityPotential S north c (radialPoint4 x))*
      (q (radialPoint4 x)/q (0,0))
  rw [div_eq_mul_inv];ring

/-- The exact near-axis kinetic polynomial, in either coordinate
ordering, on the original orbit plane. -/
def windowOrbitKinetic (i:Fin 2)(v z:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  let y:=if i=0 then p.1 else p.2
  Real.exp (-4*v p)/4*(y^4*(orbD 0 z p*orbD 0 z p+orbD 1 z p*orbD 1 z p)+
    8*y^3*z p*orbD i z p+16*y^2*(z p)^2)

theorem windowOrbitKinetic_packed (i:Fin 2)(v z:OrbitPlane→ℝ)(zs:ContDiff ℝ ∞ z)(p:E₂):
    unitWindowKineticSource true i (v∘euclideanPlane) (z∘euclideanPlane) p=
      windowOrbitKinetic i v z (euclideanPlane p):=by
  have H(j:Fin 2):partialDeriv j (z∘euclideanPlane) p=orbD j z (euclideanPlane p):=
    plane_partial (zs.differentiable (by simp) _) j
  have h10:(1:Fin 2)≠0:=by decide
  have hi:i=0∨i=1:=by omega
  rcases hi with rfl|rfl <;>
    simp [unitWindowKineticSource,unitWindowJetDot,windowOrbitKinetic,Fin.sum_univ_two,H,euclideanPlane_apply,h10]

theorem windowOrbitKinetic_continuous (i:Fin 2){v z:OrbitPlane→ℝ}
    (vs:ContDiff ℝ ∞ v)(zs:ContDiff ℝ ∞ z):
    Continuous (windowOrbitKinetic i v z):=by
  have h0:Continuous (orbD 0 z):=(orbD_smooth zs 0).continuous
  have h1:Continuous (orbD 1 z):=(orbD_smooth zs 1).continuous
  have hv:=vs.continuous
  have hz:=zs.continuous
  have hi:i=0∨i=1:=by omega
  rcases hi with rfl|rfl
  · change Continuous (fun p:OrbitPlane=>Real.exp (-4*v p)/4*
      (p.1^4*(orbD 0 z p*orbD 0 z p+orbD 1 z p*orbD 1 z p)+
        8*p.1^3*z p*orbD 0 z p+16*p.1^2*(z p)^2))
    fun_prop
  · change Continuous (fun p:OrbitPlane=>Real.exp (-4*v p)/4*
      (p.2^4*(orbD 0 z p*orbD 0 z p+orbD 1 z p*orbD 1 z p)+
        8*p.2^3*z p*orbD 1 z p+16*p.2^2*(z p)^2))
    fun_prop

theorem windowOrbitKinetic_evenX (i:Fin 2){v z:OrbitPlane→ℝ}(zs:ContDiff ℝ ∞ z)
    (ve:∀x y,v (-x,y)=v (x,y))(ze:∀x y,z (-x,y)=z (x,y))(x y:ℝ):
    windowOrbitKinetic i v z (-x,y)=windowOrbitKinetic i v z (x,y):=by
  have H0:orbD 0 z (-x,y)= -orbD 0 z (x,y):=by
    simpa using orbD_signX zs 1 (fun x y=>by rw [ze,one_mul]) 0 x y
  have H1:orbD 1 z (-x,y)=orbD 1 z (x,y):=by
    simpa using orbD_signX zs 1 (fun x y=>by rw [ze,one_mul]) 1 x y
  have h10:(1:Fin 2)≠0:=by decide
  have hi:i=0∨i=1:=by omega
  rcases hi with rfl|rfl
  · simp [windowOrbitKinetic,ve,ze,H0,H1]
    ring
  · simp [windowOrbitKinetic,ve,ze,H0,H1,h10]

theorem windowOrbitKinetic_evenY (i:Fin 2){v z:OrbitPlane→ℝ}(zs:ContDiff ℝ ∞ z)
    (ve:∀x y,v (x,-y)=v (x,y))(ze:∀x y,z (x,-y)=z (x,y))(x y:ℝ):
    windowOrbitKinetic i v z (x,-y)=windowOrbitKinetic i v z (x,y):=by
  have H0:orbD 0 z (x,-y)=orbD 0 z (x,y):=by
    simpa using orbD_signY zs 1 (fun x y=>by rw [ze,one_mul]) 0 x y
  have H1:orbD 1 z (x,-y)= -orbD 1 z (x,y):=by
    simpa using orbD_signY zs 1 (fun x y=>by rw [ze,one_mul]) 1 x y
  have h10:(1:Fin 2)≠0:=by decide
  have hi:i=0∨i=1:=by omega
  rcases hi with rfl|rfl
  · simp [windowOrbitKinetic,ve,ze,H0,H1]
  · simp [windowOrbitKinetic,ve,ze,H0,H1,h10]
    ring

theorem orbitSwap_partial (f:OrbitPlane→ℝ)(fs:ContDiff ℝ ∞ f)(p:OrbitPlane)(i:Fin 2):
    orbD i (fun q=>f (q.2,q.1)) p=orbD (if i=0 then 1 else 0) f (p.2,p.1):=by
  let A:OrbitPlane→L[ℝ]OrbitPlane:=(ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have H:HasFDerivAt (fun q=>f (q.2,q.1))
      ((fderiv ℝ f (p.2,p.1)).comp A) p:=
    ((fs.differentiable (by simp) (p.2,p.1)).hasFDerivAt).comp p A.hasFDerivAt
  unfold orbD
  rw [H.fderiv,ContinuousLinearMap.comp_apply]
  fin_cases i <;> rfl

theorem windowOrbitKinetic_swap (v z:OrbitPlane→ℝ)(zs:ContDiff ℝ ∞ z)(p:OrbitPlane):
    windowOrbitKinetic 0 (fun p=>v (p.2,p.1)) (fun p=>z (p.2,p.1)) p=
      windowOrbitKinetic 1 v z (p.2,p.1):=by
  unfold windowOrbitKinetic
  have h10:(1:Fin 2)≠0:=by decide
  rw [orbitSwap_partial z zs p 0,orbitSwap_partial z zs p 1]
  simp only [ite_true,h10,ite_false]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
