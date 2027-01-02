/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannPotential
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ConformalBochnerJets
import Mathlib.Tactic

/-! # Actual weighted chain rule for the hyperbolic target

The two scalar components are assembled using the existing continuous
linear identification of the orbit plane with Euclidean two-space.
All orbit and target derivatives are actual Fréchet derivatives.
The connection correction is the genuine target Christoffel symbol,
so the weighted trace splits into a covariant Hessian and tension.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

local notation "D" => partialDeriv (n:=2)

/-- Literally the two real coordinates in the Euclidean target. -/
def targetVector (a b:ℝ):Plane:=microscopicEuclideanCLM (a,b)

@[simp] theorem targetVector_zero (a b:ℝ):targetVector a b 0=a:=by
  simp [targetVector,microscopicEuclideanCLM,stdBasis]

@[simp] theorem targetVector_one (a b:ℝ):targetVector a b 1=b:=by
  simp [targetVector,microscopicEuclideanCLM,stdBasis]

def targetMap (x y:OrbitPlane→ℝ)(p:OrbitPlane):Plane:=
  targetVector (x p) (y p)

def targetMapD (x y:OrbitPlane→ℝ)(i:Fin 2)(p:OrbitPlane):Plane:=
  targetVector (orbitD i x p) (orbitD i y p)

theorem targetMap_smooth {x y:OrbitPlane→ℝ}(hx:ContDiff ℝ ∞ x)(hy:ContDiff ℝ ∞ y):
    ContDiff ℝ ∞ (targetMap x y):=
  microscopicEuclideanCLM.contDiff.comp (hx.prodMk hy)

theorem targetDerivative_vector (f:Plane→ℝ)(z:Plane)(a b:ℝ):
    targetDerivative f z (targetVector a b)=D 0 f z*a+D 1 f z*b:=by
  unfold targetDerivative
  simp only [Fin.sum_univ_two,targetVector_zero,targetVector_one]

theorem targetDerivative_eq_fderiv (f:Plane→ℝ)(z v:Plane):
    targetDerivative f z v=fderiv ℝ f z v:=by
  have H:targetVector (v 0) (v 1)=v:=by
    ext i;fin_cases i <;> simp
  rw [←H]
  rw [targetDerivative_vector]
  unfold targetVector microscopicEuclideanCLM partialDeriv
  simp
  ring

/-- First orbit derivative of a scalar pullback, in the target coordinates. -/
theorem targetMap_first {x y:OrbitPlane→ℝ}{p:OrbitPlane}
    (hx:DifferentiableAt ℝ x p)(hy:DifferentiableAt ℝ y p)
    {f:Plane→ℝ}(hf:DifferentiableAt ℝ f (targetMap x y p))(i:Fin 2):
    orbitD i (f∘targetMap x y) p=D 0 f (targetMap x y p)*orbitD i x p+
      D 1 f (targetMap x y p)*orbitD i y p:=by
  have H:HasFDerivAt (targetMap x y)
      (microscopicEuclideanCLM.comp ((fderiv ℝ x p).prod (fderiv ℝ y p))) p:=
    microscopicEuclideanCLM.hasFDerivAt.comp p (hx.hasFDerivAt.prodMk hy.hasFDerivAt)
  have A:=hf.hasFDerivAt.comp p H
  unfold orbitD
  rw [A.fderiv]
  change fderiv ℝ f (targetMap x y p)
      (targetVector (fderiv ℝ x p (planarBasis i)) (fderiv ℝ y p (planarBasis i)))=_
  rw [←targetDerivative_eq_fderiv,targetDerivative_vector]

theorem targetPartial_smoothOn {f:Plane→ℝ}(hf:ContDiffOn ℝ ∞ f targetPositive)(i:Fin 2):
    ContDiffOn ℝ ∞ (D i f) targetPositive:=
  (hf.fderiv_of_isOpen (m:=∞) targetPositive_open (by simp)).clm_apply contDiffOn_const

private def targetPartialHessian (f:Plane→ℝ)(z:Plane):Matrix (Fin 2) (Fin 2) ℝ:=
  fun a b=>D a (D b f) z

private theorem targetMap_second {x y:OrbitPlane→ℝ}(hx:ContDiff ℝ ∞ x)(hy:ContDiff ℝ ∞ y)
    {p:OrbitPlane}(hp:0<x p){f:Plane→ℝ}(hf:ContDiffOn ℝ ∞ f targetPositive)(i:Fin 2):
    orbitD i (orbitD i (f∘targetMap x y)) p=
      targetQuadratic (targetPartialHessian f (targetMap x y p)) (targetMapD x y i p)+
        D 0 f (targetMap x y p)*orbitD i (orbitD i x) p+
        D 1 f (targetMap x y p)*orbitD i (orbitD i y) p:=by
  let Φ:=targetMap x y
  have phis:ContDiff ℝ ∞ Φ:=targetMap_smooth hx hy
  have phid:DifferentiableAt ℝ Φ p:=phis.differentiable (by simp) p
  have Φpos(q:OrbitPlane)(hq:0<x q):Φ q∈targetPositive:=by
    change 0<targetVector (x q) (y q) 0
    simpa only [targetVector_zero] using hq
  have E:orbitD i (f∘Φ)=ᶠ[𝓝 p] fun q=>D 0 f (Φ q)*orbitD i x q+D 1 f (Φ q)*orbitD i y q:=by
    filter_upwards [hx.continuous.continuousAt.tendsto.eventually (lt_mem_nhds hp)] with q hq
    exact targetMap_first (hx.differentiable (by simp) q) (hy.differentiable (by simp) q)
      ((hf.contDiffAt (targetPositive_open.mem_nhds (Φpos q hq))).differentiableAt (by simp)) i
  have dDf(j:Fin 2):DifferentiableAt ℝ (D j f) (Φ p):=
    ((targetPartial_smoothOn hf j).contDiffAt (targetPositive_open.mem_nhds (Φpos p hp))).differentiableAt (by simp)
  have DX:DifferentiableAt ℝ (orbitD i x) p:=
    (directional_contDiffAt (n:=1) (planarBasis i) (hx.contDiffAt.of_le (by simp))).differentiableAt (by simp)
  have DY:DifferentiableAt ℝ (orbitD i y) p:=
    (directional_contDiffAt (n:=1) (planarBasis i) (hy.contDiffAt.of_le (by simp))).differentiableAt (by simp)
  have A(j:Fin 2):orbitD i (fun q=>D j f (Φ q)) p=
      D 0 (D j f) (Φ p)*orbitD i x p+D 1 (D j f) (Φ p)*orbitD i y p:=
    targetMap_first (hx.differentiable (by simp) p) (hy.differentiable (by simp) p) (dDf j) i
  change directional (planarBasis i) (orbitD i (f∘Φ)) p=_
  have h0:DifferentiableAt ℝ (fun q=>D 0 f (Φ q)) p:=(dDf 0).comp p phid
  have h1:DifferentiableAt ℝ (fun q=>D 1 f (Φ q)) p:=(dDf 1).comp p phid
  have h0x:DifferentiableAt ℝ (fun q=>D 0 f (Φ q)*orbitD i x q) p:=h0.mul DX
  have h1y:DifferentiableAt ℝ (fun q=>D 1 f (Φ q)*orbitD i y q) p:=h1.mul DY
  rw [directional_congr _ E,directional_add_real _ h0x h1y,directional_mul_real _ h0 DX,
    directional_mul_real _ h1 DY]
  change orbitD i (fun q=>D 0 f (Φ q)) p*orbitD i x p+D 0 f (Φ p)*orbitD i (orbitD i x) p+
    (orbitD i (fun q=>D 1 f (Φ q)) p*orbitD i y p+D 1 f (Φ p)*orbitD i (orbitD i y) p)=_
  rw [A,A]
  unfold targetQuadratic targetPartialHessian targetMapD
  simp only [Fin.sum_univ_two,targetVector_zero,targetVector_one]
  ring

private theorem targetMap_lap_euclidean (μ:ℝ)(k l x y:OrbitPlane→ℝ)
    (hx:ContDiff ℝ ∞ x)(hy:ContDiff ℝ ∞ y){p:OrbitPlane}(hp:0<x p)
    {f:Plane→ℝ}(hf:ContDiffOn ℝ ∞ f targetPositive):
    lap μ k l (f∘targetMap x y) p=
      scale k p*(μ⁻¹^2*targetQuadratic (targetPartialHessian f (targetMap x y p)) (targetMapD x y 0 p)+
        targetQuadratic (targetPartialHessian f (targetMap x y p)) (targetMapD x y 1 p))+
        D 0 f (targetMap x y p)*lap μ k l x p+D 1 f (targetMap x y p)*lap μ k l y p:=by
  have hpos:targetMap x y p∈targetPositive:=by
    change 0<targetVector (x p) (y p) 0
    simpa only [targetVector_zero] using hp
  have fd:= (hf.contDiffAt (targetPositive_open.mem_nhds hpos)).differentiableAt (by simp)
  have A(i:Fin 2):orbitD i (f∘targetMap x y) p=D 0 f (targetMap x y p)*orbitD i x p+
      D 1 f (targetMap x y p)*orbitD i y p:=
    targetMap_first (hx.differentiable (by simp) p) (hy.differentiable (by simp) p) fd i
  have B(i:Fin 2):=targetMap_second hx hy hp hf i
  unfold lap conformalLaplacian conformalDot dxConformal dyConformal
  change scale k p*(μ⁻¹^2*orbitD 0 (orbitD 0 (f∘targetMap x y)) p+
    orbitD 1 (orbitD 1 (f∘targetMap x y)) p+
    (μ⁻¹^2*(orbitD 0 l p*orbitD 0 (f∘targetMap x y) p)+
      orbitD 1 l p*orbitD 1 (f∘targetMap x y) p))=
    scale k p*(μ⁻¹^2*targetQuadratic (targetPartialHessian f (targetMap x y p)) (targetMapD x y 0 p)+
      targetQuadratic (targetPartialHessian f (targetMap x y p)) (targetMapD x y 1 p))+
      D 0 f (targetMap x y p)*(scale k p*(μ⁻¹^2*orbitD 0 (orbitD 0 x) p+orbitD 1 (orbitD 1 x) p+
        (μ⁻¹^2*(orbitD 0 l p*orbitD 0 x p)+orbitD 1 l p*orbitD 1 x p)))+
      D 1 f (targetMap x y p)*(scale k p*(μ⁻¹^2*orbitD 0 (orbitD 0 y) p+orbitD 1 (orbitD 1 y) p+
        (μ⁻¹^2*(orbitD 0 l p*orbitD 0 y p)+orbitD 1 l p*orbitD 1 y p)))
  rw [B,B,A,A]
  ring

/-- The actual weighted trace of the covariant target derivatives. -/
def targetConnectionTrace (μ:ℝ)(k x y:OrbitPlane→ℝ)(p:OrbitPlane)(a:Fin 2):ℝ :=
  scale k p *
    (μ⁻¹^2*targetQuadratic (fun i j=>targetChristoffel (targetMap x y p) a i j) (targetMapD x y 0 p)+
      targetQuadratic (fun i j=>targetChristoffel (targetMap x y p) a i j) (targetMapD x y 1 p))

def targetTension (μ:ℝ)(k l x y:OrbitPlane→ℝ)(p:OrbitPlane):Plane :=
  targetVector (lap μ k l x p+targetConnectionTrace μ k x y p 0)
    (lap μ k l y p+targetConnectionTrace μ k x y p 1)

/-- The genuine weighted chain rule for a target scalar. -/
theorem targetMap_weighted_chain (μ:ℝ)(k l x y:OrbitPlane→ℝ)
    (hx:ContDiff ℝ ∞ x)(hy:ContDiff ℝ ∞ y){p:OrbitPlane}(hp:0<x p)
    {f:Plane→ℝ}(hf:ContDiffOn ℝ ∞ f targetPositive):
    lap μ k l (f∘targetMap x y) p=
      scale k p*(μ⁻¹^2*targetQuadratic (targetHessian f (targetMap x y p)) (targetMapD x y 0 p)+
        targetQuadratic (targetHessian f (targetMap x y p)) (targetMapD x y 1 p))+
        targetDerivative f (targetMap x y p) (targetTension μ k l x y p):=by
  rw [targetMap_lap_euclidean μ k l x y hx hy hp hf]
  unfold targetTension targetConnectionTrace targetHessian
  rw [targetDerivative_vector]
  unfold targetQuadratic targetPartialHessian
  simp only [Fin.sum_univ_two]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
