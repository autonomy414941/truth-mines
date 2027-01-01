/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTargetWeightedChain
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAreaOpticalTensor
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.TargetBochner
import Mathlib.Tactic

/-! # Weighted tension of the actual reduced vacuum fields

The target map is (V²,Y). The two already established weighted field
equations, in the genuine area conformal metric, supply its tension
(-2Λ,0) = -(2Λ/V²)e₁. The target weighted chain rule then has precisely
the connection correction and tension term, with no curvature premise.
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
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

local notation "D" => partialDeriv (n:=2)

def nativeTargetX (S:Space)(p:OrbitPlane):ℝ := (S.V p)^2

def nativeHyperbolicMap (S:Space)(T:GlobalTwist S)(p:OrbitPlane):Plane :=
  targetMap (nativeTargetX S) T.Y p

def nativeHyperbolicMapD (S:Space)(T:GlobalTwist S)(i:Fin 2)(p:OrbitPlane):Plane :=
  targetMapD (nativeTargetX S) T.Y i p

theorem nativeTargetX_smooth (S:Space):ContDiff ℝ ∞ (nativeTargetX S):=
  (V_smooth S).pow 2

theorem nativeHyperbolicMap_positive (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    nativeHyperbolicMap S T p∈targetPositive:=by
  change 0<targetVector (nativeTargetX S p) (T.Y p) 0
  rw [targetVector_zero]
  exact sq_pos_of_pos (V_pos S hp)

theorem nativeHyperbolicMap_smooth (S:Space)(T:GlobalTwist S):
    ContDiff ℝ ∞ (nativeHyperbolicMap S T):=targetMap_smooth (nativeTargetX_smooth S) T.smooth

theorem nativeTargetX_partial_log (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior)(i:Fin 2):
    orbitD i (nativeTargetX S) p=
      2*nativeTargetX S p*orbitD i (logRadius (nativeAreaFields S T)) p:=by
  have v0:0<S.V p:=V_pos S hp
  have Vd: DifferentiableAt ℝ S.V p:=(V_smooth S).differentiable (by simp) p
  have hX:HasDerivAt (fun s:ℝ=>s^2) (2*S.V p) (S.V p):=by
    simpa using hasDerivAt_pow 2 (S.V p)
  change directional (planarBasis i) (fun p=> (S.V p)^2) p=
    2*(S.V p)^2*directional (planarBasis i) (fun p=>Real.log (S.V p)) p
  rw [dir_chain Vd hX,dir_chain Vd (Real.hasDerivAt_log v0.ne')]
  field_simp [v0.ne']

theorem nativeTargetX_lap (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    let F:=nativeAreaFields S T
    Bochner.lap S.μ F.k (logDensity F) (nativeTargetX S) p=
      4*nativeTargetX S p*gradSq S.μ F.k (logRadius F) p-2*S.Λ-
        nativeTargetX S p*spinSq S.μ F p:=by
  dsimp only
  let F:=nativeAreaFields S T
  let w:=logRadius F
  have v0:0<S.V p:=V_pos S hp
  have u0:0<S.U p:=U_pos S hp
  have w2:ContDiffAt ℝ 2 w p:=((V_smooth S).contDiffAt.of_le (by simp)).log v0.ne'
  have hd:DifferentiableAt ℝ (orbitRadius F) p:=
    ((U_smooth S).mul (V_smooth S)).differentiable (by simp) p
  have hn:orbitRadius F p≠0:=mul_ne_zero u0.ne' v0.ne'
  have OO:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have Xeq:nativeTargetX S=ᶠ[𝓝 p] expWeight 2 w:=by
    filter_upwards [OO.mem_nhds hp] with q hq
    change (S.V q)^2=Real.exp (2*Real.log (S.V q))
    rw [show 2*Real.log (S.V q)=Real.log ((S.V q)^2) by rw [Real.log_pow];norm_num,
      Real.exp_log (pow_pos (V_pos S hq) 2)]
  have E:expWeight 2 w p=nativeTargetX S p:=Xeq.eq_of_nhds.symm
  calc
    Bochner.lap S.μ F.k (logDensity F) (nativeTargetX S) p=
        4*nativeTargetX S p*gradSq S.μ F.k w p+
          2*nativeTargetX S p*Bochner.lap S.μ F.k (logDensity F) w p:=by
      rw [lap_congr S.μ F.k (logDensity F) Xeq,lap_eq_drift hd hn,expWeight_drift S.μ 2 _ w2,E,
        lap_eq_drift hd hn]
      unfold gradSq
      ring
    _=_:=by
      rw [log_lap OO (nativeAreaFields_solves S T) hp]
      change _=4*(S.V p)^2*gradSq S.μ F.k w p-2*S.Λ-(S.V p)^2*spinSq S.μ F p
      change 4*(S.V p)^2*gradSq S.μ F.k w p+2*(S.V p)^2*(-S.Λ/(S.V p)^2-spinSq S.μ F p/2)=_
      field_simp [v0.ne']
      ring

theorem targetChristoffel_quad_zero {z:Plane}(hz:0<z 0)(v:Plane):
    targetQuadratic (fun i j=>targetChristoffel z 0 i j) v= (-(v 0)^2+(v 1)^2)/(z 0):=by
  unfold targetQuadratic
  simp_rw [targetChristoffel_components hz]
  simp [Fin.sum_univ_two]
  ring

theorem targetChristoffel_quad_one {z:Plane}(hz:0<z 0)(v:Plane):
    targetQuadratic (fun i j=>targetChristoffel z 1 i j) v= -2*v 0*v 1/(z 0):=by
  unfold targetQuadratic
  simp_rw [targetChristoffel_components hz]
  simp [Fin.sum_univ_two]
  ring

private theorem native_connTrace_zero (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    let F:=nativeAreaFields S T
    targetConnectionTrace S.μ F.k (nativeTargetX S) T.Y p 0=
      -4*nativeTargetX S p*gradSq S.μ F.k (logRadius F) p+nativeTargetX S p*spinSq S.μ F p:=by
  dsimp only
  let F:=nativeAreaFields S T
  have hz:0<targetMap (nativeTargetX S) T.Y p 0:=nativeHyperbolicMap_positive S T hp
  unfold targetConnectionTrace
  rw [targetChristoffel_quad_zero hz,targetChristoffel_quad_zero hz]
  simp only [targetMap,targetMapD,targetVector_zero,targetVector_one]
  simp_rw [nativeTargetX_partial_log S T hp]
  unfold gradSq spinSq rotationSq conformalDot dxConformal dyConformal
  change scale F.k p*
    (S.μ⁻¹^2*((-(2*nativeTargetX S p*orbitD 0 (logRadius F) p)^2+(orbitD 0 T.Y p)^2)/(nativeTargetX S p))+
      (-(2*nativeTargetX S p*orbitD 1 (logRadius F) p)^2+(orbitD 1 T.Y p)^2)/(nativeTargetX S p))=_
  unfold nativeTargetX
  have v0:0<S.V p:=V_pos S hp
  change _= -4*(S.V p)^2*(scale F.k p*
    (S.μ⁻¹^2*(orbitD 0 (logRadius F) p*orbitD 0 (logRadius F) p)+
      orbitD 1 (logRadius F) p*orbitD 1 (logRadius F) p))+
    (S.V p)^2*(scale F.k p*((S.μ⁻¹^2*(orbitD 0 T.Y p*orbitD 0 T.Y p)+
      orbitD 1 T.Y p*orbitD 1 T.Y p)/(S.V p)^4))
  field_simp [v0.ne']
  ring

private theorem native_connTrace_one (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    let F:=nativeAreaFields S T
    targetConnectionTrace S.μ F.k (nativeTargetX S) T.Y p 1=
      -4*pairing S.μ F (logRadius F) F.twist p:=by
  dsimp only
  let F:=nativeAreaFields S T
  have hz:0<targetMap (nativeTargetX S) T.Y p 0:=nativeHyperbolicMap_positive S T hp
  unfold targetConnectionTrace
  rw [targetChristoffel_quad_one hz,targetChristoffel_quad_one hz]
  simp only [targetMap,targetMapD,targetVector_zero,targetVector_one]
  simp_rw [nativeTargetX_partial_log S T hp]
  unfold pairing conformalDot dxConformal dyConformal
  change scale F.k p*
    (S.μ⁻¹^2*((-2*(2*nativeTargetX S p*orbitD 0 (logRadius F) p)*orbitD 0 T.Y p)/(nativeTargetX S p))+
      -2*(2*nativeTargetX S p*orbitD 1 (logRadius F) p)*orbitD 1 T.Y p/(nativeTargetX S p))=_
  unfold nativeTargetX
  have v0:0<S.V p:=V_pos S hp
  change _= -4*(scale F.k p*(S.μ⁻¹^2*(orbitD 0 (logRadius F) p*orbitD 0 T.Y p)+
    orbitD 1 (logRadius F) p*orbitD 1 T.Y p))
  field_simp [v0.ne']
  ring

/-- The actual weighted tension of the reduced vacuum target map. -/
theorem nativeHyperbolic_tension (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    let F:=nativeAreaFields S T
    targetTension S.μ F.k (logDensity F) (nativeTargetX S) T.Y p=targetVector (-2*S.Λ) 0:=by
  dsimp only
  let F:=nativeAreaFields S T
  have OO:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have Y:=twist_lap OO (nativeAreaFields_solves S T) hp
  unfold targetTension
  rw [nativeTargetX_lap S T hp,native_connTrace_zero S T hp,native_connTrace_one S T hp]
  change targetVector (_+_) (Bochner.lap S.μ F.k (logDensity F) F.twist p+_)=_
  rw [Y]
  congr 1 <;> ring

/-- The actual weighted chain rule on the reduced orbit domain.
The final term is -λ dv(e₁), with e₁=X∂X and λ=2Λ/X. -/
theorem nativeHyperbolic_weighted_chain (S:Space)(T:GlobalTwist S)
    {p:OrbitPlane}(hp:p∈Exterior){f:Plane→ℝ}(hf:ContDiffOn ℝ ∞ f targetPositive):
    let F:=nativeAreaFields S T
    Bochner.lap S.μ F.k (logDensity F) (f∘nativeHyperbolicMap S T) p=
      scale F.k p*(S.μ⁻¹^2*targetQuadratic (targetHessian f (nativeHyperbolicMap S T p))
        (nativeHyperbolicMapD S T 0 p)+targetQuadratic (targetHessian f (nativeHyperbolicMap S T p))
        (nativeHyperbolicMapD S T 1 p))-
        (2*S.Λ/(S.V p)^2)*targetDerivative f (nativeHyperbolicMap S T p) ((S.V p)^2 • stdBasis 0):=by
  dsimp only
  let F:=nativeAreaFields S T
  change Bochner.lap S.μ F.k (logDensity F) (f∘targetMap (nativeTargetX S) T.Y) p=_
  rw [targetMap_weighted_chain S.μ F.k (logDensity F) (nativeTargetX S) T.Y
    (nativeTargetX_smooth S) T.smooth (sq_pos_of_pos (V_pos S hp)) hf,
    nativeHyperbolic_tension S T hp,targetDerivative_vector]
  have H:targetDerivative f (nativeHyperbolicMap S T p) ((S.V p)^2 • stdBasis 0)=
      D 0 f (nativeHyperbolicMap S T p)*(S.V p)^2:=by
    rw [targetDerivative_eq_fderiv,map_smul,smul_eq_mul]
    unfold partialDeriv
    ring
  rw [H]
  change _=scale F.k p*(S.μ⁻¹^2*targetQuadratic (targetHessian f (targetMap (nativeTargetX S) T.Y p))
        (targetMapD (nativeTargetX S) T.Y 0 p)+targetQuadratic (targetHessian f (targetMap (nativeTargetX S) T.Y p))
        (targetMapD (nativeTargetX S) T.Y 1 p))-
        (2*S.Λ/(S.V p)^2)*(D 0 f (targetMap (nativeTargetX S) T.Y p)*(S.V p)^2)
  field_simp [(V_pos S hp).ne']
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
