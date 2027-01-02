/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannCriticalRates
import Mathlib.Tactic

/-! # Real pullback of the two-pole target Hessian bound

The metric and target covector contractions use the actual
orthonormal differential matrix, including its modulus factor.
The chain rule and tension give the literal lower bound without a
critical-point hypothesis. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

def ef2NativeTargetPotential (S : Space) (T : GlobalTwist S) : Plane→ℝ :=
  targetPotential (relativeAxisTwistValue T true) (relativeAxisTwistValue T false)

def ef2NativePotential (S : Space) (T : GlobalTwist S) : OrbitPlane→ℝ :=
  ef2NativeTargetPotential S T∘nativeHyperbolicMap S T

def ef2NativeN (S : Space) (T : GlobalTwist S) (p : OrbitPlane) : EF2Vec :=
  ef2TargetFrameGradient (ef2NativeTargetPotential S T) (nativeHyperbolicMap S T p)

theorem ef2NativeTargetPotential_C2 (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (hp : p∈Exterior) :
    ContDiffAt ℝ 2 (ef2NativeTargetPotential S T) (nativeHyperbolicMap S T p) :=
  ((targetPotential_smoothOn _ _).contDiffAt
    (targetPositive_open.mem_nhds (nativeHyperbolicMap_positive S T hp))).of_le (by simp)

theorem ef2NativePotential_C2 (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (hp : p∈Exterior) :
    ContDiffAt ℝ 2 (ef2NativePotential S T) p :=
  (ef2NativeTargetPotential_C2 S T hp).comp p ((nativeHyperbolicMap_smooth S T).contDiffAt.of_le (by simp))

theorem ef2NativeN_norm_lt (S : Space) (T : GlobalTwist S) (hJ : T.J≠0)
    {p : OrbitPlane} (hp : p∈Exterior) : ∑ a,(ef2NativeN S T p a)^2<1 := by
  have hz:0<nativeHyperbolicMap S T p 0:=nativeHyperbolicMap_positive S T hp
  have hcd:relativeAxisTwistValue T true≠relativeAxisTwistValue T false:=by
    simp [relativeAxisTwistValue,relativeAxisSign]
    intro h
    exact hJ (by linarith)
  unfold ef2NativeN ef2NativeTargetPotential
  rw [ef2TargetFrameGradient_norm _ hz]
  exact targetPotential_gradient_lt_one _ _ hcd hz

theorem ef2NativeN_dot (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (hp : p∈Exterior) (i : Fin 2) :
    let F:=nativeAreaFields S T
    ef2TargetDot (ef2ActualDiff S.μ F p) (ef2NativeN S T p) i=
      ef2OrbitUnit S.μ F.k p i*orbitD i (ef2NativePotential S T) p :=
  ef2NativeTargetDot S T hp ((ef2NativeTargetPotential_C2 S T hp).differentiableAt (by norm_num)) i

private theorem ef2NativeMetricDir (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (hp : p∈Exterior) (i : Fin 2) :
    let F:=nativeAreaFields S T
    (ef2OrbitUnit S.μ F.k p i)^2*
      targetQuadratic (targetMetric (nativeHyperbolicMap S T p)) (nativeHyperbolicMapD S T i p)=
      ∑ a,(ef2ActualDiff S.μ F p a i)^2 := by
  let F:=nativeAreaFields S T
  have hv:0<S.V p:=V_pos S hp
  dsimp only
  rw [targetQuadratic_metric]
  simp only [nativeHyperbolicMap,nativeHyperbolicMapD,targetMap,targetMapD,targetVector_zero,targetVector_one,
    nativeTargetX_partial_log S T hp,nativeTargetX,ef2ActualDiff,Fin.sum_univ_two,
    Fin.isValue,ite_true,Fin.reduceEq,ite_false,rotationComponent,Bochner.d]
  dsimp only [nativeAreaFields]
  field_simp [hv.ne']

private theorem ef2NativeDerivativeDir (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (hp : p∈Exterior) (i : Fin 2) :
    let F:=nativeAreaFields S T
    ef2OrbitUnit S.μ F.k p i*targetDerivative (ef2NativeTargetPotential S T)
      (nativeHyperbolicMap S T p) (nativeHyperbolicMapD S T i p)=
      ef2TargetDot (ef2ActualDiff S.μ F p) (ef2NativeN S T p) i := by
  let F:=nativeAreaFields S T
  dsimp only
  rw [ef2NativeN_dot S T hp i]
  congr 1
  unfold ef2NativePotential nativeHyperbolicMapD targetMapD
  rw [targetDerivative_vector]
  symm
  exact targetMap_first ((nativeTargetX_smooth S).differentiable (by simp) p)
    (T.smooth.differentiable (by simp) p)
    ((ef2NativeTargetPotential_C2 S T hp).differentiableAt (by norm_num)) i

private theorem ef2NativeDerivativeTension (S : Space) (T : GlobalTwist S) (p : OrbitPlane) :
    targetDerivative (ef2NativeTargetPotential S T) (nativeHyperbolicMap S T p) ((S.V p)^2 • stdBasis 0)=
      ef2NativeN S T p 0 := by
  rw [targetDerivative_eq_fderiv,map_smul,smul_eq_mul]
  simp only [ef2NativeN,ef2TargetFrameGradient,nativeHyperbolicMap,targetMap,targetVector_zero,nativeTargetX,partialDeriv]

theorem ef2NativePotential_lap_lower (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (hp : p∈Exterior) :
    let F:=nativeAreaFields S T
    let A:=ef2ActualDiff S.μ F p
    let n:=ef2NativeN S T p
    let lam:=2*S.Λ/(S.V p)^2;
    -(ef2MatrixNormSq A-∑ k,(ef2TargetDot A n k)^2)-
      2*lam*(∑ a,n a*ef2ActualTensionDirection a)≤
      2*Bochner.lap S.μ F.k (logDensity F) (ef2NativePotential S T) p := by
  let F:=nativeAreaFields S T
  let A:=ef2ActualDiff S.μ F p
  let n:=ef2NativeN S T p
  let lam:=2*S.Λ/(S.V p)^2
  let r:=ef2OrbitUnit S.μ F.k p
  let Φ:=nativeHyperbolicMap S T p
  let f:=ef2NativeTargetPotential S T
  let D:=fun i=>nativeHyperbolicMapD S T i p
  have hz:0<Φ 0:=nativeHyperbolicMap_positive S T hp
  have H (i:Fin 2): -(1/2:ℝ)*(targetQuadratic (targetMetric Φ) (D i)-
      (targetDerivative f Φ (D i))^2)≤targetQuadratic (targetHessian f Φ) (D i):=
    targetPotential_hessian_ge _ _ hz (D i)
  have B (i:Fin 2): -(∑ a,(A a i)^2)+(ef2TargetDot A n i)^2≤
      2*(r i)^2*targetQuadratic (targetHessian f Φ) (D i):=by
    have K:=mul_le_mul_of_nonneg_left (H i) (mul_nonneg (by norm_num:0≤(2:ℝ)) (sq_nonneg (r i)))
    have M: (r i)^2*targetQuadratic (targetMetric Φ) (D i)=∑ a,(A a i)^2:=ef2NativeMetricDir S T hp i
    have P:(r i)*targetDerivative f Φ (D i)=ef2TargetDot A n i:=ef2NativeDerivativeDir S T hp i
    calc
      _= -((r i)^2*targetQuadratic (targetMetric Φ) (D i))+
          ((r i)*targetDerivative f Φ (D i))^2:=by rw [M,P]
      _=(2*(r i)^2)*(-(1/2:ℝ)*(targetQuadratic (targetMetric Φ) (D i)-(targetDerivative f Φ (D i))^2)):=by ring
      _≤_:=K
  have L:Bochner.lap S.μ F.k (logDensity F) (ef2NativePotential S T) p=
      (r 0)^2*targetQuadratic (targetHessian f Φ) (D 0)+
        (r 1)^2*targetQuadratic (targetHessian f Φ) (D 1)-lam*n 0:=by
    change Bochner.lap S.μ F.k (logDensity F) (f∘nativeHyperbolicMap S T) p=_
    have hf:ContDiffOn ℝ ∞ f targetPositive:=targetPotential_smoothOn _ _
    rw [nativeHyperbolic_weighted_chain S T hp (f:=f) hf]
    change scale F.k p*(S.μ⁻¹^2*targetQuadratic (targetHessian f Φ) (D 0)+
      targetQuadratic (targetHessian f Φ) (D 1))-lam*targetDerivative (ef2NativeTargetPotential S T)
        (nativeHyperbolicMap S T p) ((S.V p)^2 • stdBasis 0)=_
    rw [ef2NativeDerivativeTension]
    change _=r 0^2*targetQuadratic (targetHessian f Φ) (D 0)+r 1^2*targetQuadratic (targetHessian f Φ) (D 1)-lam*ef2NativeN S T p 0
    unfold r ef2OrbitUnit
    simp only [Fin.isValue,ite_true,Fin.reduceEq,ite_false,ef2Scale_eq]
    ring
  change -(ef2MatrixNormSq A-∑ k,(ef2TargetDot A n k)^2)-
      2*lam*(∑ a,n a*ef2ActualTensionDirection a)≤_
  rw [L]
  simp only [ef2MatrixNormSq,Fin.sum_univ_two,ef2ActualTensionDirection,Fin.isValue,ite_true,Fin.reduceEq,
    ite_false,mul_zero,mul_one,add_zero] at *
  linarith only [B 0,B 1]

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
end
