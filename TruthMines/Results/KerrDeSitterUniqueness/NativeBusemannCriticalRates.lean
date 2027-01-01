/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannCriticalFrame
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannAxisFormula
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.BernsteinJetNorms
import Mathlib.Tactic

/-! # Derivatives of the actual frame energy and target pullback

The target Hessian contraction is the actual derivative of the
energy, not an independent compatibility assumption. The target
covector contraction is the ordinary chain rule in these frames.
-/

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
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

theorem ef2NativeEnergy_components_germ (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (hp : p∈Exterior) :
    let F:=nativeAreaFields S T
    ef2ActualEnergy S.μ F=ᶠ[𝓝 p]
      fun q=>4*gradSq S.μ F.k (logRadius F) q+spinSq S.μ F q := by
  let F:=nativeAreaFields S T
  change ef2ActualEnergy S.μ F=ᶠ[𝓝 p] _
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq
  rw [ef2ActualEnergy,energy_eq_components S.μ F ((V_smooth S).differentiable (by simp) q) (V_pos S hq)]
  ring

private theorem ef2NativeLogRadius_C3 (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (hp : p∈Exterior) :
    ContDiffAt ℝ 3 (logRadius (nativeAreaFields S T)) p :=
  ((V_smooth S).contDiffAt.of_le (by simp)).log (V_pos S hp).ne'

private theorem ef2NativeK_C2 (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (hp : p∈Exterior) :
    ContDiffAt ℝ 2 (nativeAreaFields S T).k p :=
  (S.a_smooth.contDiffAt.of_le (by simp)).add ((ef2NativeLogRadius_C3 S T hp).of_le (by norm_num))

private theorem ef2NativeGradSq_C2 (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (hp : p∈Exterior) :
    let F:=nativeAreaFields S T
    ContDiffAt ℝ 2 (gradSq S.μ F.k (logRadius F)) p := by
  exact (scale_C (ef2NativeK_C2 S T hp)).mul
    (cd_dot S.μ (n:=2) (ef2NativeLogRadius_C3 S T hp) (ef2NativeLogRadius_C3 S T hp))

private theorem ef2NativeSpinSq_C2 (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (hp : p∈Exterior) :
    ContDiffAt ℝ 2 (spinSq S.μ (nativeAreaFields S T)) p := by
  let F:=nativeAreaFields S T
  have Y3:ContDiffAt ℝ 3 F.twist p:=T.smooth.contDiffAt.of_le (by simp)
  have V2:ContDiffAt ℝ 2 F.axial p:=(V_smooth S).contDiffAt.of_le (by simp)
  unfold spinSq rotationSq
  exact (scale_C (ef2NativeK_C2 S T hp)).mul
    ((cd_dot S.μ (n:=2) Y3 Y3).div (V2.pow 4) (pow_ne_zero _ (V_pos S hp).ne'))

theorem ef2NativeEnergy_C2 (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (hp : p∈Exterior) :
    ContDiffAt ℝ 2 (ef2ActualEnergy S.μ (nativeAreaFields S T)) p :=
  ((contDiffAt_const.mul (ef2NativeGradSq_C2 S T hp)).add (ef2NativeSpinSq_C2 S T hp)).congr_of_eventuallyEq
    (ef2NativeEnergy_components_germ S T hp)

/-- True differential energy/Hessian contraction in each actual
domain orthonormal direction. -/
theorem ef2NativeEnergy_rate (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (hp : p∈Exterior)
    (i : Fin 2) :
    let F:=nativeAreaFields S T
    ef2OrbitUnit S.μ F.k p i*orbitD i (ef2ActualEnergy S.μ F) p/2=
      ef2CriticalContraction (ef2ActualDiff S.μ F p) (ef2ActualHessian S.μ F p) i := by
  let F:=nativeAreaFields S T
  let w:=logRadius F
  have hv:0<F.axial p:=V_pos S hp
  have hk: DifferentiableAt ℝ F.k p:=(ef2NativeK_C2 S T hp).differentiableAt (by norm_num)
  have hw:ContDiffAt ℝ 2 w p:=(ef2NativeLogRadius_C3 S T hp).of_le (by norm_num)
  have hY:ContDiffAt ℝ 2 F.twist p:=T.smooth.contDiffAt.of_le (by simp)
  have hV:DifferentiableAt ℝ F.axial p:=(V_smooth S).differentiable (by simp) p
  have hP: DifferentiableAt ℝ (gradSq S.μ F.k w) p:=
    (ef2NativeGradSq_C2 S T hp).differentiableAt (by norm_num)
  have hB: DifferentiableAt ℝ (spinSq S.μ F) p:=
    (ef2NativeSpinSq_C2 S T hp).differentiableAt (by norm_num)
  have rateP (j:Fin 2): orbitD j (gradSq S.μ F.k w) p=
      2*scale F.k p*Bochner.dot S.μ
        (fun b=>orbitHess (conformalBase S.μ F.k) w j b p) (d w p) := by
    change orbitD j (pairing S.μ F w w) p=_
    rw [d_pairing S.μ_pos.ne' hk hw hw]
    unfold Bochner.dot
    ring
  have rateE (j:Fin 2):orbitD j (ef2ActualEnergy S.μ F) p=
      4*orbitD j (gradSq S.μ F.k w) p+orbitD j (spinSq S.μ F) p:=by
    change directional (planarBasis j) _ p=_
    rw [directional_congr _ (ef2NativeEnergy_components_germ S T hp)]
    exact orbitD_linear 4 hP hB j
  change ef2OrbitUnit S.μ F.k p i*orbitD i (ef2ActualEnergy S.μ F) p/2=
    ef2CriticalContraction (ef2ActualDiff S.μ F p) (ef2ActualHessian S.μ F p) i
  rw [rateE,rateP,spinSq_rate S.μ_pos.ne' hk hV hY hv]
  fin_cases i <;>
    simp only [ef2CriticalContraction,ef2ActualDiff,ef2ActualHessian,ef2OrbitUnit,spinHess,
      Fin.sum_univ_two,Fin.isValue,ite_true,Fin.reduceEq,ite_false,ef2Scale_eq,rotationComponent,Bochner.dot,d,w] <;>
    field_simp [hv.ne',S.μ_pos.ne'] <;> ring

/-- Components of the target gradient in the hyperbolic orthonormal
frame X∂X,X∂Y. -/
def ef2TargetFrameGradient (f : Plane→ℝ) (z : Plane) : EF2Vec :=
  fun a=>z 0*partialDeriv (n:=2) a f z

theorem ef2TargetFrameGradient_norm (f : Plane→ℝ) {z : Plane} (hz : 0<z 0) :
    ∑ a,(ef2TargetFrameGradient f z a)^2=targetGradientPair f f z := by
  rw [targetGradientPair_eq f f hz]
  simp [ef2TargetFrameGradient,Fin.sum_univ_two]
  ring

theorem ef2NativeTargetDot (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (hp : p∈Exterior)
    {f : Plane→ℝ} (hf : DifferentiableAt ℝ f (nativeHyperbolicMap S T p)) (i : Fin 2) :
    let F:=nativeAreaFields S T
    ef2TargetDot (ef2ActualDiff S.μ F p) (ef2TargetFrameGradient f (nativeHyperbolicMap S T p)) i=
      ef2OrbitUnit S.μ F.k p i*orbitD i (f∘nativeHyperbolicMap S T) p := by
  let F:=nativeAreaFields S T
  have hv:0<S.V p:=V_pos S hp
  have H:=targetMap_first ((nativeTargetX_smooth S).differentiable (by simp) p)
    (T.smooth.differentiable (by simp) p) hf i
  change orbitD i (f∘nativeHyperbolicMap S T) p=_
    at H
  rw [nativeTargetX_partial_log S T hp] at H
  change ef2TargetDot (ef2ActualDiff S.μ F p) (ef2TargetFrameGradient f (nativeHyperbolicMap S T p)) i=_
  rw [H]
  simp only [ef2TargetDot,ef2ActualDiff,ef2TargetFrameGradient,Fin.sum_univ_two,
    Fin.isValue,ite_true,Fin.reduceEq,ite_false,rotationComponent,d,nativeHyperbolicMap,targetMap,targetVector_zero,nativeTargetX]
  dsimp only [F,nativeAreaFields]
  field_simp [hv.ne']

theorem ef2NativeGradientNorm (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (i : Fin 2)
    (g : OrbitPlane→ℝ) :
    (ef2OrbitUnit S.μ (nativeAreaFields S T).k p i)^2*(orbitD i g p)^2=
      scale (nativeAreaFields S T).k p*(if i=0 then S.μ⁻¹^2 else 1)*(orbitD i g p)^2 := by
  rw [ef2Scale_eq]
  unfold ef2OrbitUnit
  split <;> ring

theorem ef2NativeGradSq_sum (S : Space) (T : GlobalTwist S) (p : OrbitPlane) (g : OrbitPlane→ℝ) :
    gradSq S.μ (nativeAreaFields S T).k g p=
      ∑ i,(ef2OrbitUnit S.μ (nativeAreaFields S T).k p i*orbitD i g p)^2 := by
  simp only [mul_pow,ef2NativeGradientNorm,Fin.sum_univ_two,Fin.isValue,ite_true,Fin.reduceEq,ite_false]
  unfold gradSq
  simp only [dot_forms,Bochner.dot,d]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
end
