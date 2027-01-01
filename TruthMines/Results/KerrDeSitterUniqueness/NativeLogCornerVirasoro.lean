/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerMatchedNormalization
public import TruthMines.Results.KerrDeSitterUniqueness.ScalarEinsteinEquations
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerLaplacian
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import Mathlib.Tactic

/-! # Actual traceless conformal constraints on a logarithmic corner

The two original Einstein constraints are written as the trace-free
part of the physical density Hessian. The true corner Hessian has
first-order coordinate terms, canceled exactly by the logarithmic
radius in the conformal factor. No limiting regularity or static
asymptotic assertion is used.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual two independent trace-free Hessian combinations in
the logarithmic chart, including the coordinate curvature terms. -/
theorem logCornerPull_traceless_hessian (μ r0:ℝ)(left north:Bool){f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f (logCornerMap μ left north r0 z)):
    let m:=logCornerMap μ left north r0
    let X:=logCornerX r0 z
    let Y:=logCornerY r0 z
    let sx:=logCornerSign left
    let sy:=logCornerSign north
    let a:=d μ 0 (d μ 0 f) (m z)-d μ 1 (d μ 1 f) (m z)
    let b:=d μ 0 (d μ 1 f) (m z)
    orbD 0 (orbD 0 (f∘m)) z-orbD 1 (orbD 1 (f∘m)) z+2*orbD 0 (f∘m) z=
      (X^2-Y^2)*a+4*sx*sy*X*Y*b ∧
    orbD 0 (orbD 1 (f∘m)) z+orbD 1 (f∘m) z=
      X*Y*a+sx*sy*(Y^2-X^2)*b:=by
  let m:=logCornerMap μ left north r0
  let X:=logCornerX r0
  let Y:=logCornerY r0
  let sx:=logCornerSign left
  let sy:=logCornerSign north
  let a:=d μ 0 f∘m
  let b:=d μ 1 f∘m
  have ms:=logCornerMap_smooth μ left north r0
  have Xs:=logCornerX_smooth r0
  have Ys:=logCornerY_smooth r0
  have as:ContDiffAt ℝ ∞ a z:=(d_smoothAt μ 0 hf).comp z ms.contDiffAt
  have bs:ContDiffAt ℝ ∞ b z:=(d_smoothAt μ 1 hf).comp z ms.contDiffAt
  have ev:∀ᶠ w in 𝓝 z,DifferentiableAt ℝ f (m w):=
    ms.continuous.continuousAt.tendsto.eventually
      (((hf.of_le (by simp:(1:ℕ∞ω)≤∞)).eventually (by norm_num)).mono fun _ h=>h.differentiableAt (by norm_num))
  have H0:orbD 0 (f∘m)=ᶠ[𝓝 z] fun w=>-sx*(X w*a w)+(-sy)*(Y w*b w):=by
    filter_upwards [ev] with w hw
    have H:=(logCornerPull_gradient μ r0 left north hw).1
    change orbD 0 (f∘m) w= -(sx*X w)*a w-(sy*Y w)*b w at H
    rw [H]
    ring
  have H1:orbD 1 (f∘m)=ᶠ[𝓝 z] fun w=>-sx*(Y w*a w)+sy*(X w*b w):=by
    filter_upwards [ev] with w hw
    have H:=(logCornerPull_gradient μ r0 left north hw).2
    change orbD 1 (f∘m) w= -(sx*Y w)*a w+sy*X w*b w at H
    rw [H]
    ring
  have X0:orbD 0 X z= -X z:=(logCornerX_derivatives r0 z).1
  have X1:orbD 1 X z= -Y z:=(logCornerX_derivatives r0 z).2
  have Y0:orbD 0 Y z= -Y z:=(logCornerY_derivatives r0 z).1
  have Y1:orbD 1 Y z=X z:=(logCornerY_derivatives r0 z).2
  have D0:orbD 0 (orbD 0 (f∘m)) z=
      -sx*((-X z)*a z+X z*orbD 0 a z)+(-sy)*((-Y z)*b z+Y z*orbD 0 b z):=by
    rw [corner_orbD_germ H0 0,corner_orbD_linear
      ((Xs.contDiffAt.mul as).differentiableAt (by simp))
      ((Ys.contDiffAt.mul bs).differentiableAt (by simp)),
      corner_orbD_mul (Xs.differentiable (by simp) z) (as.differentiableAt (by simp)),
      corner_orbD_mul (Ys.differentiable (by simp) z) (bs.differentiableAt (by simp)),X0,Y0]
  have D1:orbD 1 (orbD 1 (f∘m)) z=
      -sx*(X z*a z+Y z*orbD 1 a z)+sy*((-Y z)*b z+X z*orbD 1 b z):=by
    rw [corner_orbD_germ H1 1,corner_orbD_linear
      ((Ys.contDiffAt.mul as).differentiableAt (by simp))
      ((Xs.contDiffAt.mul bs).differentiableAt (by simp)),
      corner_orbD_mul (Ys.differentiable (by simp) z) (as.differentiableAt (by simp)),
      corner_orbD_mul (Xs.differentiable (by simp) z) (bs.differentiableAt (by simp)),Y1,X1]
  have D01:orbD 0 (orbD 1 (f∘m)) z=
      -sx*((-Y z)*a z+Y z*orbD 0 a z)+sy*((-X z)*b z+X z*orbD 0 b z):=by
    rw [corner_orbD_germ H1 0,corner_orbD_linear
      ((Ys.contDiffAt.mul as).differentiableAt (by simp))
      ((Xs.contDiffAt.mul bs).differentiableAt (by simp)),
      corner_orbD_mul (Ys.differentiable (by simp) z) (as.differentiableAt (by simp)),
      corner_orbD_mul (Xs.differentiable (by simp) z) (bs.differentiableAt (by simp)),Y0,X0]
  obtain ⟨a0,a1⟩:=logCornerPull_gradient μ r0 left north
    ((d_smoothAt μ 0 hf).differentiableAt (by simp))
  obtain ⟨b0,b1⟩:=logCornerPull_gradient μ r0 left north
    ((d_smoothAt μ 1 hf).differentiableAt (by simp))
  change orbD 0 a z= -(sx*X z)*d μ 0 (d μ 0 f) (m z)-(sy*Y z)*d μ 1 (d μ 0 f) (m z) at a0
  change orbD 1 a z= -(sx*Y z)*d μ 0 (d μ 0 f) (m z)+sy*X z*d μ 1 (d μ 0 f) (m z) at a1
  change orbD 0 b z= -(sx*X z)*d μ 0 (d μ 1 f) (m z)-(sy*Y z)*d μ 1 (d μ 1 f) (m z) at b0
  change orbD 1 b z= -(sx*Y z)*d μ 0 (d μ 1 f) (m z)+sy*X z*d μ 1 (d μ 1 f) (m z) at b1
  rw [d_commute μ 1 0 hf] at a0 a1
  have sx2:sx^2=1:=logCornerSign_sq left
  have sy2:sy^2=1:=logCornerSign_sq north
  change orbD 0 (orbD 0 (f∘m)) z-orbD 1 (orbD 1 (f∘m)) z+2*orbD 0 (f∘m) z=
    (X z^2-Y z^2)*(d μ 0 (d μ 0 f) (m z)-d μ 1 (d μ 1 f) (m z))+
      4*sx*sy*X z*Y z*d μ 0 (d μ 1 f) (m z) ∧
    orbD 0 (orbD 1 (f∘m)) z+orbD 1 (f∘m) z=
      X z*Y z*(d μ 0 (d μ 0 f) (m z)-d μ 1 (d μ 1 f) (m z))+
        sx*sy*(Y z^2-X z^2)*d μ 0 (d μ 1 f) (m z)
  constructor
  · rw [D0,D1,a0,a1,b0,b1,H0.self_of_nhds]
    linear_combination (norm:=ring) (X z^2-Y z^2)*d μ 0 (d μ 0 f) (m z)*sx2-
      (X z^2-Y z^2)*d μ 1 (d μ 1 f) (m z)*sy2
  · rw [D01,a0,b0,H1.self_of_nhds]
    linear_combination (norm:=ring) X z*Y z*d μ 0 (d μ 0 f) (m z)*sx2-
      X z*Y z*d μ 1 (d μ 1 f) (m z)*sy2

private theorem d_orb0 (μ:ℝ)(f:OrbitPlane→ℝ)(p:OrbitPlane):
    d μ 0 f p=μ⁻¹*orbD 0 f p:=d0 μ f p

private theorem d_orb1 (μ:ℝ)(f:OrbitPlane→ℝ):
    d μ 1 f=orbD 1 f:=rfl

private theorem d_orb00 (μ:ℝ){f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)(p:OrbitPlane):
    d μ 0 (d μ 0 f) p=μ⁻¹^2*orbD 0 (orbD 0 f) p:=by
  rw [show d μ 0 f=(fun w=>μ⁻¹*orbD 0 f w) from funext (d_orb0 μ f),
    d_scale μ 0 _ ((orbD_smooth hf 0).differentiable (by simp) p),d_orb0]
  ring

private theorem d_orb01 (μ:ℝ)(f:OrbitPlane→ℝ)(p:OrbitPlane):
    d μ 0 (d μ 1 f) p=μ⁻¹*orbD 0 (orbD 1 f) p:=by rw [d_orb1,d_orb0]

/-- Physical density form of the original Virasoro tensor. -/
def cornerVirasoroTensor (μ:ℝ)(ρ σ a P Y:OrbitPlane→ℝ)(p:OrbitPlane)(i j:Fin 2):ℝ :=
  d μ i (d μ j ρ) p-d μ i σ p*d μ j ρ p-d μ j σ p*d μ i ρ p-
    ρ p*(d μ i a p*d μ j P p+d μ j a p*d μ i P p)+
      ρ p/(2*Real.exp (4*P p))*d μ i Y p*d μ j Y p

/-- The actual physical tensor is isotropic, including the arbitrary
constant normalization of the original density. -/
theorem nativePhysical_virasoro_tensor (S:Space)(T:GlobalTwist S)(k:ℝ)
    {p:OrbitPlane}(hp:p∈Exterior):
    let ρ:=fun w=>k*(S.U w*S.V w)
    let E:=cornerVirasoroTensor S.μ ρ S.a (nativeAxisLogLapse S) (actualTargetBackground S T).p T.Y p
    E 0 0-E 1 1=0∧E 0 1=0:=by
  let μ:=S.μ
  let ρ:=fun w=>k*(S.U w*S.V w)
  let a:=nativeAxisLogLapse S
  let P:=fun w=>Real.log (S.V w)
  have us:=U_smooth S
  have vs:=V_smooth S
  have u0:0<S.U p:=U_pos S hp
  have v0:0<S.V p:=V_pos S hp
  have hD(i:Fin 2)(w:OrbitPlane):d μ i ρ w=k*(d μ i S.U w*S.V w+S.U w*d μ i S.V w):=by
    dsimp [ρ]
    rw [d_scale μ i _ ((us.mul vs).differentiable (by simp) w),
      d_product μ i (us.differentiable (by simp) w) (vs.differentiable (by simp) w)]
  have hDD(i j:Fin 2):d μ i (d μ j ρ) p=k*(d μ i (d μ j S.U) p*S.V p+
      d μ j S.U p*d μ i S.V p+d μ i S.U p*d μ j S.V p+S.U p*d μ i (d μ j S.V) p):=by
    have ud:ContDiffAt ℝ ∞ (d μ j S.U) p:=d_smoothAt μ j us.contDiffAt
    have vd:ContDiffAt ℝ ∞ (d μ j S.V) p:=d_smoothAt μ j vs.contDiffAt
    rw [funext (hD j),
      d_scale μ i _ (((ud.mul vs.contDiffAt).add (us.contDiffAt.mul vd)).differentiableAt (by simp)),
      d_sumTwo μ i ((ud.mul vs.contDiffAt).differentiableAt (by simp))
        ((us.contDiffAt.mul vd).differentiableAt (by simp)),
      d_product μ i (ud.differentiableAt (by simp)) (vs.differentiable (by simp) p),
      d_product μ i (us.differentiable (by simp) p) (vd.differentiableAt (by simp))]
    ring
  have ha(i:Fin 2):d μ i a p=d μ i S.U p/S.U p:=
    scalar_log_d μ i (us.differentiable (by simp) p) u0.ne'
  have hP(i:Fin 2):d μ i P p=d μ i S.V p/S.V p:=
    scalar_log_d μ i (vs.differentiable (by simp) p) v0.ne'
  have hV:Real.exp (4*P p)=S.V p^4:=by
    change Real.exp (4*Real.log (S.V p))=S.V p^4
    rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log v0]
  have H0:=virasoro_real S T hp
  have H1:=virasoro_imag S T hp
  change (S.U p*orbD 1 (orbD 1 S.V) p+S.V p*orbD 1 (orbD 1 S.U) p)-
    S.μ⁻¹^2*(S.U p*orbD 0 (orbD 0 S.V) p+S.V p*orbD 0 (orbD 0 S.U) p)+
    2*S.μ⁻¹^2*(orbD 0 S.U p*S.V p+S.U p*orbD 0 S.V p)*orbD 0 S.a p-
    2*(orbD 1 S.U p*S.V p+S.U p*orbD 1 S.V p)*orbD 1 S.a p-
    (S.U p/(2*S.V p^3))*(S.μ⁻¹^2*(orbD 0 T.Y p)^2-(orbD 1 T.Y p)^2)=0 at H0
  change S.μ⁻¹*(2*(S.U p*orbD 0 (orbD 1 S.V) p+S.V p*orbD 0 (orbD 1 S.U) p)-
    2*(orbD 0 S.U p*S.V p+S.U p*orbD 0 S.V p)*orbD 1 S.a p-
    2*(orbD 1 S.U p*S.V p+S.U p*orbD 1 S.V p)*orbD 0 S.a p+
    (S.U p/S.V p^3)*orbD 0 T.Y p*orbD 1 T.Y p)=0 at H1
  rw [native_p_logV]
  change cornerVirasoroTensor μ ρ S.a a P T.Y p 0 0-
    cornerVirasoroTensor μ ρ S.a a P T.Y p 1 1=0∧cornerVirasoroTensor μ ρ S.a a P T.Y p 0 1=0
  constructor
  · unfold cornerVirasoroTensor
    rw [hDD 0 0,hDD 1 1]
    simp only [hD,ha,hP,hV,d_orb00 μ us,d_orb00 μ vs,d_orb0,d_orb1,ρ,μ]
    linear_combination (norm:= (field_simp [u0.ne',v0.ne'];ring)) -k*H0
  · unfold cornerVirasoroTensor
    rw [hDD 0 1]
    simp only [hD,ha,hP,hV,d_orb0,d_orb1,ρ,μ]
    linear_combination (norm:= (field_simp [u0.ne',v0.ne'];ring)) (k/2)*H1

private theorem corner_logRadius_gradient {r0:ℝ}(hr:0<r0)(z:OrbitPlane):
    orbD 0 (fun w=>Real.log (logCornerRadius r0 w)) z= -1∧
    orbD 1 (fun w=>Real.log (logCornerRadius r0 w)) z=0:=by
  rw [show (fun w=>Real.log (logCornerRadius r0 w))=(fun w:OrbitPlane=>Real.log r0-w.1)
    from funext (logCorner_logRadius_eq hr)]
  have D:HasDerivAt (fun t=>Real.log r0-t) (-1) z.1:=by
    convert (hasDerivAt_const z.1 (Real.log r0)).sub (hasDerivAt_id z.1) using 1
    · rfl
    · norm_num
  exact ⟨(sliceX_hasDeriv (contDiff_const.sub contDiff_fst) z.1 z.2).unique D,
    (sliceY_hasDeriv (contDiff_const.sub contDiff_fst) z.1 z.2).unique (hasDerivAt_const z.2 (Real.log r0-z.1))⟩

/-- Both actual logarithmic-cylinder traceless Einstein constraints.
The radial correction in sbar is exactly the coordinate Hessian correction. -/
theorem nativeLogCorner_traceless_constraints (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0){z:OrbitPlane}(hz:logCornerMap S.μ left north r0 z∈Exterior):
    let R:=logCornerR S T left north r0
    let A:=logCornerA S T left north r0
    let P:=logCornerP S T left north r0
    let sbar:=logCornerSigma S left north r0
    let Y:=logCornerActualY S T left north r0
    orbD 0 (orbD 0 R) z-orbD 1 (orbD 1 R) z-
      2*(orbD 0 sbar z*orbD 0 R z-orbD 1 sbar z*orbD 1 R z)-
      2*R z*(orbD 0 A z*orbD 0 P z-orbD 1 A z*orbD 1 P z)+
      R z/(2*Real.exp (4*P z))*((orbD 0 Y z)^2-(orbD 1 Y z)^2)=0 ∧
    orbD 0 (orbD 1 R) z-orbD 0 sbar z*orbD 1 R z-orbD 1 sbar z*orbD 0 R z-
      R z*(orbD 0 A z*orbD 1 P z+orbD 1 A z*orbD 0 P z)+
      R z/(2*Real.exp (4*P z))*orbD 0 Y z*orbD 1 Y z=0:=by
  let m:=logCornerMap S.μ left north r0
  let κ:=logCornerKappa S left
  let ρ:=fun w=>κ⁻¹*(S.U w*S.V w)
  let a:=nativeAxisLogLapse S
  let p:=(actualTargetBackground S T).p
  let X:=logCornerX r0 z
  let Z:=logCornerY r0 z
  let sx:=logCornerSign left
  let sy:=logCornerSign north
  let R:=logCornerR S T left north r0
  let A:=logCornerA S T left north r0
  let P:=logCornerP S T left north r0
  let sbar:=logCornerSigma S left north r0
  let Y:=logCornerActualY S T left north r0
  have hρ:ContDiff ℝ ∞ ρ:=contDiff_const.mul ((U_smooth S).mul (V_smooth S))
  have ha:ContDiffAt ℝ ∞ a (m z):=(U_smooth S).contDiffAt.log (U_pos S hz).ne'
  have hp:ContDiffAt ℝ ∞ p (m z):=(nativeRegularFields S T).logAxial_smoothOn.contDiffAt
    ((isOpen_Ioo.prod isOpen_Ioo:IsOpen Exterior).mem_nhds hz)
  have hm:=logCornerMap_smooth S.μ left north r0
  have Rpull:R=ρ∘m:=by
    funext w
    change (actualTargetBackground S T).ρ (m w)/κ=κ⁻¹*(S.U (m w)*S.V (m w))
    change (nativeRegularFields S T).rho (m w)/κ=_
    rw [nativeRegularFields_rho]
    ring
  have Apull:A=fun w=>(a∘m) w-Real.log κ:=rfl
  have Ppull:P=p∘m:=rfl
  have Ypull:Y=T.Y∘m:=rfl
  have Spull:sbar=fun w=>(S.a∘m) w+Real.log (logCornerRadius r0 w):=rfl
  have AD(i:Fin 2):orbD i A z=orbD i (a∘m) z:=by
    rw [Apull]
    unfold orbD
    rw [fderiv_sub_const]
  have S0:orbD 0 sbar z=orbD 0 (S.a∘m) z-1:=by
    rw [Spull,orbD_add_at ((S.a_smooth.comp hm).differentiable (by simp) z)
      ((logCorner_logRadius_smooth hr).differentiable (by simp) z), (corner_logRadius_gradient hr z).1]
    ring
  have S1:orbD 1 sbar z=orbD 1 (S.a∘m) z:=by
    rw [Spull,orbD_add_at ((S.a_smooth.comp hm).differentiable (by simp) z)
      ((logCorner_logRadius_smooth hr).differentiable (by simp) z), (corner_logRadius_gradient hr z).2,add_zero]
  have H:=logCornerPull_traceless_hessian S.μ r0 left north (z:=z) hρ.contDiffAt
  obtain ⟨Hre,Him⟩:=nativePhysical_virasoro_tensor S T κ⁻¹ hz
  change cornerVirasoroTensor S.μ ρ S.a a p T.Y (m z) 0 0-
    cornerVirasoroTensor S.μ ρ S.a a p T.Y (m z) 1 1=0 at Hre
  change cornerVirasoroTensor S.μ ρ S.a a p T.Y (m z) 0 1=0 at Him
  have grad {f:OrbitPlane→ℝ}(hf:DifferentiableAt ℝ f (m z)):
      orbD 0 (f∘m) z= -(sx*X)*d S.μ 0 f (m z)-(sy*Z)*d S.μ 1 f (m z)∧
      orbD 1 (f∘m) z= -(sx*Z)*d S.μ 0 f (m z)+sy*X*d S.μ 1 f (m z):=
    logCornerPull_gradient S.μ r0 left north hf
  have Gρ:=grad (hρ.differentiable (by simp) (m z))
  have Gσ:=grad (S.a_smooth.differentiable (by simp) (m z))
  have Ga:=grad (ha.differentiableAt (by simp))
  have Gp:=grad (hp.differentiableAt (by simp))
  have Gy:=grad (T.smooth.differentiable (by simp) (m z))
  have sx2:sx^2=1:=logCornerSign_sq left
  have sy2:sy^2=1:=logCornerSign_sq north
  have Hd:orbD 0 (orbD 0 (ρ∘m)) z-orbD 1 (orbD 1 (ρ∘m)) z=
      (X^2-Z^2)*(d S.μ 0 (d S.μ 0 ρ) (m z)-d S.μ 1 (d S.μ 1 ρ) (m z))+
      4*sx*sy*X*Z*d S.μ 0 (d S.μ 1 ρ) (m z)-2*orbD 0 (ρ∘m) z:=by
    linarith only [H.1]
  have Hm:orbD 0 (orbD 1 (ρ∘m)) z=
      X*Z*(d S.μ 0 (d S.μ 0 ρ) (m z)-d S.μ 1 (d S.μ 1 ρ) (m z))+
      sx*sy*(Z^2-X^2)*d S.μ 0 (d S.μ 1 ρ) (m z)-orbD 1 (ρ∘m) z:=by
    linarith only [H.2]
  change orbD 0 (orbD 0 R) z-orbD 1 (orbD 1 R) z-
    2*(orbD 0 sbar z*orbD 0 R z-orbD 1 sbar z*orbD 1 R z)-
    2*R z*(orbD 0 A z*orbD 0 P z-orbD 1 A z*orbD 1 P z)+
    R z/(2*Real.exp (4*P z))*((orbD 0 Y z)^2-(orbD 1 Y z)^2)=0∧
    orbD 0 (orbD 1 R) z-orbD 0 sbar z*orbD 1 R z-orbD 1 sbar z*orbD 0 R z-
    R z*(orbD 0 A z*orbD 1 P z+orbD 1 A z*orbD 0 P z)+
    R z/(2*Real.exp (4*P z))*orbD 0 Y z*orbD 1 Y z=0
  unfold cornerVirasoroTensor at Hre Him
  constructor
  · rw [Rpull,Ppull,Ypull,AD 0,AD 1,S0,S1,Hd,Gρ.1,Gρ.2,Gσ.1,Gσ.2,Ga.1,Ga.2,Gp.1,Gp.2,Gy.1,Gy.2]
    simp only [Function.comp_apply]
    -- The two physical trace-free components transform by the genuine rotation.
    linear_combination (norm:=ring) (X^2-Z^2)*Hre+4*sx*sy*X*Z*Him+
      (sx2)*(X^2-Z^2)*( -2*d S.μ 0 S.a (m z)*d S.μ 0 ρ (m z)-
        2*ρ (m z)*d S.μ 0 a (m z)*d S.μ 0 p (m z)+
        ρ (m z)/(2*Real.exp (4*p (m z)))*(d S.μ 0 T.Y (m z))^2)-
      (sy2)*(X^2-Z^2)*( -2*d S.μ 1 S.a (m z)*d S.μ 1 ρ (m z)-
        2*ρ (m z)*d S.μ 1 a (m z)*d S.μ 1 p (m z)+
        ρ (m z)/(2*Real.exp (4*p (m z)))*(d S.μ 1 T.Y (m z))^2)
  · rw [Rpull,Ppull,Ypull,AD 0,AD 1,S0,S1,Hm,Gρ.1,Gρ.2,Gσ.1,Gσ.2,Ga.1,Ga.2,Gp.1,Gp.2,Gy.1,Gy.2]
    simp only [Function.comp_apply]
    linear_combination (norm:=ring) X*Z*Hre+sx*sy*(Z^2-X^2)*Him+
      sx2*X*Z*( -2*d S.μ 0 S.a (m z)*d S.μ 0 ρ (m z)-
        2*ρ (m z)*d S.μ 0 a (m z)*d S.μ 0 p (m z)+
        ρ (m z)/(2*Real.exp (4*p (m z)))*(d S.μ 0 T.Y (m z))^2)-
      sy2*X*Z*( -2*d S.μ 1 S.a (m z)*d S.μ 1 ρ (m z)-
        2*ρ (m z)*d S.μ 1 a (m z)*d S.μ 1 p (m z)+
        ρ (m z)/(2*Real.exp (4*p (m z)))*(d S.μ 1 T.Y (m z))^2)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
