module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeComparisonPoint
public import TruthMines.Results.KerrDeSitterUniqueness.FrameDefectDirichletUniqueness
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OrbitSigmaHessian
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OrbitLogFieldEquations
import Mathlib.Tactic

/-! # Exact coordinate conversion for the slow-rotation cone

The weight and real Weyl scalar in the frame-defect identity are
not surrogate quantities: they are the same gradient and curvature
as the intrinsic comparison estimates, with their exact conformal
scale. The opposite twist orientation leaves these real quadratic
quantities invariant. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

private theorem dz_ratio_re (μ:ℝ)(f:OrbitPlane→ℝ)(c:ℝ)(p:OrbitPlane):
    (dzConformal μ (fun z=>(f z:ℂ)) p/(c:ℂ)).re=
      (1/2)*μ⁻¹*dxConformal f p/c:=by
  rw [dzConformal_ofReal]
  simp only [←Complex.ofReal_inv,Complex.div_ofReal_re,Complex.mul_re,Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.one_re,Complex.one_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  ring

private theorem dz_ratio_im (μ:ℝ)(f:OrbitPlane→ℝ)(c:ℝ)(p:OrbitPlane):
    (dzConformal μ (fun z=>(f z:ℂ)) p/(c:ℂ)).im=
      -(1/2)*dyConformal f p/c:=by
  rw [dzConformal_ofReal]
  simp only [←Complex.ofReal_inv,Complex.div_ofReal_im,Complex.mul_im,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.one_re,Complex.one_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  ring

theorem areaGrad_normSq (S:Space)(T:GlobalTwist S)(C:ℝ)(p:OrbitPlane)(hp:p∈Exterior):
    Complex.normSq (wirtingerAreaGrad S.μ S.U S.V p)=
      conformalDot S.μ (orbitSigma (comparisonFields S T) C)
        (orbitSigma (comparisonFields S T) C) p/4:=by
  have U: DifferentiableAt ℝ (comparisonFields S T).lapse p:=
    (U_smooth S).differentiable (by simp) p
  have V: DifferentiableAt ℝ (comparisonFields S T).axial p:=
    (V_smooth S).differentiable (by simp) p
  have H(i:OrbitSlot):orbitD i (orbitSigma (comparisonFields S T) C) p=
      -orbitD i S.U p/S.U p-orbitD i S.V p/S.V p:=
    orbitSigma_rate C U V (U_pos S hp) (V_pos S hp) i
  unfold wirtingerAreaGrad conformalDot
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,dz_ratio_re,dz_ratio_im]
  change _=(S.μ⁻¹^2*(orbitD 0 (orbitSigma (comparisonFields S T) C) p*
    orbitD 0 (orbitSigma (comparisonFields S T) C) p)+
    orbitD 1 (orbitSigma (comparisonFields S T) C) p*
    orbitD 1 (orbitSigma (comparisonFields S T) C) p)/4
  rw [H 0,H 1]
  rw [show orbitD 0 S.U p=dxConformal S.U p from rfl,
    show orbitD 1 S.U p=dyConformal S.U p from rfl,
    show orbitD 0 S.V p=dxConformal S.V p from rfl,
    show orbitD 1 S.V p=dyConformal S.V p from rfl]
  ring

theorem area_ratio_normSq_difference (μ:ℝ)(U V:OrbitPlane→ℝ)(p:OrbitPlane):
    Complex.normSq (wirtingerAreaGrad μ U V p)-
      Complex.normSq (wirtingerRatioGrad μ U V p)=conformalDot μ U V p/(U p*V p):=by
  unfold wirtingerAreaGrad wirtingerRatioGrad conformalDot
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,dz_ratio_re,dz_ratio_im]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem same_twist_rates (S:Space)(T:GlobalTwist S)
    (P:ReducedConformalRouthianPackage S)(p:OrbitPlane)(hp:p∈Exterior):
    dxConformal P.Y p=dxConformal T.Y p∧dyConformal P.Y p=dyConformal T.Y p:=by
  have X:=P.twist_dx p hp
  change S.μ⁻¹*orbD 0 P.Y p=(S.V p)^3/S.U p*orbD 1 S.drag p at X
  have Y:=P.twist_dy p hp
  change orbD 1 P.Y p=-(S.μ⁻¹*(S.V p)^3/S.U p)*orbD 0 S.drag p at Y
  have X' := twist_dx_eq S T hp
  have Y' := twist_dy_eq S T hp
  unfold weight at X' Y'
  constructor
  · change orbD 0 P.Y p=orbD 0 T.Y p
    rw [X']
    have e:=congrArg (fun q:ℝ=>S.μ*q) X
    rw [←mul_assoc,mul_inv_cancel₀ S.μ_pos.ne',one_mul] at e
    simpa only [mul_assoc] using e
  · change orbD 1 P.Y p=orbD 1 T.Y p
    rw [Y,Y']
    ring

theorem twist_normSq_eq (S:Space)(T:GlobalTwist S)
    (P:ReducedConformalRouthianPackage S)(p:OrbitPlane)(hp:p∈Exterior):
    Complex.normSq (wirtingerTwist S.μ S.V P.Y p)=rotationSq S.μ (comparisonFields S T) p/4:=by
  have eq:=same_twist_rates S T P p hp
  unfold wirtingerTwist rotationSq conformalDot
  rw [show ((S.V p:ℂ)^2)=((S.V p)^2:ℝ) from by push_cast; rfl]
  simp only [Complex.normSq_apply,dz_ratio_re,dz_ratio_im,eq.1,eq.2]
  change _=(S.μ⁻¹^2*(dxConformal (fun z=>-T.Y z) p*dxConformal (fun z=>-T.Y z) p)+
    dyConformal (fun z=>-T.Y z) p*dyConformal (fun z=>-T.Y z) p)/(S.V p)^4/4
  rw [comparison_dx_neg,comparison_dy_neg]
  field_simp [(V_pos S hp).ne']
  ring

private theorem exp_scale_cancel (a:ℝ):Real.exp (2*a)*Real.exp (-2*a)=1:=by
  rw [←Real.exp_add,show 2*a+ -2*a=0 by ring,Real.exp_zero]

theorem weight_eq_native (S:Space)(T:GlobalTwist S)(C:ℝ)(p:OrbitPlane)(hp:p∈Exterior):
    wirtingerCosmoWeightSq S.μ S.Λ S.U S.V S.a p=
      Real.exp (2*S.a p)*(S.Λ/3+(1/4:ℝ)*gradSq S.μ S.a (orbitSigma (comparisonFields S T) C) p):=by
  unfold wirtingerCosmoWeightSq gradSq scale
  rw [areaGrad_normSq S T C p hp]
  rw [mul_add]
  rw [show Real.exp (2*S.a p)*(1/4*
      (Real.exp (-2*S.a p)*conformalDot S.μ (orbitSigma (comparisonFields S T) C)
        (orbitSigma (comparisonFields S T) C) p))=
      conformalDot S.μ (orbitSigma (comparisonFields S T) C)
        (orbitSigma (comparisonFields S T) C) p/4 by
    calc _=(Real.exp (2*S.a p)*Real.exp (-2*S.a p))*
          (conformalDot S.μ (orbitSigma (comparisonFields S T) C)
            (orbitSigma (comparisonFields S T) C) p/4):=by ring
      _= _:=by rw [exp_scale_cancel,one_mul]]
  ring

theorem spin_eq_native (S:Space)(T:GlobalTwist S)(P:ReducedConformalRouthianPackage S)
    (p:OrbitPlane)(hp:p∈Exterior):
    Complex.normSq (wirtingerTwist S.μ S.V P.Y p)=
      Real.exp (2*S.a p)*(orbitSpinSq S.μ (comparisonFields S T) p/4):=by
  rw [twist_normSq_eq S T P p hp]
  unfold orbitSpinSq scale
  change _=Real.exp (2*S.a p)*(Real.exp (-2*S.a p)*rotationSq S.μ (comparisonFields S T) p/4)
  rw [show Real.exp (2*S.a p)*(Real.exp (-2*S.a p)*rotationSq S.μ (comparisonFields S T) p/4)=
      (Real.exp (2*S.a p)*Real.exp (-2*S.a p))*(rotationSq S.μ (comparisonFields S T) p/4) by ring,
    exp_scale_cancel,one_mul]

theorem realWeyl_eq_native (S:Space)(T:GlobalTwist S)(P:ReducedConformalRouthianPackage S)
    (p:OrbitPlane)(hp:p∈Exterior):
    (wirtingerSelfDualWeyl S.μ S.Λ S.U S.V S.a P.Y p).re=
      orbitRealWeyl S.μ S.Λ (comparisonFields S T) p:=by
  have E: (wirtingerSelfDualWeyl S.μ S.Λ S.U S.V S.a P.Y p).re=
      Real.exp (-(2*S.a p))*(wirtingerCosmoWeightSq S.μ S.Λ S.U S.V S.a p-
        Complex.normSq (wirtingerRatioGrad S.μ S.U S.V p)+
        Complex.normSq (wirtingerTwist S.μ S.V P.Y p)):=by
    unfold wirtingerSelfDualWeyl
    rw [Complex.re_ofReal_mul]
    simp only [Complex.sub_re,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,Complex.normSq_apply]
    ring
  rw [E,twist_normSq_eq S T P p hp]
  unfold orbitRealWeyl wirtingerCosmoWeightSq
  change _=S.Λ/3+Real.exp (-2*S.a p)*
    (conformalDot S.μ S.U S.V p/(S.U p*S.V p)+rotationSq S.μ (comparisonFields S T) p/4)
  rw [←area_ratio_normSq_difference S.μ S.U S.V p]
  rw [show Real.exp (-(2*S.a p))=Real.exp (-2*S.a p) by congr 1; ring]
  calc _=Real.exp (-2*S.a p)*(Complex.normSq (wirtingerAreaGrad S.μ S.U S.V p)-
          Complex.normSq (wirtingerRatioGrad S.μ S.U S.V p)+rotationSq S.μ (comparisonFields S T) p/4)+
        (Real.exp (2*S.a p)*Real.exp (-2*S.a p))*(S.Λ/3):=by ring
    _=_:=by rw [exp_scale_cancel,one_mul];ring

end TruthMines.Results.KerrDeSitterUniqueness
