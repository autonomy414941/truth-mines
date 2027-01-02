module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.RegularPathSmooth
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisDistanceAsymptotic
import Mathlib.Tactic

/-! # Tangential momentum at a collapsed axis

The Euler-Lagrange momentum of the actual unit area-metric geodesic
satisfies P'=∂ₓ k. Near a regular axis k=log y+log H, so its rate is
bounded by the tangential logarithmic derivative of the smooth
nonvanishing factor H. The vanishing metric coefficient forces the
momentum itself to vanish at the endpoint. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

def axialMomentum (μ:ℝ) (F:Fields) (γ:ℝ→Plane) (t:ℝ) :=
  areaScale F (γ t)*μ^2*(deriv γ t).1

/-- The actual orbit geodesic equation gives the tangential Euler-Lagrange
momentum rate, with unit energy as required by the distance parametrization. -/
theorem axialMomentum_derivative {μ:ℝ} (hm:μ≠0) {F:Fields} {γ:ℝ→Plane} {t:ℝ}
    (reg:DifferentiableAt ℝ γ t) (hk:DifferentiableAt ℝ F.k (γ t))
    (unit:areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1)
    (acc:let q:=γ t;let v:=deriv γ t
      HasDerivAt (deriv γ)
        (-(2*directional v F.k q)•v+(μ^2*v.1^2+v.2^2)•
          (μ⁻¹^2*orbitD 0 F.k q,orbitD 1 F.k q)) t) :
    HasDerivAt (axialMomentum μ F γ) (orbitD 0 F.k (γ t)) t := by
  let q:=γ t
  let v:=deriv γ t
  let s:=directional v F.k q
  let K:=areaScale F q
  have d:HasDerivAt (fun z=>F.k (γ z)) s t:=hk.hasFDerivAt.comp_hasDerivAt t reg.hasDerivAt
  have dK:HasDerivAt (fun z=>areaScale F (γ z)) (2*s*K) t := by
    have H:=((d.const_mul (2:ℝ))).exp
    change HasDerivAt (fun z=>Real.exp (2*F.k (γ z))) _ t at H
    change HasDerivAt (fun z=>areaScale F (γ z)) _ t at H
    convert H using 1
    change 2*s*K=Real.exp (2*F.k q)*(2*s)
    rw [show K=Real.exp (2*F.k q) from rfl]
    ring
  have dX:HasDerivAt (fun z=>(deriv γ z).1)
      (-(2*s)*v.1+(μ^2*v.1^2+v.2^2)*(μ⁻¹^2*orbitD 0 F.k q)) t := by
    dsimp only at acc
    have A:=((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t acc)
    exact A
  have H:=((dK.mul_const (μ^2)).mul dX)
  change HasDerivAt (axialMomentum μ F γ) _ t at H
  convert H using 1
  change orbitD 0 F.k q=
    (2*s*K*μ^2)*v.1+
    (K*μ^2)*(-(2*s)*v.1+(μ^2*v.1^2+v.2^2)*(μ⁻¹^2*orbitD 0 F.k q))
  change K*(μ^2*v.1*v.1+v.2*v.2)=1 at unit
  have E:μ^2*μ⁻¹^2=1:=by field_simp [hm]
  calc orbitD 0 F.k q=(K*(μ^2*v.1*v.1+v.2*v.2))*orbitD 0 F.k q:=by rw [unit,one_mul]
    _ = (K*(μ^2*v.1*v.1+v.2*v.2))*orbitD 0 F.k q*(μ^2*μ⁻¹^2):=by rw [E,mul_one]
    _ = _ := by ring

theorem axialMomentum_bound {μ:ℝ} (hm:0<μ) {F:Fields} {γ:ℝ→Plane} {t:ℝ}
    (pos:0<F.axial (γ t))
    (unit:areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1) :
    |axialMomentum μ F γ t|≤μ*completionDensity F (γ t) := by
  let q:=γ t;let v:=deriv γ t;let W:=completionDensity F q
  have W0:0<W:=mul_pos pos (Real.exp_pos _)
  have Kw:areaScale F q=W^2 := by
    change Real.exp (2*F.k q)=(F.axial q*Real.exp (F.conformal q))^2
    change Real.exp (2*(F.conformal q+Real.log (F.axial q)))=_
    rw [show 2*(F.conformal q+Real.log (F.axial q))=
      2*F.conformal q+2*Real.log (F.axial q) by ring,Real.exp_add]
    rw [show Real.exp (2*F.conformal q)=Real.exp (F.conformal q)^2 by rw [←Real.exp_nat_mul];norm_num,
      show Real.exp (2*Real.log (F.axial q))=Real.exp (Real.log (F.axial q))^2 by rw [←Real.exp_nat_mul];norm_num]
    rw [Real.exp_log pos]
    ring
  have U:W^2*(μ^2*v.1^2+v.2^2)=1 := by
    change areaScale F q*(μ^2*v.1*v.1+v.2*v.2)=1 at unit
    rw [Kw] at unit
    linear_combination unit
  change |areaScale F q*μ^2*v.1|≤μ*W
  rw [Kw]
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg W),abs_of_nonneg (sq_nonneg μ)]
  have B: (W*μ*|v.1|)^2≤1 := by
    rw [mul_pow,mul_pow,sq_abs]
    nlinarith only [U,sq_nonneg (W*v.2)]
  have V:W*μ*|v.1|≤1 := (sq_le_sq₀ (by positivity) zero_le_one).mp (by simpa using B)
  nlinarith only [mul_le_mul_of_nonneg_left V (by positivity:0≤μ*W)]

/-- The logarithmic singularity of the area density contributes only
transverse derivative. The tangential rate is the derivative of its
positive smooth factor. -/
theorem axialMomentum_rate_factor {F:Fields} {H:Plane→ℝ} {q:Plane}
    (hH:DifferentiableAt ℝ H q) (pos:0<H q) (y:0<q.2)
    (factor:F.k=ᶠ[𝓝 q] fun z=> Real.log z.2 + Real.log (H z)) :
    orbitD 0 F.k q=orbitD 0 H q/H q := by
  have dH:orbitD 0 (fun z=>Real.log (H z)) q=(H q)⁻¹*orbitD 0 H q :=
    dir_chain (v:=planarBasis 0) hH (Real.hasDerivAt_log pos.ne')
  have dy:orbitD 0 (fun z:Plane=>Real.log z.2) q=0 := by
    have D:=dir_chain (v:=planarBasis 0) (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt
      (Real.hasDerivAt_log y.ne')
    change orbitD 0 (fun z:Plane=>Real.log z.2) q=(q.2)⁻¹*orbitD 0 (fun z:Plane=>z.2) q at D
    rw [D]
    change (q.2)⁻¹*(fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) q (planarBasis 0))=_
    rw [ContinuousLinearMap.fderiv]
    change q.2⁻¹*0=0
    ring
  change directional (planarBasis 0) F.k q=_
  rw [directional_congr _ factor,directional_add_real _ (differentiableAt_snd.log y.ne') (hH.log pos.ne')]
  change orbitD 0 (fun z:Plane=>Real.log z.2) q+orbitD 0 (fun z=>Real.log (H z)) q=_
  rw [dy,dH,zero_add]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
