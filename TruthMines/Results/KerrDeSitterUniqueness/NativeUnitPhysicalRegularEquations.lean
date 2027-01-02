/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatRadialDriftAlgebra
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisPhysicalDensity4
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAreaOpticalTensor
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OrbitLogFieldEquations
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistAxis
import Mathlib.Tactic

/-! Literal physical divided fields and their true drift equations
in the four unit-window chart types. The translations are retained
only in coordinates without a radial factor; every inward normal
sign is the actual physical sign. No uniform bound is inferred. -/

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
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def unitPhysicalScaleX (S:Space)(i right:Bool):ℝ:=
  if i&&right then -S.μ⁻¹ else S.μ⁻¹
def unitPhysicalScaleY (j north:Bool):ℝ:=
  if j&&(!north) then -1 else 1
def unitPhysicalOffsetX (S:Space)(i right:Bool)(c:ℝ):ℝ:=
  if i then (if right then Real.pi else 0) else c/S.μ
def unitPhysicalOffsetY (j north:Bool)(d:ℝ):ℝ:=
  if j then (if north then 0 else Real.pi) else d

def unitPhysicalChartCLM (S:Space)(i j right north:Bool):OrbitPlane→L[ℝ]OrbitPlane:=
  (unitPhysicalScaleX S i right • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (unitPhysicalScaleY j north • ContinuousLinearMap.snd ℝ ℝ ℝ)

def unitPhysicalChart (S:Space)(i j right north:Bool)(c d:ℝ)(p:OrbitPlane):OrbitPlane:=
  unitPhysicalChartCLM S i j right north p+
    (unitPhysicalOffsetX S i right c,unitPhysicalOffsetY j north d)

theorem unitPhysicalChart_coords (S:Space)(i j right north:Bool)(c d:ℝ)(p:OrbitPlane):
    unitPhysicalChart S i j right north c d p=
      (if i then (if right then Real.pi-p.1/S.μ else p.1/S.μ) else (c+p.1)/S.μ,
        if j then (if north then p.2 else Real.pi-p.2) else d+p.2):=by
  ext
  · cases i <;> cases right <;>
      simp [unitPhysicalChart,unitPhysicalChartCLM,unitPhysicalScaleX,unitPhysicalOffsetX,div_eq_mul_inv] <;> ring
  · cases j <;> cases north <;>
      simp [unitPhysicalChart,unitPhysicalChartCLM,unitPhysicalScaleY,unitPhysicalOffsetY] <;> ring

theorem unitPhysicalChart_smooth (S:Space)(i j right north:Bool)(c d:ℝ):
    ContDiff ℝ ∞ (unitPhysicalChart S i j right north c d):=
  (unitPhysicalChartCLM S i j right north).contDiff.add contDiff_const

private theorem unitPhysicalChart_deriv (S:Space)(i j right north:Bool)(c d:ℝ)(p:OrbitPlane):
    HasFDerivAt (unitPhysicalChart S i j right north c d) (unitPhysicalChartCLM S i j right north) p:=
  (unitPhysicalChartCLM S i j right north).hasFDerivAt.add_const _

def unitPhysicalScale (S:Space)(i j right north:Bool)(k:Fin 2):ℝ:=
  if k=0 then unitPhysicalScaleX S i right else unitPhysicalScaleY j north

private theorem unitPhysicalChart_basis (S:Space)(i j right north:Bool)(k:Fin 2):
    unitPhysicalChartCLM S i j right north (planarBasis k)=
      unitPhysicalScale S i j right north k • planarBasis k:=by
  fin_cases k <;> ext <;> simp [unitPhysicalChartCLM,unitPhysicalScale,planarBasis]

theorem unitPhysicalChart_partial (S:Space)(i j right north:Bool)(c d:ℝ)
    {f:OrbitPlane→ℝ}{p:OrbitPlane}(hf:DifferentiableAt ℝ f (unitPhysicalChart S i j right north c d p))
    (k:Fin 2):
    orbD k (f∘unitPhysicalChart S i j right north c d) p=
      unitPhysicalScale S i j right north k*orbD k f (unitPhysicalChart S i j right north c d p):=by
  unfold orbD
  rw [(hf.hasFDerivAt.comp p (unitPhysicalChart_deriv S i j right north c d p)).fderiv,
    ContinuousLinearMap.comp_apply,unitPhysicalChart_basis,map_smul,smul_eq_mul]

theorem unitPhysicalChart_second (S:Space)(i j right north:Bool)(c d:ℝ)
    {f:OrbitPlane→ℝ}{p:OrbitPlane}(hf:ContDiffAt ℝ 2 f (unitPhysicalChart S i j right north c d p))
    (k:Fin 2):
    orbD k (orbD k (f∘unitPhysicalChart S i j right north c d)) p=
      (unitPhysicalScale S i j right north k)^2*orbD k (orbD k f) (unitPhysicalChart S i j right north c d p):=by
  let A:=unitPhysicalChart S i j right north c d
  let a:=unitPhysicalScale S i j right north k
  have H:orbD k (f∘A)=ᶠ[𝓝 p] fun z=>a*((orbD k f)∘A) z:=by
    filter_upwards [((unitPhysicalChart_smooth S i j right north c d).continuous.continuousAt.tendsto.eventually
      (hf.eventually (by norm_num)))] with z hz
    exact unitPhysicalChart_partial S i j right north c d (hz.differentiableAt (by norm_num)) k
  have E:=congrArg (fun M:OrbitPlane→L[ℝ]ℝ=>M (planarBasis k)) H.fderiv_eq
  change orbD k (orbD k (f∘A)) p=orbD k (fun z=>a*((orbD k f)∘A) z) p at E
  have hs:ContDiffAt ℝ 1 (orbD k f) (A p):=directional_contDiffAt (n:=1) (planarBasis k) hf
  rw [E,orbD_scale_local k a ((hs.comp p ((unitPhysicalChart_smooth S i j right north c d).contDiffAt.of_le (by simp))).differentiableAt (by simp)),
    unitPhysicalChart_partial S i j right north c d (hs.differentiableAt (by simp))]
  change a*(a*orbD k (orbD k f) (A p))=_
  ring

private theorem unitPhysicalScaleX_sq (S:Space)(i right:Bool):
    (unitPhysicalScaleX S i right)^2=S.μ⁻¹^2:=by
  cases i <;> cases right <;> simp [unitPhysicalScaleX]
private theorem unitPhysicalScaleY_sq (j north:Bool):(unitPhysicalScaleY j north)^2=1:=by
  cases j <;> cases north <;> norm_num [unitPhysicalScaleY]

theorem unitPhysicalChart_laplacian (S:Space)(i j right north:Bool)(c d:ℝ)
    {f:OrbitPlane→ℝ}{p:OrbitPlane}(hf:ContDiffAt ℝ 2 f (unitPhysicalChart S i j right north c d p)):
    conformalLaplacian 1 (f∘unitPhysicalChart S i j right north c d) p=
      conformalLaplacian S.μ f (unitPhysicalChart S i j right north c d p):=by
  let A:=unitPhysicalChart S i j right north c d
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 (f∘A)) p+orbD 1 (orbD 1 (f∘A)) p=
    S.μ⁻¹^2*orbD 0 (orbD 0 f) (A p)+orbD 1 (orbD 1 f) (A p)
  rw [unitPhysicalChart_second S i j right north c d hf,
    unitPhysicalChart_second S i j right north c d hf]
  simp [unitPhysicalScale,unitPhysicalScaleX_sq,unitPhysicalScaleY_sq,A]

theorem unitPhysicalChart_dot (S:Space)(i j right north:Bool)(c d:ℝ)
    {f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f (unitPhysicalChart S i j right north c d p))
    (hg:DifferentiableAt ℝ g (unitPhysicalChart S i j right north c d p)):
    conformalDot 1 (f∘unitPhysicalChart S i j right north c d) (g∘unitPhysicalChart S i j right north c d) p=
      conformalDot S.μ f g (unitPhysicalChart S i j right north c d p):=by
  let A:=unitPhysicalChart S i j right north c d
  change (1:ℝ)⁻¹^2*(orbD 0 (f∘A) p*orbD 0 (g∘A) p)+orbD 1 (f∘A) p*orbD 1 (g∘A) p=
    S.μ⁻¹^2*(orbD 0 f (A p)*orbD 0 g (A p))+orbD 1 f (A p)*orbD 1 g (A p)
  rw [unitPhysicalChart_partial S i j right north c d hf 0,
    unitPhysicalChart_partial S i j right north c d hf 1,
    unitPhysicalChart_partial S i j right north c d hg 0,
    unitPhysicalChart_partial S i j right north c d hg 1]
  simp only [unitPhysicalScale,ite_true,Fin.isValue,one_ne_zero,ite_false,inv_one,one_pow,one_mul]
  rw [←unitPhysicalScaleX_sq S i right]
  calc _=unitPhysicalScaleX S i right^2*(orbD 0 f (A p)*orbD 0 g (A p))+
      unitPhysicalScaleY j north^2*(orbD 1 f (A p)*orbD 1 g (A p)):=by dsimp [A];ring
    _=_:=by rw [unitPhysicalScaleY_sq,one_mul]

theorem unitPhysicalChart_drift (S:Space)(i j right north:Bool)(c d:ℝ)
    {ρ f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hρ:DifferentiableAt ℝ ρ (unitPhysicalChart S i j right north c d p))
    (hf:ContDiffAt ℝ 2 f (unitPhysicalChart S i j right north c d p)):
    drift 1 (ρ∘unitPhysicalChart S i j right north c d) (f∘unitPhysicalChart S i j right north c d) p=
      drift S.μ ρ f (unitPhysicalChart S i j right north c d p):=by
  unfold drift
  rw [unitPhysicalChart_laplacian S i j right north c d hf,
    unitPhysicalChart_dot S i j right north c d hρ (hf.differentiableAt (by norm_num))]
  rfl

def unitPhysicalLapseFactor (S:Space)(i j right north:Bool)(c d:ℝ)(p:OrbitPlane):ℝ:=
  (if i then S.μ⁻¹*sineRatio (p.1/S.μ) else Real.sin (unitPhysicalChart S i j right north c d p).1)*
    S.u₀ (unitPhysicalChart S i j right north c d p)
def unitPhysicalAxialFactor (S:Space)(i j right north:Bool)(c d:ℝ)(p:OrbitPlane):ℝ:=
  (if j then sineRatio p.2 else Real.sin (unitPhysicalChart S i j right north c d p).2)*
    S.v₀ (unitPhysicalChart S i j right north c d p)

def unitPhysicalQ (S:Space)(i j right north:Bool)(c d:ℝ)(p:OrbitPlane):ℝ:=
  unitPhysicalLapseFactor S i j right north c d p*unitPhysicalAxialFactor S i j right north c d p
def unitPhysicalVLog (S:Space)(i j right north:Bool)(c d:ℝ)(p:OrbitPlane):ℝ:=
  Real.log (unitPhysicalAxialFactor S i j right north c d p)
def unitPhysicalLambdaLog (S:Space)(i j right north:Bool)(c d:ℝ)(p:OrbitPlane):ℝ:=
  Real.log (unitPhysicalLapseFactor S i j right north c d p)

theorem unitPhysicalLapseFactor_smooth (S:Space)(i j right north:Bool)(c d:ℝ):
    ContDiff ℝ ∞ (unitPhysicalLapseFactor S i j right north c d):=by
  have hA:=unitPhysicalChart_smooth S i j right north c d
  cases i
  · exact (Real.contDiff_sin.comp (contDiff_fst.comp hA)).mul (S.u₀_smooth.comp hA)
  · exact (contDiff_const.mul (sineRatio_smooth.comp (contDiff_fst.div_const _))).mul (S.u₀_smooth.comp hA)

theorem unitPhysicalAxialFactor_smooth (S:Space)(i j right north:Bool)(c d:ℝ):
    ContDiff ℝ ∞ (unitPhysicalAxialFactor S i j right north c d):=by
  have hA:=unitPhysicalChart_smooth S i j right north c d
  cases j
  · exact (Real.contDiff_sin.comp (contDiff_snd.comp hA)).mul (S.v₀_smooth.comp hA)
  · exact (sineRatio_smooth.comp contDiff_snd).mul (S.v₀_smooth.comp hA)

theorem unitPhysicalQ_smooth (S:Space)(i j right north:Bool)(c d:ℝ):
    ContDiff ℝ ∞ (unitPhysicalQ S i j right north c d):=
  (unitPhysicalLapseFactor_smooth S i j right north c d).mul (unitPhysicalAxialFactor_smooth S i j right north c d)

theorem unitPhysicalLapseFactor_radius (S:Space)(i j right north:Bool)(c d:ℝ)(p:OrbitPlane):
    flatRadialFactorX i p*unitPhysicalLapseFactor S i j right north c d p=S.U (unitPhysicalChart S i j right north c d p):=by
  cases i
  · change 1*(Real.sin (unitPhysicalChart S false j right north c d p).1*S.u₀ _)=_
    rw [one_mul]
    rfl
  · have H:Real.sin (unitPhysicalChart S true j right north c d p).1=Real.sin (p.1/S.μ):=by
      rw [unitPhysicalChart_coords]
      cases right <;> simp [Real.sin_pi_sub]
    unfold flatRadialFactorX unitPhysicalLapseFactor TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
    rw [H,sineRatio_factor (p.1/S.μ)]
    simp only [ite_true,div_eq_mul_inv]
    ring

theorem unitPhysicalAxialFactor_radius (S:Space)(i j right north:Bool)(c d:ℝ)(p:OrbitPlane):
    flatRadialFactorY j p*unitPhysicalAxialFactor S i j right north c d p=S.V (unitPhysicalChart S i j right north c d p):=by
  cases j
  · change 1*(Real.sin (unitPhysicalChart S i false right north c d p).2*S.v₀ _)=_
    rw [one_mul]
    rfl
  · have H:Real.sin (unitPhysicalChart S i true right north c d p).2=Real.sin p.2:=by
      rw [unitPhysicalChart_coords]
      cases north <;> simp [Real.sin_pi_sub]
    unfold flatRadialFactorY unitPhysicalAxialFactor TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    rw [H,sineRatio_factor p.2]
    simp only [ite_true]
    ring

theorem unitPhysicalQ_radius (S:Space)(i j right north:Bool)(c d:ℝ)(p:OrbitPlane):
    flatRadialWeight i j p*unitPhysicalQ S i j right north c d p=
      S.U (unitPhysicalChart S i j right north c d p)*S.V (unitPhysicalChart S i j right north c d p):=by
  rw [←unitPhysicalLapseFactor_radius S i j right north c d p,
    ←unitPhysicalAxialFactor_radius S i j right north c d p]
  unfold flatRadialWeight unitPhysicalQ
  ring

theorem unitPhysicalLapseFactor_pos (S:Space)(i j right north:Bool)(c d:ℝ){p:OrbitPlane}
    (hp:unitPhysicalChart S i j right north c d p∈Exterior)(hx:i=true→0<p.1):
    0<unitPhysicalLapseFactor S i j right north c d p:=by
  have H:=U_pos S hp
  rw [←unitPhysicalLapseFactor_radius] at H
  refine pos_of_mul_pos_right H ?_
  cases i
  · exact zero_le_one
  · exact (hx rfl).le

theorem unitPhysicalAxialFactor_pos (S:Space)(i j right north:Bool)(c d:ℝ){p:OrbitPlane}
    (hp:unitPhysicalChart S i j right north c d p∈Exterior)(hy:j=true→0<p.2):
    0<unitPhysicalAxialFactor S i j right north c d p:=by
  have H:=V_pos S hp
  rw [←unitPhysicalAxialFactor_radius] at H
  refine pos_of_mul_pos_right H ?_
  cases j
  · exact zero_le_one
  · exact (hy rfl).le

theorem unitPhysicalQ_pos (S:Space)(i j right north:Bool)(c d:ℝ){p:OrbitPlane}
    (hp:unitPhysicalChart S i j right north c d p∈Exterior)(hx:i=true→0<p.1)(hy:j=true→0<p.2):
    0<unitPhysicalQ S i j right north c d p:=
  mul_pos (unitPhysicalLapseFactor_pos S i j right north c d hp hx)
    (unitPhysicalAxialFactor_pos S i j right north c d hp hy)

theorem unitPhysicalVLog_relation (S:Space)(i j right north:Bool)(c d:ℝ){p:OrbitPlane}
    (hp:unitPhysicalChart S i j right north c d p∈Exterior)(hy:j=true→0<p.2):
    Real.log (S.V (unitPhysicalChart S i j right north c d p))=
      unitPhysicalVLog S i j right north c d p+(if j then Real.log p.2 else 0):=by
  have hV:=unitPhysicalAxialFactor_pos S i j right north c d hp hy
  rw [←unitPhysicalAxialFactor_radius]
  cases j
  · change Real.log (1*unitPhysicalAxialFactor S i false right north c d p)=_
    simp [unitPhysicalVLog]
  · change Real.log (p.2*unitPhysicalAxialFactor S i true right north c d p)=_
    rw [Real.log_mul (hy rfl).ne' hV.ne']
    simp [unitPhysicalVLog,add_comm]

theorem unitPhysicalLambdaLog_relation (S:Space)(i j right north:Bool)(c d:ℝ){p:OrbitPlane}
    (hp:unitPhysicalChart S i j right north c d p∈Exterior)(hx:i=true→0<p.1):
    Real.log (S.U (unitPhysicalChart S i j right north c d p))=
      unitPhysicalLambdaLog S i j right north c d p+(if i then Real.log p.1 else 0):=by
  have hU:=unitPhysicalLapseFactor_pos S i j right north c d hp hx
  rw [←unitPhysicalLapseFactor_radius]
  cases i
  · change Real.log (1*unitPhysicalLapseFactor S false j right north c d p)=_
    simp [unitPhysicalLambdaLog]
  · change Real.log (p.1*unitPhysicalLapseFactor S true j right north c d p)=_
    rw [Real.log_mul (hx rfl).ne' hU.ne']
    simp [unitPhysicalLambdaLog,add_comm]

theorem unitPhysicalLambdaLog_eq_logQ_sub (S:Space)(i j right north:Bool)(c d:ℝ){p:OrbitPlane}
    (hp:unitPhysicalChart S i j right north c d p∈Exterior)(hx:i=true→0<p.1)(hy:j=true→0<p.2):
    unitPhysicalLambdaLog S i j right north c d p=
      Real.log (unitPhysicalQ S i j right north c d p)-unitPhysicalVLog S i j right north c d p:=by
  unfold unitPhysicalQ unitPhysicalVLog unitPhysicalLambdaLog
  rw [Real.log_mul (unitPhysicalLapseFactor_pos S i j right north c d hp hx).ne'
    (unitPhysicalAxialFactor_pos S i j right north c d hp hy).ne']
  ring

/-- The actual native divided fields have precisely the flat
density drift in the inward physical chart, with the original
twist energy and cosmological potential. -/
theorem unitPhysical_regular_equations (S:Space)(T:GlobalTwist S)(i j right north:Bool)(c d:ℝ)
    {p:OrbitPlane}(hp:unitPhysicalChart S i j right north c d p∈Exterior)
    (hx:i=true→0<p.1)(hy:j=true→0<p.2):
    let A:=unitPhysicalChart S i j right north c d
    let q:=unitPhysicalQ S i j right north c d
    let v:=unitPhysicalVLog S i j right north c d
    let ell:=unitPhysicalLambdaLog S i j right north c d
    let Q:=2*S.Λ*Real.exp (2*S.a (A p))
    let Tkin:=twistEnergy S T (A p)
    flatRadialLaplacian i j v p+conformalDot 1 q v p/q p=
      -Q/2-2*Tkin-(if j then orbD 1 q p/(p.2*q p) else 0)∧
    flatRadialLaplacian i j (fun z=>q z*v z) p=
      flatRadialDivGradient i j v q p-q p*Q/2-2*q p*Tkin-flatRadialCoefficientY j p*orbD 1 q p∧
    flatRadialLaplacian i j ell p+conformalDot 1 q ell p/q p=
      -Q/2+2*Tkin-(if i then orbD 0 q p/(p.1*q p) else 0):=by
  let A:=unitPhysicalChart S i j right north c d
  let q:=unitPhysicalQ S i j right north c d
  let v:=unitPhysicalVLog S i j right north c d
  let ell:=unitPhysicalLambdaLog S i j right north c d
  let ρ:=fun z=>S.U z*S.V z
  let Q:=2*S.Λ*Real.exp (2*S.a (A p))
  let Tkin:=twistEnergy S T (A p)
  let P:=fun z=>Real.log (S.V z)
  let L:=fun z=>Real.log (S.U z)
  have hO:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have As:=unitPhysicalChart_smooth S i j right north c d
  have hρ:ContDiff ℝ ∞ ρ:=(U_smooth S).mul (V_smooth S)
  have hpP:ContDiffAt ℝ 2 P (A p):=((V_smooth S).contDiffAt.of_le (by simp)).log (V_pos S hp).ne'
  have hpL:ContDiffAt ℝ 2 L (A p):=((U_smooth S).contDiffAt.of_le (by simp)).log (U_pos S hp).ne'
  have qs:ContDiffAt ℝ 2 q p:=(unitPhysicalQ_smooth S i j right north c d).contDiffAt.of_le (by simp)
  have qp:=unitPhysicalQ_pos S i j right north c d hp hx hy
  have vs:ContDiffAt ℝ 2 v p:=((unitPhysicalAxialFactor_smooth S i j right north c d).contDiffAt.of_le (by simp)).log
    (unitPhysicalAxialFactor_pos S i j right north c d hp hy).ne'
  have ls:ContDiffAt ℝ 2 ell p:=((unitPhysicalLapseFactor_smooth S i j right north c d).contDiffAt.of_le (by simp)).log
    (unitPhysicalLapseFactor_pos S i j right north c d hp hx).ne'
  have hRad:(fun z=>flatRadialWeight i j z*q z)=ρ∘A:=funext (unitPhysicalQ_radius S i j right north c d)
  have hDom:∀ᶠ z in 𝓝 p,A z∈Exterior:=
    As.continuous.continuousAt.tendsto.eventually (hO.mem_nhds hp)
  have hxN:∀ᶠ z:OrbitPlane in 𝓝 p,i=true→0<z.1:=by
    cases i
    · simp
    · exact (continuous_fst.continuousAt.tendsto.eventually (Ioi_mem_nhds (hx rfl))).mono (fun z hz _=>hz)
  have hyN:∀ᶠ z:OrbitPlane in 𝓝 p,j=true→0<z.2:=by
    cases j
    · simp
    · exact (continuous_snd.continuousAt.tendsto.eventually (Ioi_mem_nhds (hy rfl))).mono (fun z hz _=>hz)
  have hVg:P∘A=ᶠ[𝓝 p]fun z=>v z+(if j then Real.log z.2 else 0):=by
    filter_upwards [hDom,hyN] with z hz hyz
    exact unitPhysicalVLog_relation S i j right north c d hz hyz
  have hLg:L∘A=ᶠ[𝓝 p]fun z=>ell z+(if i then Real.log z.1 else 0):=by
    filter_upwards [hDom,hxN] with z hz hxz
    exact unitPhysicalLambdaLog_relation S i j right north c d hz hxz
  have hVS:ContDiffAt ℝ 2 (fun z=>v z+(if j then Real.log z.2 else 0)) p:=by
    cases j
    · exact vs.add contDiffAt_const
    · exact vs.add (contDiff_snd.contDiffAt.log (hy rfl).ne')
  have hLS:ContDiffAt ℝ 2 (fun z=>ell z+(if i then Real.log z.1 else 0)) p:=by
    cases i
    · exact ls.add contDiffAt_const
    · exact ls.add (contDiff_fst.contDiffAt.log (hx rfl).ne')
  have hρpos:0<(ρ∘A) p:=mul_pos (U_pos S hp) (V_pos S hp)
  have hρd:DifferentiableAt ℝ (ρ∘A) p:=(hρ.comp As).differentiable (by simp) p
  have hV:=unitPhysicalChart_drift S i j right north c d (hρ.differentiable (by simp) _) hpP
  have hU:=unitPhysicalChart_drift S i j right north c d (hρ.differentiable (by simp) _) hpL
  change drift 1 (ρ∘A) (P∘A) p=drift S.μ ρ P (A p) at hV
  change drift 1 (ρ∘A) (L∘A) p=drift S.μ ρ L (A p) at hU
  rw [drift_germ_eq 1 hρd hρpos.ne' (hpP.comp p (As.contDiffAt.of_le (by simp))) hVS hVg,←hRad] at hV
  rw [drift_germ_eq 1 hρd hρpos.ne' (hpL.comp p (As.contDiffAt.of_le (by simp))) hLS hLg,←hRad] at hU
  have EV:=logRadius_drift hO (nativeAreaFields_solves S T) hp
  have EU:=AreaMetric.Comparison.logLapse_drift hO (nativeAreaFields_solves S T) hp
  change drift S.μ ρ P (A p)=
    -S.Λ*Real.exp (2*S.a (A p))-conformalDot S.μ T.Y T.Y (A p)/(2*(S.V (A p))^4) at EV
  change drift S.μ ρ L (A p)=
    -S.Λ*Real.exp (2*S.a (A p))+(conformalDot S.μ T.Y T.Y (A p)/(S.V (A p))^4)/2 at EU
  rw [EV] at hV
  rw [EU] at hU
  have hV':drift 1 (fun z=>flatRadialWeight i j z*q z) (fun z=>v z+(if j then Real.log z.2 else 0)) p=
      -Q/2-2*Tkin:=by
    rw [hV]
    unfold Q Tkin twistEnergy
    ring
  have hU':drift 1 (fun z=>flatRadialWeight i j z*q z) (fun z=>ell z+(if i then Real.log z.1 else 0)) p=
      -Q/2+2*Tkin:=by
    rw [hU]
    unfold Q Tkin twistEnergy
    ring
  obtain ⟨HV,HP⟩:=flatRadial_axial_equations i j qs vs qp hx hy Q Tkin hV'
  exact ⟨HV,HP,flatRadial_lapse_equation i j (qs.differentiableAt (by norm_num)) ls qp hx hy Q Tkin hU'⟩

/-- Exact scale- and sign-alignment of the corner density profile. -/
theorem unitPhysicalQ_corner (S:Space)(right north:Bool)(c d:ℝ)(p:OrbitPlane):
    unitPhysicalQ S true true right north c d p=cornerPhysicalDensityProfile S right north p:=by
  have H:unitPhysicalChart S true true right north c d p=cornerPhysicalOrbit S right north p:=by
    rw [unitPhysicalChart_coords,cornerPhysicalOrbit_coords]
    rfl
  unfold unitPhysicalQ unitPhysicalLapseFactor unitPhysicalAxialFactor cornerPhysicalDensityProfile
  rw [H]
  simp only [ite_true]
  ring

/-- Exact normal-first alignment of the ordinary-axis density. -/
theorem unitPhysicalQ_axis (S:Space)(right north:Bool)(c d:ℝ)(p:OrbitPlane):
    unitPhysicalQ S false true right north c d p=axisPhysicalDensityProfile S north c (p.2,p.1):=by
  have H:unitPhysicalChart S false true right north c d p=
      nativeOpenAxisNormalChart S north c (microscopicEuclidean (p.2,p.1)):=by
    rw [unitPhysicalChart_coords,nativeOpenAxisNormalChart_coords]
    simp [microscopicEuclidean]
  unfold unitPhysicalQ unitPhysicalLapseFactor unitPhysicalAxialFactor axisPhysicalDensityProfile
  rw [H]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
  ring

/-- Exact horizon density with a translated angular coordinate. -/
theorem unitPhysicalQ_horizon (S:Space)(right north:Bool)(c d:ℝ)(p:OrbitPlane):
    unitPhysicalQ S true false right north c d p=horizonDensityProfile S right (p.1,d+p.2):=by
  have H:unitPhysicalChart S true false right north c d p=horizonOrbit S right (p.1,d+p.2):=by
    rw [unitPhysicalChart_coords]
    rfl
  unfold unitPhysicalQ unitPhysicalLapseFactor unitPhysicalAxialFactor horizonDensityProfile horizonNumerator
    TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  rw [H]
  simp only [Bool.false_eq_true,ite_false,ite_true]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
