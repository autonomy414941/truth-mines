/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitPhysicalRegularEquations
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteRegularConstraintJets
import all TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLift
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalDensity6
import Mathlib.Tactic

/-! The literal conformal scalar equation in each of the four
physical charts. The two logarithmic radial factors occur only
in orthogonal coordinates, and their mixed product vanishes.
The statement is at genuine positive-radius physical points;
no smooth quotient or bound is inferred from it. -/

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
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem logRadialX_derivative (i:Bool){p:OrbitPlane}(hx:i=true→0<p.1)
    (k:Fin 2):
    orbD k (fun z:OrbitPlane=>if i then Real.log z.1 else 0) p=
      if k=0 then flatRadialCoefficientX i p else 0:=by
  cases i
  · simp [flatRadialCoefficientX,orbD]
  · change orbD k (fun z:OrbitPlane=>Real.log z.1) p=_
    rw [orbD_log_at (f:=Prod.fst) differentiableAt_fst (hx rfl).ne']
    fin_cases k
    · change orbD 0 (Prod.fst:OrbitPlane→ℝ) p/p.1=flatRadialCoefficientX true p
      rw [density_coordD0];simp [flatRadialCoefficientX,one_div]
    · change orbD 1 (Prod.fst:OrbitPlane→ℝ) p/p.1=0
      rw [density_coordD1];simp

private theorem logRadialY_derivative (j:Bool){p:OrbitPlane}(hy:j=true→0<p.2)
    (k:Fin 2):
    orbD k (fun z:OrbitPlane=>if j then Real.log z.2 else 0) p=
      if k=1 then flatRadialCoefficientY j p else 0:=by
  cases j
  · simp [flatRadialCoefficientY,orbD]
  · change orbD k (fun z:OrbitPlane=>Real.log z.2) p=_
    rw [orbD_log_at (f:=Prod.snd) differentiableAt_snd (hy rfl).ne']
    fin_cases k
    · change orbD 0 (Prod.snd:OrbitPlane→ℝ) p/p.2=0
      rw [coordSndD0];simp
    · change orbD 1 (Prod.snd:OrbitPlane→ℝ) p/p.2=flatRadialCoefficientY true p
      rw [coordSndD1];simp [flatRadialCoefficientY,one_div]

/-- The actual signed coordinate logarithmic gradients expand
by their true orthogonal radial derivatives. -/
theorem unitPhysical_conformal_equation (S:Space)(T:GlobalTwist S)
    (i j right north:Bool)(c d:ℝ){p:OrbitPlane}
    (hp:unitPhysicalChart S i j right north c d p∈Exterior)
    (hx:i=true→0<p.1)(hy:j=true→0<p.2):
    let A:=unitPhysicalChart S i j right north c d
    let v:=unitPhysicalVLog S i j right north c d
    let ell:=unitPhysicalLambdaLog S i j right north c d
    conformalLaplacian 1 (S.a∘A) p=
      twistEnergy S T (A p)+conformalDot 1 ell v p+
        flatRadialCoefficientX i p*orbD 0 v p+
        flatRadialCoefficientY j p*orbD 1 ell p:=by
  let A:=unitPhysicalChart S i j right north c d
  let v:=unitPhysicalVLog S i j right north c d
  let ell:=unitPhysicalLambdaLog S i j right north c d
  let P:=fun z=>Real.log (S.V z)
  let L:=fun z=>Real.log (S.U z)
  have hO:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have As:=unitPhysicalChart_smooth S i j right north c d
  have hup:0<S.U (A p):=U_pos S hp
  have hvp:0<S.V (A p):=V_pos S hp
  have ud:DifferentiableAt ℝ S.U (A p):=(U_smooth S).differentiable (by simp) _
  have vd:DifferentiableAt ℝ S.V (A p):=(V_smooth S).differentiable (by simp) _
  have hLd:DifferentiableAt ℝ L (A p):=(ud.hasFDerivAt.log hup.ne').differentiableAt
  have hPd:DifferentiableAt ℝ P (A p):=(vd.hasFDerivAt.log hvp.ne').differentiableAt
  have hdot:conformalDot S.μ L P (A p)=
      conformalDot S.μ S.U S.V (A p)/(S.U (A p)*S.V (A p)):=by
    change S.μ⁻¹^2*(orbD 0 L (A p)*orbD 0 P (A p))+orbD 1 L (A p)*orbD 1 P (A p)=
      (S.μ⁻¹^2*(orbD 0 S.U (A p)*orbD 0 S.V (A p))+orbD 1 S.U (A p)*orbD 1 S.V (A p))/
        (S.U (A p)*S.V (A p))
    dsimp only [L,P]
    rw [orbD_log_at ud hup.ne' 0,orbD_log_at ud hup.ne' 1,
      orbD_log_at vd hvp.ne' 0,orbD_log_at vd hvp.ne' 1]
    field_simp [hup.ne',hvp.ne']
  have hAeq:=scalar_A S T hp
  have hSigma:conformalLaplacian S.μ S.a (A p)=
      twistEnergy S T (A p)+conformalDot S.μ L P (A p):=by
    change conformalLaplacian S.μ S.a (A p)-
      conformalDot S.μ S.U S.V (A p)/(S.U (A p)*S.V (A p))-
      twistEnergy S T (A p)=0 at hAeq
    rw [hdot]
    linarith only [hAeq]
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
  have hdv:DifferentiableAt ℝ v p:=((unitPhysicalAxialFactor_smooth S i j right north c d).differentiable
    (by simp) p).hasFDerivAt.log (unitPhysicalAxialFactor_pos S i j right north c d hp hy).ne' |>.differentiableAt
  have hdl:DifferentiableAt ℝ ell p:=((unitPhysicalLapseFactor_smooth S i j right north c d).differentiable
    (by simp) p).hasFDerivAt.log (unitPhysicalLapseFactor_pos S i j right north c d hp hx).ne' |>.differentiableAt
  have hlogX:DifferentiableAt ℝ (fun z:OrbitPlane=>if i then Real.log z.1 else 0) p:=by
    cases i
    · exact differentiableAt_const _
    · exact (differentiableAt_fst.hasFDerivAt.log (hx rfl).ne').differentiableAt
  have hlogY:DifferentiableAt ℝ (fun z:OrbitPlane=>if j then Real.log z.2 else 0) p:=by
    cases j
    · exact differentiableAt_const _
    · exact (differentiableAt_snd.hasFDerivAt.log (hy rfl).ne').differentiableAt
  have hxD(k:Fin 2):
      orbD k (L∘A) p=orbD k ell p+(if k=0 then flatRadialCoefficientX i p else 0):=by
    calc
      _=orbD k (fun z=>ell z+(if i then Real.log z.1 else 0)) p:=by
        unfold orbD
        rw [hLg.fderiv_eq]
      _=orbD k ell p+orbD k (fun z=>if i then Real.log z.1 else 0) p:=orbD_add_at hdl hlogX k
      _=_:=by rw [logRadialX_derivative i hx k]
  have hyD(k:Fin 2):
      orbD k (P∘A) p=orbD k v p+(if k=1 then flatRadialCoefficientY j p else 0):=by
    calc
      _=orbD k (fun z=>v z+(if j then Real.log z.2 else 0)) p:=by
        unfold orbD
        rw [hVg.fderiv_eq]
      _=orbD k v p+orbD k (fun z=>if j then Real.log z.2 else 0) p:=orbD_add_at hdv hlogY k
      _=_:=by rw [logRadialY_derivative j hy k]
  change conformalLaplacian 1 (S.a∘A) p=
    twistEnergy S T (A p)+conformalDot 1 ell v p+
      flatRadialCoefficientX i p*orbD 0 v p+flatRadialCoefficientY j p*orbD 1 ell p
  rw [unitPhysicalChart_laplacian S i j right north c d (S.a_smooth.contDiffAt.of_le (by simp)),
    hSigma,←unitPhysicalChart_dot S i j right north c d hLd hPd]
  change twistEnergy S T (A p)+
    ((1:ℝ)⁻¹^2*(orbD 0 (L∘A) p*orbD 0 (P∘A) p)+orbD 1 (L∘A) p*orbD 1 (P∘A) p)=
    twistEnergy S T (A p)+
      ((1:ℝ)⁻¹^2*(orbD 0 ell p*orbD 0 v p)+orbD 1 ell p*orbD 1 v p)+
      flatRadialCoefficientX i p*orbD 0 v p+flatRadialCoefficientY j p*orbD 1 ell p
  rw [hxD 0,hxD 1,hyD 0,hyD 1]
  norm_num
  ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
