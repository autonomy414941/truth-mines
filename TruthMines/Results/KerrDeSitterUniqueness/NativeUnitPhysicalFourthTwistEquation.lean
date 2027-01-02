/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatRadialFourthTwist
import all TruthMines.Results.KerrDeSitterUniqueness.NativeFlatRadialDriftAlgebra
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistAxis
import Mathlib.Tactic

/-! The exact regular fourth-order twist equation of the actual frozen
native fields in a unit physical corner or open-axis chart. -/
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

theorem unitPhysical_fourthTwist_equations (S:Space)(T:GlobalTwist S)(i right north:Bool)
    (c d:ℝ){p:OrbitPlane}
    (hp:unitPhysicalChart S i true right north c d p∈Exterior)
    (hx:i=true→0<p.1)(hy:0<p.2)(hy':p.2<1/4):
    let A:=unitPhysicalChart S i true right north c d
    let q:=unitPhysicalQ S i true right north c d
    let v:=unitPhysicalVLog S i true right north c d
    let z:=unitPhysicalRegularTwistZ S T i right north c d
    let f:=fun w=>Real.log (q w)-4*v w
    flatTwistRadialLaplacian i z p= -conformalDot 1 f z p-4*z p/p.2*orbD 1 f p ∧
    twistEnergy S T (A p)=Real.exp (-4*v p)/4*
      (p.2^4*conformalDot 1 z z p+8*p.2^3*z p*orbD 1 z p+16*p.2^2*z p^2) :=by
  let A:=unitPhysicalChart S i true right north c d
  let q:=unitPhysicalQ S i true right north c d
  let v:=unitPhysicalVLog S i true right north c d
  let z:=unitPhysicalRegularTwistZ S T i right north c d
  let ρ:=fun w=>S.U w*S.V w
  let ρp:=fun w=>flatRadialWeight i true w*q w
  let P:=fun w=>Real.log (S.V w)
  let L:=fun w=>v w+Real.log w.2
  let Ya:=relativeAxisTwistValue T north
  let Y:=T.Y∘A
  let ψ:=fun w=>Y w-Ya
  let Ψ:=fun w=>w.2^4*z w
  have As:=unitPhysicalChart_smooth S i true right north c d
  have qs:ContDiff ℝ ∞ q:=unitPhysicalQ_smooth S i true right north c d
  have zs:ContDiff ℝ ∞ z:=unitPhysicalRegularTwistZ_smooth S T i right north c d
  have hq:=unitPhysicalQ_pos S i true right north c d hp hx (fun _=>hy)
  have hax:=unitPhysicalAxialFactor_pos S i true right north c d hp (fun _=>hy)
  have vs:ContDiffAt ℝ 2 v p:=((unitPhysicalAxialFactor_smooth S i true right north c d).contDiffAt.of_le (by simp)).log hax.ne'
  have ρs:ContDiff ℝ ∞ ρ:=(U_smooth S).mul (V_smooth S)
  have Y0s:ContDiffAt ℝ 2 T.Y (A p):=T.smooth.contDiffAt.of_le (by simp)
  have Ys:ContDiff ℝ ∞ Y:=T.smooth.comp As
  have ψs:ContDiff ℝ ∞ ψ:=Ys.sub contDiff_const
  have Ψs:ContDiff ℝ ∞ Ψ:=(contDiff_snd.pow 4).mul zs
  have Ps:ContDiffAt ℝ 2 P (A p):=((V_smooth S).contDiffAt.of_le (by simp)).log (V_pos S hp).ne'
  have hRad:ρp=ρ∘A:=funext (unitPhysicalQ_radius S i true right north c d)
  have hO:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have hDom:∀ᶠ w in 𝓝 p,A w∈Exterior:=
    As.continuous.continuousAt.tendsto.eventually (hO.mem_nhds hp)
  have hYpos:∀ᶠ w:OrbitPlane in 𝓝 p,0<w.2:=
    continuous_snd.continuousAt.tendsto.eventually (Ioi_mem_nhds hy)
  have hYsmall:∀ᶠ w:OrbitPlane in 𝓝 p,w.2<1/4:=
    continuous_snd.continuousAt.tendsto.eventually (Iio_mem_nhds hy')
  have hPg:P∘A=ᶠ[𝓝 p]L:=by
    filter_upwards [hDom,hYpos] with w hw hwy
    exact unitPhysicalVLog_relation S i true right north c d hw (fun _=>hwy)
  have hΨ:ψ=ᶠ[𝓝 p]Ψ:=by
    filter_upwards [hYpos,hYsmall] with w hwy hw'
    exact (unitPhysicalRegularTwistZ_factor S T i right north c d
      (abs_le.mpr ⟨by linarith,hw'.le⟩)).symm
  have hYrate(k:Fin 2):orbD k Y p=orbD k Ψ p:=by
    have h1:orbD k ψ p=orbD k Y p:=by
      calc
        _=orbD k Y p-orbD k (fun _=>Ya) p:=
          directional_sub_real (planarBasis k) (Ys.differentiable (by simp) p) (differentiableAt_const Ya)
        _=_:=by simp [orbD]
    exact h1.symm.trans (directional_congr (planarBasis k) hΨ)
  have hPrate(k:Fin 2):orbD k (P∘A) p=orbD k L p:=
    directional_congr (planarBasis k) hPg
  have hnativeTwist:drift S.μ ρ T.Y (A p)=4*conformalDot S.μ P T.Y (A p):=
    twist_drift hO (nativeAreaFields_solves S T) hp
  have hchartD:=unitPhysicalChart_drift S i true right north c d
    (ρs.differentiable (by simp) (A p)) Y0s
  have hchartDot:=unitPhysicalChart_dot S i true right north c d
    (Ps.differentiableAt (by norm_num)) (Y0s.differentiableAt (by norm_num))
  change drift 1 (ρ∘A) Y p=drift S.μ ρ T.Y (A p) at hchartD
  change conformalDot 1 (P∘A) Y p=conformalDot S.μ P T.Y (A p) at hchartDot
  have hTwist:drift 1 ρp Y p=4*conformalDot 1 (P∘A) Y p:=by
    rw [hRad,hchartD,hnativeTwist,←hchartDot]
  have hshift:drift 1 ρp ψ p=drift 1 ρp Y p:=by
    have he(t:ℝ):HasDerivAt (fun r=>r-Ya) 1 t:=(hasDerivAt_id t).sub_const Ya
    unfold ψ
    rw [drift_chain 1 ρp (Ys.contDiffAt.of_le (by simp)) (Eventually.of_forall he)
        (hasDerivAt_const _ (1:ℝ)),zero_mul,one_mul,zero_add]
  have hρp:0<ρp p:=by
    rw [hRad]
    exact mul_pos (U_pos S hp) (V_pos S hp)
  have hρpd:DifferentiableAt ℝ ρp p:=by
    rw [hRad]; exact (ρs.comp As).differentiable (by simp) p
  have hG:drift 1 ρp ψ p=drift 1 ρp Ψ p:=
    drift_germ_eq 1 hρpd hρp.ne' (ψs.contDiffAt.of_le (by simp)) (Ψs.contDiffAt.of_le (by simp)) hΨ
  have hEq:drift 1 ρp Ψ p=4*conformalDot 1 L Ψ p:=by
    rw [←hG,hshift,hTwist]
    simp only [flatDot1,hPrate,hYrate]
  have hT:conformalDot S.μ T.Y T.Y (A p)=conformalDot 1 Ψ Ψ p:=by
    rw [←unitPhysicalChart_dot S i true right north c d (Y0s.differentiableAt (by norm_num))
      (Y0s.differentiableAt (by norm_num))]
    change conformalDot 1 Y Y p=_
    simp only [flatDot1,hYrate]
  have hV:S.V (A p)=p.2*Real.exp (v p):=by
    have he:Real.exp (v p)=unitPhysicalAxialFactor S i true right north c d p:=
      Real.exp_log hax
    rw [he]
    exact (unitPhysicalAxialFactor_radius S i true right north c d p).symm
  refine ⟨flatRadial_fourthTwist_equation i (qs.contDiffAt.of_le (by simp)) vs
    (zs.contDiffAt.of_le (by simp)) hq hx hy hEq,?_⟩
  unfold twistEnergy
  rw [hT,hV]
  exact flatRadial_fourthTwist_energy (zs.differentiable (by simp) p) hy (v p)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
