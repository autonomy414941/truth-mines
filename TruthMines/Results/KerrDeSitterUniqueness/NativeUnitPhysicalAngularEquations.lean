/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitPhysicalRegularEquations
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonAxialProduct3
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonAxialProduct3
import all TruthMines.Results.KerrDeSitterUniqueness.NativeFlatRadialDriftAlgebra
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistAxis
import Mathlib.Tactic

/-! Exact undivided angular logarithm and affine twist on positive angular
patches. The cut-off logarithm is smooth on the entire chart, and equals the
actual logarithm on the specified angular interval. The equations use the
actual native density, twist and cosmological source. -/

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

def unitPhysicalAngularLog (S:Space)(i right:Bool)(c d r:ℝ)(p:OrbitPlane):ℝ :=
  Real.log (horizonPositiveSine d r p.2*S.v₀ (unitPhysicalChart S i false right false c d p))

def unitPhysicalAngularTwist (S:Space)(T:GlobalTwist S)(i right:Bool)(c d Yc η:ℝ)
    (p:OrbitPlane):ℝ :=
  (T.Y (unitPhysicalChart S i false right false c d p)-Yc)/η

theorem unitPhysicalAngularLog_smooth (S:Space)(i right:Bool)(c:ℝ){d r:ℝ}
    (hr:0<r)(hd:2*r<d)(hd':d+2*r<Real.pi):
    ContDiff ℝ ∞ (unitPhysicalAngularLog S i right c d r):=
  (((horizonPositiveSine_smooth d r).comp contDiff_snd).mul
    (S.v₀_smooth.comp (unitPhysicalChart_smooth S i false right false c d))).log
    (fun p=>(mul_pos (horizonPositiveSine_pos hr hd hd' p.2) (vProfile_pos S _)).ne')

theorem unitPhysicalAngularLog_eq (S:Space)(i right:Bool)(c:ℝ){d r:ℝ}
    (hr:0<r){p:OrbitPlane}(hp:|p.2|≤r):
    unitPhysicalAngularLog S i right c d r p =
      unitPhysicalVLog S i false right false c d p:=by
  have H:(unitPhysicalChart S i false right false c d p).2=d+p.2:=by
    rw [unitPhysicalChart_coords];rfl
  simp [unitPhysicalAngularLog,unitPhysicalVLog,unitPhysicalAxialFactor,H,
    horizonPositiveSine_eq hr hp]

theorem unitPhysicalAngularTwist_smooth (S:Space)(T:GlobalTwist S)(i right:Bool)(c d Yc η:ℝ):
    ContDiff ℝ ∞ (unitPhysicalAngularTwist S T i right c d Yc η):=
  ((T.smooth.comp (unitPhysicalChart_smooth S i false right false c d)).sub
    contDiff_const).div_const _

theorem unitPhysicalAngularLog_even (S:Space)(right:Bool)(c d r x y:ℝ):
    unitPhysicalAngularLog S true right c d r (-x,y)=
      unitPhysicalAngularLog S true right c d r (x,y):=by
  have H(p:OrbitPlane):unitPhysicalChart S true false right false c d p=
      horizonOrbit S right (p.1,d+p.2):=by rw [unitPhysicalChart_coords];rfl
  unfold unitPhysicalAngularLog
  simp only [H,horizonOrbit_even S right S.v₀_reflected]

theorem unitPhysicalAngularTwist_even (S:Space)(T:GlobalTwist S)(right:Bool)(c d Yc η x y:ℝ):
    unitPhysicalAngularTwist S T true right c d Yc η (-x,y)=
      unitPhysicalAngularTwist S T true right c d Yc η (x,y):=by
  have H(p:OrbitPlane):unitPhysicalChart S true false right false c d p=
      horizonOrbit S right (p.1,d+p.2):=by rw [unitPhysicalChart_coords];rfl
  unfold unitPhysicalAngularTwist
  simp only [H,horizonOrbit_even S right T.reflected]

/-- The twist is translated and divided by a constant only; its energy
identity is multiplicative, so that it also has a continuous closure. -/
theorem unitPhysical_angular_equations (S:Space)(T:GlobalTwist S)(i right:Bool)
    (c:ℝ){d r:ℝ}(Yc:ℝ){η:ℝ}(hr:0<r)(hd:2*r<d)(hd':d+2*r<Real.pi)(hη:0<η)
    {p:OrbitPlane}(hp:unitPhysicalChart S i false right false c d p∈Exterior)
    (hx:i=true→0<p.1)(hy:|p.2|<r):
    let A:=unitPhysicalChart S i false right false c d
    let q:=unitPhysicalQ S i false right false c d
    let w:=unitPhysicalAngularLog S i right c d r
    let ψ:=unitPhysicalAngularTwist S T i right c d Yc η
    let Q:=2*S.Λ*Real.exp (2*S.a (A p))
    let Tk:=twistEnergy S T (A p)
    flatRadialLaplacian i false w p=-conformalDot 1 q w p/q p-Q/2-2*Tk ∧
    flatRadialLaplacian i false ψ p=-conformalDot 1 q ψ p/q p+4*conformalDot 1 w ψ p ∧
    4*(S.V (A p))^4*Tk=η^2*conformalDot 1 ψ ψ p:=by
  let A:=unitPhysicalChart S i false right false c d
  let q:=unitPhysicalQ S i false right false c d
  let w:=unitPhysicalAngularLog S i right c d r
  let ψ:=unitPhysicalAngularTwist S T i right c d Yc η
  let ρ:=fun z=>S.U z*S.V z
  let P:=fun z=>Real.log (S.V z)
  let Y:=T.Y∘A
  let Q:=2*S.Λ*Real.exp (2*S.a (A p))
  let Tk:=twistEnergy S T (A p)
  have As:=unitPhysicalChart_smooth S i false right false c d
  have qs:=unitPhysicalQ_smooth S i false right false c d
  have ws:=unitPhysicalAngularLog_smooth S i right c hr hd hd'
  have ψs:=unitPhysicalAngularTwist_smooth S T i right c d Yc η
  have Ys:ContDiff ℝ ∞ Y:=T.smooth.comp As
  have hq:=unitPhysicalQ_pos S i false right false c d hp hx (by simp)
  have hV:=V_pos S hp
  have Ps:ContDiffAt ℝ 2 P (A p):=((V_smooth S).contDiffAt.of_le (by simp)).log hV.ne'
  have ρs:ContDiff ℝ ∞ ρ:=(U_smooth S).mul (V_smooth S)
  have hRad:(fun z=>flatRadialWeight i false z*q z)=ρ∘A:=funext (unitPhysicalQ_radius S i false right false c d)
  have E:w=ᶠ[𝓝 p]unitPhysicalVLog S i false right false c d:=by
    have O:IsOpen {z:OrbitPlane| |z.2|<r}:=isOpen_lt continuous_snd.abs continuous_const
    filter_upwards [O.mem_nhds hy] with z hz
    exact unitPhysicalAngularLog_eq S i right c hr (le_of_lt hz)
  have hDom:∀ᶠ z in 𝓝 p,A z∈Exterior:=
    As.continuous.continuousAt.tendsto.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
  have hP:P∘A=ᶠ[𝓝 p]w:=by
    filter_upwards [hDom,E] with z hz he
    have H:=unitPhysicalVLog_relation S i false right false c d hz (by simp)
    simpa [P,Function.comp_def,A,he] using H
  have hW:flatRadialLaplacian i false w p=-conformalDot 1 q w p/q p-Q/2-2*Tk:=by
    have H:flatRadialLaplacian i false (unitPhysicalVLog S i false right false c d) p+
        conformalDot 1 q (unitPhysicalVLog S i false right false c d) p/q p=
        -Q/2-2*Tk:=
      by simpa [Q,Tk] using (unitPhysical_regular_equations S T i false right false c d hp hx (by simp)).1
    rw [←flatLap_germ i false E] at H
    have HD:conformalDot 1 q (unitPhysicalVLog S i false right false c d) p=conformalDot 1 q w p:=by
      rw [flatDot1,flatDot1,←(orbD_eventuallyEq E 0).eq_of_nhds,←(orbD_eventuallyEq E 1).eq_of_nhds]
    rw [HD] at H
    calc
      _ = -Q/2-2*Tk-conformalDot 1 q w p/q p := eq_sub_of_add_eq H
      _ = _ := by ring
  have D(k:Fin 2):orbD k ψ p=orbD k Y p/η:=by
    have H:ψ=fun z=>η⁻¹*(Y z-Yc):=by
      funext z; unfold ψ unitPhysicalAngularTwist Y; rw [div_eq_mul_inv,mul_comm];rfl
    rw [H,orbD_scale_local k η⁻¹ ((Ys.sub contDiff_const).differentiable (by simp) p)]
    have HD:orbD k (fun z=>Y z-Yc) p=orbD k Y p:=by
      change fderiv ℝ (fun z=>Y z-Yc) p (planarBasis k)=_
      rw [((Ys.differentiable (by simp) p).hasFDerivAt.sub_const Yc).fderiv]
    rw [HD];ring
  have ET:conformalDot S.μ T.Y T.Y (A p)=η^2*conformalDot 1 ψ ψ p:=by
    have H:=unitPhysicalChart_dot S i false right false c d
      (T.smooth.differentiable (by simp) (A p)) (T.smooth.differentiable (by simp) (A p))
    change conformalDot 1 Y Y p=_ at H
    rw [←H]
    simp only [flatDot1,D]
    field_simp [hη.ne']
  have hT:4*(S.V (A p))^4*Tk=η^2*conformalDot 1 ψ ψ p:=by
    unfold Tk twistEnergy
    rw [ET]
    have hV':S.V (A p)≠0:=hV.ne'
    field_simp [hV']
  have hTwist:drift 1 (ρ∘A) Y p=4*conformalDot 1 (P∘A) Y p:=by
    have H:=unitPhysicalChart_drift S i false right false c d (p:=p)
      (ρs.differentiable (by simp) _) (T.smooth.contDiffAt.of_le (by simp))
    change drift 1 (ρ∘A) Y p=drift S.μ ρ T.Y (A p) at H
    have hn:drift S.μ ρ T.Y (A p)=4*conformalDot S.μ P T.Y (A p):=
      twist_drift (isOpen_Ioo.prod isOpen_Ioo) (nativeAreaFields_solves S T) hp
    rw [H,hn]
    rw [←unitPhysicalChart_dot S i false right false c d
      (Ps.differentiableAt (by norm_num)) (T.smooth.differentiable (by simp) _)]
  have hψ:drift 1 (ρ∘A) ψ p=drift 1 (ρ∘A) Y p/η:=by
    have H(t:ℝ):HasDerivAt (fun x:ℝ=>(x-Yc)/η) (1/η) t:=
      ((hasDerivAt_id t).sub_const Yc).div_const η
    change drift 1 (ρ∘A) (fun z=>(Y z-Yc)/η) p=_
    rw [drift_chain 1 (ρ∘A) (Ys.contDiffAt.of_le (by simp))
      (Eventually.of_forall H) (hasDerivAt_const _ (1/η)),zero_mul,zero_add]
    ring
  have hDot:conformalDot 1 (P∘A) Y p/η=conformalDot 1 w ψ p:=by
    rw [flatDot1,flatDot1,(orbD_eventuallyEq hP 0).eq_of_nhds,(orbD_eventuallyEq hP 1).eq_of_nhds,D,D]
    ring
  rw [hTwist] at hψ
  rw [←hRad,flatRadialWeight_drift i false (qs.differentiable (by simp) p) hq hx (by simp)] at hψ
  refine ⟨hW,?_,hT⟩
  rw [show 4*conformalDot 1 (P∘A) Y p/η=4*conformalDot 1 w ψ p by
    rw [mul_div_assoc,hDot]] at hψ
  calc
    _=4*conformalDot 1 w ψ p-conformalDot 1 q ψ p/q p:=eq_sub_of_add_eq hψ
    _=_:=by ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
