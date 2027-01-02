/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLocalRadialLogSub
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonAxialProduct3
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonAxialProduct3
import Mathlib.Tactic

/-! The ordinary-axis sector of Theorem F uses lambda = log(q)-v
instead of v. Its actual E3 equation has no singular inhomogeneous
term. The safe even smooth envelope is local to a compact positive
density band; it carries no uniform estimate. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def axisPhysicalLambdaLog (S:Space)(north:Bool)(c:ℝ)(p:OrbitPlane):ℝ:=
  Real.log (axisPhysicalDensityProfile S north c p)-axisPhysicalVLog S north c p

private theorem axisPhysicalLambda_orbit_interior (S:Space)(north:Bool)(c:ℝ)
    {p:OrbitPlane}(hy:p.1∈Ioo 0 (1/4:ℝ))(hx:0<c+p.2)(hx':c+p.2<S.μ*Real.pi):
    axisPhysicalOrbit S north c p∈Exterior:=by
  rw [axisPhysicalOrbit_coords]
  have hx0:(c+p.2)/S.μ∈Ioo (0:ℝ) Real.pi:=⟨div_pos hx S.μ_pos,
    (div_lt_iff₀ S.μ_pos).2 (by linarith)⟩
  have hy0:p.1∈Ioo (0:ℝ) Real.pi:=⟨hy.1,hy.2.trans (by linarith [Real.pi_gt_three])⟩
  cases north
  · exact ⟨hx0,sub_pos.mpr hy0.2,sub_lt_self _ hy0.1⟩
  · exact ⟨hx0,hy0⟩

private theorem axisPhysicalLambdaLog_match (S:Space)(north:Bool)(c:ℝ)
    {p:OrbitPlane}(hy:p.1∈Ioo 0 (1/4:ℝ))(hx:0<c+p.2)(hx':c+p.2<S.μ*Real.pi):
    axisPhysicalLambdaLog S north c p=
      unitPhysicalLambdaLog S false true false north c 0 (p.2,p.1):=by
  have hA:unitPhysicalChart S false true false north c 0 (p.2,p.1)=axisPhysicalOrbit S north c p:=by
    rw [unitPhysicalChart_coords,axisPhysicalOrbit_coords];simp
  have hp:=axisPhysicalLambda_orbit_interior S north c hy hx hx'
  rw [unitPhysicalLambdaLog_eq_logQ_sub S false true false north c 0 (hA.symm ▸ hp)
    (by simp) (fun _=>hy.1),unitPhysicalQ_axis,←axisPhysicalVLog_eq S north c]
  · rfl
  · simpa only [abs_of_pos hy.1] using hy.2.le

private theorem axisPhysicalLambdaLog_germ (S:Space)(north:Bool)(c:ℝ)
    {p:OrbitPlane}(hy:p.1∈Ioo 0 (1/4:ℝ))(hx:0<c+p.2)(hx':c+p.2<S.μ*Real.pi):
    (fun w:OrbitPlane=>axisPhysicalLambdaLog S north c (w.2,w.1))=ᶠ[𝓝 (p.2,p.1)]
      unitPhysicalLambdaLog S false true false north c 0:=by
  have O:IsOpen (Ioo (-c) (S.μ*Real.pi-c)×ˢIoo (0:ℝ) (1/4:ℝ)):=isOpen_Ioo.prod isOpen_Ioo
  filter_upwards [O.mem_nhds (show (p.2,p.1)∈Ioo (-c) (S.μ*Real.pi-c)×ˢIoo (0:ℝ) (1/4:ℝ)
    from ⟨⟨by linarith,by linarith⟩,hy⟩)] with w hw
  exact axisPhysicalLambdaLog_match S north c (p:=(w.2,w.1)) hw.2 (by linarith [hw.1.1]) (by linarith [hw.1.2])

private theorem swapDot {q f:OrbitPlane→ℝ}(qs:ContDiff ℝ ∞ q)(fs:ContDiff ℝ ∞ f)(p:OrbitPlane):
    conformalDot 1 (fun w=>q (w.2,w.1)) (fun w=>f (w.2,w.1)) (p.2,p.1)=
      conformalDot 1 q f p:=by
  change (1:ℝ)⁻¹^2*(orbD 0 (fun w=>q (w.2,w.1)) (p.2,p.1)*
      orbD 0 (fun w=>f (w.2,w.1)) (p.2,p.1))+
      orbD 1 (fun w=>q (w.2,w.1)) (p.2,p.1)*orbD 1 (fun w=>f (w.2,w.1)) (p.2,p.1)=
    (1:ℝ)⁻¹^2*(orbD 0 q p*orbD 0 f p)+orbD 1 q p*orbD 1 f p
  rw [meridianSwap_orbD qs,meridianSwap_orbD qs,meridianSwap_orbD fs,meridianSwap_orbD fs]
  norm_num
  ring

/-- Actual ordinary-axis logarithmic lapse: literal physical chart,
true positive divided density, and globally smooth even envelope
on a prescribed compact strip strictly away from the horizons.
The true E3 Laplacian and divided-density drift have only the
regular potential and twist sources, up to and including the axis. -/
theorem axisPhysicalLambda_lift3 (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)
    {a b:ℝ}(hab:a<b)(ha:0<c+a)(hb:c+b<S.μ*Real.pi):
    let q:=axisPhysicalDensityProfile S north c
    let v:=axisPhysicalVLog S north c
    let ell:=axisPhysicalLambdaLog S north c
    let Q:=axisPhysicalDensityPotential S north c
    let Tkin:=twistEnergy S T∘axisPhysicalOrbit S north c
    let K:=Icc (0:ℝ) (1/4:ℝ)×ˢIcc a b
    ∃m>0,let e:=radialLogSubEnvelope m q v
      ContDiff ℝ ∞ e∧(∀x y,e (-x,y)=e (x,y))∧
      (∀p∈K,m≤q p∧e=ᶠ[𝓝 p]ell)∧
      ∀z:E₃,radialPoint z∈K→
        0<lift3 q z∧(lift3 e=ᶠ[𝓝 z]lift3 ell)∧
        ContDiffAt ℝ ∞ (lift3 ell) z∧
        Δ (lift3 ell) z+
          (∑i:Fin 3,partialDeriv i (lift3 q) z*partialDeriv i (lift3 ell) z)/lift3 q z=
            -Q (radialPoint z)/2+2*Tkin (radialPoint z):=by
  let q:=axisPhysicalDensityProfile S north c
  let v:=axisPhysicalVLog S north c
  let ell:=axisPhysicalLambdaLog S north c
  let Q:=axisPhysicalDensityPotential S north c
  let Tkin:=twistEnergy S T∘axisPhysicalOrbit S north c
  let K:=Icc (0:ℝ) (1/4:ℝ)×ˢIcc a b
  have qs:=axisPhysicalDensityProfile_smooth S north c
  have qe:=axisPhysicalDensityProfile_even S north c
  have vs:=axisPhysicalVLog_smooth S north c
  have ve:=axisPhysicalVLog_even S north c
  have hqp:∀p∈K,0<q p:=by
    intro p hp
    exact axisPhysicalDensityProfile_pos S north c
      ⟨hp.1.1,hp.1.2.trans_lt (by linarith [Real.pi_gt_three])⟩
      (by linarith [hp.2.1]) (by linarith [hp.2.2])
  have hc:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have hne:K.Nonempty:=⟨(0,a),⟨by norm_num,le_rfl,hab.le⟩⟩
  obtain ⟨p0,hp0,hmin⟩:=hc.exists_isMinOn hne qs.continuous.continuousOn
  let m:=q p0
  have hm:0<m:=hqp p0 hp0
  let e:=radialLogSubEnvelope m q v
  have es:=radialLogSubEnvelope_smooth hm qs vs
  have ee:=radialLogSubEnvelope_even m qe ve
  have E:∀p∈K,m≤q p∧e=ᶠ[𝓝 p]ell:=by
    intro p hp
    have H:m≤q p:=hmin hp
    exact ⟨H,radialLogSubEnvelope_germ (p:=p) (v:=v) hm qs.continuous (by linarith)⟩
  refine ⟨m,hm,es,ee,E,?_⟩
  have Qc:Continuous Q:=(axisPhysicalDensityPotential_smooth S north c).continuous
  have Tc:Continuous Tkin:=twistComposition_continuous S T (axisPhysicalOrbit_smooth S north c).continuous
  have Eq:∀p∈Ioo (0:ℝ) (1/4:ℝ)×ˢIoo a b,
      flatRadialLaplacian true false e p+conformalDot 1 q e p/q p=-Q p/2+2*Tkin p:=by
    intro p hp
    let P:OrbitPlane:=(p.2,p.1)
    have hpK:p∈K:=⟨⟨hp.1.1.le,hp.1.2.le⟩,⟨hp.2.1.le,hp.2.2.le⟩⟩
    have hx:0<c+p.2:=by linarith [hp.2.1]
    have hx':c+p.2<S.μ*Real.pi:=by linarith [hp.2.2]
    have hA:unitPhysicalChart S false true false north c 0 P=axisPhysicalOrbit S north c p:=by
      rw [unitPhysicalChart_coords,axisPhysicalOrbit_coords];simp [P]
    have hpPhys:=axisPhysicalLambda_orbit_interior S north c hp.1 hx hx'
    have hq:unitPhysicalQ S false true false north c 0=(fun w=>q (w.2,w.1)):=
      funext (unitPhysicalQ_axis S false north c 0)
    have hE:(fun w:OrbitPlane=>e (w.2,w.1))=ᶠ[𝓝 P]unitPhysicalLambdaLog S false true false north c 0:=by
      have h0:Continuous (fun w:OrbitPlane=>(w.2,w.1)):=continuous_snd.prodMk continuous_fst
      have H:=((E p hpK).2.comp_tendsto (h0.continuousAt (x:=P)).tendsto)
      exact H.trans (axisPhysicalLambdaLog_germ S north c hp.1 hx hx')
    have H:=(unitPhysical_regular_equations S T false true false north c 0
      (p:=P) (hA.symm ▸ hpPhys) (by simp) (fun _=>hp.1.1)).2.2
    simp only [Bool.false_eq_true,ite_false,sub_zero] at H
    rw [hq,hA,←flatLap_germ false true hE,meridianSwap_lap es] at H
    have D(i:Fin 2):orbD i (unitPhysicalLambdaLog S false true false north c 0) P=
        orbD i (fun w=>e (w.2,w.1)) P:=(orbD_eventuallyEq hE i).eq_of_nhds.symm
    change _+conformalDot 1 (fun w=>q (w.2,w.1))
      (unitPhysicalLambdaLog S false true false north c 0) P/q p=_ at H
    have HD:conformalDot 1 (fun w=>q (w.2,w.1))
      (unitPhysicalLambdaLog S false true false north c 0) P=
      conformalDot 1 q e p:=by
      rw [←swapDot qs es]
      change (1:ℝ)⁻¹^2*(orbD 0 (fun w=>q (w.2,w.1)) P*
        orbD 0 (unitPhysicalLambdaLog S false true false north c 0) P)+
        orbD 1 (fun w=>q (w.2,w.1)) P*orbD 1 (unitPhysicalLambdaLog S false true false north c 0) P=_
      rw [D 0,D 1]
      rfl
    rw [HD] at H
    exact H
  intro z hz
  have H:=singleRadialLapse_lift3 qs qe es ee Qc Tc (by norm_num) hab hqp Eq z hz.1.2 hz.2
  have E3:lift3 e=ᶠ[𝓝 z]lift3 ell:=(E (radialPoint z) hz).2.comp_tendsto radialPoint_continuous.continuousAt.tendsto
  have D(i:Fin 3):partialDeriv i (lift3 ell) z=partialDeriv i (lift3 e) z:=by
    unfold partialDeriv
    rw [E3.fderiv_eq]
  refine ⟨H.1,E3,(lift3_smooth es ee).contDiffAt.congr_of_eventuallyEq E3.symm,?_⟩
  change Δ (lift3 ell) z+
    (∑i:Fin 3,partialDeriv i (lift3 q) z*partialDeriv i (lift3 ell) z)/lift3 q z=
      -Q (radialPoint z)/2+2*Tkin (radialPoint z)
  simp_rw [D]
  rw [←(InnerProductSpace.laplacian_congr_nhds E3).eq_of_nhds]
  exact H.2

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
