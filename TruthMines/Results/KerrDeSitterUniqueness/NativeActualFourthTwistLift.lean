/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFourthTwistSourceClosure
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitPhysicalFourthTwistEquation
import all TruthMines.Results.KerrDeSitterUniqueness.NativeFlatRadialDriftAlgebra
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonAxialProduct3
import Mathlib.Tactic

/-! Actual corner and ordinary axial sixth-normal lifts with their
continuous source on precisely the local positive-density domains.
Neither global positivity of the divided density nor uniform bounds
on the force are assumed. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift
local notation "E₈" => EuclideanSpace ℝ (Fin 8)
local notation "E₇" => EuclideanSpace ℝ (Fin 7)

def cornerPhysicalTwistZ (S:Space)(T:GlobalTwist S)(right north:Bool):OrbitPlane→ℝ:=
  unitPhysicalRegularTwistZ S T true right north 0 0

theorem cornerPhysicalTwistZ_smooth (S:Space)(T:GlobalTwist S)(right north:Bool):
    ContDiff ℝ ∞ (cornerPhysicalTwistZ S T right north):=
  unitPhysicalRegularTwistZ_smooth S T true right north 0 0

theorem cornerPhysicalTwistZ_even (S:Space)(T:GlobalTwist S)(right north:Bool):
    DoublyEven (cornerPhysicalTwistZ S T right north):=
  ⟨unitPhysicalRegularTwistZ_evenX S T right north 0 0,
    unitPhysicalRegularTwistZ_evenY S T true right north 0 0⟩

def axisPhysicalTwistZ (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)(p:OrbitPlane):ℝ:=
  unitPhysicalRegularTwistZ S T false false north c 0 (p.2,p.1)

theorem axisPhysicalTwistZ_smooth (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ):
    ContDiff ℝ ∞ (axisPhysicalTwistZ S T north c):=
  (unitPhysicalRegularTwistZ_smooth S T false false north c 0).comp (contDiff_snd.prodMk contDiff_fst)

theorem axisPhysicalTwistZ_even (S:Space)(T:GlobalTwist S)(north:Bool)(c x y:ℝ):
    axisPhysicalTwistZ S T north c (-x,y)=axisPhysicalTwistZ S T north c (x,y):=
  unitPhysicalRegularTwistZ_evenY S T false false north c 0 y x

theorem cornerPhysicalTwistLift26_smooth (S:Space)(T:GlobalTwist S)(right north:Bool):
    ContDiff ℝ ∞ (lift26 (cornerPhysicalTwistZ S T right north)):=
  lift26_smooth (cornerPhysicalTwistZ_smooth S T right north) (cornerPhysicalTwistZ_even S T right north)

theorem axisPhysicalTwistLift61_smooth (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ):
    ContDiff ℝ ∞ (lift61 (axisPhysicalTwistZ S T north c)):=
  lift61_smooth (axisPhysicalTwistZ_smooth S T north c) (axisPhysicalTwistZ_even S T north c)

theorem cornerPhysical_fourthTwist_lift26 (S:Space)(T:GlobalTwist S)(right north:Bool):
    let q:=cornerPhysicalDensityProfile S right north
    let v:=cornerPhysicalVLog S right north
    let z:=cornerPhysicalTwistZ S T right north
    ∃ hq hv:OrbitPlane→ℝ,
      ContDiff ℝ ∞ hq∧DoublyEven hq∧(∀p,orbD 1 q p=p.2*hq p)∧
      ContDiff ℝ ∞ hv∧DoublyEven hv∧(∀p,orbD 1 v p=p.2*hv p)∧
      ∀w:E₈,(radialPoint26 w).1<S.μ*Real.pi→(radialPoint26 w).2≤1/4→
        Δ (lift26 z) w=regularFourthTwistSource q v z hq hv (radialPoint26 w):=by
  let q:=cornerPhysicalDensityProfile S right north
  let v:=cornerPhysicalVLog S right north
  let z:=cornerPhysicalTwistZ S T right north
  have qs:=cornerPhysicalDensityProfile_smooth S right north
  have qe:=cornerPhysicalDensityProfile_even S right north
  have vs:=cornerPhysicalVLog_smooth S right north
  have ve:=cornerPhysicalVLog_even S right north
  have zs:=cornerPhysicalTwistZ_smooth S T right north
  have ze:=cornerPhysicalTwistZ_even S T right north
  obtain ⟨hq,hqs,hqe,hqY⟩:=doublyEven_quotientY qs qe
  obtain ⟨hv,hvs,hve,hvY⟩:=doublyEven_quotientY vs ve
  obtain ⟨gx,gxs,gxe,hgx⟩:=doublyEven_quotientX zs ze
  obtain ⟨gy,gys,gye,hgy⟩:=doublyEven_quotientY zs ze
  let L:=regularLift26Trace gx gy
  let R:=regularFourthTwistSource q v z hq hv
  have hA:unitPhysicalChart S true true right north 0 0=cornerPhysicalOrbit S right north:=by
    funext p;rw [unitPhysicalChart_coords,cornerPhysicalOrbit_coords];rfl
  have hqeq:unitPhysicalQ S true true right north 0 0=q:=funext (unitPhysicalQ_corner S right north 0 0)
  have hOpen:EqOn L R (Ioo 0 (S.μ*Real.pi)×ˢIoo 0 (1/4:ℝ)):=by
    intro p hp
    have hy:p.2∈Ioo 0 Real.pi:=⟨hp.2.1,hp.2.2.trans (by linarith [Real.pi_gt_three])⟩
    have hP:unitPhysicalChart S true true right north 0 0 p∈Exterior:=by
      rw [hA];exact cornerPhysicalOrbit_exterior S right north hp.1 hy
    have hV:v=ᶠ[𝓝 p]unitPhysicalVLog S true true right north 0 0:=by
      have O:IsOpen {w:OrbitPlane | |w.2|<1/4}:=isOpen_lt continuous_snd.abs continuous_const
      filter_upwards [O.mem_nhds (show |p.2|<1/4 by rw [abs_of_pos hp.2.1];exact hp.2.2)] with w hw
      exact cornerPhysicalVLog_eq S right north 0 0 hw.le
    have hF:(fun w=>Real.log (q w)-4*v w)=ᶠ[𝓝 p]
      (fun w=>Real.log (q w)-4*unitPhysicalVLog S true true right north 0 0 w):=by
      filter_upwards [hV] with w hw
      rw [hw]
    have hD(k:Fin 2):orbD k (fun w=>Real.log (q w)-4*v w) p=
      orbD k (fun w=>Real.log (q w)-4*unitPhysicalVLog S true true right north 0 0 w) p:=
      directional_congr (planarBasis k) hF
    have H:=(unitPhysical_fourthTwist_equations S T true right north 0 0 hP
      (fun _=>hp.1.1) hp.2.1 hp.2.2).1
    rw [hqeq] at H
    change flatTwistRadialLaplacian true z p=
      -conformalDot 1 (fun w=>Real.log (q w)-4*unitPhysicalVLog S true true right north 0 0 w) z p-
      4*z p/p.2*orbD 1 (fun w=>Real.log (q w)-4*unitPhysicalVLog S true true right north 0 0 w) p at H
    have H':flatTwistRadialLaplacian true z p=
      -conformalDot 1 (fun w=>Real.log (q w)-4*v w) z p-
      4*z p/p.2*orbD 1 (fun w=>Real.log (q w)-4*v w) p:=by
      simpa only [flatDot1,hD 0,hD 1] using H
    have hpos:=cornerPhysicalDensityProfile_pos S right north
      (p:=p) ⟨hp.1.1.le,hp.1.2⟩ ⟨hy.1.le,hy.2⟩
    rw [regularLift26Trace_eq gxs gys hgx hgy hp.1.1 hp.2.1,
      fourthTwistSource_eq (qs.differentiable (by simp) p)
        (vs.differentiable (by simp) p) hpos hp.2.1 (hqY p) (hvY p)] at H'
    exact H'
  refine ⟨hq,hv,hqs,hqe,hqY,hvs,hve,hvY,?_⟩
  intro w hx hy
  let p:=radialPoint26 w
  have hx0:0≤p.1:=norm_nonneg _
  have hy0:0≤p.2:=norm_nonneg _
  let b:ℝ:=(p.1+S.μ*Real.pi)/2
  have hb:0<b:=by dsimp [b];linarith [mul_pos S.μ_pos Real.pi_pos]
  have hbb:b<S.μ*Real.pi:=by dsimp [b];linarith only [hx]
  let K:=Icc (0:ℝ) b×ˢIcc (0:ℝ) (1/4)
  have hQ:∀w∈K,0<q w:=by
    intro w hw
    exact cornerPhysicalDensityProfile_pos S right north ⟨hw.1.1,hw.1.2.trans_lt hbb⟩
      ⟨hw.2.1,hw.2.2.trans_lt (by linarith [Real.pi_gt_three])⟩
  have hR:ContinuousOn R K:=regularFourthTwistSource_continuousOn qs vs zs hqs.continuous hvs.continuous hQ
  have hE:EqOn L R K:=continuous_twist_rect_eq hb (by norm_num)
    (regularLift26Trace_continuous gxs gys) hR
    (fun w hw=>hOpen ⟨⟨hw.1.1,hw.1.2.trans hbb⟩,hw.2⟩)
  have hp:p∈K:=⟨⟨hx0,by dsimp [b];linarith only [hx]⟩,⟨hy0,hy⟩⟩
  rw [lift26_laplacian zs ze gxs gxe gys gye hgx hgy]
  exact hE hp

theorem axisPhysical_fourthTwist_lift61 (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ):
    let q:=axisPhysicalDensityProfile S north c
    let v:=axisPhysicalVLog S north c
    let z:=axisPhysicalTwistZ S T north c
    ∃ hq hv:OrbitPlane→ℝ,
      ContDiff ℝ ∞ hq∧(∀x y,hq (-x,y)=hq (x,y))∧(∀p,orbD 0 q p=p.1*hq p)∧
      ContDiff ℝ ∞ hv∧(∀x y,hv (-x,y)=hv (x,y))∧(∀p,orbD 0 v p=p.1*hv p)∧
      ∀w:E₇,(radialPoint61 w).1≤1/4→(radialPoint61 w).2∈Ioo (-c) (S.μ*Real.pi-c)→
        Δ (lift61 z) w=regularFourthTwistSource q v z hq hv (radialPoint61 w):=by
  let q:=axisPhysicalDensityProfile S north c
  let v:=axisPhysicalVLog S north c
  let z:=axisPhysicalTwistZ S T north c
  have qs:=axisPhysicalDensityProfile_smooth S north c
  have qe:=axisPhysicalDensityProfile_even S north c
  have vs:=axisPhysicalVLog_smooth S north c
  have ve:=axisPhysicalVLog_even S north c
  have zs:=axisPhysicalTwistZ_smooth S T north c
  have ze:=axisPhysicalTwistZ_even S T north c
  obtain ⟨hq,hqs,hqe,hqX⟩:=even_normal_derivative_quotient qs qe
  obtain ⟨hv,hvs,hve,hvX⟩:=even_normal_derivative_quotient vs ve
  obtain ⟨g,gs,ge,hg⟩:=even_normal_derivative_quotient zs ze
  let L:=regularLift61Trace z g
  let R:=regularFourthTwistSource q v z hq hv
  let qS:=fun w:OrbitPlane=>q (w.2,w.1)
  let vS:=fun w:OrbitPlane=>v (w.2,w.1)
  let zS:=fun w:OrbitPlane=>z (w.2,w.1)
  let hqS:=fun w:OrbitPlane=>hq (w.2,w.1)
  let hvS:=fun w:OrbitPlane=>hv (w.2,w.1)
  have qsS:ContDiff ℝ ∞ qS:=qs.comp (contDiff_snd.prodMk contDiff_fst)
  have vsS:ContDiff ℝ ∞ vS:=vs.comp (contDiff_snd.prodMk contDiff_fst)
  have hqeq:unitPhysicalQ S false true false north c 0=qS:=funext (unitPhysicalQ_axis S false north c 0)
  have hOpen:EqOn L R (Ioo 0 (1/4:ℝ)×ˢIoo (-c) (S.μ*Real.pi-c)):=by
    intro p hp
    let P:OrbitPlane:=(p.2,p.1)
    have hP:unitPhysicalChart S false true false north c 0 P∈Exterior:=by
      rw [unitPhysicalChart_coords]
      have hx:(c+p.2)/S.μ∈Ioo 0 Real.pi:=⟨div_pos (by linarith [hp.2.1]) S.μ_pos,
        (div_lt_iff₀ S.μ_pos).2 (by linarith [hp.2.2])⟩
      have hy:p.1∈Ioo 0 Real.pi:=⟨hp.1.1,hp.1.2.trans (by linarith [Real.pi_gt_three])⟩
      cases north
      · exact ⟨hx,sub_pos.mpr hy.2,sub_lt_self _ hy.1⟩
      · exact ⟨hx,hy⟩
    have hV:vS=ᶠ[𝓝 P]unitPhysicalVLog S false true false north c 0:=by
      have O:IsOpen {w:OrbitPlane | |w.2|<1/4}:=isOpen_lt continuous_snd.abs continuous_const
      filter_upwards [O.mem_nhds (show |p.1|<1/4 by rw [abs_of_pos hp.1.1];exact hp.1.2)] with w hw
      exact axisPhysicalVLog_eq S north c (p:=(w.2,w.1)) hw.le
    have hF:(fun w=>Real.log (qS w)-4*vS w)=ᶠ[𝓝 P]
      (fun w=>Real.log (qS w)-4*unitPhysicalVLog S false true false north c 0 w):=by
      filter_upwards [hV] with w hw
      rw [hw]
    have hD(k:Fin 2):orbD k (fun w=>Real.log (qS w)-4*vS w) P=
      orbD k (fun w=>Real.log (qS w)-4*unitPhysicalVLog S false true false north c 0 w) P:=
      directional_congr (planarBasis k) hF
    have H:=(unitPhysical_fourthTwist_equations S T false false north c 0 hP
      (by simp) hp.1.1 hp.1.2).1
    rw [hqeq] at H
    change flatTwistRadialLaplacian false zS P=
      -conformalDot 1 (fun w=>Real.log (qS w)-4*unitPhysicalVLog S false true false north c 0 w) zS P-
      4*zS P/P.2*orbD 1 (fun w=>Real.log (qS w)-4*unitPhysicalVLog S false true false north c 0 w) P at H
    have H':flatTwistRadialLaplacian false zS P=
      -conformalDot 1 (fun w=>Real.log (qS w)-4*vS w) zS P-
      4*zS P/P.2*orbD 1 (fun w=>Real.log (qS w)-4*vS w) P:=by
      simpa only [flatDot1,hD 0,hD 1] using H
    have hpos:0<qS P:=axisPhysicalDensityProfile_pos S north c
      ⟨hp.1.1.le,hp.1.2.trans (by linarith [Real.pi_gt_three])⟩
      (by linarith [hp.2.1]) (by linarith [hp.2.2])
    have hqY:orbD 1 qS P=P.2*hqS P:=by
      rw [show orbD 1 qS P=orbD 0 q p from meridianSwap_orbD qs 1 P,hqX]
    have hvY:orbD 1 vS P=P.2*hvS P:=by
      rw [show orbD 1 vS P=orbD 0 v p from meridianSwap_orbD vs 1 P,hvX]
    rw [fourthTwistSource_eq (qsS.differentiable (by simp) P) (vsS.differentiable (by simp) P)
      hpos hp.1.1 hqY hvY] at H'
    have hLap:flatTwistRadialLaplacian false zS P=conformalLaplacian 1 z p+5*orbD 0 z p/p.1:=by
      unfold flatTwistRadialLaplacian
      rw [show flatRadialLaplacian false true zS P=flatRadialLaplacian true false z p from meridianSwap_lap zs p,
        show orbD 1 zS P=orbD 0 z p from meridianSwap_orbD zs 1 P]
      unfold flatRadialLaplacian
      simp [flatRadialCoefficientX,flatRadialCoefficientY,P]
      ring
    have hR:regularFourthTwistSource qS vS zS hqS hvS P=R p:=by
      unfold R regularFourthTwistSource
      simp only [flatDot1,show orbD 0 qS P=orbD 1 q p from meridianSwap_orbD qs 0 P,
        show orbD 1 qS P=orbD 0 q p from meridianSwap_orbD qs 1 P,
        show orbD 0 vS P=orbD 1 v p from meridianSwap_orbD vs 0 P,
        show orbD 1 vS P=orbD 0 v p from meridianSwap_orbD vs 1 P,
        show orbD 0 zS P=orbD 1 z p from meridianSwap_orbD zs 0 P,
        show orbD 1 zS P=orbD 0 z p from meridianSwap_orbD zs 1 P]
      dsimp [qS,vS,zS,hqS,hvS,P]
      ring
    rw [hLap,regularLift61Trace_eq gs hg hp.1.1,hR] at H'
    exact H'
  refine ⟨hq,hv,hqs,hqe,hqX,hvs,hve,hvX,?_⟩
  intro w hx hy
  let p:=radialPoint61 w
  have hx0:0≤p.1:=norm_nonneg _
  let a:ℝ:=(-c+p.2)/2
  let b:ℝ:=(p.2+(S.μ*Real.pi-c))/2
  have ha:-c<a:=by dsimp [a];linarith [hy.1]
  have hb:b<S.μ*Real.pi-c:=by dsimp [b];linarith [hy.2]
  have hab:a<b:=by dsimp [a,b];linarith [mul_pos S.μ_pos Real.pi_pos]
  let K:=Icc (0:ℝ) (1/4)×ˢIcc a b
  have hQ:∀w∈K,0<q w:=by
    intro w hw
    exact axisPhysicalDensityProfile_pos S north c ⟨hw.1.1,hw.1.2.trans_lt (by linarith [Real.pi_gt_three])⟩
      (by linarith [hw.2.1]) (by linarith [hw.2.2])
  have hR:ContinuousOn R K:=regularFourthTwistSource_continuousOn qs vs zs hqs.continuous hvs.continuous hQ
  have hE:EqOn L R K:=continuous_twist_rect_eq (by norm_num) hab
    (regularLift61Trace_continuous zs gs) hR
    (fun w hw=>hOpen ⟨hw.1,⟨ha.trans hw.2.1,hw.2.2.trans hb⟩⟩)
  have hp:p∈K:=⟨⟨hx0,hx⟩,⟨by dsimp [a];linarith [hy.1],by dsimp [b];linarith [hy.2]⟩⟩
  rw [lift61_laplacian_regular zs ze gs ge hg]
  exact hE hp

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
