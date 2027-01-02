/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeWindowDensityKineticAlgebra
import Mathlib.Tactic

/-! Exact kinetic source on the actual signed near-axis charts.
The positive-radius twist identity extends by genuine continuity
to the existing axis value, and by the true native reflections. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology ContDiff NNReal ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem cornerWindowKinetic_positive (S:Space)(T:GlobalTwist S)(right north:Bool)
    {p:OrbitPlane}(hx:0<p.1)(hx':p.1<S.μ*Real.pi)(hy:0<p.2)(hy':p.2<1/4):
    twistEnergy S T (cornerPhysicalOrbit S right north p)=
      windowOrbitKinetic 1 (cornerPhysicalVLog S right north) (cornerPhysicalTwistZ S T right north) p:=by
  have hA:unitPhysicalChart S true true right north 0 0 p=cornerPhysicalOrbit S right north p:=by
    rw [unitPhysicalChart_coords,cornerPhysicalOrbit_coords];rfl
  have hx0:0<p.1/S.μ:=div_pos hx S.μ_pos
  have hx1:p.1/S.μ<Real.pi:=(div_lt_iff₀ S.μ_pos).mpr (by simpa [mul_comm] using hx')
  have hp:unitPhysicalChart S true true right north 0 0 p∈Exterior:=by
    rw [unitPhysicalChart_coords]
    have hyπ:p.2<Real.pi:=by linarith [Real.pi_gt_three]
    cases right <;> cases north
    · exact ⟨⟨hx0,hx1⟩,⟨sub_pos.mpr hyπ,sub_lt_self _ hy⟩⟩
    · exact ⟨⟨hx0,hx1⟩,⟨hy,hyπ⟩⟩
    · exact ⟨⟨sub_pos.mpr hx1,sub_lt_self _ hx0⟩,⟨sub_pos.mpr hyπ,sub_lt_self _ hy⟩⟩
    · exact ⟨⟨sub_pos.mpr hx1,sub_lt_self _ hx0⟩,⟨hy,hyπ⟩⟩
  have H:=(unitPhysical_fourthTwist_equations S T true right north 0 0 hp (fun _=>hx) hy hy').2
  change twistEnergy S T (unitPhysicalChart S true true right north 0 0 p)=
    Real.exp (-4*unitPhysicalVLog S true true right north 0 0 p)/4*
      (p.2^4*conformalDot 1 (cornerPhysicalTwistZ S T right north) (cornerPhysicalTwistZ S T right north) p+
      8*p.2^3*cornerPhysicalTwistZ S T right north p*orbD 1 (cornerPhysicalTwistZ S T right north) p+
      16*p.2^2*(cornerPhysicalTwistZ S T right north p)^2) at H
  rw [hA,←cornerPhysicalVLog_eq S right north 0 0 (by simpa [abs_of_pos hy] using hy'.le)] at H
  have h10:(1:Fin 2)≠0:=by decide
  simpa [windowOrbitKinetic,conformalDot,show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl,h10] using H

private theorem axisWindowKinetic_positive (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)
    {p:OrbitPlane}(hy:0<p.1)(hy':p.1<1/4)(hx:0<c+p.2)(hx':c+p.2<S.μ*Real.pi):
    twistEnergy S T (axisPhysicalOrbit S north c p)=
      windowOrbitKinetic 0 (axisPhysicalVLog S north c) (axisPhysicalTwistZ S T north c) p:=by
  let z:=unitPhysicalRegularTwistZ S T false false north c 0
  let v:=unitPhysicalVLog S false true false north c 0
  have hA:unitPhysicalChart S false true false north c 0 (p.2,p.1)=axisPhysicalOrbit S north c p:=by
    rw [unitPhysicalChart_coords,axisPhysicalOrbit_coords];simp
  have hx0:0<(c+p.2)/S.μ:=div_pos hx S.μ_pos
  have hx1:(c+p.2)/S.μ<Real.pi:=(div_lt_iff₀ S.μ_pos).mpr (by simpa [mul_comm] using hx')
  have hp:unitPhysicalChart S false true false north c 0 (p.2,p.1)∈Exterior:=by
    rw [unitPhysicalChart_coords]
    have hyπ:p.1<Real.pi:=by linarith [Real.pi_gt_three]
    cases north
    · exact ⟨⟨hx0,hx1⟩,⟨sub_pos.mpr hyπ,sub_lt_self _ hy⟩⟩
    · exact ⟨⟨hx0,hx1⟩,⟨hy,hyπ⟩⟩
  have H:=(unitPhysical_fourthTwist_equations S T false false north c 0 hp (by simp) hy hy').2
  change twistEnergy S T (unitPhysicalChart S false true false north c 0 (p.2,p.1))=
    Real.exp (-4*v (p.2,p.1))/4*(p.1^4*conformalDot 1 z z (p.2,p.1)+
      8*p.1^3*z (p.2,p.1)*orbD 1 z (p.2,p.1)+16*p.1^2*(z (p.2,p.1))^2) at H
  rw [hA] at H
  have h10:(1:Fin 2)≠0:=by decide
  have H0:twistEnergy S T (axisPhysicalOrbit S north c p)=windowOrbitKinetic 1 v z (p.2,p.1):=by
    simpa [windowOrbitKinetic,conformalDot,show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl,h10] using H
  rw [H0,←windowOrbitKinetic_swap v z (unitPhysicalRegularTwistZ_smooth S T false false north c 0) p]
  unfold windowOrbitKinetic
  change Real.exp (-4*v (p.2,p.1))/4*_=
    Real.exp (-4*axisPhysicalVLog S north c p)/4*_
  have hv:v (p.2,p.1)=axisPhysicalVLog S north c p:=
    (axisPhysicalVLog_eq S north c (by simpa [abs_of_pos hy] using hy'.le)).symm
  rw [hv]
  rfl

theorem cornerWindow_kinetic_source_eq (S:Space)(T:GlobalTwist S)(right north:Bool)
    {b:ℝ}(hb:0<b)(hbx:b<S.μ*Real.pi)(hby:b<1/4)
    {x:E₂}(hx:x∈closedBall 0 b):
    unitWindowKineticSource true 1 (cornerPhysicalVLog S right north∘euclideanPlane)
      (cornerPhysicalTwistZ S T right north∘euclideanPlane) x=
      twistEnergy S T (cornerPhysicalOrbit S right north (euclideanPlane x)):=by
  let v:=cornerPhysicalVLog S right north
  let z:=cornerPhysicalTwistZ S T right north
  let f:=twistEnergy S T∘cornerPhysicalOrbit S right north
  let g:=windowOrbitKinetic 1 v z
  have hfc:Continuous f:=(cornerPhysicalTwistEnergy_smooth S T right north).continuous
  have hgc:Continuous g:=windowOrbitKinetic_continuous 1 (cornerPhysicalVLog_smooth S right north)
    (cornerPhysicalTwistZ_smooth S T right north)
  have hclosed:IsClosed {p:OrbitPlane|f p=g p}:=isClosed_eq hfc hgc
  have hsub:Ioo (0:ℝ) b×ˢ Ioo (0:ℝ) b⊆{p:OrbitPlane|f p=g p}:=by
    intro p hp
    exact cornerWindowKinetic_positive S T right north hp.1.1 (hp.1.2.trans hbx) hp.2.1 (hp.2.2.trans hby)
  have hrect:Icc (0:ℝ) b×ˢIcc (0:ℝ) b⊆{p:OrbitPlane|f p=g p}:=by
    have H:=closure_minimal hsub hclosed
    rw [closure_prod_eq,closure_Ioo hb.ne] at H
    exact H
  have hN:‖x‖≤b:=by simpa only [mem_closedBall,dist_zero_right] using hx
  have h0:|x 0|≤b:=(microscopic_coordinate_abs_le x 0).trans hN
  have h1:|x 1|≤b:=(microscopic_coordinate_abs_le x 1).trans hN
  have H:f (|x 0|,|x 1|)=g (|x 0|,|x 1|):=hrect ⟨⟨abs_nonneg _,h0⟩,⟨abs_nonneg _,h1⟩⟩
  have fe:DoublyEven f:=cornerPhysicalTwistEnergy_even S T right north
  have ve:=cornerPhysicalVLog_even S right north
  have ze:=cornerPhysicalTwistZ_even S T right north
  have zs:=cornerPhysicalTwistZ_smooth S T right north
  have gx:∀s t,g (-s,t)=g (s,t):=windowOrbitKinetic_evenX 1 zs ve.1 ze.1
  have gy:∀s t,g (s,-t)=g (s,t):=windowOrbitKinetic_evenY 1 zs ve.2 ze.2
  have H':f (x 0,x 1)=g (x 0,x 1):=by
    by_cases hx0:0≤x 0 <;> by_cases hx1:0≤x 1
    · simpa [abs_of_nonneg hx0,abs_of_nonneg hx1] using H
    · rw [abs_of_nonneg hx0,abs_of_neg (lt_of_not_ge hx1),fe.2,gy] at H
      exact H
    · rw [abs_of_neg (lt_of_not_ge hx0),abs_of_nonneg hx1,fe.1,gx] at H
      exact H
    · rw [abs_of_neg (lt_of_not_ge hx0),abs_of_neg (lt_of_not_ge hx1),fe.1,fe.2,gx,gy] at H
      exact H
  rw [windowOrbitKinetic_packed 1 v z zs]
  exact H'.symm

theorem axisWindow_kinetic_source_eq (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)
    {b:ℝ}(hb:0<b)(hbc:b<c)(hbc':c+b<S.μ*Real.pi)(hby:b<1/4)
    {x:E₂}(hx:x∈closedBall 0 b):
    unitWindowKineticSource true 0 (axisPhysicalVLog S north c∘euclideanPlane)
      (axisPhysicalTwistZ S T north c∘euclideanPlane) x=
      twistEnergy S T (axisPhysicalOrbit S north c (euclideanPlane x)):=by
  let v:=axisPhysicalVLog S north c
  let z:=axisPhysicalTwistZ S T north c
  let f:=twistEnergy S T∘axisPhysicalOrbit S north c
  let g:=windowOrbitKinetic 0 v z
  have hfc:Continuous f:=(axisPhysicalTwistEnergy_smooth S T north c).continuous
  have hgc:Continuous g:=windowOrbitKinetic_continuous 0 (axisPhysicalVLog_smooth S north c)
    (axisPhysicalTwistZ_smooth S T north c)
  have hclosed:IsClosed {p:OrbitPlane|f p=g p}:=isClosed_eq hfc hgc
  have hsub:Ioo (0:ℝ) b×ˢ Ioo (-b) b⊆{p:OrbitPlane|f p=g p}:=by
    intro p hp
    exact axisWindowKinetic_positive S T north c hp.1.1 (hp.1.2.trans hby)
      (by linarith only [hp.2.1,hbc]) (by linarith only [hp.2.2,hbc'])
  have hrect:Icc (0:ℝ) b×ˢIcc (-b) b⊆{p:OrbitPlane|f p=g p}:=by
    have H:=closure_minimal hsub hclosed
    rw [closure_prod_eq,closure_Ioo hb.ne,closure_Ioo (by linarith: -b≠b)] at H
    exact H
  have hN:‖x‖≤b:=by simpa only [mem_closedBall,dist_zero_right] using hx
  have h0:|x 0|≤b:=(microscopic_coordinate_abs_le x 0).trans hN
  have h1:|x 1|≤b:=(microscopic_coordinate_abs_le x 1).trans hN
  have H:f (|x 0|,x 1)=g (|x 0|,x 1):=hrect ⟨⟨abs_nonneg _,h0⟩,abs_le.mp h1⟩
  have fe:∀s t,f (-s,t)=f (s,t):=axisPhysicalTwistEnergy_even S T north c
  have gx:∀s t,g (-s,t)=g (s,t):=windowOrbitKinetic_evenX 0
    (axisPhysicalTwistZ_smooth S T north c) (axisPhysicalVLog_even S north c) (axisPhysicalTwistZ_even S T north c)
  have H':f (x 0,x 1)=g (x 0,x 1):=by
    by_cases hx0:0≤x 0
    · simpa [abs_of_nonneg hx0] using H
    · rw [abs_of_neg (lt_of_not_ge hx0),fe,gx] at H
      exact H
  rw [windowOrbitKinetic_packed 0 v z (axisPhysicalTwistZ_smooth S T north c)]
  exact H'.symm

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
