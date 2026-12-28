module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonWeylMomentProfiles
import Mathlib.Tactic

/-! # Exact zeroth and first centered Weyl moments of both horizons

The moments are integrated in the actual area coordinate of each rod.
The conical slopes and the normalized Komar axis twist give all
boundary terms, including the signed imaginary first moment. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

theorem horizon_weyl_moments (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    {x:ℝ}(hx:x=0∨x=Real.pi):
    let L:=areaCoord S x Real.pi
    (∫y in (0:ℝ)..Real.pi,horizonDensity S x y*(Q.boundaryWeyl S P (x,y)).re)=1-S.Λ*L/6 ∧
    (∫y in (0:ℝ)..Real.pi,horizonDensity S x y*(Q.boundaryWeyl S P (x,y)).im)=0 ∧
    (∫y in (0:ℝ)..Real.pi,(areaCoord S x y-L/2)*horizonDensity S x y*(Q.boundaryWeyl S P (x,y)).re)=0 ∧
    (∫y in (0:ℝ)..Real.pi,(areaCoord S x y-L/2)*horizonDensity S x y*(Q.boundaryWeyl S P (x,y)).im)=2*P.J:=by
  obtain ⟨T⟩:=globalTwist_exists S
  let L:=areaCoord S x Real.pi
  let t:=areaCoord S x
  let ρ:=horizonDensity S x
  let r:=curvatureFlux S x
  let w:=twistFlux S x
  let er:=fun y=>(Q.boundaryWeyl S P (x,y)).re
  let ei:=fun y=>(Q.boundaryWeyl S P (x,y)).im
  let z:=fun y=>t y-L/2
  let v:=fun y=>S.V (x,y)
  let F:=fun y=> -(1/2:ℝ)*r y-S.Λ/6*t y
  let G:=fun y=> -(1/4:ℝ)*w y
  let F1:=fun y=> -(1/2:ℝ)*(z y*r y)+v y^2/4-S.Λ/12*(z y)^2
  let G1:=fun y=> -(1/4:ℝ)*(z y*w y)+T.Y (x,y)/4
  have tc:Continuous t:=areaCoord_cont S x
  have rc:Continuous r:=curvatureFlux_cont S x
  have wc:Continuous w:=twistFlux_cont S x
  have vc:Continuous v:=(V_smooth S).continuous.comp (continuous_const.prodMk continuous_id)
  have zc:Continuous z:=tc.sub continuous_const
  have ρc:Continuous ρ:=density_cont S x
  have hxc:x∈Icc 0 Real.pi:=by rcases hx with h|h <;> simp [h,Real.pi_pos.le]
  have eC:ContinuousOn (fun y=>Q.boundaryWeyl S P (x,y)) (Icc 0 Real.pi):=
    (Q.boundaryWeyl_cont S P hD).comp
      ((continuous_const.prodMk continuous_id).continuousOn) (fun y hy=>⟨hxc,hy⟩)
  have erc:ContinuousOn er (Icc 0 Real.pi):=Complex.continuous_re.comp_continuousOn eC
  have eic:ContinuousOn ei (Icc 0 Real.pi):=Complex.continuous_im.comp_continuousOn eC
  have dt(y:ℝ):HasDerivAt t (ρ y) y:=areaCoord_derivative S x y
  have dr(y:ℝ)(hy:y∈Ioo 0 Real.pi):HasDerivAt r (-2*ρ y*(er y+S.Λ/6)) y:=
    Q.curvatureFlux_derivative S P hD T hx hy
  have dw(y:ℝ)(hy:y∈Ioo 0 Real.pi):HasDerivAt w (-4*ρ y*ei y) y:=
    Q.twistFlux_derivative S P hD T hx hy
  have dF(y:ℝ)(hy:y∈Ioo 0 Real.pi):HasDerivAt F (ρ y*er y) y:=by
    convert ((dr y hy).const_mul (-(1/2:ℝ))).sub ((dt y).const_mul (S.Λ/6)) using 1
    ring
  have dG(y:ℝ)(hy:y∈Ioo 0 Real.pi):HasDerivAt G (ρ y*ei y) y:=by
    convert (dw y hy).const_mul (-(1/4:ℝ)) using 1
    ring
  have dF1(y:ℝ)(hy:y∈Ioo 0 Real.pi):HasDerivAt F1 (z y*ρ y*er y) y:=by
    have dz:HasDerivAt z (ρ y) y:=(dt y).sub_const (L/2)
    have dv:HasDerivAt v (orbD 1 S.V (x,y)) y:=sliceY_hasDeriv (V_smooth S) x y
    have D:=(((dz.mul (dr y hy)).const_mul (-(1/2:ℝ))).add ((dv.pow 2).div_const 4)).sub
      ((dz.pow 2).const_mul (S.Λ/12))
    have e:ρ y*r y=v y*orbD 1 S.V (x,y):=by
      unfold ρ r v horizonDensity curvatureFlux
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos _).ne']
    convert D using 1
    linear_combination e/2
  have dG1(y:ℝ)(hy:y∈Ioo 0 Real.pi):HasDerivAt G1 (z y*ρ y*ei y) y:=by
    have dz:HasDerivAt z (ρ y) y:=(dt y).sub_const (L/2)
    have dY:=sliceY_hasDeriv T.smooth x y
    have D:=((dz.mul (dw y hy)).const_mul (-(1/4:ℝ))).add (dY.div_const 4)
    have e:ρ y*w y=orbD 1 T.Y (x,y):=by
      unfold ρ w horizonDensity
      rw [twistFlux_eq S T hy,Real.exp_neg]
      have v0:0<S.V (x,y):=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)
      field_simp [(Real.exp_pos _).ne',v0.ne']
    convert D using 1
    linear_combination e/4
  have Fc:Continuous F:=(continuous_const.mul rc).sub (continuous_const.mul tc)
  have Gc:Continuous G:=continuous_const.mul wc
  have F1c:Continuous F1:=((continuous_const.mul (zc.mul rc)).add ((vc.pow 2).div_const 4)).sub
    (continuous_const.mul (zc.pow 2))
  have G1c:Continuous G1:=(continuous_const.mul (zc.mul wc)).add
    ((T.smooth.continuous.comp (continuous_const.prodMk continuous_id)).div_const 4)
  have iF:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le Fc.continuousOn
    dF (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le Real.pi_pos.le]; exact ρc.continuousOn.mul erc)
  have iG:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le Gc.continuousOn
    dG (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le Real.pi_pos.le]; exact ρc.continuousOn.mul eic)
  have iF1:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le F1c.continuousOn
    dF1 (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le Real.pi_pos.le]; exact (zc.mul ρc).continuousOn.mul erc)
  have iG1:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le G1c.continuousOn
    dG1 (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le Real.pi_pos.le]; exact (zc.mul ρc).continuousOn.mul eic)
  have t0:t 0=0:=by simp [t,areaCoord]
  have tπ:t Real.pi=L:=rfl
  obtain ⟨r0,rπ⟩:=curvatureFlux_endpoints S hxc
  obtain ⟨w0,wπ⟩:=twistFlux_endpoints S x
  change r 0=1 at r0
  change r Real.pi= -1 at rπ
  change w 0=0 at w0
  change w Real.pi=0 at wπ
  have v0:v 0=0:=by simp [v,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]
  have vπ:v Real.pi=0:=by simp [v,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]
  have m:Real.pi/2∈Ioo (0:ℝ) Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have j:T.J=P.J:=(T.komar _ m).symm.trans (P.komar_const _ m)
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · change (∫y in (0:ℝ)..Real.pi,ρ y*er y)=1-S.Λ*L/6
    rw [iF]
    unfold F
    rw [t0,tπ,r0,rπ]
    ring
  · change (∫y in (0:ℝ)..Real.pi,ρ y*ei y)=0
    rw [iG]
    unfold G
    rw [w0,wπ]
    ring
  · change (∫y in (0:ℝ)..Real.pi,z y*ρ y*er y)=0
    rw [iF1]
    unfold F1 z
    rw [t0,tπ,r0,rπ,v0,vπ]
    ring
  · change (∫y in (0:ℝ)..Real.pi,z y*ρ y*ei y)=2*P.J
    rw [iG1]
    unfold G1
    rw [w0,wπ,T.axisLeft,T.axisRight,j]
    ring

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
