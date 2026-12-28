module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonWeylMoments
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # Closed-form evaluations of the horizon moments

The reciprocal cubic affine potential has elementary antiderivatives
which remain valid when the horizon slope vanishes. There is no
division by angular momentum or by a difference of endpoint values. -/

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

theorem horizon_moment_evaluation (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    {x:ℝ}(hx:x=0∨x=Real.pi):
    let a:=Q.boundaryPhi S P (x,0)
    let b:=Q.boundaryPhi S P (x,Real.pi)
    let L:=areaCoord S x Real.pi
    (L:ℂ)*(a+b)/(2*(a*b)^2)=(1-S.Λ*L/6:ℝ) ∧
    (L:ℂ)^2*(a-b)/(4*(a*b)^2)=Complex.I*(2*P.J:ℝ):=by
  let a:=Q.boundaryPhi S P (x,0)
  let b:=Q.boundaryPhi S P (x,Real.pi)
  let L:=areaCoord S x Real.pi
  let c:= -Complex.I*(Q.cP+(S.drag (x,0):ℂ)*Q.cT)
  let t:=areaCoord S x
  let ρ:=horizonDensity S x
  let z:=fun y=>(t y:ℂ)
  let w:=fun y=>a+c*z y
  let f:=fun y=>z y*(a+w y)/((2*a^2)*w y^2)
  let g:=fun y=>z y^2/((2*a)*w y^2)
  let G:=fun y=>g y-((L:ℂ)/2)*f y
  have hxc:x∈Icc 0 Real.pi:=by rcases hx with h|h <;> simp [h,Real.pi_pos.le]
  have h0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have hπ:Real.pi∈Icc 0 Real.pi:=⟨Real.pi_pos.le,le_rfl⟩
  have a0:a≠0:=Q.boundaryPhi_ne S P hD ⟨hxc,h0⟩
  have b0:b≠0:=Q.boundaryPhi_ne S P hD ⟨hxc,hπ⟩
  have wEq(y:ℝ)(hy:y∈Icc 0 Real.pi):w y=Q.boundaryPhi S P (x,y):=by
    have e:=Q.horizon_line S P hx hy
    change Q.boundaryPhi S P (x,y)-a=c*z y at e
    change a+c*z y=_
    linear_combination -e
  have w0(y:ℝ)(hy:y∈Icc 0 Real.pi):w y≠0:=by
    rw [wEq y hy]
    exact Q.boundaryPhi_ne S P hD ⟨hxc,hy⟩
  have dt(y:ℝ):HasDerivAt z (ρ y:ℂ) y:=(areaCoord_derivative S x y).ofReal_comp
  have dw(y:ℝ):HasDerivAt w (c*(ρ y:ℂ)) y:=((dt y).const_mul c).const_add a
  have fD(y:ℝ)(hy:y∈Icc 0 Real.pi):HasDerivAt f ((ρ y:ℂ)/(w y)^3) y:=by
    have d:HasDerivAt (fun y=>z y*(a+w y)) ((ρ y:ℂ)*(a+w y)+z y*(c*(ρ y:ℂ))) y:=
      (dt y).mul ((dw y).const_add a)
    have dd:=((dw y).pow 2).const_mul (2*a^2)
    have H:=d.fun_div dd (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ a0))
      (pow_ne_zero _ (w0 y hy)))
    convert H using 1
    simp only [Pi.pow_apply]
    field_simp [a0,w0 y hy]
    dsimp only [w]
    ring
  have gD(y:ℝ)(hy:y∈Icc 0 Real.pi):HasDerivAt g (z y*(ρ y:ℂ)/(w y)^3) y:=by
    have dd:=((dw y).pow 2).const_mul (2*a)
    have H:=((dt y).pow 2).fun_div dd (mul_ne_zero (mul_ne_zero (by norm_num) a0)
      (pow_ne_zero _ (w0 y hy)))
    convert H using 1
    simp only [Pi.pow_apply]
    field_simp [a0,w0 y hy]
    dsimp only [w]
    ring
  have GD(y:ℝ)(hy:y∈Icc 0 Real.pi):HasDerivAt G ((z y-(L:ℂ)/2)*(ρ y:ℂ)/(w y)^3) y:=by
    convert (gD y hy).sub ((fD y hy).const_mul ((L:ℂ)/2)) using 1
    ring
  have zc:Continuous z:=Complex.continuous_ofReal.comp (areaCoord_cont S x)
  have ρc:Continuous (fun y=>(ρ y:ℂ)):=Complex.continuous_ofReal.comp (density_cont S x)
  have wc:Continuous w:=continuous_const.add (continuous_const.mul zc)
  have Fint:IntervalIntegrable (fun y=>(ρ y:ℂ)/(w y)^3) volume 0 Real.pi:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le Real.pi_pos.le]
    exact ρc.continuousOn.div (wc.continuousOn.pow 3) (fun y hy=>pow_ne_zero _ (w0 y hy))
  have Gint:IntervalIntegrable (fun y=>(z y-(L:ℂ)/2)*(ρ y:ℂ)/(w y)^3) volume 0 Real.pi:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le Real.pi_pos.le]
    exact ((zc.sub continuous_const).mul ρc).continuousOn.div (wc.continuousOn.pow 3)
      (fun y hy=>pow_ne_zero _ (w0 y hy))
  have FI:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy=>fD y (uIcc_of_le Real.pi_pos.le ▸ hy)) Fint
  have GI:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy=>GD y (uIcc_of_le Real.pi_pos.le ▸ hy)) Gint
  have z0:z 0=0:=by simp [z,t,areaCoord]
  have zπ:z Real.pi=(L:ℂ):=rfl
  have wa:w 0=a:=wEq 0 h0
  have wb:w Real.pi=b:=wEq Real.pi hπ
  have FI0:f Real.pi-f 0=(L:ℂ)*(a+b)/(2*(a*b)^2):=by
    unfold f
    rw [z0,zπ,wa,wb]
    field_simp [a0,b0]
    ring
  have GI0:G Real.pi-G 0=(L:ℂ)^2*(a-b)/(4*(a*b)^2):=by
    unfold G g f
    rw [z0,zπ,wa,wb]
    field_simp [a0,b0]
    ring
  rw [FI0] at FI
  rw [GI0] at GI
  have iF:(∫y in (0:ℝ)..Real.pi,(ρ y:ℂ)*Q.boundaryWeyl S P (x,y))=(L:ℂ)*(a+b)/(2*(a*b)^2):=by
    rw [←FI]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le Real.pi_pos.le] at hy
    unfold boundaryWeyl
    dsimp only
    rw [wEq y hy,div_eq_mul_inv] <;> ring
  have iG:(∫y in (0:ℝ)..Real.pi,(z y-(L:ℂ)/2)*(ρ y:ℂ)*Q.boundaryWeyl S P (x,y))=
      (L:ℂ)^2*(a-b)/(4*(a*b)^2):=by
    rw [←GI]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le Real.pi_pos.le] at hy
    unfold boundaryWeyl
    dsimp only
    rw [wEq y hy,div_eq_mul_inv] <;> ring
  have IF:IntervalIntegrable (fun y=>(ρ y:ℂ)*Q.boundaryWeyl S P (x,y)) volume 0 Real.pi:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le Real.pi_pos.le]
    exact ρc.continuousOn.mul ((Q.boundaryWeyl_cont S P hD).comp
      ((continuous_const.prodMk continuous_id).continuousOn) (fun y hy=>⟨hxc,hy⟩))
  have IG:IntervalIntegrable (fun y=>(z y-(L:ℂ)/2)*(ρ y:ℂ)*Q.boundaryWeyl S P (x,y)) volume 0 Real.pi:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le Real.pi_pos.le]
    exact ((zc.sub continuous_const).mul ρc).continuousOn.mul ((Q.boundaryWeyl_cont S P hD).comp
      ((continuous_const.prodMk continuous_id).continuousOn) (fun y hy=>⟨hxc,hy⟩))
  obtain ⟨hr,hi,hr1,hi1⟩:=Q.horizon_weyl_moments S P hD hx
  have rF:(∫ y in (0:ℝ)..Real.pi,((ρ y:ℂ)*Q.boundaryWeyl S P (x,y)).re)=
      (∫ y in (0:ℝ)..Real.pi,(ρ y:ℂ)*Q.boundaryWeyl S P (x,y)).re:=
    intervalIntegral.intervalIntegral_re IF
  have iF':(∫ y in (0:ℝ)..Real.pi,((ρ y:ℂ)*Q.boundaryWeyl S P (x,y)).im)=
      (∫ y in (0:ℝ)..Real.pi,(ρ y:ℂ)*Q.boundaryWeyl S P (x,y)).im:=
    intervalIntegral.intervalIntegral_im IF
  have rG:(∫ y in (0:ℝ)..Real.pi,((z y-(L:ℂ)/2)*(ρ y:ℂ)*Q.boundaryWeyl S P (x,y)).re)=
      (∫ y in (0:ℝ)..Real.pi,(z y-(L:ℂ)/2)*(ρ y:ℂ)*Q.boundaryWeyl S P (x,y)).re:=
    intervalIntegral.intervalIntegral_re IG
  have iG':(∫ y in (0:ℝ)..Real.pi,((z y-(L:ℂ)/2)*(ρ y:ℂ)*Q.boundaryWeyl S P (x,y)).im)=
      (∫ y in (0:ℝ)..Real.pi,(z y-(L:ℂ)/2)*(ρ y:ℂ)*Q.boundaryWeyl S P (x,y)).im:=
    intervalIntegral.intervalIntegral_im IG
  have zEq(y:ℝ):z y-(L:ℂ)/2=((t y-L/2:ℝ):ℂ):=by
    unfold z
    push_cast
    ring
  dsimp only
  change (L:ℂ)*(a+b)/(2*(a*b)^2)=(1-S.Λ*L/6:ℝ) ∧ _
  constructor
  · rw [←iF]
    apply Complex.ext
    · rw [←rF]
      simp only [Complex.re_ofReal_mul,Complex.ofReal_re]
      exact hr
    · rw [←iF']
      simp only [Complex.im_ofReal_mul,Complex.ofReal_im]
      exact hi
  · change (L:ℂ)^2*(a-b)/(4*(a*b)^2)=Complex.I*(2*P.J:ℝ)
    rw [←iG]
    apply Complex.ext
    · rw [←rG]
      simp only [zEq,←Complex.ofReal_mul,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
      simpa only [zero_mul,mul_zero,sub_zero] using hr1
    · rw [←iG']
      simp only [zEq,←Complex.ofReal_mul,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
      simpa only [zero_mul,mul_zero,zero_add,add_zero,one_mul] using hi1

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
