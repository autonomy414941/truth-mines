module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentScalarSeparation
public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentDirichletSine
public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentGaussCoefficients
import Mathlib.Tactic

/-! # The genuine confluent polar quartic and positive sine lapse -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD
variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

structure ConfluentQuarticData where
  C : ℝ
  ε : ℝ
  B : ℝ
  lapseAmp : ℝ
  Cpos : 0<C
  Bpos : 0<B
  lapseAmpPos : 0<lapseAmp
  radiusPos : 0<Q.radialCoordinate S P 0
  conformal : ∀p∈closedOrbitRect2,Real.exp (2*S.a p)=C*Q.sigma S P p
  lapse : ∀x∈Icc 0 Real.pi,confluentLapse S x=lapseAmp*Real.sin x
  eps : ε*Q.radialCoordinate S P 0= -2*(S.Λ*C/3)*(Q.radialCoordinate S P 0)^3-C
  const : B=C*Q.radialCoordinate S P 0-(S.Λ*C/3)*(Q.radialCoordinate S P 0)^4
  radius_eq : S.μ⁻¹^2*Q.radialCoordinate S P 0=4*(S.Λ*C/3)*(Q.radialCoordinate S P 0)^3-C
  polar : ∀y∈Icc 0 Real.pi,(Q.Py S P y)^2=
    -(S.Λ*C/3)*(Q.polarCoordinate S P y)^4+ε*(Q.polarCoordinate S P y)^2+B
  polar_acc : ∀y∈Icc 0 Real.pi,Q.Pyy S P y=
    -2*(S.Λ*C/3)*(Q.polarCoordinate S P y)^3+ε*Q.polarCoordinate S P y

theorem confluent_quartic_data (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0):
    Nonempty (ConfluentQuarticData S P Q):=by
  obtain ⟨C,hC,he⟩:=Q.conformal_denominator S P hD ht hp
  change ∀p∈closedOrbitRect2,Real.exp (2*S.a p)=C*Q.sigma S P p at he
  obtain ⟨ell,ε,le,lu,po⟩:=Q.confluent_scalar_separation S P hD ht hp hJ hT he
  obtain ⟨κe,amp,amp0,lapse⟩:=positive_dirichlet_sine (confluentLapse_smooth S)
    (confluentLapse_ends S).1 (confluentLapse_ends S).2 (fun x hx=>confluentLapse_pos S hx) lu
  let r:=Q.radialCoordinate S P 0
  let K:=S.Λ*C/3
  have K0:0<K:=div_pos (mul_pos S.Λ_pos hC) (by norm_num)
  have r0:r≠0:=Q.radial_ne_on_closed S P hD ht hp hJ 0 ⟨le_rfl,Real.pi_pos.le⟩
  obtain ⟨D,B,pa,pb⟩:=quartic_integrate (Q.polar_smooth S P) (Q.Py_smooth S P)
    (ν:=1) (K:=S.Λ*C) (ε:=ε) (by norm_num) (by intro y;unfold Py;ring)
    (fun y hy=>Q.Py_ne S P hD hJ ht hp hy) (by intro y hy;simpa only [one_pow,one_mul,mul_assoc] using po y hy)
  let A:=2*K*r^3+ε*r
  let E:= -3*K*r^4-ε*r^2
  have ra:∀x∈Ioo 0 Real.pi,Q.Rxx S P x= -2*(S.Λ*C)/3*(Q.radialCoordinate S P x)^3+
      (-ε)*Q.radialCoordinate S P x+A:=by
    intro x hx
    have z:Q.Rx S P=fun _:ℝ=>0:=funext (Q.confluent_radial_rate S P hT)
    unfold Rxx
    rw [z,Q.confluent_radius_constant S P hT x]
    simp only [deriv_const,mul_zero]
    unfold A K r
    ring
  have rb:∀x∈Icc 0 Real.pi,(Q.Rx S P x)^2= -(S.Λ*C)/3*(Q.radialCoordinate S P x)^4+
      (-ε)*(Q.radialCoordinate S P x)^2+2*A*Q.radialCoordinate S P x+E:=by
    intro x hx
    rw [Q.confluent_radial_rate S P hT,Q.confluent_radius_constant S P hT x]
    unfold A E K r
    ring
  have pa':∀y∈Ioo 0 Real.pi,Q.Pyy S P y= -2*(S.Λ*C)/3*(Q.polarCoordinate S P y)^3-
      (-ε)*Q.polarCoordinate S P y+D:=by
    intro y hy
    have e:=pa y hy
    unfold Pyy
    linear_combination e
  have pb':∀y∈Icc 0 Real.pi,(Q.Py S P y)^2= -(S.Λ*C)/3*(Q.polarCoordinate S P y)^4-
      (-ε)*(Q.polarCoordinate S P y)^2+2*D*Q.polarCoordinate S P y+B:=by
    intro y hy
    linear_combination pb y hy
  let a:=|Q.polarCoordinate S P 0|
  have a0:0<a:=by
    have e:0<P.J*Q.polarCoordinate S P 0:=(Q.polar_endpoint_orientation S P hD ht hp hJ).2
    exact abs_pos.mpr (right_ne_zero_of_mul (ne_of_gt e))
  have poly:∀t∈Ioo (-a) a,(A+C)*(r^3-3*r*t^2)-D*(3*r^2*t-t^3)-(E-B)*(t^2-r^2)=0:=by
    intro t ht'
    have img:=Q.polar_image S P hD ht hp hJ
    change Q.polarCoordinate S P '' Ioo 0 Real.pi=Ioo (-a) a at img
    rw [←img] at ht'
    obtain ⟨y,hy,ey⟩:=ht'
    have e:=Q.separated_gauss_polynomial S P hD ht hp hC he ra pa' rb pb' (Real.pi/2,y)
      ⟨⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩,hy⟩
    dsimp only at e
    rw [Q.confluent_radius_constant S P hT (Real.pi/2),ey] at e
    exact e
  obtain ⟨A0,D0,E0⟩:=constant_radius_gauss_coefficients r0 a0 poly
  have eps:ε*r= -2*K*r^3-C:=by unfold A at A0;linarith
  have con:B=C*r-K*r^4:=by
    unfold E at E0
    linear_combination -E0-r*eps
  have pb0:∀y∈Icc 0 Real.pi,(Q.Py S P y)^2= -K*(Q.polarCoordinate S P y)^4+
      ε*(Q.polarCoordinate S P y)^2+B:=by
    intro y hy
    have e:=pb y hy
    rw [D0] at e
    unfold K
    linear_combination e
  obtain ⟨B0,_⟩:=Q.polar_constant_positive S P hD ht hp hJ (K:=K) (ε:= -ε) (B:=B)
    (fun y hy=>by have e:=pb0 y hy;linear_combination e)
  have rpos:0<r:=by
    have e:0<C*r:=by linarith [con,mul_nonneg K0.le (by positivity:r^4≥0)]
    exact pos_of_mul_pos_right e hC.le
  have lam:ell= -S.μ⁻¹^2:=by
    apply mul_left_cancel₀ (pow_ne_zero 2 S.μ_pos.ne')
    field_simp [S.μ_pos.ne']
    linear_combination κe
  have req:S.μ⁻¹^2*r=4*K*r^3-C:=by
    change ell+ε+2*S.Λ*C*r^2=0 at le
    rw [lam] at le
    unfold K
    linear_combination -r*le+eps
  have pa0:EqOn (Q.Pyy S P) (fun y=> -2*K*(Q.polarCoordinate S P y)^3+
      ε*Q.polarCoordinate S P y) (Ioo 0 Real.pi):=by
    intro y hy
    have e:=pa' y hy
    rw [D0] at e
    unfold K
    linear_combination e
  have ps:Continuous (Q.polarCoordinate S P):=(Q.polar_smooth S P).continuous
  have pyc:Continuous (Q.Pyy S P):=(contDiff_infty_iff_deriv.mp (Q.Py_smooth S P)).2.continuous
  have pa1:=pa0.of_subset_closure pyc.continuousOn
    ((continuous_const.mul (ps.pow 3)).add (continuous_const.mul ps)).continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo Real.pi_pos.ne])
  exact ⟨{ C:=C,ε:=ε,B:=B,lapseAmp:=amp,Cpos:=hC,Bpos:=B0,lapseAmpPos:=amp0,
           radiusPos:=rpos,conformal:=he,lapse:=lapse,eps:=eps,const:=con,radius_eq:=req,polar:=pb0,polar_acc:=pa1 }⟩

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
