module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterNormalizedScales
import Mathlib.Tactic

/-! # Extract subextremal Kerr–de Sitter parameters from a true nonconfluent rotating type-D exterior -/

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

def radialSign:ℝ:=if 0<Q.cT.re then 1 else -1

theorem radialSign_sq:(Q.radialSign S P)^2=1:=by unfold radialSign;split <;> norm_num

theorem radialSign_mul (hT:Q.cT.re≠0):Q.radialSign S P*Q.cT.re=|Q.cT.re|:=by
  unfold radialSign
  split
  · rw [one_mul,abs_of_pos (by assumption)]
  · rw [neg_one_mul,abs_of_neg (lt_of_le_of_ne (le_of_not_gt (by assumption)) hT)]

structure RotatingCarterModel where
  C : ℝ
  α : ℝ
  L : ℝ
  model : SubextremalKerrDeSitterParams
  Cpos : 0<C
  αpos : 0<α
  cosmological : model.Λ=S.Λ
  mass : model.M=α^3
  spin : model.a=Q.radialSign S P*(α*Q.polarCoordinate S P 0)
  spin_ne : model.a≠0
  low : model.r_b=α*min (Q.radialCoordinate S P 0) (Q.radialCoordinate S P Real.pi)
  high : model.r_c=α*max (Q.radialCoordinate S P 0) (Q.radialCoordinate S P Real.pi)
  conformal : ∀p∈closedOrbitRect2,Real.exp (2*S.a p)=C*Q.sigma S P p
  radial : ∀x∈Icc 0 Real.pi,α^4/C*(Q.Rx S P x)^2=
    kdsDeltaRScalar model.Λ model.M model.a (α*Q.radialCoordinate S P x)
  polar : ∀y∈Icc 0 Real.pi,α^4/C*(Q.Py S P y)^2=
    (model.a^2-(α*Q.polarCoordinate S P y)^2)*(1+(model.Λ/3)*(α*Q.polarCoordinate S P y)^2)
  axial_r : ∀p∈Exterior,Q.radialAxial S P p=L*((Q.polarCoordinate S P 0)^2-(Q.polarCoordinate S P p.2)^2)
  axial_p : ∀p∈Exterior,Q.polarAxial S P p=L*((Q.polarCoordinate S P 0)^2+(Q.radialCoordinate S P p.1)^2)
  axis_scale : L*Q.polarCoordinate S P 0*kdsXiScalar model.Λ model.a= -α^2

theorem rotating_carter_model (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0):
    Nonempty (RotatingCarterModel S P Q):=by
  obtain ⟨C,hC,he⟩:=Q.conformal_denominator S P hD ht hp
  change ∀q∈closedOrbitRect2,Real.exp (2*S.a q)=C*Q.sigma S P q at he
  obtain ⟨ε,B,rb,pb,ra,pa⟩:=Q.carter_quartic_parameters S P hD ht hp hJ hT hC he
  let K:=S.Λ*C/3
  let a:=Q.polarCoordinate S P 0
  let r:=Q.radialCoordinate S P
  let lo:=min (r 0) (r Real.pi)
  let hi:=max (r 0) (r Real.pi)
  have K0:0<K:=div_pos (mul_pos S.Λ_pos hC) (by norm_num)
  have pb':∀y∈Icc 0 Real.pi,(Q.Py S P y)^2= -K*(Q.polarCoordinate S P y)^4-ε*(Q.polarCoordinate S P y)^2+B:=by
    intro y hy
    dsimp [K]
    linear_combination pb y hy
  have rb':∀x∈Icc 0 Real.pi,(Q.Rx S P x)^2= -K*(r x)^4+ε*(r x)^2-2*C*r x+B:=by
    intro x hx
    dsimp [K,r]
    linear_combination rb x hx
  obtain ⟨B0,Ba⟩:=Q.polar_constant_positive S P hD ht hp hJ pb' 
  change B=a^2*(ε+K*a^2) at Ba
  obtain ⟨α,hα,hscale⟩:=carter_normalizing_scale (Λ:=S.Λ) (ε:=ε) (a:=a) hC B0 Ba
  obtain ⟨nr,np⟩:=carter_scaled_quartics (Λ:=S.Λ) (ε:=ε) (a:=a) hC.ne' Ba hscale
  have z0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have zπ:Real.pi∈Icc 0 Real.pi:=⟨Real.pi_pos.le,le_rfl⟩
  have pos:=Q.positive_radial_range S P hD ht hp hJ hT K0 hC B0 rb'
  have lo0:0<lo:=lt_min (pos 0 z0) (pos Real.pi zπ)
  have lc:lo<hi:=by
    apply min_lt_max.mpr
    rcases Q.radial_strict_order S P hT with h|h
    · exact (h z0 zπ Real.pi_pos).ne
    · exact (h z0 zπ Real.pi_pos).ne'
  have r0:=rb' 0 z0
  have rπ:=rb' Real.pi zπ
  rw [(Q.radial_endpoint_zero_rates S P).1] at r0
  rw [(Q.radial_endpoint_zero_rates S P).2] at rπ
  have root(t:ℝ)(h:t=r 0∨t=r Real.pi): -K*t^4+ε*t^2-2*C*t+B=0:=by
    rcases h with h|h
    · rw [h]
      change -K*(Q.radialCoordinate S P 0)^4+ε*(Q.radialCoordinate S P 0)^2-2*C*Q.radialCoordinate S P 0+B=0
      linear_combination -r0
    · rw [h]
      change -K*(Q.radialCoordinate S P Real.pi)^4+ε*(Q.radialCoordinate S P Real.pi)^2-2*C*Q.radialCoordinate S P Real.pi+B=0
      linear_combination -rπ
  have slo:0< -4*K*lo^3+2*ε*lo-2*C:=Q.lower_radial_root_slope S P ht hp hT
    (fun x hx=>by have e:=ra x hx;change _=-(2*S.Λ*C)/3*(r x)^3+ε*r x-C at e;dsimp [K];linear_combination e)
  obtain ⟨rm,hm,em⟩:=carter_third_root K0 B0 lo0 lc (root lo (min_choice _ _)) (root hi (max_choice _ _)) slo
  let aB:=Q.radialSign S P*(α*a)
  have aBsq:aB^2=(α*a)^2:=by unfold aB;rw [mul_pow,Q.radialSign_sq S P,one_mul]
  have a0:a≠0:=by
    intro z
    have h:0<P.J*a:=(Q.polar_endpoint_orientation S P hD ht hp hJ).2
    rw [z,mul_zero] at h
    exact (lt_irrefl _) h
  have aB0:aB≠0:=by
    intro z
    rw [z,zero_pow (by decide:2≠0)] at aBsq
    exact (pow_ne_zero 2 (mul_ne_zero hα.ne' a0)) aBsq.symm
  have delta(t:ℝ):kdsDeltaRScalar S.Λ (α^3) aB (α*t)=
      α^4/C*(-K*t^4+ε*t^2-2*C*t+B):=by
    rw [nr]
    unfold kdsDeltaRScalar
    rw [aBsq]
  let M:SubextremalKerrDeSitterParams:={
    Λ:=S.Λ
    M:=α^3
    a:=aB
    r_m:=α*rm
    r_b:=α*lo
    r_c:=α*hi
    Λ_pos:=S.Λ_pos
    M_pos:=pow_pos hα _
    r_m_nonneg:=mul_nonneg hα.le hm.1.le
    r_m_lt_r_b:=mul_lt_mul_of_pos_left hm.2 hα
    r_b_lt_r_c:=mul_lt_mul_of_pos_left lc hα
    root_m:=by rw [delta rm,em,mul_zero]
    root_b:=by rw [delta lo,root lo (min_choice _ _),mul_zero]
    root_c:=by rw [delta hi,root hi (max_choice _ _),mul_zero] }
  obtain ⟨k,k0,prod⟩:=Q.separated_area_product S P hD ht hp hJ hT
  obtain ⟨b,pol⟩:=Q.principal_axial_polynomials S P hD ht hp hJ hT hC he prod
  obtain ⟨be,Le⟩:=Q.carter_axis_normalization S P hD ht hp hJ hT he pol
  let L:=C*k*Q.cT.re
  have Ls:L*(-a*(ε+2*K*a^2))=C:=by
    have p:=pa 0 z0
    change Q.Pyy S P 0= -(2*S.Λ*C)/3*a^3-ε*a at p
    have e:L*Q.Pyy S P 0=C:=Le
    rw [p] at e
    dsimp [K]
    linear_combination e
  have Lscale:=carter_axis_scale (Λ:=S.Λ) (ε:=ε) (a:=a) hC.ne' hscale Ls
  refine ⟨{
    C:=C
    α:=α
    L:=L
    model:=M
    Cpos:=hC
    αpos:=hα
    cosmological:=rfl
    mass:=rfl
    spin:=rfl
    spin_ne:=aB0
    low:=rfl
    high:=rfl
    conformal:=he
    radial:=?_
    polar:=?_
    axial_r:=?_
    axial_p:=?_
    axis_scale:=?_ }⟩
  · intro x hx
    change _=kdsDeltaRScalar S.Λ (α^3) aB (α*r x)
    rw [delta,rb' x hx]
  · intro y hy
    change _=(aB^2-(α*Q.polarCoordinate S P y)^2)*(1+(S.Λ/3)*(α*Q.polarCoordinate S P y)^2)
    rw [aBsq,pb' y hy,np]
  · intro p h
    rw [(pol p h).1,be]
    unfold L
    ring
  · intro p h
    rw [(pol p h).2,be]
    unfold L
    ring
  · change L*a*kdsXiScalar S.Λ aB=_
    unfold kdsXiScalar at Lscale ⊢
    rw [aBsq]
    exact Lscale

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
