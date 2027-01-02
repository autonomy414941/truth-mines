module

public import TruthMines.Results.KerrDeSitterUniqueness.CanonicalFluxCurve
import Mathlib.Tactic

/-! # Actual Kerr--de Sitter parameters from normalized root ratios
Vieta's equations give the true quartic and all three simple outer
root locations. The dimensionless spin is an explicit continuous
real function also at the degenerate endpoint of the parameter curve. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.CanonicalFlux

def prodWeight(x z:ℝ):ℝ:=x*z*(1+x+z)
def quadWeight(x z:ℝ):ℝ:=1+x^2+z^2+x+z+x*z
def massWeight(x z:ℝ):ℝ:=(1+x+z)*(x+z+x*z)-x*z
def scaleT(x z:ℝ):ℝ:=2/(quadWeight x z+Real.sqrt ((quadWeight x z)^2+4*prodWeight x z))

theorem prodWeight_nonneg {x z:ℝ}(hx:0≤x)(hz:0≤z):0≤prodWeight x z:=by unfold prodWeight;positivity
theorem quadWeight_pos {x z:ℝ}(hx:0≤x)(hz:0≤z):0<quadWeight x z:=by unfold quadWeight;positivity

theorem massWeight_pos {x z:ℝ}(hx:0<x)(hz:0≤z):0<massWeight x z:=by
  have e:massWeight x z=(1+x+z)*(x+z)+(x+z)*x*z:=by unfold massWeight;ring
  rw [e]
  positivity

theorem scale_pos {x z:ℝ}(hx:0≤x)(hz:0≤z):0<scaleT x z:=by
  unfold scaleT
  exact div_pos (by norm_num) (add_pos_of_pos_of_nonneg (quadWeight_pos hx hz) (Real.sqrt_nonneg _))

theorem scale_rel {x z:ℝ}(hx:0≤x)(hz:0≤z):
    scaleT x z*quadWeight x z+(scaleT x z)^2*prodWeight x z=1:=by
  let a:=quadWeight x z
  let b:=prodWeight x z
  let c:=Real.sqrt (a^2+4*b)
  have ap:0<a:=quadWeight_pos hx hz
  have bp:0≤b:=prodWeight_nonneg hx hz
  have cp:0≤c:=Real.sqrt_nonneg _
  have eq:c^2=a^2+4*b:=Real.sq_sqrt (by positivity)
  have d:a+c≠0:=(add_pos_of_pos_of_nonneg ap cp).ne'
  change (2/(a+c))*a+(2/(a+c))^2*b=1
  field_simp [d]
  linear_combination -eq

def radiusC(Λ x z:ℝ):ℝ:=Real.sqrt (scaleT x z/(Λ/3))
def spinA(Λ x z:ℝ):ℝ:=radiusC Λ x z*Real.sqrt (scaleT x z*prodWeight x z)
def massM(Λ x z:ℝ):ℝ:=(Λ/3)*(radiusC Λ x z)^3*massWeight x z/2

theorem radius_pos {Λ x z:ℝ}(hΛ:0<Λ)(hx:0≤x)(hz:0≤z):0<radiusC Λ x z:=
  Real.sqrt_pos_of_pos (div_pos (scale_pos hx hz) (by positivity))

theorem radius_norm {Λ x z:ℝ}(hΛ:0<Λ)(hx:0≤x)(hz:0≤z):
    (Λ/3)*(radiusC Λ x z)^2=scaleT x z:=by
  unfold radiusC
  rw [Real.sq_sqrt (div_nonneg (scale_pos hx hz).le (by positivity))]
  field_simp [hΛ.ne']

theorem spin_sq {Λ x z:ℝ}(hx:0≤x)(hz:0≤z):
    (spinA Λ x z)^2=(radiusC Λ x z)^2*scaleT x z*prodWeight x z:=by
  unfold spinA
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (scale_pos hx hz).le (prodWeight_nonneg hx hz))]
  ring

theorem quartic_factor {Λ x z:ℝ}(hΛ:0<Λ)(hx:0≤x)(hz:0≤z)(r:ℝ):
    kdsDeltaRScalar Λ (massM Λ x z) (spinA Λ x z) r=
      -(Λ/3)*(r-radiusC Λ x z)*(r-x*radiusC Λ x z)*(r-z*radiusC Λ x z)*
        (r+(1+x+z)*radiusC Λ x z):=by
  let c:=radiusC Λ x z
  let t:=scaleT x z
  let p:=prodWeight x z
  let q:=quadWeight x z
  let m:=massWeight x z
  let a:=spinA Λ x z
  let M:=massM Λ x z
  let l:=Λ/3
  have tc:l*c^2=t:=radius_norm hΛ hx hz
  have asq:a^2=c^2*t*p:=spin_sq hx hz
  have mm:2*M=l*c^3*m:=by unfold M massM l c m;ring
  have ar:a^2=l*c^4*p:=by
    rw [asq,←tc]
    ring
  have coeff:1-l*a^2=l*c^2*q:=by
    rw [asq]
    have a0:l*(c^2*t*p)=(l*c^2)*t*p:=by ring
    rw [a0,tc]
    have e:=scale_rel hx hz
    change t*q+t^2*p=1 at e
    nlinarith
  calc
    _= -l*r^4+(1-l*a^2)*r^2-2*M*r+a^2:=by unfold kdsDeltaRScalar l a M;ring
    _= -l*r^4+l*c^2*q*r^2-l*c^3*m*r+l*c^4*p:=by rw [coeff,mm,ar]
    _=_:=by unfold q m p quadWeight massWeight prodWeight l c;ring

def parameterModel (Λ x z:ℝ)(hΛ:0<Λ)(hz:0≤z)(hxz:z<x)(hx:x<1):
    SubextremalKerrDeSitterParams where
  Λ:=Λ
  M:=massM Λ x z
  a:=spinA Λ x z
  r_m:=z*radiusC Λ x z
  r_b:=x*radiusC Λ x z
  r_c:=radiusC Λ x z
  Λ_pos:=hΛ
  M_pos:=by
    unfold massM
    have xp:0<x:=hz.trans_lt hxz
    have rp:=radius_pos hΛ xp.le hz
    have mp:=massWeight_pos xp hz
    positivity
  r_m_nonneg:=mul_nonneg hz (radius_pos hΛ (hz.trans hxz.le) hz).le
  r_m_lt_r_b:=mul_lt_mul_of_pos_right hxz (radius_pos hΛ (hz.trans hxz.le) hz)
  r_b_lt_r_c:=by
    have rp:=radius_pos hΛ (hz.trans hxz.le) hz
    nlinarith [mul_pos (sub_pos.mpr hx) rp]
  root_m:=by rw [quartic_factor hΛ (hz.trans hxz.le) hz,sub_self,mul_zero,zero_mul]
  root_b:=by rw [quartic_factor hΛ (hz.trans hxz.le) hz,sub_self,mul_zero,zero_mul,zero_mul]
  root_c:=by rw [quartic_factor hΛ (hz.trans hxz.le) hz,sub_self,mul_zero,zero_mul,zero_mul,zero_mul]

/-- Dimensionless spin, including both endpoints as ordinary real
values; no subextremal parameter structure exists at the right end. -/
def spinScalar(x z:ℝ):ℝ:=
  (3/2)*(scaleT x z)^2*massWeight x z*Real.sqrt (scaleT x z*prodWeight x z)/
    (1+(scaleT x z)^2*prodWeight x z)^2

theorem model_spin(Λ x z:ℝ)(hΛ:0<Λ)(hz:0≤z)(hxz:z<x)(hx:x<1):
    Λ*(parameterModel Λ x z hΛ hz hxz hx).komarAngularMomentum=spinScalar x z:=by
  let c:=radiusC Λ x z
  let t:=scaleT x z
  let p:=prodWeight x z
  let m:=massWeight x z
  let l:=Λ/3
  let r:=Real.sqrt (t*p)
  have xp:0<x:=hz.trans_lt hxz
  have tc:l*c^2=t:=radius_norm hΛ xp.le hz
  have ax:kdsXiScalar Λ (spinA Λ x z)=1+t^2*p:=by
    unfold kdsXiScalar
    rw [spin_sq xp.le hz]
    change 1+l*(c^2*t*p)=_
    rw [←mul_assoc,←mul_assoc,tc]
    ring
  unfold SubextremalKerrDeSitterParams.komarAngularMomentum
  change Λ*(massM Λ x z*spinA Λ x z/(kdsXiScalar Λ (spinA Λ x z))^2)=spinScalar x z
  rw [ax]
  change Λ*((l*c^3*m/2)*(c*r)/(1+t^2*p)^2)=
    (3/2)*t^2*m*r/(1+t^2*p)^2
  have e:t^2=(l*c^2)^2:=by rw [tc]
  have eq:Λ*l=3*l^2:=by unfold l;ring
  calc
    _=(Λ*l*c^4*m*r/2)/(1+t^2*p)^2:=by ring
    _=(3*(l*c^2)^2*m*r/2)/(1+t^2*p)^2:=by rw [eq];ring
    _=_:=by rw [←e];ring

theorem spin_at_zero(x:ℝ):spinScalar x 0=0:=by
  unfold spinScalar prodWeight
  simp

theorem spin_at_triple:
    spinScalar 1 1=(1/4:ℝ)*Real.sqrt (2*Real.sqrt 3-3):=by
  let t:=scaleT 1 1
  have tr:=scale_rel (x:=1) (z:=1) (by norm_num) (by norm_num)
  norm_num [quadWeight,prodWeight] at tr
  change t*6+t^2*3=1 at tr
  have tp:0<t:=scale_pos (by norm_num) (by norm_num)
  have e:3*t=2*Real.sqrt 3-3:=by
    have rt:0≤Real.sqrt 3:=Real.sqrt_nonneg _
    have rs:(Real.sqrt 3)^2=3:=Real.sq_sqrt (by norm_num)
    have ee:(3*t+3)^2=(2*Real.sqrt 3)^2:=by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ee with h|h <;> linarith
  have sq:(1+3*t^2)^2=48*t^2:=by
    have a:1+3*t^2=2-6*t:=by linarith
    rw [a]
    nlinarith
  unfold spinScalar
  norm_num [massWeight,prodWeight]
  rw [←Real.sqrt_mul tp.le]
  change (3/2)*t^2*8*Real.sqrt (t*3)/(1+t^2*3)^2=_
  rw [show t*3=2*Real.sqrt 3-3 by linarith,show t^2*3=3*t^2 by ring,sq]
  field_simp [tp.ne']
  ring

end TruthMines.Results.KerrDeSitterUniqueness.CanonicalFlux
