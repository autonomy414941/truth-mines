module

public import TruthMines.Results.KerrDeSitterUniqueness.CanonicalModelsAtCharges
import Mathlib.Tactic

/-! # Positivity of the normalized charge Jacobian

The analytic Jacobian reduces using the Vieta equation
t b + t² p = 1. In the coordinates x = 1/(1+u),
z = x/(1+v), the two remaining coefficients are
positive polynomials after clearing positive denominators.
The identities below are proved in the kernel by polynomial normalization. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real
namespace TruthMines.Results.KerrDeSitterUniqueness.CanonicalFlux

def qxNumerator(x z:ℝ):ℝ:=2*(1-z)*(x^2+2*x*z+4*x+1)
def qzNumerator(x z:ℝ):ℝ:=2*(x-1)*(x+1)*(x+2*z+1)

def qB_x(x z:ℝ):ℝ:=2*x+z+1
def qB_z(x z:ℝ):ℝ:=x+2*z+1
def qP_x(x z:ℝ):ℝ:=z*qB_x x z
def qP_z(x z:ℝ):ℝ:=x*qB_z x z
def qM_x(x z:ℝ):ℝ:=(z+1)*qB_x x z
def qM_z(x z:ℝ):ℝ:=(x+1)*qB_z x z

def weightedLogDerivative(x z t db dp dm:ℝ):ℝ:=
  let b:=quadWeight x z
  let p:=prodWeight x z
  let m:=massWeight x z;
  (-(5-3*t^2*p)*(db+t*dp)*m*p+
    (b+2*t*p)*(1+t^2*p)*(2*dm*p+m*dp)-
    4*t^2*dp*(b+2*t*p)*m*p)

def jacNumerator(x z t:ℝ):ℝ:=
    weightedLogDerivative x z t (qB_z x z) (qP_z x z) (qM_z x z)*qxNumerator x z-
    weightedLogDerivative x z t (qB_x x z) (qP_x x z) (qM_x x z)*qzNumerator x z

private def rem0(x z:ℝ):ℝ:=
  x^6*z^2 + 2*x^6*z + x^6 + 3*x^5*z^3
  + 3*x^5*z^2 + 5*x^5*z + 5*x^5 + 4*x^4*z^4
  + 3*x^4*z^3 - 8*x^4*z^2 - x^4*z + 6*x^4
  + 3*x^3*z^5 + 5*x^3*z^4 - 18*x^3*z^3 - 26*x^3*z^2
  - x^3*z + 5*x^3 + x^2*z^6 + 3*x^2*z^5
  - 4*x^2*z^4 - 18*x^2*z^3 - 8*x^2*z^2 + 5*x^2*z
  + x^2 + 3*x*z^5 + 5*x*z^4 + 3*x*z^3
  + 3*x*z^2 + 2*x*z + z^6 + 3*z^5
  + 4*z^4 + 3*z^3 + z^2

private def positive0(u v:ℝ):ℝ:=
  u^6*v^6 + 8*u^6*v^5 + 26*u^6*v^4 + 44*u^6*v^3
  + 41*u^6*v^2 + 20*u^6*v + 4*u^6 + 11*u^5*v^6
  + 83*u^5*v^5 + 259*u^5*v^4 + 429*u^5*v^3 + 398*u^5*v^2
  + 196*u^5*v + 40*u^5 + 46*u^4*v^6 + 330*u^4*v^5
  + 982*u^4*v^4 + 1566*u^4*v^3 + 1420*u^4*v^2 + 696*u^4*v
  + 144*u^4 + 99*u^3*v^6 + 679*u^3*v^5 + 1902*u^3*v^4
  + 2822*u^3*v^3 + 2380*u^3*v^2 + 1104*u^3*v + 224*u^3
  + 117*u^2*v^6 + 778*u^2*v^5 + 2046*u^2*v^4 + 2720*u^2*v^3
  + 1944*u^2*v^2 + 736*u^2*v + 128*u^2 + 72*u*v^6
  + 474*u*v^5 + 1188*u*v^4 + 1392*u*v^3 + 736*u*v^2
  + 128*u*v + 18*v^6 + 120*v^5 + 296*v^4
  + 320*v^3 + 128*v^2

private def rem1(x z:ℝ):ℝ:=
  4*x^8*z + 8*x^7*z^2 + 16*x^7*z + 4*x^6*z^3
  + 20*x^6*z^2 + 12*x^6*z - 6*x^5*z^4 - 6*x^5*z^3
  + 2*x^5*z^2 - 14*x^5*z - 4*x^4*z^5 - 22*x^4*z^4
  - 26*x^4*z^3 - 18*x^4*z^2 - 14*x^4*z + 8*x^3*z^6
  + 6*x^3*z^5 - 26*x^3*z^4 - 26*x^3*z^3 + 2*x^3*z^2
  + 12*x^3*z + 8*x^2*z^7 + 22*x^2*z^6 + 6*x^2*z^5
  - 22*x^2*z^4 - 6*x^2*z^3 + 20*x^2*z^2 + 16*x^2*z
  + 2*x*z^8 + 8*x*z^7 + 8*x*z^6 - 4*x*z^5
  - 6*x*z^4 + 4*x*z^3 + 8*x*z^2 + 4*x*z

private def positive1(u v:ℝ):ℝ:=
  4*u^7*v^7 + 28*u^7*v^6 + 84*u^7*v^5 + 140*u^7*v^4
  + 140*u^7*v^3 + 84*u^7*v^2 + 28*u^7*v + 4*u^7
  + 44*u^6*v^7 + 316*u^6*v^6 + 972*u^6*v^5 + 1660*u^6*v^4
  + 1700*u^6*v^3 + 1044*u^6*v^2 + 356*u^6*v + 52*u^6
  + 192*u^5*v^7 + 1412*u^5*v^6 + 4444*u^5*v^5 + 7760*u^5*v^4
  + 8120*u^5*v^3 + 5092*u^5*v^2 + 1772*u^5*v + 264*u^5
  + 426*u^4*v^7 + 3204*u^4*v^6 + 10292*u^4*v^5 + 18304*u^4*v^4
  + 19466*u^4*v^3 + 12380*u^4*v^2 + 4360*u^4*v + 656*u^4
  + 510*u^3*v^7 + 3920*u^3*v^6 + 12800*u^3*v^5 + 23004*u^3*v^4
  + 24562*u^3*v^3 + 15572*u^3*v^2 + 5424*u^3*v + 800*u^3
  + 330*u^2*v^7 + 2590*u^2*v^6 + 8510*u^2*v^5 + 15122*u^2*v^4
  + 15632*u^2*v^3 + 9352*u^2*v^2 + 2976*u^2*v + 384*u^2
  + 126*u*v^7 + 1008*u*v^6 + 3262*u*v^5 + 5436*u*v^4
  + 4880*u*v^3 + 2208*u*v^2 + 384*u*v + 36*v^7
  + 294*v^6 + 952*v^5 + 1528*v^4 + 1216*v^3
  + 384*v^2

private def quotient(x z t:ℝ):ℝ:=
  -2*x*z*(x+1)*(x+z+1)*(x+2*z+1)*(
    3*x^4*z^2*t - 2*x^4*z*t + 3*x^4*t + 4*x^4
  + 6*x^3*z^3*t - 10*x^3*z*t + 12*x^3*t + 8*x^3
  + 3*x^2*z^4*t - 2*x^2*z^3*t - 10*x^2*z^2*t + 2*x^2*z^2
  - 10*x^2*z*t - 12*x^2*z + 3*x^2*t - 6*x^2
  - 4*x*z^4*t - 2*x*z^3*t + 4*x*z^3 - 8*x*z^2
  - 2*x*z*t - 12*x*z + 8*x + 3*z^4*t
  + 2*z^4 + 6*z^3*t + 4*z^3 + 3*z^2*t
  + 2*z^2 + 4)

set_option maxRecDepth 2000 in
private theorem reduction_identity(x z t:ℝ):
    jacNumerator x z t=2*(x+1)*(x+2*z+1)*(rem0 x z+t*rem1 x z)+
    (t*quadWeight x z+t^2*prodWeight x z-1)*quotient x z t:=by
  unfold jacNumerator weightedLogDerivative qP_x qP_z qM_x qM_z qB_x qB_z qxNumerator qzNumerator
    rem0 rem1 quotient quadWeight prodWeight massWeight
  ring

private theorem reduction(x z t:ℝ)(h:t*quadWeight x z+t^2*prodWeight x z=1):
    jacNumerator x z t=2*(x+1)*(x+2*z+1)*(rem0 x z+t*rem1 x z):=by
  rw [reduction_identity,h,sub_self,zero_mul,add_zero]

private theorem transformed0(u v:ℝ)(hu:0≤u)(hv:0≤v):
    rem0 (1/(1+u)) (1/((1+u)*(1+v))) *
      (1+u)^8*(1+v)^6=positive0 u v:=by
  unfold rem0 positive0
  field_simp [(show 1+u≠0 by positivity),(show 1+v≠0 by positivity)]
  ring

private theorem transformed1(u v:ℝ)(hu:0≤u)(hv:0≤v):
    rem1 (1/(1+u)) (1/((1+u)*(1+v))) *
      (1+u)^9*(1+v)^8=positive1 u v:=by
  unfold rem1 positive1
  field_simp [(show 1+u≠0 by positivity),(show 1+v≠0 by positivity)]
  ring

theorem jacNumerator_pos {x z t:ℝ}(hz:0<z)(hzx:z<x)(hx:x<1)(ht:0<t)
    (h:t*quadWeight x z+t^2*prodWeight x z=1):0<jacNumerator x z t:=by
  let u:=x⁻¹-1
  let v:=x/z-1
  have xp:0<x:=hz.trans hzx
  have up:0<u:=sub_pos.mpr ((one_lt_inv₀ xp).2 hx)
  have vp:0<v:=sub_pos.mpr ((lt_div_iff₀ hz).2 (by simpa using hzx))
  have eu:1+u=x⁻¹:=by unfold u;ring
  have ev:1+v=x/z:=by unfold v;ring
  have ex:1/(1+u)=x:=by rw [eu,one_div,inv_inv]
  have ez:1/((1+u)*(1+v))=z:=by
    rw [eu,ev]
    field_simp [xp.ne',hz.ne']
  have p0:0<positive0 u v:=by unfold positive0;positivity
  have p1:0<positive1 u v:=by unfold positive1;positivity
  have r0:=transformed0 u v up.le vp.le
  have r1:=transformed1 u v up.le vp.le
  rw [ex,ez] at r0 r1
  have a0:0<rem0 x z:=by
    have e:0<rem0 x z*(1+u)^8*(1+v)^6:=r0.symm ▸ p0
    exact pos_of_mul_pos_left (pos_of_mul_pos_left e (by positivity)) (by positivity)
  have a1:0<rem1 x z:=by
    have e:0<rem1 x z*(1+u)^9*(1+v)^8:=r1.symm ▸ p1
    exact pos_of_mul_pos_left (pos_of_mul_pos_left e (by positivity)) (by positivity)
  rw [reduction _ _ _ h]
  positivity

end TruthMines.Results.KerrDeSitterUniqueness.CanonicalFlux
