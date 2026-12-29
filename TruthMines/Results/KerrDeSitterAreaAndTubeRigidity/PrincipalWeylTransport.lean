module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ReferenceIdentification
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.CurvaturePolynomials
import Mathlib.Tactic

/-! # A single complex identity for Gauss, Ricci and the curl of the real boost

Write Fₜ=(k+taq)/Z for t=±1. Both opposite derivatives are exactly
D₋ₜ Fₜ = (Σ/2)(E−ℓ). Averaging one equality with the complex conjugate of
the other recovers Ricci; their difference recovers the curvature of the
Coulomb connection. The same polynomial also gives Gauss. -/
@[expose] public section
noncomputable section
open Complex Filter
open scoped ComplexConjugate Topology
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open FourCurrent Gauge Radial

def principalQuot (l M a t r u : ℝ) : ℂ :=
  ((dr l M a r:ℂ)+a*((t*polRoot l a u:ℝ):ℂ))/((r:ℂ)+I*((a:ℂ)*u))

def principalWeyl (M a r u : ℝ) : ℂ := (M:ℂ)/((r:ℂ)+I*((a:ℂ)*u))^3

private theorem nzeta {a r u:ℝ} (h:0<r) : (r:ℂ)+I*((a:ℂ)*u)≠0 := by
  intro hz;exact h.ne' (by simpa [Complex.mul_re] using congrArg Complex.re hz)

/-- Kernel form of the curvature identity, before combining conjugate modes. -/
theorem quot_derivative_value {l M a r u : ℝ} (hr : 0<r) :
    let Z:ℂ:=(r:ℂ)+I*((a:ℂ)*u)
    (((slope l M a r:ℂ)+I*((a:ℂ)*angularSlope l a u))/4)/Z-
      (((delta l M a r:ℂ)-(a:ℂ)^2*angular l a u)/2)/Z^2 =
      (sig a r u:ℂ)/2*(principalWeyl M a r u-l) := by
  intro Z
  have ne:Z≠0:=nzeta hr
  have zeta : (⟨r,a*u⟩:ℂ)=Z:=by apply Complex.ext <;> simp [Z,Complex.mul_re,Complex.mul_im]
  have e:=exact_gauss_numerator l M a r u
  dsimp only at e
  rw [zeta] at e
  push_cast at e
  change _=(sig a r u:ℂ)/2*((M:ℂ)/Z^3-l)
  simp only [sig,BoyerLindquist.kdsSigma,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_mul]
  field_simp [ne];linear_combination -4*e

private theorem loc_deriv {R U : ℝ→ℝ} {s z : ℂ} {k q : ℝ}
    (rLine : HasDerivAt R k z.re) (uLine : HasDerivAt U (-q) z.im) (a:ℝ) :
    let Z:=fun v : ℂ=>(R v.re:ℂ)+I*((a:ℂ)*U v.im)
    DifferentiableAt ℝ Z z ∧ d s Z z=((k:ℂ)-s*I*((a:ℂ)*q))/2 := by
  intro Z
  have R':=radial_d rLine s;have U':=angular_d uLine s
  let c:ℂ:=I*a
  have e : Z=fun v=>reField R v+c*imField U v:=by funext v; dsimp [Z,c,reField,imField];ring
  rw [e]
  have hc : DifferentiableAt ℝ (fun _:ℂ=>c) z := differentiableAt_const _
  have dc : d s (fun _:ℂ=>c) z=0:=by simp [d]
  refine ⟨R'.1.add (hc.mul U'.1),?_⟩
  rw [d_add s (g:=fun x=>c*imField U x) R'.1 (hc.mul U'.1),d_mul s (f:=fun _=>c) hc U'.1,dc,R'.2,U'.2]
  simp [c];ring

theorem weyl_transport {l M a : ℝ} (R U : ℝ→ℝ) {z : ℂ} {t:ℝ} (hr : 0<R z.re)
    (rLine : HasDerivAt R (dr l M a (R z.re)) z.re)
    (uLine : HasDerivAt U (-polRoot l a (U z.im)) z.im) :
    let f:=fun v:ℂ=>principalWeyl M a (R v.re) (U v.im)
    DifferentiableAt ℝ f z ∧ d (I*t) f z=
      -(3/2:ℂ)*principalQuot l M a t (R z.re) (U z.im)*f z := by
  intro f
  let s:ℂ:=I*t
  let Z:=fun v:ℂ=>(R v.re:ℂ)+I*((a:ℂ)*U v.im)
  let N:=fun _:ℂ=>(M:ℂ)
  have nz : Z z≠0:=nzeta hr
  have ⟨zd,de⟩:=loc_deriv (s:=s) rLine uLine a
  change DifferentiableAt ℝ Z z at zd
  change d s Z z=_ at de
  have dp : d s (fun v=>Z v ^3) z=3*Z z^2*d s Z z := by
    simp only [pow_succ,pow_zero,one_mul]
    rw [d_mul s (f:=fun v=>Z v*Z v) (zd.mul zd) zd,d_mul s zd zd];ring
  have dn : d s N z=0:=by simp [N,d]
  have di:=((hasDerivAt_inv (pow_ne_zero 3 nz)).differentiableAt.restrictScalars ℝ).comp z (zd.pow 3)
  refine ⟨(differentiableAt_const (M:ℂ)).mul di |>.congr_of_eventuallyEq (by
    filter_upwards with v; simp [f,principalWeyl,Z,div_eq_mul_inv]),?_⟩
  change d s (fun v=>N v/(Z v)^3) z=_
  rw [div_d s (n:=N) (Z:=fun v=>Z v^3) (differentiableAt_const _) (zd.pow 3) (pow_ne_zero _ nz),dn,dp,de]
  dsimp only [principalQuot,f,principalWeyl,N]
  change _= -(3/2:ℂ)*(_/Z z)*((M:ℂ)/(Z z)^3)
  push_cast;dsimp only [s];field_simp [nz];ring_nf;simp [I_sq] <;>ring

/-- Opposite chiral derivative of either of the two root numerators over ζ.
All radial/angular derivatives are taken on the true isothermal charts. -/
theorem quot_transport {l M a : ℝ} (R U : ℝ→ℝ) {z : ℂ} {t:ℝ} (one:t=1 ∨ t= -1)
    (hr : 0<R z.re) (hd : 0<delta l M a (R z.re)) (hq : 0<angular l a (U z.im))
    (rLine : HasDerivAt R (dr l M a (R z.re)) z.re)
    (uLine : HasDerivAt U (-polRoot l a (U z.im)) z.im) :
    let f:=fun v:ℂ=>principalQuot l M a t (R v.re) (U v.im)
    DifferentiableAt ℝ f z ∧ d (-I*t) f z=
      (sig a (R z.re) (U z.im):ℂ)/2*(principalWeyl M a (R z.re) (U z.im)-l) := by
  intro f
  let r:=R z.re;let u:=U z.im;let s:ℂ:= -I*t
  let K:=fun x=>dr l M a (R x);let Q:=fun y=>polRoot l a (U y)
  let k:=K z.re;let q:=Q z.im
  let Z:=fun v:ℂ=>(R v.re:ℂ)+I*((a:ℂ)*U v.im)
  let N:=fun v:ℂ=> reField K v+((a*t:ℝ):ℂ)*imField Q v
  have nz : Z z≠0:=nzeta hr
  have kp : 0<k:=Real.sqrt_pos.mpr hd
  have qp : 0<q:=Real.sqrt_pos.mpr hq
  have k2 : k^2=delta l M a r:=Real.sq_sqrt hd.le
  have q2 : q^2=angular l a u:=Real.sq_sqrt hq.le
  have rx:=rootLine (e:=1) kp k2 (by simpa only [one_mul] using rLine)
    (Gauge.dRad (l:=l) (M:=M) (a:=a) (r:=r)) (dRadialSlope l M a r)
  have uy:=rootLine (e:=-1) qp q2 (by simpa only [neg_one_mul] using uLine)
    (dAngular l a u) (dAngularSlope l a u)
  have dk : HasDerivAt K (slope l M a r/2) z.re:=by simpa only [K,dr,one_mul] using rx.1
  have dq : HasDerivAt Q (-angularSlope l a u/2) z.im:=by simpa only [Q,polRoot,neg_one_mul] using uy.1
  have Kr:=radial_d dk s;have Qu:=angular_d dq s
  have zd:=loc_deriv (s:=s) rLine uLine a
  change DifferentiableAt ℝ Z z ∧ d s Z z=_ at zd
  have nc : DifferentiableAt ℝ (fun _:ℂ=>((a*t:ℝ):ℂ)) z:=differentiableAt_const _
  have n0 : d s (fun _:ℂ=>((a*t:ℝ):ℂ)) z=0:=by simp [d]
  have nd : DifferentiableAt ℝ N z := Kr.1.add (nc.mul Qu.1)
  have nD : d s N z=((slope l M a r:ℂ)+I*((a:ℂ)*angularSlope l a u))/4 := by
    rw [show d s N z=_ from d_add s Kr.1 (nc.mul Qu.1),d_mul s nc Qu.1,n0,Kr.2,Qu.2]
    rcases one with t0|t0 <;> dsimp [s] <;> rw [t0] <;> push_cast <;> ring
  have fd : f=fun v=>N v/Z v:=by
    funext v; dsimp [f,N,Z,principalQuot,reField,imField,K,Q];push_cast;ring
  rw [fd]
  refine ⟨?_,?_⟩
  · simp only [div_eq_mul_inv]
    exact nd.mul (((hasDerivAt_inv nz).differentiableAt.restrictScalars ℝ).comp z zd.1)
  · rw [div_d s nd zd.1 nz,nD,zd.2]
    have mulN : N z*((k:ℂ)-s*I*((a:ℂ)*q))=(delta l M a r:ℂ)-(a:ℂ)^2*angular l a u := by
      change ((k:ℂ)+((a*t:ℝ):ℂ)*q)*_ = _
      rw [←k2,←q2];rcases one with e|e <;> dsimp [s] <;> rw [e] <;> push_cast <;>
        ring_nf <;> simp [I_sq] <;> ring
    have cmp:=quot_derivative_value (l:=l) (M:=M) (a:=a) (u:=u) hr
    change _=(sig a r u:ℂ)/2*(principalWeyl M a r u-l)
    rw [←cmp]
    change _-_ = _/Z z-_/Z z^2
    congr 1
    field_simp [nz];linear_combination mulN

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
