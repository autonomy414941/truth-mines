module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ReferenceConnection
import Mathlib.Tactic

/-! # The actual radial and polar potentials realize the signed Riccati equation -/
@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open FourCurrent Gauge

def polRoot (l a u : ℝ) := Real.sqrt (Background.angular l a u)
def xLog (l M a r : ℝ) := Radial.slope l M a r/(4*dr l M a r)
def yLog (l a u : ℝ) := angularSlope l a u/(4*polRoot l a u)
def signedLog (l M a t r u : ℝ) : ℂ := (xLog l M a r:ℂ)-I*((t*yLog l a u:ℝ):ℂ)
def signedFrame (l M a t r u : ℝ) : ℂ :=
  ((dr l M a r:ℂ)+(a:ℂ)*((t*polRoot l a u:ℝ):ℂ))/
    ((r:ℂ)+I*((a:ℂ)*u))-signedLog l M a t r u
def signedB (l M a t r u : ℝ) : ℂ :=
  ⟨a*r*(t*polRoot l a u)/(r^2+a^2*u^2),-a*u*dr l M a r/(r^2+a^2*u^2)⟩

theorem signedFrame_connection {l M a t : ℝ} (one : t=1 ∨ t= -1) (R U : ℝ→ℝ) {z : ℂ}
    (hr : 0<R z.re) (hk : 0<Radial.delta l M a (R z.re)) (hq : 0<Background.angular l a (U z.im))
    (rLine : HasDerivAt R (dr l M a (R z.re)) z.re)
    (uLine : HasDerivAt U (-polRoot l a (U z.im)) z.im) :
    let v:=fun w : ℂ=>signedFrame l M a t (R w.re) (U w.im)
    let b:=signedB l M a t (R z.re) (U z.im)
    let L:=signedLog l M a t (R z.re) (U z.im)
    DifferentiableAt ℝ v z ∧ d (I*t) v z= -b*v z-(L*v z+conj L*conj (v z))/2 := by
  let r:=R z.re;let u:=U z.im
  let k:=dr l M a r; let q:=polRoot l a u
  let x:=xLog l M a r;let y:=yLog l a u
  let Kf:=fun s=>dr l M a (R s)
  let Qf:=fun s=>polRoot l a (U s)
  let Xf:=fun s=>xLog l M a (R s)
  let Yf:=fun s=>yLog l a (U s)
  let s:ℂ:=I*(t:ℂ)
  have kp : 0<k:=Real.sqrt_pos.mpr hk
  have qp : 0<q:=Real.sqrt_pos.mpr hq
  have k2 : k^2=Radial.delta l M a r:=Real.sq_sqrt hk.le
  have q2 : q^2=Background.angular l a u:=Real.sq_sqrt hq.le
  have rx:=rootLine (e:=1) kp k2 (by simpa only [one_mul] using rLine)
     (Gauge.dRad (l:=l) (M:=M) (a:=a) (r:=r)) (dRadialSlope l M a r)
  have uy:=rootLine (e:=-1) qp q2 (by simpa only [neg_one_mul] using uLine)
    (dAngular l a u) (dAngularSlope l a u)
  have kd : HasDerivAt Kf (Radial.slope l M a r/2) z.re := by simpa only [one_mul,Kf,dr,r] using rx.1
  have qd : HasDerivAt Qf (-(angularSlope l a u)/2) z.im := by simpa only [neg_one_mul,Qf,polRoot,u] using uy.1
  have xd : HasDerivAt Xf (radialSecond l a r/4-2*x^2) z.re := by simpa only [one_mul,Xf,x,xLog,k,r,dr] using rx.2
  have yd : HasDerivAt Yf (-(angularSecond l a u/4-2*y^2)) z.im := by simpa only [neg_one_mul,Yf,y,yLog,q,u,polRoot] using uy.2
  have hR:=radial_d rLine s
  have hU:=angular_d uLine s
  have hK:=radial_d kd s
  have hQ:=angular_d (qd.const_mul t) s
  have hX:=radial_d xd s
  have hY:=angular_d (yd.const_mul t) s
  have den1 : (k:ℂ)≠0:=by exact_mod_cast kp.ne'
  have den2 : (q:ℂ)≠0:=by exact_mod_cast qp.ne'
  have eX : (x:ℂ)=(Radial.slope l M a r:ℂ)/(4*(k:ℂ)) := by dsimp [x,xLog,k];push_cast;rfl
  have eY : (y:ℂ)=(angularSlope l a u:ℂ)/(4*(q:ℂ)) := by dsimp [y,yLog,q];push_cast;rfl
  have DR : d s (reField R) z=(k:ℂ)/2 := hR.2
  have DU : d s (imField U) z= -I*((t*q:ℝ):ℂ)/2 := by rw [hU.2]; dsimp [s];push_cast;ring
  have DK : d s (reField Kf) z=(k:ℂ)*x := by rw [hK.2,eX];push_cast;field_simp [den1];ring
  have DQ : d s (imField (fun x=>t*Qf x)) z= -I*(((t*q:ℝ):ℂ)*((t*y:ℝ):ℂ)) := by
    rw [hQ.2];push_cast;rw [eY];dsimp [s];field_simp [den2];ring
  have DX : d s (reField Xf) z=(radialSecond l a r:ℂ)/8-(x:ℂ)^2 := by rw [hX.2];push_cast;ring
  have DY : d s (imField (fun x=>t*Yf x)) z=I*(-(angularSecond l a u:ℂ)/8+((t*y:ℝ):ℂ)^2) := by
    rw [hY.2];push_cast;dsimp [s];rcases one with h|h <;> rw [h] <;> push_cast <;> ring
  have bal : (r^2+a^2*u^2)*(radialSecond l a r-angularSecond l a u)/8 =
      2*(r*k*x-a^2*u*(t*q)*(t*y))-(k^2-a^2*(t*q)^2)/2 := by
    have c:=radial_angular_cancellation l M a r u
    have kx : k*x=Radial.slope l M a r/4 := by dsimp only [x,xLog];change k*(_/(4*k))=_;field_simp [kp.ne']
    have qy : q*y=angularSlope l a u/4 := by dsimp only [y,yLog];change q*(_/(4*q))=_;field_simp [qp.ne']
    rcases one with h|h <;> rw [h] <;> simp only [one_mul,neg_one_mul,neg_mul_neg,neg_sq] <;>
      linear_combination -c/8+(-2*r)*kx+(2*a^2*u)*qy+k2/2-a^2*q2/2
  exact principal_derivative hr hR.1 hU.1 hK.1 hQ.1 hX.1 hY.1 rfl rfl rfl rfl rfl rfl
    DR DU DK DQ DX DY bal

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
