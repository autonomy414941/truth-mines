module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ReferenceIdentification
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FrameReduction
import Mathlib.Tactic

/-! # The area weight of the exact exterior

The area factor is the square root of the actual lapse–axial product,
not a solution of an assumed transport equation. -/
@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open Gauge FourCurrent
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BoyerLindquist

def areaWeight (l M a : ℝ) (R U : ℝ→ℝ) (z : ℂ) : ℝ :=
  Real.sqrt (dr l M a (R z.re)*polRoot l a (U z.im)/kdsXi (3*l) a)

theorem weight_transport {l M a : ℝ} (R U : ℝ→ℝ) {z : ℂ}
    (hl : 0≤l) (hd : 0<Radial.delta l M a (R z.re)) (hq : 0<Background.angular l a (U z.im))
    (rLine : HasDerivAt R (dr l M a (R z.re)) z.re)
    (uLine : HasDerivAt U (-polRoot l a (U z.im)) z.im) (s : ℂ) :
    let w:=areaWeight l M a R U
    0<w z ∧ DifferentiableAt ℝ (fun p=>(w p:ℂ)) z ∧
      d s (fun p=>(w p:ℂ)) z=((xLog l M a (R z.re):ℂ)-s*(yLog l a (U z.im):ℂ))*(w z:ℂ)/2 := by
  let r:=R z.re;let u:=U z.im
  let K:=fun t=>dr l M a (R t)
  let Q:=fun t=>polRoot l a (U t)
  let k:=K z.re;let q:=Q z.im
  let X:=kdsXi (3*l) a
  let ρ:= fun p : ℂ=>K p.re*Q p.im/X
  have xp : 0<X := by dsimp [X,kdsXi]; positivity
  have kp : 0<k := Real.sqrt_pos.mpr hd
  have qp : 0<q := Real.sqrt_pos.mpr hq
  have rp : 0<ρ z := div_pos (mul_pos kp qp) xp
  have kd : HasDerivAt K (Radial.slope l M a r/2) z.re := by
    simpa only [K,dr,one_mul,r] using (rootLine (e:=1) kp (Real.sq_sqrt hd.le)
      (by simpa only [one_mul] using rLine) (Gauge.dRad (l:=l) (M:=M) (a:=a) (r:=r)) (dRadialSlope l M a r)).1
  have qd : HasDerivAt Q (-angularSlope l a u/2) z.im := by
    simpa only [Q,polRoot,neg_one_mul,u] using (rootLine (e:=-1) qp (Real.sq_sqrt hq.le)
      (by simpa only [neg_one_mul] using uLine) (dAngular l a u) (dAngularSlope l a u)).1
  have dk : DifferentiableAt ℝ (fun p : ℂ=>K p.re) z := kd.differentiableAt.comp z Complex.reCLM.differentiableAt
  have dq : DifferentiableAt ℝ (fun p : ℂ=>Q p.im) z := qd.differentiableAt.comp z Complex.imCLM.differentiableAt
  have diff : DifferentiableAt ℝ ρ z := by
    change DifferentiableAt ℝ (fun p : ℂ=>(K p.re*Q p.im)/X) z
    simp only [div_eq_mul_inv]
    exact (dk.fun_mul dq).fun_mul (differentiableAt_const (X⁻¹))
  have j:=radial_d kd s;have h:=angular_d qd s
  have wdiff:= (Real.hasDerivAt_sqrt rp.ne').differentiableAt.comp z diff
  refine ⟨Real.sqrt_pos.mpr rp,Complex.ofRealCLM.differentiableAt.comp z wdiff,?_⟩
  change d s (fun p=>((Real.sqrt (ρ p):ℝ):ℂ)) z=_
  rw [OrbitFrame.real_chain s diff (Real.hasDerivAt_sqrt rp.ne')]
  have ρeq : OrbitFrame.realField ρ=fun p=> (reField K p*imField Q p)*(X:ℂ)⁻¹ := by
    funext p; simp [ρ,div_eq_mul_inv,OrbitFrame.realField]
  have d0 : d s (fun _ : ℂ=> (X:ℂ)⁻¹) z=0 := by simp [d]
  rw [ρeq,d_mul s (j.1.fun_mul h.1) (differentiableAt_const ((X:ℂ)⁻¹)),d_mul s j.1 h.1,d0,j.2,h.2]
  change _ = ((xLog l M a r:ℂ)-s*(yLog l a u:ℂ))*(Real.sqrt (ρ z):ℂ)/2
  have sq : (Real.sqrt (ρ z):ℂ)^2=(k:ℂ)*q/X := by
    exact_mod_cast Real.sq_sqrt rp.le
  have wn : (Real.sqrt (ρ z):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr rp).ne'
  have xn : (X:ℂ)≠0 := by exact_mod_cast xp.ne'
  have kn : (k:ℂ)≠0 := by exact_mod_cast kp.ne'
  have qn : (q:ℂ)≠0 := by exact_mod_cast qp.ne'
  let W : ℂ:=Real.sqrt (ρ z)
  change (↑(1 / (2 * Real.sqrt (ρ z)):ℝ):ℂ) *
    (((((Radial.slope l M a r/2:ℝ):ℂ)/2*(q:ℂ)+(k:ℂ)*(s*((-angularSlope l a u/2:ℝ):ℂ)/2))*(X:ℂ)⁻¹)+(k:ℂ)*q*0) =
    (((Radial.slope l M a r/(4*k):ℝ):ℂ)-s*((angularSlope l a u/(4*q):ℝ):ℂ))*W/2
  push_cast
  let b : ℂ:=Radial.slope l M a r
  let c : ℂ:=angularSlope l a u
  trans (b/(4*k)-s*(c/(4*q)))*W^2/(2*W)
  · change _ = _ * (Real.sqrt (ρ z):ℂ)^2 / (2*W)
    rw [sq]
    dsimp only [W,b,c]
    field_simp [xn,kn,qn,wn] <;> ring
  · dsimp only [W,b,c]
    field_simp [kn,qn,wn] <;> ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
