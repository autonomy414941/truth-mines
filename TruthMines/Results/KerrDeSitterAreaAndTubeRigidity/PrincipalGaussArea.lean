module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.PrincipalRicciCurl
import Mathlib.Tactic

/-! # The area and Gauss frame equations on a subextremal Kerr–de Sitter exterior -/
@[expose] public section
noncomputable section
open Complex Filter
open scoped ComplexConjugate Topology
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open FourCurrent Gauge Radial

private theorem density_closed {l M a r u:ℝ} (hu:u^2<1) :
    physicalL l M a r u=(xLog l M a r:ℂ)+I*(yLog l a u:ℂ) := by
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add,
    add_zero,sub_zero]
  · rfl
  · change _=yLog l a u
    rw [yLog,polRoot_eq (l:=l) (a:=a) hu];unfold physicalL angularSlope
    dsimp only;ring

theorem physical_area {l M a R U z} (hl:0≤l) (hM:0≤M)
    (charts : ∀ᶠ v in 𝓝 z,ChartPoint l M a R U v) :
    let b:=metricFrame l M a R U
    DifferentiableAt ℝ b.L z ∧
    d (-I) (fun v=>conj (b.L v)) z= -(3*l:ℂ)*b.g z/2-Complex.normSq (b.L z) ∧
    d I b.L z= -(3*l:ℂ)*b.g z/2-Complex.normSq (b.L z) := by
  intro b
  let r:=R z.re; let u:=U z.im; let k:=dr l M a r; let q:=polRoot l a u
  let x:=xLog l M a r;let y:=yLog l a u
  let X:=fun v=>xLog l M a (R v);let Y:=fun v=>yLog l a (U v)
  have p:=charts.self_of_nhds
  have kp : 0<k:=Real.sqrt_pos.mpr p.radial
  have qp : 0<q:=Real.sqrt_pos.mpr (p.polar hl)
  have k2 : k^2=delta l M a r:=Real.sq_sqrt p.radial.le
  have q2 : q^2=angular l a u:=Real.sq_sqrt (p.polar hl).le
  have rx:=rootLine (e:=1) kp k2 (by simpa only [one_mul] using p.rLine)
    (Gauge.dRad (l:=l) (M:=M) (a:=a) (r:=r)) (dRadialSlope l M a r)
  have uy:=rootLine (e:=-1) qp q2 (by simpa only [neg_one_mul] using p.uLine)
    (dAngular l a u) (dAngularSlope l a u)
  have xd : HasDerivAt X (radialSecond l a r/4-2*x^2) z.re:=by simpa only [one_mul,X,x,xLog,k,r,dr] using rx.2
  have yd : HasDerivAt Y (-(angularSecond l a u/4-2*y^2)) z.im:=by simpa only [neg_one_mul,Y,y,yLog,q,u,polRoot] using uy.2
  have e : b.L=ᶠ[𝓝 z] fun v=>reField X v+I*imField Y v:=by
    filter_upwards [charts] with v cv
    exact (mode_values cv hl hM).density.trans (density_closed cv.axis)
  have xr:=radial_d xd I;have ya:=angular_d yd I
  have di : DifferentiableAt ℝ (fun _:ℂ=>I) z:=differentiableAt_const _
  have d0 : d I (fun _:ℂ=>I) z=0:=by simp [d]
  have df:= (xr.1.add (di.mul ya.1)).congr_of_eventuallyEq e
  have eq0 : Complex.normSq (b.L z)=x^2+y^2:=by
    rw [e.eq_of_nhds]
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,X,Y,reField,imField,x,y,r,u,pow_two]
  have s:=exact_area_potential l a r u
  have gp : b.g z=(sig a r u:ℂ):=(mode_values p hl hM).conformal
  have am : d I b.L z= -(3*l:ℂ)*b.g z/2-Complex.normSq (b.L z):=by
    rw [chiral_congr _ e,d_add I (g:=fun v=>I*imField Y v) xr.1 (di.mul ya.1),d_mul I (f:=fun _=>I) di ya.1,d0,xr.2,ya.2,gp,eq0]
    have sb : (radialSecond l a r:ℂ)+angularSecond l a u = -12*(l:ℂ)*(sig a r u:ℂ):=by exact_mod_cast s
    have iid (q:ℂ) : I*(I*q/2) = -q/2:=by calc
      _ = I^2*q/2 := by ring
      _ = _ := by rw [Complex.I_sq];ring
    rw [iid];push_cast;linear_combination sb/8
  refine ⟨df,?_,am⟩
  rw [d_conj (-I) df,map_neg,Complex.conj_I,neg_neg,am,gp]
  have h2 : conj (2:ℂ)=2:=by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
  have h3 : conj (3:ℂ)=3:=by rw [show (3:ℂ)=2+1 by norm_num,map_add,h2,map_one]
  simp [h2,h3]

theorem physical_gauss {l M a R U z} (p:ChartPoint l M a R U z) (hl:0≤l) (hM:0≤M) :
    let b:=metricFrame l M a R U
    b.A z*b.C z=(b.energy (3*l) z:ℂ)-b.g z*b.E z := by
  intro b
  let r:=R z.re;let u:=U z.im;let k:=dr l M a r;let q:=polRoot l a u
  let x:=xLog l M a r;let y:=yLog l a u
  let Z:ℂ:=(r:ℂ)+I*((a:ℂ)*u);let S:=sig a r u
  let F:=qMode l M a 1 R U z;let G:=qMode l M a (-1) R U z
  have nz : Z≠0:=fun h=>p.radius.ne' (by simpa [Z,r,Complex.mul_re] using congrArg Complex.re h)
  have kp : 0<k:=Real.sqrt_pos.mpr p.radial
  have qp : 0<q:=Real.sqrt_pos.mpr (p.polar hl)
  have k2:k^2=delta l M a r:=Real.sq_sqrt p.radial.le
  have q2:q^2=angular l a u:=Real.sq_sqrt (p.polar hl).le
  have kx:k*x=slope l M a r/4:=by change k*(_/(4*k))=_;field_simp [kp.ne']
  have qy:q*y=angularSlope l a u/4:=by change q*(_/(4*q))=_;field_simp [qp.ne']
  have ⟨gv,dv,_,_,_,ap,cm,_,_,_⟩:=mode_values p hl hM
  have L : b.L z=(x:ℂ)+I*(y:ℂ):=dv.trans (density_closed p.axis)
  have fp : F=((k:ℂ)+(a:ℂ)*q)/Z:=by simp [F,qMode,principalQuot,k,q,Z,r,u]
  have fm : G=((k:ℂ)-(a:ℂ)*q)/Z:=by simp [G,qMode,principalQuot,k,q,Z,r,u,sub_eq_add_neg]
  have fg : F*G=((delta l M a r:ℂ)-(a:ℂ)^2*angular l a u)/Z^2 := by
    rw [fp,fm,←k2,←q2];push_cast;field_simp [nz];ring
  have lin : F*(b.L z)+G*conj (b.L z)=((slope l M a r:ℂ)+I*((a:ℂ)*angularSlope l a u))/(2*Z) := by
    rw [fp,fm,L];simp only [map_add,map_mul,Complex.conj_I,Complex.conj_ofReal]
    have kx' : (k:ℂ)*x=(slope l M a r:ℂ)/4:=by exact_mod_cast kx
    have qy' : (q:ℂ)*y=(angularSlope l a u:ℂ)/4:=by exact_mod_cast qy
    have cross : (((k:ℂ)+a*q)*(x+I*(y:ℂ))+((k:ℂ)-a*q)*(x-I*(y:ℂ)))=
        ((slope l M a r:ℂ)+I*((a:ℂ)*angularSlope l a u))/2 := by
      linear_combination 2*kx'+(2*I*a)*qy'
    rw [show (x:ℂ)+(-I)*(y:ℂ)=(x:ℂ)-I*y by ring]
    calc
      _ = (((k:ℂ)+a*q)*(x+I*(y:ℂ))+((k:ℂ)-a*q)*(x-I*(y:ℂ)))/Z := by ring
      _ = _ := by rw [cross,div_div]
  have v:=quot_derivative_value (l:=l) (M:=M) (a:=a) (u:=u) p.radius
  change ((_+_)/4)/Z-(_/2)/Z^2=(S:ℂ)/2*(b.E z-l) at v
  have eg : (b.energy (3*l) z:ℂ)=(Complex.normSq (b.L z):ℂ)+(l:ℂ)*b.g z:=by
    unfold OrbitFrame.energy OrbitFrame.g;push_cast;ring
  change b.A z=F-conj (b.L z) at ap
  change b.C z=G-b.L z at cm
  rw [ap,cm,eg,gv]
  have norm:=Complex.mul_conj (b.L z)
  rw [←div_div] at lin
  linear_combination fg-lin+norm-2*v

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
