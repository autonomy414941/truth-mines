module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.OrbitPotentials
import Mathlib.Tactic

/-! # Axial, twist and lapse derivatives in the principal frame

All four coefficients come from differentiating the metric's orbit potentials.
The boost only divides by positive real orbit functions; no eigenvalue of the
Weyl tensor occurs in these formulas. -/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Gauge
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BoyerLindquist Radial

private theorem four_relations (l M a r u k v w : ℝ) (hk : k≠0) (hv : v≠0) (hw : w≠0)
    (hd : k^2=Radial.delta l M a r) (hb : v^2=1-u^2) (hf : w^2=1+l*a^2*u^2)
    (hs : r^2+a^2*u^2≠0) (hg : ((r^2+a^2)*w)^2-(a*v*k)^2≠0) :
    let J:=r^2+a^2
    let S:=r^2+a^2*u^2
    let D:=Radial.delta l M a r
    let d:=Radial.slope l M a r
    let P:=J*w
    let E:=a*v*k
    let F:=P^2-E^2
    let c:=(P^2+E^2)/F
    let s:=2*P*E/F
    let q:=v*w
    let R:=d/(4*k)
    let I:=u*(1+l*a^2*(2*u^2-1))/(2*q)
    let Hr:=r*k/S-R
    let Hi:=a^2*u*q/S+I
    let Br:=a*r*q/S
    let Bi:=a*u*k/S
    k*(4*r*J*(1+l*a^2*u^2)-a^2*(1-u^2)*d)/(2*F)-r*k/S-R=c*Hr-s*Br ∧
    q/2*(2*M*a*(-3*S^2-a^2*(1-5*u^2)*S+2*a^4*u^2*(1-u^2))/(S*F))=s*Hr-c*Br ∧
    -w*u/(2*v)+q*(2*l*a^2*u*J^2+2*a^2*u*D)/(2*F)-
      a^2*u*q/S-l*a^2*u*v/(2*w) = -c*Hi+s*Bi ∧
    k/2*(4*M*a^3*u*(1-u^2)*r/(S*F)) = s*Hi-c*Bi := by
  have k3 : k^3=(Radial.delta l M a r)^1*k := calc
    _=(k^2)^1*k := by ring
    _=_ := by rw [hd]
  have k4 : k^4=(Radial.delta l M a r)^2 := calc
    _=(k^2)^2 := by ring
    _=_ := by rw [hd]
  have k5 : k^5=(Radial.delta l M a r)^2*k := calc
    _=(k^2)^2*k := by ring
    _=_ := by rw [hd]
  have k6 : k^6=(Radial.delta l M a r)^3 := calc
    _=(k^2)^3 := by ring
    _=_ := by rw [hd]
  have k7 : k^7=(Radial.delta l M a r)^3*k := calc
    _=(k^2)^3*k := by ring
    _=_ := by rw [hd]
  have k8 : k^8=(Radial.delta l M a r)^4 := calc
    _=(k^2)^4 := by ring
    _=_ := by rw [hd]
  have v3 : v^3=(1-u^2)^1*v := calc
    _=(v^2)^1*v := by ring
    _=_ := by rw [hb]
  have v4 : v^4=(1-u^2)^2 := calc
    _=(v^2)^2 := by ring
    _=_ := by rw [hb]
  have v5 : v^5=(1-u^2)^2*v := calc
    _=(v^2)^2*v := by ring
    _=_ := by rw [hb]
  have v6 : v^6=(1-u^2)^3 := calc
    _=(v^2)^3 := by ring
    _=_ := by rw [hb]
  have v7 : v^7=(1-u^2)^3*v := calc
    _=(v^2)^3*v := by ring
    _=_ := by rw [hb]
  have v8 : v^8=(1-u^2)^4 := calc
    _=(v^2)^4 := by ring
    _=_ := by rw [hb]
  have w3 : w^3=(1+l*a^2*u^2)^1*w := calc
    _=(w^2)^1*w := by ring
    _=_ := by rw [hf]
  have w4 : w^4=(1+l*a^2*u^2)^2 := calc
    _=(w^2)^2 := by ring
    _=_ := by rw [hf]
  have w5 : w^5=(1+l*a^2*u^2)^2*w := calc
    _=(w^2)^2*w := by ring
    _=_ := by rw [hf]
  have w6 : w^6=(1+l*a^2*u^2)^3 := calc
    _=(w^2)^3 := by ring
    _=_ := by rw [hf]
  have w7 : w^7=(1+l*a^2*u^2)^3*w := calc
    _=(w^2)^3*w := by ring
    _=_ := by rw [hf]
  have w8 : w^8=(1+l*a^2*u^2)^4 := calc
    _=(w^2)^4 := by ring
    _=_ := by rw [hf]
  dsimp only
  generalize hF : ((r^2+a^2)*w)^2-(a*v*k)^2 = F at hg ⊢
  generalize hS : r^2+a^2*u^2 = S at hs ⊢
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    field_simp [hk,hv,hw,hs,hg]
    subst F; subst S
    ring_nf
  all_goals
    simp only [hd,hb,hf,k3,k4,k5,k6,k7,k8,v3,v4,v5,v6,v7,v8,w3,w4,w5,w6,w7,w8]
    simp only [Radial.delta,Radial.slope]
    ring

theorem lapseGradient_eq {l M a r u : ℝ} (hl : 0≤l) (hu : u^2<1) (hd : 0<delta l M a r) :
    lapseGradient l M a r u=physicalL l M a r u := by
  have vx : 0<v u := Real.sqrt_pos.mpr (sub_pos.mpr hu)
  have wx : 0<w l a u := by unfold w; positivity
  have kk : 0<dr l M a r := Real.sqrt_pos.mpr hd
  have xx := kdsXi_pos (a:=a) (by positivity : 0≤3*l)
  have rr : 0<rho l M a r u := by unfold rho; positivity
  have dk := (dRad (l:=l) (M:=M) (a:=a) (r:=r)).sqrt hd.ne'
  have dv := (polar_b u).sqrt (sub_pos.mpr hu).ne'
  have dw : HasDerivAt (w l a) (l*a^2*(2*u)/(2*w l a u)) u :=
    ((((((hasDerivAt_id u).pow 2).const_mul (l*a^2)).const_add 1).sqrt
      (by positivity : 1+l*a^2*u^2 ≠ 0))).congr_deriv (by dsimp [w]; ring)
  have r' := (((dk.mul_const (v u*w l a u)).div_const (kdsXi (3*l) a))).log rr.ne'
  have u' := ((((dv.mul dw).const_mul (dr l M a r)).div_const (kdsXi (3*l) a))).log rr.ne'
  have vv : (v u)^2=1-u^2 := Real.sq_sqrt (sub_nonneg.mpr hu.le)
  have ww : (w l a u)^2=1+l*a^2*u^2 := Real.sq_sqrt (by positivity)
  apply Complex.ext
  all_goals dsimp only [physicalL]
  · change dr l M a r/2*deriv _ r=_
    rw [show deriv (fun t => Real.log (rho l M a t u)) r=_ from r'.deriv]
    change dr l M a r/2*((slope l M a r/(2*dr l M a r)*(v u*w l a u)/kdsXi (3*l) a)/
      rho l M a r u)=_
    unfold rho
    field_simp [kk.ne',vx.ne',wx.ne',xx.ne']; ring
  · change v u*w l a u/2*deriv _ u=_
    rw [show deriv (fun t => Real.log (rho l M a r t)) u=_ from u'.deriv]
    change v u*w l a u/2*((dr l M a r*((-2*u/(2*v u))*w l a u+
      v u*(l*a^2*(2*u)/(2*w l a u)))/kdsXi (3*l) a)/rho l M a r u)=_
    unfold rho
    generalize hxi : kdsXi (3*l) a = xi at xx ⊢
    field_simp [kk.ne',vx.ne',wx.ne',xx.ne']
    linear_combination -u*(ww-l*a^2*vv)

def physicalH (l M a r u : ℝ) : ℂ :=
  (⟨r*dr l M a r/sig a r u,a^2*u*(v u*w l a u)/sig a r u⟩:ℂ)-physicalL l M a r u

theorem chiralPair_eq {l M a r u : ℝ} (hl : 0≤l) (hM : 0≤M) (hr : 0<r)
    (hu : u^2<1) (hd : 0<delta l M a r) :
    chiralPair l M a r u =
      (conj (physicalH l M a r u+coulombConnection l M a r u),
        physicalH l M a r u-coulombConnection l M a r u) := by
  have ⟨g,minus,plus⟩ := factors hl hM hr hu hd
  have k : 0<dr l M a r := Real.sqrt_pos.mpr hd
  have v₀ : 0<v u := Real.sqrt_pos.mpr (sub_pos.mpr hu)
  have w₀ : 0<w l a u := by unfold w; positivity
  have s₀ : sig a r u≠0 := (kdsSigma_pos (a:=a) (p:=(r,u)) hr).ne'
  have g₀ : G l M a r u≠0 := (kdsMetricA_pos (a:=a) (by positivity : 0≤3*l) hM (p:=(r,u)) hr hu).ne'
  obtain ⟨sr,su⟩ := scaled_shape hl hM hr hu hd
  obtain ⟨yr,yu⟩ := twist_over_axial hl hM hr hu
  let PP:=P l a r u
  let EE:=E l M a r u
  let FF:=G l M a r u
  let c:=(PP^2+EE^2)/FF
  let s:=2*PP*EE/FF
  have hpin : FF=(PP-EE)*(PP+EE) := by dsimp only [PP,EE,FF]; rw [g]; ring
  have quot (p e f : ℝ) (hm : p-e ≠ 0) (hp : p+e ≠ 0) (h : f=(p-e)*(p+e)) :
      (p-e)/(p+e)=(p^2+e^2)/f-2*p*e/f ∧ (p+e)/(p-e)=(p^2+e^2)/f+2*p*e/f := by
    have nz : f ≠ 0 := h ▸ mul_ne_zero hm hp
    constructor <;> field_simp [nz,hm,hp] <;> rw [h] <;> ring
  have coef := quot PP EE FF minus.ne' plus.ne' hpin
  have ep : Real.exp (boost l M a r u)=c-s := by
    change Real.exp (Real.log ((PP-EE)/(PP+EE)))=_
    rw [Real.exp_log (div_pos minus plus)]
    exact coef.1
  have em : Real.exp (-(boost l M a r u))=c+s := by
    rw [Real.exp_neg]
    change (Real.exp (Real.log ((PP-EE)/(PP+EE))))⁻¹=_
    rw [Real.exp_log (div_pos minus plus),inv_div]
    exact coef.2
  have inv : (c-s)*(c+s)=1 := by
    rw [←ep,←em,←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have rel := four_relations l M a r u (dr l M a r) (v u) (w l a u) k.ne' v₀.ne' w₀.ne'
    (Real.sq_sqrt hd.le) (Real.sq_sqrt (sub_nonneg.mpr hu.le)) (Real.sq_sqrt (by positivity))
    s₀ (g ▸ g₀)
  let HR:=(physicalH l M a r u).re
  let HI:=a^2*u*(v u*w l a u)/sig a r u+u*(1+l*a^2*(2*u^2-1))/(2*(v u*w l a u))
  have hI : (physicalH l M a r u).im=HI := by dsimp only [physicalH,physicalL,HI,Complex.sub_im]; ring
  let BR:=a*r*(v u*w l a u)/sig a r u
  let BI:=a*u*dr l M a r/sig a r u
  rw [coulombConnection_eq hl hM hr hu hd]
  dsimp only [chiralPair]
  rw [sr,su,yr,yu,em,ep]
  dsimp only at rel
  rw [show ((r^2+a^2)*w l a u)^2-(a*v u*dr l M a r)^2=G l M a r u from g.symm] at rel
  change _=c*HR-s*BR ∧ _=s*HR-c*BR ∧ _=(-c)*HI+s*BI ∧ _=s*HI-c*BI at rel
  obtain ⟨r₁,r₂,r₃,r₄⟩ := rel
  apply Prod.ext
  · apply Complex.ext
    · change (c+s)*(_-_) = HR+BR
      simp only [radialF, angularF, Ypol, sig, kdsSigma] at r₁ r₂ ⊢
      rw [r₁,r₂]; linear_combination (HR+BR)*inv
    · change (c+s)*(_+_) = -((physicalH l M a r u).im+BI)
      simp only [radialF, angularF, Ypol, sig, kdsSigma] at r₃ r₄ ⊢
      rw [hI,r₃,r₄]; linear_combination -(HI+BI)*inv
  · apply Complex.ext
    · change (c-s)*(_+_) = HR-BR
      simp only [radialF, angularF, Ypol, sig, kdsSigma] at r₁ r₂ ⊢
      rw [r₁,r₂]; linear_combination (HR-BR)*inv
    · change (c-s)*(-_+_) = (physicalH l M a r u).im-BI
      simp only [radialF, angularF, Ypol, sig, kdsSigma] at r₃ r₄ ⊢
      rw [hI,r₃,r₄]; linear_combination (HI-BI)*inv

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Gauge
