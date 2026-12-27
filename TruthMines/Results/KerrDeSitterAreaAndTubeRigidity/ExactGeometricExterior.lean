module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.EquatorialAnchor
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ExactExterior
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ExactMetricEquations
import Mathlib.Tactic

/-! # A genuine unshifted metric solution on the full open comparison rectangle -/
@[expose] public section
noncomputable section
open Complex Set Filter
open scoped Topology ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open FourCurrent Gauge Radial

private theorem point_defects {l M a R U z} (v : ModeValues l M a R U z) :
    let b:=metricFrame l M a R U
    b.T z=0 ∧ b.Udefect z=0 ∧ b.P z=0 ∧ b.Q z=0 := by
  intro b
  have p : b.T z=0:=by rw [OrbitFrame.T,v.frameP,v.plus];ring
  have m : b.Udefect z=0:=by rw [OrbitFrame.Udefect,v.frameM,v.minus];ring
  refine ⟨p,m,?_,?_⟩
  · rw [OrbitFrame.P,m];change _*(-b.E z+b.E z)-_=0;ring
  · rw [OrbitFrame.Q,p];change _*(-b.E z+b.E z)-_=0;ring

theorem exact_geometric_exterior {l M a rm rp rc:ℝ} (hl:0<l) (hm:0≤rm) (mr:rm<rp)
    (pc:rp<rc) (ha:0≤a) (h₀:delta l M a rm=0) (h₁:delta l M a rp=0) (h₂:delta l M a rc=0) :
    RealizedExterior l M a rp rc := by
  obtain ⟨X,Y,N,xp,yp,np,R,U,rr,uu,_,bounds⟩:=exact_exterior hl hm mr pc ha h₀ h₁ h₂
  let b:=metricFrame l M a R U
  have rp0:=hm.trans_lt mr;have rc0:=rp0.trans pc
  obtain ⟨_,mass,_⟩:=vieta_of_three_horizons mr pc h₀ h₁ h₂
  have mPos : 0<M:=by
    nlinarith only [mass,mul_pos hl (mul_pos (mul_pos (add_pos rp0 rc0)
      (add_pos_of_nonneg_of_pos hm rp0)) (add_pos_of_nonneg_of_pos hm rc0))]
  have mp:=mPos.le
  have chart (z:ℂ) (ix:z.re∈Ioo 0 X) (iy:z.im∈Ioo 0 Y) : ChartPoint l M a R U z:=by
    obtain ⟨lo,hi,u0,dR,dU,_⟩:=bounds z ix iy
    have hrad : 0<delta l M a (R z.re):=by
      rw [rootFactor mr pc h₀ h₁ h₂]
      exact mul_pos (mul_pos (mul_pos (mul_pos hl (sub_pos.mpr (mr.trans lo))) (sub_pos.mpr lo))
        (sub_pos.mpr hi)) (by linarith)
    have sq : (U z.im)^2<(1:ℝ)^2 := sq_lt_sq.mpr (by simpa only [abs_one] using u0)
    exact ⟨rp0.trans lo,by simpa only [one_pow] using sq,hrad,dR,dU⟩
  obtain ⟨s,hs,crit⟩:=equatorial_radius rp0 pc h₁ h₂
  obtain ⟨x,ix,rx⟩:=rr s hs.1 hs.2
  obtain ⟨y,iy,uy⟩:=uu 0 (by norm_num)
  refine ⟨X,Y,N,xp,yp,np,R,U,b,rr,uu,⟨x,ix,y,iy,uy,by rwa [rx]⟩,?_,?_⟩
  · intro i
    apply (contDiffOn_const (c:=(0:ℝ))).congr
    intro p hp
    let z:=equivRealProdCLM.symm p
    have E:=point_defects (mode_values (chart z hp.1 hp.2) hl.le mp)
    fin_cases i <;> simp [flux,Fields.left,Fields.right,OrbitFrame.fields,leftCurrent,rightCurrent,z,
      show b.T z=0 from E.1,show b.Udefect z=0 from E.2.1,show b.P z=0 from E.2.2.1,
      show b.Q z=0 from E.2.2.2]
  intro z ix iy r u t
  have p:=chart z ix iy;have v:=mode_values p hl.le mp;have d:=point_defects v
  have nR:∀ᶠ w in 𝓝 z,w.re∈Ioo 0 X:=Complex.continuous_re.continuousAt (isOpen_Ioo.mem_nhds ix)
  have nU:∀ᶠ w in 𝓝 z,w.im∈Ioo 0 Y:=Complex.continuous_im.continuousAt (isOpen_Ioo.mem_nhds iy)
  have e:=genuine_frame hl.le mp (nR.and nU |>.mono fun w h=>chart w h.1 h.2)
  have uv : b.U z*b.V z=rho l M a r u:=div_mul_cancel₀ _ e.2.1.ne'
  have sigv : Real.exp (2*b.a z)=sig a r u:=Complex.ofReal_injective v.conformal
  have energy : b.energy (3*l) z=physicalEnergy l M a r u:=by
    rw [OrbitFrame.energy,v.density,sigv,physicalEnergy];ring
  obtain ⟨lo,hi,u0,_,_,_,_,ac,wt,wn,_,_,_,_,atop,ctop⟩:=bounds z ix iy
  have f:=frame_values R U hl.le mp p.radius p.axis p.radial p.rLine p.uLine
  have zz : (r:ℂ)+I*((a:ℂ)*u)≠0:=by
    intro h;exact p.radius.ne' (by simpa [Complex.mul_re] using congrArg Complex.re h)
  have en : b.E z≠0:=div_ne_zero (by exact_mod_cast mPos.ne') (pow_ne_zero 3 zz)
  refine ⟨lo,hi,u0,p.rLine,p.uLine,e.1,e.2.1,e.2.2.1,e.2.2.2,rfl,uv,rfl,rfl,rfl,rfl,en,
    f.chiral,v.potential,v.density,energy,?_,d.1,d.2.1,d.2.2.1,d.2.2.2,?_,?_⟩
  · rw [OrbitFrame.weight,uv,←wt];exact wn
  · rw [v.chiralP];exact atop
  · rw [v.chiralM];exact ctop

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
