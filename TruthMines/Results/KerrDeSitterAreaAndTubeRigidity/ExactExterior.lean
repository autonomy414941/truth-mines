module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ExteriorBounds
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ExteriorCoverage
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ReferenceJet
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.RodDistances
import Mathlib.Tactic

/-! # Exact Kerr–de Sitter exteriors are in the rectangular class

One genuine isothermal rectangle and one bound work for the whole open
exterior, both axes, and both horizons, for every subextremal parameter
tuple. All coefficients and the weight are those of the same metric. -/
@[expose] public section
noncomputable section
open Complex Set
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open Gauge Radial FourCurrent

theorem exact_exterior {l M a rm rp rc : ℝ} (hl : 0<l) (hm : 0≤rm) (mr : rm<rp)
    (pc : rp<rc) (ha : 0≤a) (m0 : delta l M a rm=0) (p0 : delta l M a rp=0)
    (c0 : delta l M a rc=0) :
    ∃ X Y N : ℝ, 0<X ∧ 0<Y ∧ 0≤N ∧ ∃ R U : ℝ→ℝ,
    let f:=referenceFields l M a R U
    (∀r, rp<r → r<rc → ∃x∈Ioo 0 X, R x=r) ∧
    (∀u, |u|<1 → ∃y∈Ioo 0 Y, U y=u) ∧
    (∀i, ContDiffOn ℝ 1 (flux f.left f.right i) (Ioo 0 X ×ˢ Ioo 0 Y)) ∧
    ∀z : ℂ, z.re∈Ioo 0 X → z.im∈Ioo 0 Y →
      let r:=R z.re;let u:=U z.im
      let t:=min (min z.re (X-z.re)) (min z.im (Y-z.im))
      rp<r ∧ r<rc ∧ |u|<1 ∧ HasDerivAt R (dr l M a r) z.re ∧ HasDerivAt U (-polRoot l a u) z.im ∧ 0<f.w z ∧ Jet f z ∧
      (f.A z,f.C z)=chiralPair l M a r u ∧
      f.w z=Real.sqrt (rho l M a r u) ∧ |f.w z|≤N ∧
      f.T z=0 ∧ f.U z=0 ∧ f.P z=0 ∧ f.Q z=0 ∧ t*‖f.A z‖≤N ∧ t*‖f.C z‖≤N := by
  obtain ⟨⟨C⟩,⟨F⟩⟩:=clocks (a:=a) hl hm mr pc
  let m:=Real.sqrt (l*(rp-rm)*(rp+rm+rp+rc))
  have rp0:=hm.trans_lt mr;have rc0:=rp0.trans pc
  have mpos : 0<m:=Real.sqrt_pos.mpr (mul_pos (mul_pos hl (sub_pos.mpr mr)) (by positivity))
  let X:=C.time Real.pi;let Y:=F.time Real.pi
  have xp : 0<X:=by simpa only [C.zero] using C.time.strictMono Real.pi_pos
  have yp : 0<Y:=by simpa only [F.zero] using F.time.strictMono Real.pi_pos
  let K:=(Real.pi/(2*m))/((rc-rp)/2*m)
  let Q:=Real.pi/2
  have kp : 0≤K:=by dsimp [K]; positivity
  have qp : 0≤Q:=by dsimp [Q]; positivity
  obtain ⟨asq,mass,vieta⟩:=vieta_of_three_horizons mr pc m0 p0 c0
  have m0' : 0≤M:=by nlinarith only [mass,mul_nonneg hl.le (mul_nonneg (mul_nonneg (add_nonneg rp0.le rc0.le)
    (add_nonneg hm rp0.le)) (add_nonneg hm rc0.le))]
  obtain ⟨N,N0,B⟩:=exterior_bounds l M a rp rc X K Q hl.le m0' xp.le kp qp
  let R:=fun x=>angleR rp rc (C.time.symm x)
  let U:=fun y=>Real.cos (F.time.symm y)
  refine ⟨X,Y,N,xp,yp,N0,R,U,fun _ lo hi=>radial_onto C lo hi,fun _ h=>polar_onto F h,?_,?_⟩
  · intro i; rw [reference_flux];exact contDiffOn_const
  intro z ix iy r u t
  have ix' : z.re∈Ioo (C.time 0) (C.time Real.pi):=by simpa only [C.zero] using ix
  have iy' : z.im∈Ioo (F.time 0) (F.time Real.pi):=by simpa only [F.zero] using iy
  obtain ⟨rl,rh,dR⟩:=radial_angle_ode hl hm mr pc m0 p0 c0 C ix'
  obtain ⟨u1,dU⟩:=polar_angle_ode F iy'
  change rp<r at rl; change r<rc at rh;change u^2<1 at u1
  have uAbs : |u|<1 := by rw [abs_lt]; constructor <;> nlinarith only [u1,sq_nonneg (u-1),sq_nonneg (u+1)]
  have hd : 0<delta l M a r:=by
    rw [rootFactor mr pc m0 p0 c0]
    exact mul_pos (mul_pos (mul_pos (mul_pos hl (sub_pos.mpr (mr.trans rl))) (sub_pos.mpr rl))
      (sub_pos.mpr rh)) (by linarith)
  have dU' : HasDerivAt U (-polRoot l a u) z.im := by rw [polRoot_eq u1];exact dU
  obtain ⟨wp,jet,ac⟩:=exact_jet R U hl.le m0' (rp0.trans rl) u1 hd dR dU'
  have c1:=metric_reference hl hm mr.le rp0 rl rh ha asq mass vieta uAbs
  dsimp only at c1
  have t0 : 0≤t:=by
    exact le_min (le_min ix.1.le (sub_nonneg.mpr ix.2.le))
      (le_min iy.1.le (sub_nonneg.mpr iy.2.le))
  have tr : t≤min z.re (X-z.re):=min_le_left _ _
  have tu : t≤min z.im (Y-z.im):=min_le_right _ _
  have tD : t≤X:=(tr.trans (min_le_left _ _)).trans ix.2.le
  let θ:=C.time.symm z.re;let ψ:=F.time.symm z.im
  have θ0 : 0<θ:=by simpa only [OrderIso.symm_apply_apply] using C.time.symm.strictMono ix'.1
  have θπ : θ<Real.pi:=by simpa only [OrderIso.symm_apply_apply] using C.time.symm.strictMono ix'.2
  have ψ0 : 0<ψ:=by simpa only [OrderIso.symm_apply_apply] using F.time.symm.strictMono iy'.1
  have ψπ : ψ<Real.pi:=by simpa only [OrderIso.symm_apply_apply] using F.time.symm.strictMono iy'.2
  have ts : t≤(Real.pi/(2*m))*Real.sin θ := by
    apply tr.trans; simpa only [C.zero,sub_zero] using rod_clock C mpos ix'
  have us : t≤Q*Real.sin ψ:=by
    apply tu.trans;simpa only [F.zero,sub_zero,mul_one,Q] using rod_clock F zero_lt_one iy'
  have mlo : m≤angleSpeed l rm rp rc θ:=by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_right rl.le _) hl.le)
      (by change rp+rm+rp+rc≤r+rm+rp+rc;linarith) (by positivity) (mul_nonneg hl.le (by linarith))
  have den : 0<(rc-rp)/2*m:=by positivity
  have keq : K*((rc-rp)/2*m)=Real.pi/(2*m):=div_mul_cancel₀ _ den.ne'
  have tk : t≤K*dr l M a r := by
    rw [show dr l M a r=(rc-rp)/2*Real.sin θ*angleSpeed l rm rp rc θ from radial_factor_eq hl hm mr pc m0 p0 c0 θ0 θπ]
    have f : 0≤K*((rc-rp)/2)*Real.sin θ:=mul_nonneg (mul_nonneg kp (by linarith)) (Real.sin_nonneg_of_nonneg_of_le_pi θ0.le θπ.le)
    nlinarith only [ts,mul_le_mul_of_nonneg_left mlo f,congrArg (fun b:ℝ=>b*Real.sin θ) keq]
  have tq : t≤Q*polRoot l a u := by
    rw [polRoot_eq u1,show v u*w l a u=Real.sin ψ*polarSpeed l a ψ from polar_factor_eq ψ0 ψπ]
    have h : 1≤polarSpeed l a ψ := Real.le_sqrt_of_sq_le (by
      nlinarith only [mul_nonneg (mul_nonneg hl.le (sq_nonneg a)) (sq_nonneg (Real.cos ψ))])
    nlinarith only [us,mul_le_mul_of_nonneg_left h (mul_nonneg qp (Real.sin_nonneg_of_nonneg_of_le_pi ψ0.le ψπ.le))]
  obtain ⟨wn,en⟩:=B r ⟨rl.le,rh.le⟩ u ⟨(abs_lt.mp uAbs).1.le,(abs_lt.mp uAbs).2.le⟩ t
    (rp0.trans rl) u1 hd t0 tD tk tq
  have posw : 0<(referenceFields l M a R U).w z:=wp
  refine ⟨rl,rh,uAbs,dR,dU',wp,jet,ac,?_,?_,rfl,rfl,rfl,rfl,?_,?_⟩
  · change Real.sqrt (dr l M a r*polRoot l a u/_)=_;rw [polRoot_eq u1];rfl
  · rwa [abs_of_pos posw]
  · have A:=congrArg Prod.fst (ac.trans c1.2.2.2.2.2.2)
    dsimp only [Prod.fst] at A
    rw [A]; nlinarith only [mul_le_mul_of_nonneg_left c1.2.2.1 t0,en]
  · have E:=congrArg Prod.snd (ac.trans c1.2.2.2.2.2.2)
    dsimp only [Prod.snd] at E
    rw [E]; nlinarith only [mul_le_mul_of_nonneg_left c1.2.2.2.1 t0,en]

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
