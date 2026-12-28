module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.TwistAxisFactor
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.HorizonGraphVariation
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.HorizonSharpSpinIndex
import Mathlib.Tactic

/-! # Native horizon angular momentum inequality

The singular lapse term cancels in the sum of the axial and conformal
Einstein equations. The resulting continuous equation extends to the
closed horizon. The genuine smooth twist factor and the elementary-flat
poles then identify the full distance variation with the scalar index. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
local notation "Plane" => (ℝ×ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))

theorem meridian_integral_positive {F:Fields}{v a:Plane→ℝ}(vs:Continuous v)(as:Continuous a)
    (V:∀p:Plane,F.axial p=Real.sin p.2*v p)(A:F.conformal=a)
    (vp:∀p∈Dπ,0<v p){x:ℝ}(hx:x∈Icc 0 Real.pi):
    0<∫y in (0:ℝ)..Real.pi,completionDensity F (x,y):=by
  have E(y:ℝ):completionDensity F (x,y)=Real.sin y*v (x,y)*Real.exp (a (x,y)):=by rw [completionDensity,V,A]
  have c:Continuous (fun y=>completionDensity F (x,y)):=by
    rw [funext E]
    exact (Real.continuous_sin.mul (vs.comp (continuous_const.prodMk continuous_id))).mul
      (Real.continuous_exp.comp (as.comp (continuous_const.prodMk continuous_id)))
  apply intervalIntegral.integral_pos Real.pi_pos c.continuousOn
  · intro y hy;rw [E]
    exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le hy.2) (vp _ ⟨hx,⟨hy.1.le,hy.2⟩⟩).le) (Real.exp_nonneg _)
  · refine ⟨Real.pi/2,⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩,?_⟩
    rw [E,Real.sin_pi_div_two,one_mul]
    exact mul_pos (vp _ ⟨hx,⟨(half_pos Real.pi_pos).le,(half_lt_self Real.pi_pos).le⟩⟩) (Real.exp_pos _)

private theorem pSmooth {f:Plane→ℝ}(fs:ContDiff ℝ ∞ f)(i:OrbitSlot):
    ContDiff ℝ ∞ (orbitD i f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  exact directional_contDiffAt (n:=∞) (planarBasis i)
    (by simpa only [show (∞:ℕ∞ω)+1=∞ by simp] using fs.contDiffAt)

private theorem sliceX {f:Plane→ℝ}(fs:ContDiff ℝ ∞ f)(x y:ℝ):
    HasDerivAt (fun t=>f (t,y)) (orbitD 0 f (x,y)) x := by
  have H:HasDerivAt (fun t:ℝ=>(t,y)) (1,0) x:=(hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (fs.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt x H

private theorem sliceY {f:Plane→ℝ}(fs:ContDiff ℝ ∞ f)(x y:ℝ):
    HasDerivAt (fun t=>f (x,t)) (orbitD 1 f (x,y)) y := by
  have H:HasDerivAt (fun t:ℝ=>(x,t)) (0,1) y:=(hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact (fs.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt y H

private theorem sliceYY {f:Plane→ℝ}(fs:ContDiff ℝ ∞ f)(x y:ℝ):
    deriv (deriv (fun t=>f (x,t))) y=orbitD 1 (orbitD 1 f) (x,y) := by
  rw [show deriv (fun t=>f (x,t))=(fun t=>orbitD 1 f (x,t)) from funext fun t=>(sliceY fs x t).deriv]
  exact (sliceY (pSmooth fs 1) x y).deriv

private theorem densityXX {V a : Plane→ℝ}(vs:ContDiff ℝ ∞ V)(as:ContDiff ℝ ∞ a)
    (x y:ℝ)(Vx:orbitD 0 V (x,y)=0)(ax:orbitD 0 a (x,y)=0):
    orbitD 0 (orbitD 0 (fun p=>V p*Real.exp (a p))) (x,y)=
      Real.exp (a (x,y))*(orbitD 0 (orbitD 0 V) (x,y)+V (x,y)*orbitD 0 (orbitD 0 a) (x,y)) := by
  let w:=fun p:Plane=>V p*Real.exp (a p)
  have ws:ContDiff ℝ ∞ w:=vs.mul as.exp
  have dr(t:ℝ):orbitD 0 w (t,y)=orbitD 0 V (t,y)*Real.exp (a (t,y))+
      V (t,y)*(Real.exp (a (t,y))*orbitD 0 a (t,y)):=by
    exact (sliceX ws t y).unique ((sliceX vs t y).mul (sliceX as t y).exp)
  have hd:=(((sliceX (pSmooth vs 0) x y).mul (sliceX as x y).exp).add
    ((sliceX vs x y).mul ((sliceX as x y).exp.mul (sliceX (pSmooth as 0) x y))))
  have de:=hd.deriv
  change deriv (fun t=>orbitD 0 V (t,y)*Real.exp (a (t,y))+
      V (t,y)*(Real.exp (a (t,y))*orbitD 0 a (t,y))) x=_ at de
  rw [←funext dr,(sliceX (pSmooth ws 0) x y).deriv] at de
  change orbitD 0 (orbitD 0 w) (x,y)=_
  rw [de]
  simp only [Pi.mul_apply,Vx,ax]
  ring

private theorem closed_combined_equation {F:Fields}{μ Λ:ℝ}
    (S:F.Solves μ Λ Ωπ)(vS:ContDiff ℝ ∞ F.axial)(aS:ContDiff ℝ ∞ F.conformal)
    (yS:ContDiff ℝ ∞ F.twist):
    ∀p∈Dπ,
      F.axial p^3*(conformalLaplacian μ F.axial p+
        F.axial p*conformalLaplacian μ F.conformal p+
        Λ*Real.exp (2*F.conformal p)*F.axial p)+conformalDot μ F.twist F.twist p/4=0 := by
  let E:=fun p:Plane=>F.axial p^3*(conformalLaplacian μ F.axial p+
        F.axial p*conformalLaplacian μ F.conformal p+
        Λ*Real.exp (2*F.conformal p)*F.axial p)+conformalDot μ F.twist F.twist p/4
  have H:EqOn E (fun _=>0) Ωπ:=by
    intro p hp
    obtain ⟨u,v⟩:=S.positive p hp
    have A:=S.equationA p hp
    have V:=S.equationV p hp
    unfold conformalEqA at A
    unfold conformalEqV at V
    change E p=0
    have L : E p=F.axial p^3*(conformalLaplacian μ F.axial p+
          conformalDot μ F.lapse F.axial p/F.lapse p+
          conformalDot μ F.twist F.twist p/(2*F.axial p^3)+
          Λ*Real.exp (2*F.conformal p)*F.axial p)+F.axial p^4*
          (conformalLaplacian μ F.conformal p-
          conformalDot μ F.lapse F.axial p/(F.lapse p*F.axial p)-
          conformalDot μ F.twist F.twist p/(4*F.axial p^4)):=by
      dsimp [E]
      field_simp [u.ne',v.ne'];ring
    rw [L,V,A];ring
  have cL {f:Plane→ℝ}(fs:ContDiff ℝ ∞ f):Continuous (conformalLaplacian μ f):=
    continuous_const.mul (pSmooth (pSmooth fs 0) 0).continuous |>.add (pSmooth (pSmooth fs 1) 1).continuous
  have cY:Continuous (fun p=>conformalDot μ F.twist F.twist p):=
    (continuous_const.mul ((pSmooth yS 0).continuous.mul (pSmooth yS 0).continuous)).add
      ((pSmooth yS 1).continuous.mul (pSmooth yS 1).continuous)
  have cE:Continuous E:=
    ((vS.continuous.pow 3).mul (((cL vS).add (vS.continuous.mul (cL aS))).add
      ((continuous_const.mul ((contDiff_const (c:=(2:ℝ))).mul aS).exp.continuous).mul vS.continuous))).add (cY.div_const 4)
  have cl:closure Ωπ=Dπ:=by
    change closure (Ioo (0:ℝ) Real.pi×ˢIoo 0 Real.pi)=Icc 0 Real.pi×ˢIcc 0 Real.pi
    simp only [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  exact H.of_subset_closure cE.continuousOn continuous_const.continuousOn
    (by rw [←cl];exact subset_closure) (by rw [cl])

theorem native_horizon_sharp_spin {F:Fields}{μ Λ J b:ℝ}
    {shift u v a:Plane→ℝ}(hm:0<μ)(hΛ:0<Λ)
    (S:F.Solves μ Λ Ωπ)(shiftEq:F.IsShift μ shift Ωπ)
    (us:ContDiff ℝ ∞ u)(vs:ContDiff ℝ ∞ v)(as:ContDiff ℝ ∞ a)
    (ys:ContDiff ℝ ∞ F.twist)(ss:ContDiff ℝ ∞ shift)
    (U:∀q:Plane,F.lapse q=Real.sin q.1*u q)(V:∀q:Plane,F.axial q=Real.sin q.2*v q)(A:F.conformal=a)
    (uvp:∀q∈Dπ,0<u q∧0<v q)
    (ur:∀x y,u (-x,y)=u (x,y)∧u (2*Real.pi-x,y)=u (x,y)∧u (x,-y)=u (x,y)∧u (x,2*Real.pi-y)=u (x,y))
    (vr:∀x y,v (-x,y)=v (x,y)∧v (2*Real.pi-x,y)=v (x,y)∧v (x,-y)=v (x,y)∧v (x,2*Real.pi-y)=v (x,y))
    (ar:∀x y,a (-x,y)=a (x,y)∧a (2*Real.pi-x,y)=a (x,y)∧a (x,-y)=a (x,y)∧a (x,2*Real.pi-y)=a (x,y))
    (yr:∀x y,F.twist (-x,y)=F.twist (x,y)∧F.twist (2*Real.pi-x,y)=F.twist (x,y))
    (sr:∀x y,shift (-x,y)=shift (x,y)∧shift (2*Real.pi-x,y)=shift (x,y))
    (strut0:∀x∈Ioo 0 Real.pi,v (x,0)=Real.exp (a (x,0)))
    (strutπ:∀x∈Ioo 0 Real.pi,v (x,Real.pi)=Real.exp (a (x,Real.pi)))
    (Yaxis:∀x∈Icc 0 Real.pi,F.twist (x,0)= -4*J∧F.twist (x,Real.pi)=4*J)
    (hb:b=0∨b=Real.pi)
    (minim:(∫y in (0:ℝ)..Real.pi,completionDensity F (b,y))≤
       finiteAreaDistance μ F Dπ (0,0) (0,Real.pi)):
    let Ah:=(∫y in (0:ℝ)..Real.pi,completionDensity F (b,y))/2
    Λ*Ah≤1 ∧ 4*J^2≤Ah^2*(1-Λ*Ah)*(1-Λ*Ah/3) := by
  let W:=completionDensity F
  let Ah:=(∫y in (0:ℝ)..Real.pi,W (b,y))/2
  have bi:b∈Icc (0:ℝ) Real.pi:=by
    rcases hb with rfl|rfl
    · exact ⟨le_rfl,Real.pi_pos.le⟩
    · exact ⟨Real.pi_pos.le,le_rfl⟩
  have bz:Real.sin b=0:=by rcases hb with rfl|rfl <;> simp
  have Ah0:0<Ah:=half_pos (meridian_integral_positive vs.continuous as.continuous V A
    (fun p hp=>(uvp p hp).2) bi)
  have Vs:ContDiff ℝ ∞ F.axial:=by rw [funext V];exact (Real.contDiff_sin.comp contDiff_snd).mul vs
  have As:ContDiff ℝ ∞ F.conformal:=A.symm ▸ as
  have Ws:ContDiff ℝ ∞ W:=Vs.mul As.exp
  have nonneg(p:Plane)(hp:p∈Dπ):0≤F.axial p:=by
    rw [V];exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2) (uvp p hp).2.le
  have Vr0(x y:ℝ):F.axial (-x,y)=F.axial (x,y):=by rw [V,V,(vr x y).1]
  have Vrπ(x y:ℝ):F.axial (2*Real.pi-x,y)=F.axial (x,y):=by rw [V,V,(vr x y).2.1]
  have Xv(y:ℝ):orbitD 0 F.axial (b,y)=0:=reflected_sine_derivative_vanish Vs Vr0 Vrπ bz
  have Xa(y:ℝ):orbitD 0 F.conformal (b,y)=0:=
    reflected_sine_derivative_vanish As (fun x y=>by rw [A,(ar x y).1])
      (fun x y=>by rw [A,(ar x y).2.1]) bz
  have Xy(y:ℝ):orbitD 0 F.twist (b,y)=0:=
    reflected_sine_derivative_vanish ys (fun x y=>(yr x y).1) (fun x y=>(yr x y).2) bz
  have up:=reflected_profile_positive (fun p hp=>(uvp p hp).1)
    (fun x y=>(ur x y).1) (fun x y=>(ur x y).2.1) (fun x y=>(ur x y).2.2.1) (fun x y=>(ur x y).2.2.2)
  have vp:=reflected_profile_positive (fun p hp=>(uvp p hp).2)
    (fun x y=>(vr x y).1) (fun x y=>(vr x y).2.1) (fun x y=>(vr x y).2.2.1) (fun x y=>(vr x y).2.2.2)
  obtain ⟨K,Ks,KId⟩:=native_twist_derivative_factor hm.ne' us vs ys ss U V up vp
    (fun x y=>(sr x y).1) (fun x y=>(sr x y).2) shiftEq
  let Vh:=fun y=>F.axial (b,y)
  let ah:=fun y=>F.conformal (b,y)
  let Yh:=fun y=>F.twist (b,y)
  let H:=fun y=>K (b,y)/v (b,y)^3
  have Vhs:ContDiff ℝ ∞ Vh:=Vs.comp (contDiff_const.prodMk contDiff_id)
  have ahs:ContDiff ℝ ∞ ah:=As.comp (contDiff_const.prodMk contDiff_id)
  have Yhs:ContDiff ℝ ∞ Yh:=ys.comp (contDiff_const.prodMk contDiff_id)
  have Hs:ContDiff ℝ ∞ H:=(Ks.comp (contDiff_const.prodMk contDiff_id)).div
    ((vs.comp (contDiff_const.prodMk contDiff_id)).pow 3) (fun y=>pow_ne_zero _ (vp (b,y)).ne')
  have TY(y:ℝ)(hy:y∈Icc (0:ℝ) Real.pi):deriv Yh y=Vh y^3*H y:=by
    rw [(sliceY ys b y).deriv,KId (b,y) ⟨bi,hy⟩]
    dsimp only [Vh,H];rw [V,mul_pow]
    field_simp [(vp (b,y)).ne']
  have R:EqOn (fun y=>orbitD 0 (orbitD 0 F.axial) (b,y)+Vh y*orbitD 0 (orbitD 0 F.conformal) (b,y))
      (fun y=> -μ^2*(deriv (deriv Vh) y+Vh y*deriv (deriv ah) y+Vh y^3*H y^2/4+
        Λ*Real.exp (2*ah y)*Vh y)) (Ioo 0 Real.pi):=by
    intro y hy
    have v0:0<Vh y:=by dsimp [Vh];rw [V];exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vp _)
    have D:=closed_combined_equation S Vs As ys (b,y) ⟨bi,Ioo_subset_Icc_self hy⟩
    unfold conformalLaplacian conformalDot at D
    change Vh y^3*(μ⁻¹^2*orbitD 0 (orbitD 0 F.axial) (b,y)+orbitD 1 (orbitD 1 F.axial) (b,y)+
      Vh y*(μ⁻¹^2*orbitD 0 (orbitD 0 F.conformal) (b,y)+orbitD 1 (orbitD 1 F.conformal) (b,y))+
      Λ*Real.exp (2*ah y)*Vh y)+(μ⁻¹^2*(orbitD 0 F.twist (b,y)*orbitD 0 F.twist (b,y))+
      orbitD 1 F.twist (b,y)*orbitD 1 F.twist (b,y))/4=0 at D
    rw [Xy,mul_zero,mul_zero,zero_add,←(sliceY ys b y).deriv,TY y (Ioo_subset_Icc_self hy),
      ←sliceYY Vs b y,←sliceYY As b y] at D
    have L:μ⁻¹^2*(orbitD 0 (orbitD 0 F.axial) (b,y)+Vh y*orbitD 0 (orbitD 0 F.conformal) (b,y))+
        deriv (deriv Vh) y+Vh y*deriv (deriv ah) y+Vh y^3*H y^2/4+Λ*Real.exp (2*ah y)*Vh y=0:=by
      have E:= (mul_eq_zero.mp (show Vh y^3*(μ⁻¹^2*(orbitD 0 (orbitD 0 F.axial) (b,y)+
        Vh y*orbitD 0 (orbitD 0 F.conformal) (b,y))+deriv (deriv Vh) y+
          Vh y*deriv (deriv ah) y+Vh y^3*H y^2/4+Λ*Real.exp (2*ah y)*Vh y)=0 by
          convert D using 1; ring)).resolve_left (pow_ne_zero _ v0.ne')
      exact E
    have P:=congrArg (fun r:ℝ=>μ^2*r) L
    change _ = _
    field_simp [hm.ne'] at P
    nlinarith only [P]
  have c1:Continuous (fun y=>orbitD 0 (orbitD 0 F.axial) (b,y)+Vh y*orbitD 0 (orbitD 0 F.conformal) (b,y)):=
    ((pSmooth (pSmooth Vs 0) 0).continuous.comp (continuous_const.prodMk continuous_id)).add
      (Vhs.continuous.mul ((pSmooth (pSmooth As 0) 0).continuous.comp (continuous_const.prodMk continuous_id)))
  have c2:Continuous (fun y=> -μ^2*(deriv (deriv Vh) y+Vh y*deriv (deriv ah) y+Vh y^3*H y^2/4+
        Λ*Real.exp (2*ah y)*Vh y)):=by
    have vd:ContDiff ℝ ∞ (deriv Vh):=(contDiff_infty_iff_deriv.mp Vhs).2
    have ad:ContDiff ℝ ∞ (deriv ah):=(contDiff_infty_iff_deriv.mp ahs).2
    exact continuous_const.mul (((((contDiff_infty_iff_deriv.mp vd).2.continuous.add
      (Vhs.continuous.mul (contDiff_infty_iff_deriv.mp ad).2.continuous)).add
      (((Vhs.continuous.pow 3).mul (Hs.continuous.pow 2)).div_const 4)).add
      ((continuous_const.mul ((contDiff_const (c:=(2:ℝ))).mul ahs).exp.continuous).mul Vhs.continuous)))
  have Rc:EqOn (fun y=>orbitD 0 (orbitD 0 F.axial) (b,y)+Vh y*orbitD 0 (orbitD 0 F.conformal) (b,y))
      (fun y=> -μ^2*(deriv (deriv Vh) y+Vh y*deriv (deriv ah) y+Vh y^3*H y^2/4+
        Λ*Real.exp (2*ah y)*Vh y)) (Icc 0 Real.pi) := by
    refine R.of_subset_closure c1.continuousOn c2.continuousOn ?_ ?_
    · exact Ioo_subset_Icc_self
    · rw [closure_Ioo Real.pi_pos.ne]
  have Wxx(y:ℝ)(hy:y∈Icc (0:ℝ) Real.pi):
      orbitD 0 (orbitD 0 W) (b,y)= -μ^2*Real.exp (ah y)*
        (deriv (deriv Vh) y+Vh y*deriv (deriv ah) y+Vh y^3*H y^2/4+
        Λ*Real.exp (2*ah y)*Vh y):=by
    change orbitD 0 (orbitD 0 (fun p=>F.axial p*Real.exp (F.conformal p))) (b,y)=_
    rw [densityXX Vs As b y (Xv y) (Xa y)]
    change Real.exp (ah y)*(orbitD 0 (orbitD 0 F.axial) (b,y)+Vh y*orbitD 0 (orbitD 0 F.conformal) (b,y))=_
    have E:=Rc hy
    dsimp only at E
    rw [E]
    ring
  have edge0(p:Plane)(_ :p∈Dπ)(hp:p.2=0):F.axial p=0:=by rw [V,hp,Real.sin_zero,zero_mul]
  have edgeπ(p:Plane)(_ :p∈Dπ)(hp:p.2=Real.pi):F.axial p=0:=by rw [V,hp,Real.sin_pi,zero_mul]
  have refl(x y:ℝ):W (2*b-x,y)=W (x,y):=by
    rcases hb with rfl|rfl
    · simp only [mul_zero,zero_sub,W,completionDensity,Vr0,A,(ar x y).1]
    · simp only [W,completionDensity,Vrπ,A,(ar x y).2.1]
  have strut(c:ℝ)(h:∀x∈Ioo 0 Real.pi,v (x,c)=Real.exp (a (x,c))):
      v (b,c)=Real.exp (a (b,c)):=by
    have E:EqOn (fun x=>v (x,c)) (fun x=>Real.exp (a (x,c))) (Ioo 0 Real.pi):=h
    have cs:=vs.continuous.comp (continuous_id.prodMk (continuous_const (y:=c)))
    have ds:=as.exp.continuous.comp (continuous_id.prodMk (continuous_const (y:=c)))
    exact E.of_subset_closure cs.continuousOn ds.continuousOn Ioo_subset_Icc_self
      (show Icc 0 Real.pi⊆closure (Ioo (0:ℝ) Real.pi) by rw [closure_Ioo Real.pi_pos.ne]) bi
  have vder(y:ℝ):deriv Vh y=Real.cos y*v (b,y)+Real.sin y*deriv (fun t=>v (b,t)) y:=by
    have E:Vh=(fun t=>Real.sin t*v (b,t)):=funext fun t=>V (b,t)
    rw [E]
    exact ((Real.hasDerivAt_sin y).mul (((vs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y).hasDerivAt)).deriv
  have g0:Real.exp (-ah 0)*deriv Vh 0=1:=by
    rw [vder,Real.cos_zero,Real.sin_zero,zero_mul,add_zero,one_mul,strut 0 strut0]
    dsimp only [ah];rw [A,←Real.exp_add];simp
  have gπ:Real.exp (-ah Real.pi)*deriv Vh Real.pi= -1:=by
    rw [vder,Real.cos_pi,Real.sin_pi,zero_mul,add_zero,neg_one_mul,strut Real.pi strutπ]
    dsimp only [ah];rw [A,mul_neg,←Real.exp_add];simp
  have area:(∫y in (0:ℝ)..Real.pi,Vh y*Real.exp (ah y))=2*Ah:=by dsimp only [Ah,W,Vh,ah,completionDensity];ring
  refine horizon_index_sharp_spin hΛ Ah0 Vhs ahs Hs Yhs
    (fun y hy=>nonneg _ ⟨bi,hy⟩) (edge0 _ ⟨bi,⟨le_rfl,Real.pi_pos.le⟩⟩ rfl)
    (edgeπ _ ⟨bi,⟨Real.pi_pos.le,le_rfl⟩⟩ rfl) g0 gπ (Yaxis _ bi).1 (Yaxis _ bi).2 TY area ?_
  intro f fs fp
  let ξ:=fun y=>f y/(μ*Real.exp (ah y))
  have ξs:ContDiff ℝ ∞ ξ:=fs.div (contDiff_const.mul ahs.exp) (fun y=>mul_ne_zero hm.ne' (Real.exp_pos _).ne')
  have ξp(y:ℝ):0≤ξ y:=div_nonneg (fp y).le (mul_nonneg hm.le (Real.exp_nonneg _))
  have P:=horizon_graph_second_minimum hb Ws
    (fun p hp=>mul_nonneg (nonneg p hp) (Real.exp_nonneg _)) edge0 edgeπ refl minim ξs ξp
  have Id(y:ℝ)(hy:y∈uIcc (0:ℝ) Real.pi):
      orbitD 0 (orbitD 0 W) (b,y)*ξ y^2+μ^2*W (b,y)*(deriv ξ y)^2=horizonIndex Vh ah H Λ f y:=by
    rw [uIcc_of_le Real.pi_pos.le] at hy
    have A0:HasDerivAt ah (deriv ah y) y:=(ahs.differentiable (by simp) y).hasDerivAt
    have F0:HasDerivAt f (deriv f y) y:=(fs.differentiable (by simp) y).hasDerivAt
    have Dξ:deriv ξ y=(deriv f y-deriv ah y*f y)/(μ*Real.exp (ah y)):=by
      have D:HasDerivAt ξ _ y:=F0.div (A0.exp.const_mul μ) (mul_ne_zero hm.ne' (Real.exp_pos _).ne')
      rw [D.deriv]
      field_simp [hm.ne',(Real.exp_pos (ah y)).ne']
    rw [Dξ,Wxx y hy,horizonIndex,Real.exp_neg]
    dsimp only [ξ]
    change _*(f y/(μ*Real.exp (ah y)))^2+μ^2*(Vh y*Real.exp (ah y))*_=_
    field_simp [hm.ne',(Real.exp_pos (ah y)).ne'];ring
  rwa [intervalIntegral.integral_congr Id] at P

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
