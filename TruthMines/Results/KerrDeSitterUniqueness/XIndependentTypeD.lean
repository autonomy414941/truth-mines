/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.DotsRicciToRouthianBridge
public import TruthMines.Results.KerrDeSitterUniqueness.EinsteinFrameDefectBridge
import TruthMines.Results.KerrDeSitterUniqueness.ReflectedCalculus
import Mathlib.Tactic

/-! # The longitudinally independent sector
For the actual reduced data, independence of the axial norm, polar
conformal factor and twist in the longitudinal direction forces the
mixed Einstein constraint to separate the lapse. In this sector the
zero boost satisfies the Coulomb equation. Both chiral frame defects
then vanish identically, so the already derived Bianchi system and
Weyl integral yield true Type D. This is the separated case of B1,
not an extra hypothesis in the final classification. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

def LongitudinalIndependent (S : Space) (P : ReducedConformalRouthianPackage S) : Prop :=
  ∀ p ∈ Exterior, dxConformal S.V p = 0 ∧ dxConformal S.a p = 0 ∧ dxConformal P.Y p = 0

private theorem mixed_eq_zero {f : OrbitPlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ p ∈ Exterior, dxConformal f p = 0) {p : OrbitPlane} (hp : p ∈ Exterior) :
    dxConformal (dyConformal f) p = 0 := by
  have H : dxConformal f =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using h q hq
  have h2 : ContDiffAt ℝ 2 f p := (hf.contDiffAt).of_le (by norm_num)
  have hd (u v : OrbitPlane) :
      directional u (directional v f) p = fderiv ℝ (fderiv ℝ f) p u v := by
    let L : (OrbitPlane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
      (h2.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
    exact directional_compL u L hfd
  have hc : dxConformal (dyConformal f) p = dyConformal (dxConformal f) p := by
    change directional (directions 0) (directional (directions 1) f) p =
      directional (directions 1) (directional (directions 0) f) p
    rw [hd,hd,(h2.isSymmSndFDerivAt (n:=2) (by norm_num)).eq]
  rw [hc]
  change directional (directions 1) (dxConformal f) p = 0
  rw [directional_congr _ H, directional_const]

theorem longitudinal_lapse_rate (S : Space) (P : ReducedConformalRouthianPackage S)
    (h : LongitudinalIndependent S P) :
    ∀ p ∈ Exterior, dyConformal S.U p = S.U p * dyConformal S.a p := by
  have ha := S.a_smooth
  have hU := U_smooth S
  have hV := V_smooth S
  rcases P.smooth_conformal with ⟨hm,hΛ,Ω,u,v,l,jx,jy,O,sub,u3,v3,a3,l3,jx1,jy1,Y3,
    up,vp,Uf,Vf,lf,dxY,dyY,xa,ya,xv,yu,hE_V,hE_U,hE_Y,hE_A,hRS,hRI,hCoul,strut⟩
  let F : OrbitPlane → ℝ := fun q => dyConformal S.U q-S.U q*dyConformal S.a q
  have Fa : ContDiff ℝ ∞ (dyConformal S.a) := orbD_smooth ha 1
  have Fu : ContDiff ℝ ∞ (dyConformal S.U) := orbD_smooth hU 1
  have Fs : ContDiff ℝ ∞ F := Fu.sub (hU.mul Fa)
  have fx : ∀ p ∈ Exterior, dxConformal F p = 0 := by
    intro p hp
    have Vxy := mixed_eq_zero hV (fun q hq => (h q hq).1) hp
    have axy := mixed_eq_zero ha (fun q hq => (h q hq).2.1) hp
    have v := hRI p hp
    unfold virasoroIm at v
    rw [Vxy,(h p hp).1,(h p hp).2.1,(h p hp).2.2] at v
    have v' := (mul_eq_zero.mp v).resolve_left (inv_ne_zero hm)
    have Vn : S.V p ≠ 0 := (V_pos S hp).ne'
    have e : dxConformal (dyConformal S.U) p - dxConformal S.U p * dyConformal S.a p = 0 := by
      have H : 2*S.V p*(dxConformal (dyConformal S.U) p-dxConformal S.U p*dyConformal S.a p)=0 := by
        linear_combination v'
      exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero (by norm_num) Vn)
    unfold F dxConformal
    rw [directional_sub_real _ (Fu.differentiable (by simp) p)
      ((hU.mul Fa).differentiable (by simp) p),
      directional_mul_real _ (hU.differentiable (by simp) p) (Fa.differentiable (by simp) p)]
    change dxConformal (dyConformal S.U) p -
      (dxConformal S.U p * dyConformal S.a p + S.U p * dxConformal (dyConformal S.a) p) = 0
    rw [axy,mul_zero,add_zero]
    exact e
  intro p hp
  have d (x : ℝ) (hx : x ∈ Ioo (0:ℝ) Real.pi) :
      HasDerivAt (fun t => F (t,p.2)) 0 x := by
    have H := sliceX_hasDeriv Fs x p.2
    change HasDerivAt (fun t => F (t,p.2)) (dxConformal F (x,p.2)) x at H
    rw [fx (x,p.2) ⟨hx,hp.2⟩] at H
    exact H
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fun x hx => (d x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (d x hx).deriv)
  have E : EqOn (fun t => F (t,p.2)) (fun _ => c) (Ioo (0:ℝ) Real.pi) := hc
  have E' : EqOn (fun t => F (t,p.2)) (fun _ => c) (Icc (0:ℝ) Real.pi) :=
    E.of_subset_closure (Fs.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo Real.pi_pos.ne])
  have H0 : S.U (0,p.2) = 0 := by simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U]
  have hzero : dyConformal S.U (0,p.2) = 0 := by
    have H := sliceY_hasDeriv hU 0 p.2
    have U0 : (fun y => S.U (0,y)) = fun _ => 0 := by
      funext y
      simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U]
    rw [U0] at H
    exact H.unique (hasDerivAt_const p.2 (0:ℝ))
  have F0 : F (0,p.2) = 0 := by simp [F,H0,hzero]
  have hc0 : c=0 := (E' (show (0:ℝ)∈Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)).symm.trans F0
  have H := hc p.1 hp.1
  change F (p.1,p.2)=c at H
  rw [hc0] at H
  exact sub_eq_zero.mp H

theorem longitudinal_zero_boost (S : Space) (P : ReducedConformalRouthianPackage S)
    (h : LongitudinalIndependent S P) :
    SmoothTwoHorizonConformalEinstein S.μ S.Λ S.U S.V S.a P.Y (fun _ => 0) := by
  rcases P.smooth_conformal with ⟨hm,hΛ,Ω,u,v,l,jx,jy,O,sub,u3,v3,a3,l3,jx1,jy1,Y3,
    up,vp,Uf,Vf,lf,dxY,dyY,xa,ya,xv,yu,hV,hU,hY,hA,hRS,hRI,hCoul,strut⟩
  refine ⟨hm,hΛ,Ω,u,v,(fun _=>0),jx,jy,O,sub,u3,v3,a3,contDiffOn_const,jx1,jy1,Y3,
    up,vp,Uf,Vf,(fun _ _=>by simp),dxY,dyY,xa,ya,xv,yu,hV,hU,hY,hA,hRS,hRI,?_,strut⟩
  intro p hp
  have x0:dxConformal (fun _=>0)=fun _=>0:=funext (fun _=>directional_const 0)
  have y0:dyConformal (fun _=>0)=fun _=>0:=funext (fun _=>directional_const 0)
  unfold coulombGaugeEq conformalLaplacian
  rw [x0,y0,x0,y0,(h p hp).1,(h p hp).2.2]
  ring

theorem longitudinal_frame_defects (S : Space) (P : ReducedConformalRouthianPackage S)
    (h : LongitudinalIndependent S P) (p : OrbitPlane) (hp : p∈Exterior) :
    coulombFrameDefectT1 S.μ S.U S.V S.a P.Y (fun _=>0) p=0 ∧
      coulombFrameDefectT2 S.μ S.U S.V S.a P.Y (fun _=>0) p=0 := by
  have hu : (S.U p:ℂ) ≠ 0 := by exact_mod_cast (U_pos S hp).ne'
  have hv : (S.V p:ℂ) ≠ 0 := by exact_mod_cast (V_pos S hp).ne'
  have u := longitudinal_lapse_rate S P h p hp
  have v := (h p hp).1
  have a := (h p hp).2.1
  have y := (h p hp).2.2
  constructor <;>
    simp only [coulombFrameDefectT1,coulombFrameDefectT2,coulombBoostDrift,
      coulombShearA,coulombShearC,wirtingerAreaGrad,wirtingerRatioGrad,wirtingerTwist,
      neg_zero,Real.exp_zero,Complex.ofReal_one,one_mul,dzConformal_const,
      dzConformal_ofReal,dbarConformal_ofReal,v,a,y,u,
      Complex.ofReal_zero,mul_zero,zero_sub,zero_add,Complex.ofReal_mul,
      map_add,map_sub,map_mul,map_div₀,map_neg,map_ofNat,map_inv₀,Complex.conj_ofReal,
      Complex.conj_I,map_one,map_zero,map_pow] <;>
    simp only [add_zero] <;>
    field_simp [hu,hv] <;> ring

theorem longitudinal_typeD (S : Space) (P : ReducedConformalRouthianPackage S)
    (h : LongitudinalIndependent S P) :
    ∃ Q : ReducedConformalRouthianPackage S, Q.J=P.J ∧ Q.Y=P.Y ∧
      Q.lam=(fun _=>0) ∧ SatisfiesPetrovTypeDOnExterior S Q.Y Q.lam := by
  have H := longitudinal_zero_boost S P h
  have hExists := (smoothTwoHorizon_gaussBonnet_weyl_integral_and_nonvanishing H).2.2
  rcases hExists with ⟨p,hp,_,hn⟩
  have E : ∃ p ∈ Exterior, wirtingerSelfDualWeyl S.μ S.Λ S.U S.V S.a P.Y p ≠ 0 :=
    ⟨p,hp,hn⟩
  let Q : ReducedConformalRouthianPackage S := {P with lam:=fun _=>0,smooth_conformal:=H}
  refine ⟨Q,rfl,rfl,rfl,?_⟩
  have O : IsOpen Exterior := isOpen_Ioo.prod isOpen_Ioo
  have U3 : ContDiffOn ℝ 3 S.U Exterior := ((U_smooth S).of_le (by simp)).contDiffOn
  have V3 : ContDiffOn ℝ 3 S.V Exterior := ((V_smooth S).of_le (by simp)).contDiffOn
  have a3 : ContDiffOn ℝ 3 S.a Exterior := (S.a_smooth.of_le (by simp)).contDiffOn
  rcases H with ⟨hm,hΛ,Ω,u,v,l,jx,jy,OΩ,sub,u3,v3,aa3,l3,jx1,jy1,Y3,
    up,vp,Uf,Vf,lf,dxY,dyY,xa,ya,xv,yu,hV,hU,hY,hA,hRS,hRI,hCoul,strut⟩
  have u0 : ∀q∈Exterior,S.U q≠0 := fun q hq => (U_pos S hq).ne'
  have v0 : ∀q∈Exterior,S.V q≠0 := fun q hq => (V_pos S hq).ne'
  have Sys := einstein_implies_full_frame_defect_and_bochner_system hm O U3 V3 a3 Y3
    (contDiffOn_const (c:=0)) u0 v0 hV hU hY hA hRS hRI hCoul
  rcases coulombFrameDefect_regularity_on_open S.μ S.Λ O U3 V3 a3 Y3
    (contDiffOn_const (c:=0)) u0 v0 with ⟨L2,_,_,_,_,A2,C2,E2,_,_,_,_,_,_⟩
  have TD := theorem7_zero_defects_imply_nonvanishing_weyl_and_typeD hm
    ((E2.of_le (by decide : (1:ℕ)≤2)).1) ((E2.of_le (by decide : (1:ℕ)≤2)).2)
    (A2.continuousOn) (C2.continuousOn) (L2.continuousOn)
    (fun p hp => (longitudinal_frame_defects S P h p hp).1)
    (fun p hp => (longitudinal_frame_defects S P h p hp).2)
    (fun _ _=>rfl) (fun _ _=>rfl)
    (fun p hp => (Sys p hp).2.2.1.1) (fun p hp => (Sys p hp).2.2.1.2)
    (fun p hp => (Sys p hp).1.1) (fun p hp => (Sys p hp).1.2) E
  intro p hp
  obtain ⟨mp,mm,en,np,nm,_⟩:=TD p hp
  exact ⟨(longitudinal_frame_defects S P h p hp).1,
      (longitudinal_frame_defects S P h p hp).2,mp,mm,en,np,nm⟩

end TruthMines.Results.KerrDeSitterUniqueness
