/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanGreenDivergence
import Mathlib.Tactic

/-! # Two-sided weighted-distance maximum for an axial product equation

The two signed inequalities use a bounded nonnegative correction only
on the positive side. The Green source mass, small inverse-gradient
mass, and ordinary L1 value mass are explicit, quantitative hypotheses.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal RealInnerProductSpace Laplacian
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

def axialMaxSmallness (p:ℕ)(a:ℝ):ℝ:=
  euclideanSurfaceMass (p+2)*a/(2*(2:ℝ)^(p+2))

private theorem axial_weighted_center {p:ℕ}(hp:0<p){a b β M R r:ℝ}
    (ha:0<a)(hb:0≤b)(hβ:0≤β)(_hM:0≤M)(_hr:0<r)
    (c z:Euclidean (p+2))
    (q v vp g:Euclidean (p+2)→ℝ)(U:Euclidean (p+2)→Euclidean (p+2))
    (hq:ContDiff ℝ ∞ q)(hv:ContDiff ℝ ∞ v)(hvp:ContDiff ℝ ∞ vp)
    (hU:ContDiff ℝ ∞ U)(hg:Continuous g)
    (hqB:∀x∈closedBall c R,a≤q x∧q x≤b)
    (hcor:∀x∈closedBall c R,v x≤vp x∧vp x≤v x+β)
    (hsub:ball z r⊆ball c R)
    (hz:z∈closedBall c R)
    (hbound:∀x∈ball z r,|v x|≤(2:ℝ)^(p+2)*|v z|)
    (hup:∀x∈ball c R,coordDiv (fun y=>vp y • U y) x-g x≤Δ (fun y=>q y*vp y) x)
    (hlo:∀x∈ball c R,coordDiv (fun y=> (-v y) • U y) x-g x≤Δ (fun y=> -(q y*v y)) x)
    (hG:∀s∈Ioo (0:ℝ) r,(∫ x in ball z s,g x*euclideanBallGreen p s (x-z))≤M)
    (hK:∀s∈Ioo (0:ℝ) r,(∫ x in ball z s,(‖x-z‖^(p+1))⁻¹*‖U x‖)≤axialMaxSmallness p a):
    ∀s∈Ioo (0:ℝ) r,
      euclideanSurfaceMass (p+2)*a/2*|v z|-
        (b*β*euclideanSurfaceMass (p+2)+M+β*axialMaxSmallness p a)≤
      b*sphereIntegral (fun x=>|v (x+z)|) s:=by
  let B:ℝ:=2^(p+2)
  let S:=euclideanSurfaceMass (p+2)
  let η:=axialMaxSmallness p a
  have hS:0<S:=euclideanSurfaceMass_pos (by omega)
  have hη:0≤η:=by dsimp[η,axialMaxSmallness];positivity
  let w:=if 0≤v z then (fun x=>q x*vp x) else (fun x=> -(q x*v x))
  let F:=if 0≤v z then (fun x=>vp x • U x) else (fun x=> (-v x) • U x)
  have hw:ContDiff ℝ ∞ w:=by
    by_cases h:0≤v z <;> simp only [w,h,ite_true,ite_false]
    · exact hq.mul hvp
    · exact (hq.mul hv).neg
  have hF:ContDiff ℝ ∞ F:=by
    by_cases h:0≤v z <;> simp only [F,h,ite_true,ite_false]
    · exact hvp.smul hU
    · exact hv.neg.smul hU
  have hP(x:Euclidean (p+2))(hx:x∈ball c R):coordDiv F x-g x≤Δ w x:=by
    by_cases h:0≤v z
    · simpa [w,F,h] using hup x hx
    · simpa [w,F,h] using hlo x hx
  have hwz:a*|v z|≤w z:=by
    by_cases h:0≤v z
    · simp only [w,ite_eq_left h,abs_of_nonneg h]
      exact (mul_le_mul_of_nonneg_right (hqB z hz).1 h).trans
        (mul_le_mul_of_nonneg_left (hcor z hz).1 (ha.le.trans (hqB z hz).1))
    · simp only [w,ite_eq_right h,abs_of_neg (lt_of_not_ge h),←mul_neg]
      exact mul_le_mul_of_nonneg_right (hqB z hz).1 (by linarith)
  have hvpabs(x:Euclidean (p+2))(hx:x∈closedBall c R):|vp x|≤|v x|+β:=by
    rw [abs_le]
    have H:=hcor x hx
    constructor <;> linarith [neg_abs_le (v x),le_abs_self (v x)]
  have hwabs(x:Euclidean (p+2))(hx:x∈closedBall c R):|w x|≤b*(|v x|+β):=by
    have hqx:0≤q x:=ha.le.trans (hqB x hx).1
    by_cases h:0≤v z
    · simp only [w,ite_eq_left h,abs_mul,abs_of_nonneg hqx]
      exact mul_le_mul (hqB x hx).2 (hvpabs x hx) (abs_nonneg _) hb
    · simp only [w,ite_eq_right h,abs_neg,abs_mul,abs_of_nonneg hqx]
      exact mul_le_mul (hqB x hx).2 (le_add_of_nonneg_right hβ) (abs_nonneg _) hb
  have hFabs(x:Euclidean (p+2))(hx:x∈ball z r):‖F x‖≤(B*|v z|+β)*‖U x‖:=by
    by_cases h:0≤v z
    · simp only [F,ite_eq_left h,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hvpabs x (ball_subset_closedBall (hsub hx))).trans
        (add_le_add (hbound x hx) le_rfl)) (norm_nonneg _)
    · simp only [F,ite_eq_right h,norm_smul,Real.norm_eq_abs,abs_neg]
      exact mul_le_mul_of_nonneg_right ((hbound x hx).trans (le_add_of_nonneg_right hβ)) (norm_nonneg _)
  intro s hs
  have hsubS:ball z s⊆ball z r:=ball_subset_ball hs.2.le
  have hsB(w:UnitSphere (p+2)):s•(w:Euclidean (p+2))+z∈ball z r:=by
    have hnorm:‖(w:Euclidean (p+2))‖=1:=by simp
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hs.1,hnorm,mul_one]
    exact hs.2
  have Hgreen:=euclidean_green_upper_of_divergence hp hs.1 z w g F hw hF hg
    (fun x hx=>hP x (hsub (hsubS hx)))
  let aS:=fun t:UnitSphere (p+2)=>s•(t:Euclidean (p+2))+z
  have haS:Continuous aS:=by unfold aS;fun_prop
  have hwa:Continuous (fun t=>|w (aS t)|):=(hw.continuous.comp haS).abs
  have hva:Continuous (fun t=>|v (aS t)|):=(hv.continuous.comp haS).abs
  have hva':Continuous (fun t=>b*|v (aS t)|+b*β):=(continuous_const.mul hva).add continuous_const
  have hSphere:(∫ t:UnitSphere (p+2),|w (aS t)| ∂surfaceMeasure (p+2))≤
      b*sphereIntegral (fun x=>|v (x+z)|) s+b*β*S:=by
    have H0:(∫ t:UnitSphere (p+2),|w (aS t)| ∂surfaceMeasure (p+2))≤
        ∫ t:UnitSphere (p+2),b*|v (aS t)|+b*β ∂surfaceMeasure (p+2):=
      integral_mono (hwa.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hva'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun t=> (hwabs (aS t) (ball_subset_closedBall (hsub (hsB t)))).trans_eq (by ring))
    rw [integral_add ((hva.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
      (integrable_const _),integral_const_mul,integral_const,smul_eq_mul] at H0
    simpa only [sphereIntegral,S,euclideanSurfaceMass,aS,mul_comm (b*β)] using H0
  have hFK:=greenInvGradient_integrable hs.1 hF.continuous.norm z
  have hUK:=greenInvGradient_integrable hs.1 hU.continuous.norm z
  have hFlux:(∫ x in ball z s,(‖x-z‖^(p+1))⁻¹*‖F x‖)≤(B*|v z|+β)*η:=by
    have H0:(∫ x in ball z s,(‖x-z‖^(p+1))⁻¹*‖F x‖)≤
        (B*|v z|+β)*(∫ x in ball z s,(‖x-z‖^(p+1))⁻¹*‖U x‖):=by
      rw [←integral_const_mul]
      apply setIntegral_mono_on hFK (hUK.const_mul _) measurableSet_ball
      intro x hx
      calc
        _≤(‖x-z‖^(p+1))⁻¹*((B*|v z|+β)*‖U x‖):=
          mul_le_mul_of_nonneg_left (hFabs x (hsubS hx)) (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
        _=_:=by ring
    exact H0.trans (mul_le_mul_of_nonneg_left (hK s hs) (by dsimp[B];positivity))
  change S*w z≤_ at Hgreen
  have h1:S*(a*|v z|)≤S*w z:=mul_le_mul_of_nonneg_left hwz hS.le
  have h2:=hSphere
  change (∫ t:UnitSphere (p+2),|w (s•(t:Euclidean (p+2))+z)| ∂surfaceMeasure (p+2))≤_ at h2
  have h3:=hG s hs
  have he:B*η=S*a/2:=by dsimp[B,η,axialMaxSmallness,S];field_simp
  have h4:(B*|v z|+β)*η=S*a/2*|v z|+β*η:=by
    rw [add_mul,mul_right_comm B _ η,he]
  rw [h4] at hFlux
  change S*a/2*|v z|-(b*β*S+M+β*η)≤_
  linarith only [Hgreen,h1,h2,h3,hFlux]

/-- Exact uniform interior bound, from the actual two signed
divergence inequalities, positive comparable density, bounded
correction, finite source mass, small drift kernel, and L1 value mass.
All constants precede the functions and the center. -/
theorem euclidean_axial_weighted_max {p:ℕ}(hp:0<p){a b β M L R:ℝ}
    (ha:0<a)(hb:0≤b)(hβ:0≤β)(hM:0≤M)(hL:0≤L)(hR:0<R):
    ∃N≥0,∀(c:Euclidean (p+2))(q v vp g:Euclidean (p+2)→ℝ)
      (U:Euclidean (p+2)→Euclidean (p+2)),
      ContDiff ℝ ∞ q→ContDiff ℝ ∞ v→ContDiff ℝ ∞ vp→ContDiff ℝ ∞ U→Continuous g→
      (∀x∈closedBall c R,a≤q x∧q x≤b)→
      (∀x∈closedBall c R,v x≤vp x∧vp x≤v x+β)→
      (∀x∈ball c R,coordDiv (fun y=>vp y • U y) x-g x≤Δ (fun y=>q y*vp y) x)→
      (∀x∈ball c R,coordDiv (fun y=> (-v y) • U y) x-g x≤Δ (fun y=> -(q y*v y)) x)→
      (∀z∈ball c R,∀s:ℝ,0<s→s≤(R-dist z c)/2→
        (∫ x in ball z s,g x*euclideanBallGreen p s (x-z))≤M)→
      (∀z∈ball c R,∀s:ℝ,0<s→s≤(R-dist z c)/2→
        (∫ x in ball z s,(‖x-z‖^(p+1))⁻¹*‖U x‖)≤axialMaxSmallness p a)→
      (∫ x in ball c R,|v x|)≤L→
      ∀x∈closedBall c (R/2),|v x|≤N:=by
  let n:=p+2
  let B:ℝ:=2^n
  let S:=euclideanSurfaceMass n
  let η:=axialMaxSmallness p a
  have hS:0<S:=euclideanSurfaceMass_pos (by dsimp[n];omega)
  have hn:0<(n:ℝ):=by dsimp[n];positivity
  have hB:0<B:=by dsimp[B];positivity
  have hη:0≤η:=by dsimp[η,axialMaxSmallness];positivity
  let C:=b*β*S+M+β*η
  have hC:0≤C:=by dsimp[C];positivity
  let K:=b*L+C*R^n/(n:ℝ)
  have hK:0≤K:=by dsimp[K];positivity
  let N:= (2*B*n*K/(S*a))/(R/2)^n
  have hN:0≤N:=by dsimp[N];positivity
  refine ⟨N,hN,?_⟩
  intro c q v vp g U hq hv hvp hU hg hqB hcor hup hlo hGreen hGrad hL1 x hx
  let D:=fun y:Euclidean n=>R-dist y c
  let W:=fun y:Euclidean n=>D y^n*|v y|
  have hW:Continuous W:=((continuous_const.sub (continuous_id.dist continuous_const)).pow n).mul hv.continuous.abs
  obtain ⟨z,hz,hmax⟩:=(isCompact_closedBall c R).exists_isMaxOn
    ⟨c,mem_closedBall_self hR.le⟩ hW.continuousOn
  have hxR:x∈closedBall c R:=closedBall_subset_closedBall (by linarith) hx
  have hxD:R/2≤D x:=by dsimp[D];linarith [mem_closedBall.mp hx]
  have Hx:(R/2)^n*|v x|≤W x:=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hxD _) (abs_nonneg _)
  by_cases hWz:0<W z
  swap
  · have H0: (R/2)^n*|v x|≤0:=(Hx.trans (hmax hxR)).trans (le_of_not_gt hWz)
    have H1:|v x|≤0:=nonpos_of_mul_nonpos_right H0 (pow_pos (by positivity) _)
    exact H1.trans hN
  let d:=D z
  have hd0:0≤d:=sub_nonneg.mpr (mem_closedBall.mp hz)
  have hd:0<d:=by
    by_contra! h
    have E:d=0:=le_antisymm h hd0
    change 0<d^n*|v z| at hWz
    have hn':n≠0:=by dsimp[n];omega
    simp [E,hn'] at hWz
  let r:=d/2
  have hr:0<r:=by dsimp[r];positivity
  have hrR:r≤R:=by dsimp[r,d,D];linarith [dist_nonneg (x:=z) (y:=c)]
  have hzI:z∈ball c R:=mem_ball.mpr (sub_pos.mp hd)
  have hsub:ball z r⊆ball c R:=by
    intro y hy
    have H:=mem_ball.mp hy
    unfold r d D at H
    exact mem_ball.mpr (by linarith [dist_triangle y z c,mem_closedBall.mp hz])
  have hbound:∀y∈ball z r,|v y|≤B*|v z|:=by
    intro y hy
    have hyD:d/2≤D y:=by
      have H:=mem_ball.mp hy
      unfold r d D at *
      linarith [dist_triangle y z c]
    have H:(d/2)^n*|v y|≤W y:=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hyD _) (abs_nonneg _)
    have H':(d/2)^n*|v y|≤d^n*|v z|:=H.trans (hmax (ball_subset_closedBall (hsub hy)))
    rw [div_pow,show (2:ℝ)^n=B from rfl,div_mul_eq_mul_div] at H'
    have E:d^n*|v y|≤d^n*(B*|v z|):=by
      have H0:=(div_le_iff₀ hB).1 H'
      convert H0 using 1;ring
    exact le_of_mul_le_mul_left E (pow_pos hd _)
  have Hpoint:=axial_weighted_center hp ha hb hβ hM hr c z q v vp g U hq hv hvp hU hg
    hqB hcor hsub hz hbound hup hlo
    (fun s hs=>hGreen z hzI s hs.1 hs.2.le)
    (fun s hs=>hGrad z hzI s hs.1 hs.2.le)
  let T:=fun y:Euclidean n=>|v (y+z)|
  have hT:Continuous T:=(hv.continuous.comp (continuous_id.add continuous_const)).abs
  let A:=S*a/2*|v z|-C
  have Havg:=intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) hr.le
    ((continuous_id.pow (p+1)).mul (continuous_const : Continuous (fun _:ℝ=>A)) |>.intervalIntegrable 0 r)
    ((continuous_id.pow (p+1)).mul (continuous_const.mul (continuous_sphereIntegral hT)) |>.intervalIntegrable 0 r)
    (fun s hs=>mul_le_mul_of_nonneg_left (Hpoint s hs) (pow_nonneg hs.1.le _))
  have HT:=integral_ball_eq_interval (n:=p+2) (by omega) hT hr.le
  unfold sphereSurfaceIntegral at HT
  rw [show p+2-1=p+1 by omega] at HT
  have htrans:(∫ y in ball (0:Euclidean n) r,T y)=∫ y in ball z r,|v y|:=
    euclidean_integral_ball_translate (fun y=>|v y|) z r
  have hLr:(∫ y in ball z r,|v y|)≤L:=
    (setIntegral_mono_set ((hv.continuous.abs.continuousOn.integrableOn_compact
      (isCompact_closedBall c R)).mono_set ball_subset_closedBall)
      (Eventually.of_forall (fun y=>abs_nonneg (v y))) (Eventually.of_forall hsub)).trans hL1
  have HR:(∫ s in 0..r,s^(p+1)*(b*sphereIntegral T s))=
      b*(∫ y in ball z r,|v y|):=by
    rw [show (fun s=>s^(p+1)*(b*sphereIntegral T s))=fun s=>b*(s^(p+1)*sphereIntegral T s)
      by funext s;ring,intervalIntegral.integral_const_mul,←HT,htrans]
  change (∫ s in 0..r,s^(p+1)*A)≤∫ s in 0..r,s^(p+1)*(b*sphereIntegral T s) at Havg
  rw [HR,intervalIntegral.integral_mul_const,integral_pow] at Havg
  have Havg':A*r^n/(n:ℝ)≤b*L:=by
    have H0:=Havg.trans (mul_le_mul_of_nonneg_left hLr hb)
    convert H0 using 1
    dsimp[n];push_cast;ring
  have hCr:C*r^n/(n:ℝ)≤C*R^n/(n:ℝ):=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrR _) hC) hn.le
  have HE:(S*a/2)*|v z| *r^n/(n:ℝ)≤K:=by
    dsimp[A] at Havg'
    rw [sub_mul,sub_div] at Havg'
    dsimp[K]
    linarith
  have Hscale:=mul_le_mul_of_nonneg_left HE (show 0≤2*B*n/(S*a) by positivity)
  have E:(2*B*n/(S*a))*((S*a/2)*|v z| *r^n/(n:ℝ))=d^n*|v z|:=by
    unfold r B
    rw [div_pow]
    field_simp
  rw [E] at Hscale
  have Hfinal:(R/2)^n*|v x|≤2*B*n*K/(S*a):=by
    exact (Hx.trans (hmax hxR)).trans (Hscale.trans_eq (by ring))
  exact (le_div_iff₀ (pow_pos (by positivity : 0<R/2) _)).2 (by
    simpa only [mul_comm] using Hfinal)

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
