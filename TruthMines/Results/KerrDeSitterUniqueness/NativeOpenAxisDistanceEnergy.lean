/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisHalfPlaneSystem
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisMatchedSmallEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisMatchedLogGradient
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSecondBlowupSelectedMass
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalDensity

/-! # Ordinary-axis actual distance-weighted hyperbolic energy (5.4)

Near an ordinary axis the selected positive hyperbolic energy disk
contradicts uniform small actual regular energy and the selected disk's
small logarithmic drift mass. All source bounds originate in the
literal admissible physical family.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Function Filter
open scoped ContDiff ENNReal NNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- At every actual interior point, the hyperbolic energy is bounded
by twice the regular lapse/twist energy plus twice the true squared
logarithmic density gradient. -/
theorem nativeOpenAxis_energy_le_regular_plus_logDensity (S:Space)(T:GlobalTwist S)
    (north:Bool)(c:ℝ){z:E₂}(hz:z∈nativeOpenAxisHalfPlaneDomain S north c):
    let chart:=nativeOpenAxisChart S north c
    let A:=actualTargetBackground S T
    let p:=A.p∘chart
    let Y:=A.Y∘chart
    let a:=nativeAxisLogLapse S∘chart
    let f:=(fun w=>Real.log (nativeCurrentDensity S w))∘chart
    let V:=targetTwistEnergy S.μ A∘chart
    hyperbolicEnergy p Y z≤2*(gradSq a z+V z)+2*gradSq f z:=by
  intro chart A p Y a f V
  have H:=nativeOpenAxis_halfPlane_system S T north c hz
  have hEq:planarGradient a z+planarGradient p z=planarGradient f z:=H.2.2.2.2.2.2
  have hP(i:Fin 2):partialDeriv i p z=partialDeriv i f z-partialDeriv i a z:=by
    have h:=congrArg (fun v:E₂=>v i) hEq
    change partialDeriv i a z+partialDeriv i p z=partialDeriv i f z at h
    linarith
  have hG:gradSq p z≤2*gradSq a z+2*gradSq f z:=by
    simp only [gradSq,Fin.sum_univ_two,hP]
    nlinarith [sq_nonneg (partialDeriv 0 f z+partialDeriv 0 a z),
      sq_nonneg (partialDeriv 1 f z+partialDeriv 1 a z)]
  have hT:(∑i:Fin 2,(hyperbolicZ p Y i z)^2)=V z:=H.2.2.1
  have hV:0≤V z:=by
    change 0≤targetTwistEnergy S.μ A (chart z)
    rw [targetTwistEnergy_eq_sum_B]
    exact Finset.sum_nonneg fun _ _=>sq_nonneg _
  change hyperbolicEnergy p Y z≤2*(gradSq a z+V z)+2*gradSq f z
  rw [hyperbolicEnergy,hT]
  linarith

private theorem ordinary_inward_ball_geometry (S:Space)(north:Bool)(c:ℝ)
    {r0 r:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(hrc:r0/4≤c)(hrc':c≤S.μ*Real.pi-r0/4)
    (hsmall:r≤(r0/2048)/16){x:E₂}(hx:x∈ball (0:E₂) r)(hx1:0<x 1):
    ∀z∈ball x (x 1/8),
      z∈ball (0:E₂) (2*r)∧z∈nativeOpenAxisHalfPlaneDomain S north c∧x 1/8≤z 1:=by
  have hnx:‖x‖<r:=mem_ball_zero_iff.mp hx
  have hxi:x 1<r:=(le_abs_self _).trans_lt
    ((show |x 1|≤‖x‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 1).trans_lt hnx)
  intro z hz
  have hdist:‖z-x‖<x 1/8:=by simpa only [mem_ball,dist_eq_norm] using hz
  have hnorm:‖z‖<2*r:=by
    have H:=norm_add_le (z-x) x
    rw [sub_add_cancel] at H
    linarith
  have h0:|z 0|<2*r:=(show |z 0|≤‖z‖ by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z 0).trans_lt hnorm
  have h1:|z 1|<2*r:=(show |z 1|≤‖z‖ by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z 1).trans_lt hnorm
  have hD:|z 1-x 1|<x 1/8:=(show |z 1-x 1|≤‖z-x‖ by
    simpa only [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (z-x) 1).trans_lt hdist
  have hzi:x 1/8≤z 1:=by linarith [(abs_lt.mp hD).1]
  have hθ:0<z 1∧z 1<Real.pi:=⟨by linarith,by linarith [(abs_lt.mp h1).2]⟩
  have hlong:0<c+z 0∧c+z 0<S.μ*Real.pi:=by
    exact ⟨by linarith [(abs_lt.mp h0).1],by linarith [(abs_lt.mp h0).2]⟩
  have hDom:z∈nativeOpenAxisHalfPlaneDomain S north c:=by
    change nativeOpenAxisChart S north c z∈Exterior
    rw [nativeOpenAxisChart_coords]
    refine ⟨⟨div_pos hlong.1 S.μ_pos,(div_lt_iff₀ S.μ_pos).2 (by linarith [hlong.2])⟩,?_⟩
    cases north <;> simp <;> exact ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
  exact ⟨mem_ball_zero_iff.mpr hnorm,hDom,hzi⟩

private theorem ordinary_swap_involutive (z:E₂):axisNormalSwap (axisNormalSwap z)=z:=by
  rw [axisNormalSwap_apply,axisNormalSwap_apply]
  ext i;fin_cases i<;>rfl

private theorem ordinary_swap_norm (z:E₂):‖axisNormalSwap z‖=‖z‖:=by
  rw [axisNormalSwap_apply,PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  simp only [Fin.sum_univ_two,microscopicEuclidean,PiLp.toLp_apply,Real.norm_eq_abs]
  congr 1
  change |z 1|^2+|z 0|^2=|z 0|^2+|z 1|^2
  ring

/-- The actual logarithmic density gradient in the ordinary chart
agrees with its original physical Euclidean gradient. -/
private theorem ordinary_logDensity_chart_fderiv (S:Space)(north:Bool)(c:ℝ)
    {z:E₂}(hz:z∈nativeOpenAxisHalfPlaneDomain S north c):
    let chart:=nativeOpenAxisChart S north c
    let f:=(fun w=>Real.log (nativeCurrentDensity S w))∘chart
    Real.sqrt (gradSq f z)=
      ‖fderiv ℝ (fun w=>Real.log (nativeCurrentDensity S (physicalTargetPoint S w)))
        (nativeOpenAxisAffine north c z)‖:=by
  intro chart f
  let g:=fun w=>Real.log (nativeCurrentDensity S (physicalTargetPoint S w))
  have h₀:0<nativeCurrentDensity S (chart z):=
    mul_pos (U_pos S hz) (V_pos S hz)
  have hg:ContDiffAt ℝ ∞ g (nativeOpenAxisAffine north c z):=
    ((nativeCurrentDensity_smooth S).comp (physicalTargetPoint_smooth S)).contDiffAt.log h₀.ne'
  have he:f=g∘nativeOpenAxisAffine north c:=rfl
  have hsq:‖fderiv ℝ f z‖^2=gradSq f z:=gradientMagnitude_sq_eq_gradSq f z
  rw [←hsq,Real.sqrt_sq (norm_nonneg _),he]
  exact polarAffine_fderiv_norm c (if north then 0 else Real.pi) (!north)
    (hg.differentiableAt (by simp))

/-- The actual ordinary near-axis energy estimate, uniform on a fixed
smaller physical disk under only the original admissibility
hypotheses. Distance is the positive physical inward coordinate. -/
theorem nativeOpenAxis_halfPlane_distance_energy_bound {Λ J A r0 δ B Mmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax):
    ∃ρ>0,ρ≤(r0/2048)/16∧∃K≥0,∀(S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      nativeOpenAxisAdmissible Λ J A r0 δ B Mmax S T c →
      ∀x∈ball (0:E₂) ρ,0<x 1 →
      let p:=(actualTargetBackground S T).p∘nativeOpenAxisChart S north c
      let Y:=(actualTargetBackground S T).Y∘nativeOpenAxisChart S north c
      x 1*Real.sqrt (hyperbolicEnergy p Y x)≤K :=by
  obtain ⟨rQ,hrQ,N,hN,HQ⟩:=nativeOpenAxis_matched_all_orders_uniform
    (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax (k:=8) (by norm_num)
  obtain ⟨rG,hrG,hrGR,C,hC,HG⟩:=nativeOpenAxis_normalized_density_distance_log_gradient_bound
    (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax
  obtain ⟨α,hα,hα1,e,he,Hselect⟩:=secondBlowup_selected_positive_mass hN
  obtain ⟨rE,hrE,HE⟩:=nativeOpenAxis_regular_small_energy_uniform
    (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax (ε:=e/8) (by positivity)
  let ρ:=min (min rQ rG) (min rE 1)/16
  have hρ:0<ρ:=div_pos (lt_min (lt_min hrQ.1 hrG) (lt_min hrE.1 (by norm_num))) (by norm_num)
  have hρQ:16*ρ≤rQ:=by dsimp [ρ];linarith [(min_le_left (min rQ rG) (min rE 1)),min_le_left rQ rG]
  have hρG:16*ρ≤rG:=by dsimp [ρ];linarith [(min_le_left (min rQ rG) (min rE 1)),min_le_right rQ rG]
  have hρE:16*ρ≤rE:=by dsimp [ρ];linarith [(min_le_right (min rQ rG) (min rE 1)),min_le_left rE 1]
  have hρ1:16*ρ≤1:=by dsimp [ρ];linarith [(min_le_right (min rQ rG) (min rE 1)),min_le_right rE 1]
  have hρr:ρ≤(r0/2048)/16:=by linarith [hrQ.2]
  let s:=Real.sqrt (e/(8*Real.pi))
  have hs:0<s:=Real.sqrt_pos.2 (by positivity)
  let L:=16+C+C/s+1
  have hLs0:0≤C/s:=by positivity
  have hL:16≤L:=by dsimp [L];linarith
  have hLp:0<L:=by linarith
  have hLC:C≤L:=by dsimp [L];linarith
  have hLs:C/s≤L:=by dsimp [L];linarith
  have hmass:Real.pi*(C/L)^2≤e/8:=by
    have hratio:C/L≤s:=(div_le_iff₀ hLp).2 (by
      have H0:C≤L*s:=(div_le_iff₀ hs).1 hLs
      simpa [mul_comm] using H0)
    calc
      _≤Real.pi*s^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) Real.pi_pos.le
      _=e/8:=by dsimp [s];rw [Real.sq_sqrt (by positivity)];field_simp [Real.pi_ne_zero]
  refine ⟨ρ,hρ,hρr,8*L,by positivity,?_⟩
  intro S T north c hp x hx hx1 p Y
  let chart:=nativeOpenAxisChart S north c
  let A₀:=actualTargetBackground S T
  let f:=(fun w=>Real.log (nativeCurrentDensity S w))∘chart
  let a:=nativeAxisLogLapse S∘chart
  let b:=nativeAxisNormalizedTwist S T north∘chart
  let V:=targetPotential A₀∘chart
  let W:=targetTwistEnergy S.μ A₀∘chart
  let Q:=nativeOpenAxisPhysicalPotential S north c
  let U:=nativeOpenAxisHalfPlaneDomain S north c
  let R:=x 1/8
  have hR:0<R:=by positivity
  have hxnorm:‖x‖<ρ:=mem_ball_zero_iff.mp hx
  have hxi:x 1<ρ:=(le_abs_self _).trans_lt
    ((show |x 1|≤‖x‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 1).trans_lt hxnorm)
  have hR1:R≤1:=by dsimp [R];linarith
  have Hgeom:=ordinary_inward_ball_geometry S north c hr hry hp.2.2.2.2.2.1
    hp.2.2.2.2.2.2.1 hρr hx hx1
  have hsub:ball x R⊆U:=fun z hz=>(Hgeom z hz).2.1
  have hsubQ:ball x R⊆ball 0 rQ:=fun z hz=>ball_subset_ball (by linarith [hρQ]) (Hgeom z hz).1
  have hsubE:ball x R⊆ball 0 rE:=fun z hz=>ball_subset_ball (by linarith [hρE]) (Hgeom z hz).1
  have hDrift:∀z∈ball x R,R*Real.sqrt (gradSq f z)≤C:=by
    intro z hz
    let w:=axisNormalSwap z
    have hwN:‖w‖<2*ρ:=by rw [show w=axisNormalSwap z from rfl,ordinary_swap_norm];exact mem_ball_zero_iff.mp (Hgeom z hz).1
    have hw: w∈closedBall (0:E₂) rG:=by
      rw [mem_closedBall,dist_zero_right]
      linarith
    have hcoord:w 0=z 1:=by rw [show w=axisNormalSwap z from rfl,axisNormalSwap_apply];rfl
    have hw0:0<w 0:=by rw [hcoord];exact hR.trans_le (Hgeom z hz).2.2
    have H0:=
      (HG S T north c hp w hw hw0).2
    rw [hcoord,show axisNormalSwap w=z from ordinary_swap_involutive z] at H0
    have H1:=ordinary_logDensity_chart_fderiv S north c (hsub hz)
    change Real.sqrt (gradSq f z)=_ at H1
    rw [H1]
    exact (mul_le_mul_of_nonneg_right (Hgeom z hz).2.2 (norm_nonneg _)).trans H0
  have hEq:∀z∈ball x R,
      (Δ p) z=halfPlanePSource p Y (fun z i=>partialDeriv i f z) V z∧
      (Δ Y) z=halfPlaneYSource p Y (fun z i=>partialDeriv i f z) z:=by
    intro z hz
    have H:=nativeOpenAxis_halfPlane_system S T north c (hsub hz)
    exact ⟨H.1,H.2.1⟩
  have hQ:=HQ S T north c hp
  have hQN:IntegrableOn (fun z=>|Q z|^(4:ℕ)) (ball 0 rQ)∧
      (∫z in ball 0 rQ,|Q z|^(4:ℕ))≤N:=by
    simpa only [Q,show (8:ℝ)/2=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hQ.2.2
  have hVeq(z:E₂):V z=Q z/2:=by
    change targetPotential A₀ (chart z)=2*S.Λ*Real.exp (2*nativeOpenAxisReflectedSigma S north c z)/2
    rw [actualTargetPotential_eq]
    change S.Λ*Real.exp (2*S.a (chart z))=2*S.Λ*Real.exp (2*S.a (chart z))/2
    ring
  have hPow:(fun z=>|V z|^(4:ℕ))=fun z=>(1/2:ℝ)^4*|Q z|^(4:ℕ):=by
    funext z
    rw [hVeq,div_eq_mul_inv,abs_mul,mul_pow,abs_of_nonneg (by norm_num:0≤(2:ℝ)⁻¹)]
    ring
  have hVI:IntegrableOn (fun z=>|V z|^(4:ℕ)) (ball x R):=by
    rw [hPow]
    exact (hQN.1.mono_set hsubQ).const_mul _
  have hVN:(∫z in ball x R,|V z|^(4:ℕ))≤N:=by
    rw [hPow,integral_const_mul]
    have hM:(∫z in ball x R,|Q z|^(4:ℕ))≤N:=
      (setIntegral_mono_set hQN.1 (Eventually.of_forall fun _=>pow_nonneg (abs_nonneg _) _) hsubQ.eventuallySubset).trans hQN.2
    exact (mul_le_mul_of_nonneg_left hM (by positivity)).trans (by norm_num;linarith)
  have hsmooth:=nativeOpenAxis_halfPlane_fields_smooth S T north c
  by_contra! hbad
  have hlarge:L<R*Real.sqrt (hyperbolicEnergy p Y x):=by
    change 8*L<x 1*Real.sqrt (hyperbolicEnergy p Y x) at hbad
    dsimp [R]
    linarith
  obtain ⟨y,hy,r,hr',hrL,h8r,hEI,hEM,hFI,hFM⟩:=Hselect p Y f V U x R C L
    (nativeOpenAxisHalfPlaneDomain_open S north c)
    hsmooth.1 hsmooth.2.1 hsmooth.2.2.2.1 hsmooth.2.2.2.2.1.continuousOn hsub
    hR hR1 hC hL hLC hDrift hEq hVI hVN hlarge
  let J₀:=ball y (r*α)
  have hJ:J₀⊆ball x R:=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by nlinarith [mul_le_mul_of_nonneg_left hα1 hr'.le]))).trans h8r
  have hJE:J₀⊆ball 0 rE:=hJ.trans hsubE
  have Hreg:=HE S T north c hp
  have hAI:IntegrableOn (fun z=>gradSq a z+W z) J₀:=
    (Hreg.1.mono_set hJE).add (Hreg.2.2.1.mono_set hJE)
  have hRegI:IntegrableOn (fun z=>gradSq a z+gradSq b z+W z) (ball 0 rE):=
    (Hreg.1.add Hreg.2.1).add Hreg.2.2.1
  have hAB:(∫z in J₀,gradSq a z+W z)≤e/8:=by
    have hpt:∀z∈J₀,gradSq a z+W z≤gradSq a z+gradSq b z+W z:=fun z hz=>by
      linarith [(Hreg.2.2.2.1 z (hJE hz)).2.1]
    have H0:=setIntegral_mono_on hAI (hRegI.mono_set hJE) measurableSet_ball hpt
    have hn:∀ᵐ z ∂volume.restrict (ball (0:E₂) rE),0≤gradSq a z+gradSq b z+W z:=
      (ae_restrict_mem measurableSet_ball).mono (fun z hz=>by
        obtain ⟨ha,hb,hW⟩:=Hreg.2.2.2.1 z hz
        positivity)
    exact H0.trans ((setIntegral_mono_set hRegI hn hJE.eventuallySubset).trans Hreg.2.2.2.2)
  have hpt:∀z∈J₀,hyperbolicEnergy p Y z≤2*(gradSq a z+W z)+2*gradSq f z:=
    fun z hz=>nativeOpenAxis_energy_le_regular_plus_logDensity S T north c (hsub (hJ hz))
  have hsum:IntegrableOn (fun z=>2*(gradSq a z+W z)+2*gradSq f z) J₀:=
    (hAI.const_mul 2).add (hFI.const_mul 2)
  have HH:=setIntegral_mono_on hEI hsum measurableSet_ball hpt
  rw [integral_add (hAI.const_mul 2) (hFI.const_mul 2),integral_const_mul,integral_const_mul] at HH
  linarith [hFM.trans hmass]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
