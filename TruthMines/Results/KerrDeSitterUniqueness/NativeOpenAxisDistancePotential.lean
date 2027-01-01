/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisDistanceEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSignedRelativeMean
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisDistanceEnergy
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic

/-! # Ordinary-axis actual distance-weighted potential (5.5)

At a genuine positive inward point, rescale a disk of radius one
thirty-second of the inward distance. The signed equation for the
original conformal target field, bounded axial oscillation and fourth
force moment give the positive physical potential bound.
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

private theorem fourth_add_bound {a b:ℝ}(ha:0≤a)(hb:0≤b):
    (a+b)^4≤16*(a^4+b^4):=by
  rcases le_total a b with h|h
  · have H:=pow_le_pow_left₀ (show 0≤a+b by positivity) (show a+b≤2*b by linarith) 4
    nlinarith only [H,pow_nonneg ha 4]
  · have H:=pow_le_pow_left₀ (show 0≤a+b by positivity) (show a+b≤2*a by linarith) 4
    nlinarith only [H,pow_nonneg hb 4]

private theorem abs_le_one_add_fourth (x:ℝ):|x|≤1+|x|^4:=by
  by_cases h:|x|≤1
  · linarith [pow_nonneg (abs_nonneg x) 4]
  · have h1:1≤|x|:=le_of_not_ge h
    have h3:1≤|x|^3:=one_le_pow₀ h1
    calc
      _ = |x| * 1 := by ring
      _ ≤ |x| * |x|^3 :=mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _≤1+|x|^4:=by ring_nf;linarith

/-- The actual conformal target field is literally p+σ, without a
corner logarithm in the ordinary physical chart. -/
theorem nativeOpenAxis_halfPlane_conformal_eq (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ):
    (actualTargetBackground S T).q∘nativeOpenAxisChart S north c=
      fun z=>nativeOpenAxisReflectedSigma S north c z+
        ((actualTargetBackground S T).p∘nativeOpenAxisChart S north c) z:=by
  funext z
  change (actualTargetBackground S T).q (nativeOpenAxisChart S north c z)=
    S.a (nativeOpenAxisChart S north c z)+(actualTargetBackground S T).p (nativeOpenAxisChart S north c z)
  change (nativeRegularFields S T).conformalLogField (nativeOpenAxisChart S north c z)=_
  rw [nativeRegularFields_conformalLogField,native_p_logV]

/-- Actual signed conformal equation on the true ordinary interior. -/
theorem nativeOpenAxis_halfPlane_conformal_equation (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)
    {z:E₂}(hz:z∈nativeOpenAxisHalfPlaneDomain S north c):
    let chart:=nativeOpenAxisChart S north c
    let A:=actualTargetBackground S T
    let p:=A.p∘chart
    let Y:=A.Y∘chart
    let w:=A.q∘chart
    let V:=targetPotential A∘chart
    (-(Δ w z)=V z+hyperbolicEnergy p Y z) := by
  intro chart A p Y w V
  let x:=chart z
  have hx:x∈Exterior:=hz
  have O:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have ρs:ContDiffAt ℝ ∞ A.ρ x:=(nativeRegularFields S T).rho_smooth.contDiffAt
  have ps:ContDiffAt ℝ ∞ A.p x:=(nativeRegularFields S T).logAxial_smoothOn.contDiffAt (O.mem_nhds hx)
  have qs:ContDiffAt ℝ ∞ A.q x:=(nativeRegularFields S T).conformalLogField_smoothOn.contDiffAt (O.mem_nhds hx)
  have Ys:ContDiffAt ℝ ∞ A.Y x:=T.smooth.contDiffAt
  obtain ⟨_,_,hQ,_⟩:=targetEquations_semilinear S.μ A ρs ps Ys (native_axis_rho_pos S T hx)
    (actualTargetBackground_equations S T hx)
  have H:=nativeOpenAxis_halfPlane_system S T north c hz
  have hE:hyperbolicEnergy p Y z=targetGradientDot S.μ A.p A.p x+targetTwistEnergy S.μ A x:=by
    rw [hyperbolicEnergy,H.2.2.1,H.2.2.2.1,dot_eq_dsum]
    rfl
  change -Δ (A.q∘chart) z=targetPotential A x+hyperbolicEnergy p Y z
  rw [nativeOpenAxisChart_laplacian S north c qs,hQ,hE]
  ring

/-- The true ordinary near-axis physical potential multiplied by the
square of the inward normal distance has a family-uniform bound on
a fixed smaller disk. -/
theorem nativeOpenAxis_halfPlane_distance_potential_bound {Λ J A r0 δ B Mmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax):
    ∃ρ>0,ρ≤(r0/2048)/16∧∃K≥0,∀(S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      nativeOpenAxisAdmissible Λ J A r0 δ B Mmax S T c →
      ∀x∈ball (0:E₂) ρ,0<x 1 →
        (x 1)^2*nativeOpenAxisPhysicalPotential S north c x≤K :=by
  obtain ⟨rQ,hrQ,N,hN,HQ⟩:=nativeOpenAxis_matched_all_orders_uniform
    (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax (k:=8) (by norm_num)
  obtain ⟨rE,hrE,hrEr,E,hE,HE⟩:=nativeOpenAxis_halfPlane_distance_energy_bound
    (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax
  let ρ:=min rQ rE/4
  have hρ:0<ρ:=div_pos (lt_min hrQ.1 hrE) (by norm_num)
  have hρQ:4*ρ≤rQ:=by dsimp [ρ];linarith [min_le_left rQ rE]
  have hρE:4*ρ≤rE:=by dsimp [ρ];linarith [min_le_right rQ rE]
  have hρr:ρ≤(r0/2048)/16:=by linarith
  let N':ℝ:=16*(E^8*Real.pi+N)
  obtain ⟨C,hC,HC⟩:=disk_positive_potential_of_fourth_source (N:=N') (by positivity)
  let K:=1024*Real.exp (2*(C+2*E))*(2*(Real.pi+N))/Real.pi
  refine ⟨ρ,hρ,hρr,K,by positivity,?_⟩
  intro S T north c hpar x hx hx1
  let chart:=nativeOpenAxisChart S north c
  let A₀:=actualTargetBackground S T
  let p:=A₀.p∘chart
  let Y:=A₀.Y∘chart
  let w:=A₀.q∘chart
  let U:=nativeOpenAxisHalfPlaneDomain S north c
  let V:=targetPotential A₀∘chart
  let Q:=nativeOpenAxisPhysicalPotential S north c
  let D:=x 1
  let r:=D/32
  have hxnorm:‖x‖<ρ:=mem_ball_zero_iff.mp hx
  have hDρ:D<ρ:=(le_abs_self _).trans_lt
    ((show |x 1|≤‖x‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 1).trans_lt hxnorm)
  have hgeom:=ordinary_inward_ball_geometry S north c hr hry hpar.2.2.2.2.2.1
    hpar.2.2.2.2.2.2.1 hρr hx hx1
  have hr':0<r:=by dsimp [r,D];positivity
  have hr1:r≤1:=by dsimp [r,D] at *;linarith [Real.pi_lt_four,hry]
  have hrD:r*2≤D/8:=by dsimp [r];linarith [hx1]
  have hdom(z:E₂)(hz:z∈ball (0:E₂) 2):blowupAffine x r z∈U:=by
    have h:=blowupAffine_mem_ball (z₀:=x) hr' hz
    exact (hgeom _ (ball_subset_ball hrD h)).2.1
  have hgeom'(z:E₂)(hz:z∈closedBall (0:E₂) 1):blowupAffine x r z∈ball x (D/8):=by
    have h:=blowupAffine_mem_ball (z₀:=x) hr'
      (closedBall_subset_ball (by norm_num : (1:ℝ)<2) hz)
    exact ball_subset_ball hrD h
  have hU:=nativeOpenAxisHalfPlaneDomain_open S north c
  have hfields:=nativeOpenAxis_halfPlane_fields_smooth S T north c
  have hp:ContDiffOn ℝ ∞ p U:=hfields.1
  have hw:ContDiffOn ℝ ∞ w U:=by
    rw [show w=fun z=>nativeOpenAxisReflectedSigma S north c z+p z from nativeOpenAxis_halfPlane_conformal_eq S T north c]
    exact (nativeOpenAxisReflectedSigma_smooth S north c).contDiffOn.add hp
  let p':=blowupScalar p x r 1 0
  let w':=blowupScalar w x r 1 (Real.log r)
  let V':=halfPlaneForce V x r
  have hp':ContDiffOn ℝ ∞ p' (ball 0 2):=
    fun z hz=>(blowupScalar_smoothAt (hp.contDiffAt (hU.mem_nhds (hdom z hz)))).contDiffWithinAt
  have hw':ContDiffOn ℝ ∞ w' (ball 0 2):=
    fun z hz=>(blowupScalar_smoothAt (hw.contDiffAt (hU.mem_nhds (hdom z hz)))).contDiffWithinAt
  have hEpoint(z:E₂)(hz:z∈closedBall (0:E₂) 1):
      r*Real.sqrt (hyperbolicEnergy p Y (blowupAffine x r z))≤E:=by
    let y:=blowupAffine x r z
    have hy:=hgeom y (hgeom' z hz)
    have hyE:y∈ball (0:E₂) rE:=ball_subset_ball (by linarith) hy.1
    have hy1:0<y 1:=lt_of_lt_of_le (by change 0<x 1/8;positivity) hy.2.2
    have J:=HE S T north c hpar y hyE hy1
    have hrL:r≤y 1:=(by dsimp [r,D];linarith : r≤x 1/8).trans hy.2.2
    exact (mul_le_mul_of_nonneg_right hrL (Real.sqrt_nonneg _)).trans J
  have hPcomponent(z:E₂)(hz:z∈closedBall (0:E₂) 1)(i:Fin 2):|partialDeriv i p' z|≤E:=by
    have hy:=hdom z (closedBall_subset_ball (by norm_num) hz)
    rw [blowupScalar_partial ((hp.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)),one_mul,abs_mul,abs_of_pos hr']
    let y:=blowupAffine x r z
    have hsum:(partialDeriv i p y)^2≤gradSq p y:=
      Finset.single_le_sum (f:=fun j:Fin 2=>(partialDeriv j p y)^2)
        (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
    have hLE:gradSq p y≤hyperbolicEnergy p Y y:=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>sq_nonneg _)
    have hs:|partialDeriv i p y|≤Real.sqrt (hyperbolicEnergy p Y y):=by
      apply (Real.le_sqrt (abs_nonneg _) (hyperbolicEnergy_nonneg _ _ _)).2
      rw [sq_abs];exact hsum.trans hLE
    exact (mul_le_mul_of_nonneg_left hs hr'.le).trans (hEpoint z hz)
  have hosc:∀z∈ball (0:E₂) 1,|p' z-p' 0|≤2*E:=by
    intro z hz
    have hC1:closedBall (0:E₂) 1⊆ball 0 2:=closedBall_subset_ball (by norm_num)
    have Hv:=(convex_closedBall (0:E₂) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu=>(hp'.contDiffAt (isOpen_ball.mem_nhds (hC1 hu))).differentiableAt (by simp))
      (fun u hu=>planar_fderiv_norm_le_of_components hE (hPcomponent u hu))
      (mem_closedBall_self (by norm_num)) (ball_subset_closedBall hz)
    rw [sub_zero,Real.norm_eq_abs] at Hv
    have hh:‖z‖≤1:=by simpa [dist_eq_norm] using (mem_ball.mp hz).le
    exact Hv.trans (by simpa using mul_le_mul_of_nonneg_left hh (show 0≤2*E by positivity))
  have hQ:=HQ S T north c hpar
  have hQN:IntegrableOn (fun z=>|Q z|^(4:ℕ)) (ball 0 rQ)∧
      (∫z in ball 0 rQ,|Q z|^(4:ℕ))≤N:=by
    simpa only [Q,show (8:ℝ)/2=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hQ.2.2
  have hVeq0(z:E₂):V z=Q z/2:=by
    change targetPotential A₀ (chart z)=2*S.Λ*Real.exp (2*nativeOpenAxisReflectedSigma S north c z)/2
    rw [actualTargetPotential_eq]
    change S.Λ*Real.exp (2*S.a (chart z))=2*S.Λ*Real.exp (2*S.a (chart z))/2
    ring
  have hPow:(fun z=>|V z|^(4:ℕ))=fun z=>(1/2:ℝ)^4*|Q z|^(4:ℕ):=by
    funext z
    rw [hVeq0,div_eq_mul_inv,abs_mul,mul_pow,abs_of_nonneg (by norm_num:0≤(2:ℝ)⁻¹)]
    ring
  have hVA:ball x (r*1)⊆ball 0 rQ:=by
    intro z hz
    have H0:=hgeom z (ball_subset_ball (by dsimp [r];linarith [hx1]) hz)
    exact ball_subset_ball (by linarith [hρQ]) H0.1
  have hInt:IntegrableOn (fun z=>|V z|^(4:ℕ)) (ball x (r*1)):=by
    rw [hPow];exact (hQN.1.mono_set hVA).const_mul _
  have hMom:(∫z in ball x (r*1),|V z|^(4:ℕ))≤N:=by
    rw [hPow,integral_const_mul]
    have hM:(∫z in ball x (r*1),|Q z|^(4:ℕ))≤N:=
      (setIntegral_mono_set hQN.1 (Eventually.of_forall fun _=>pow_nonneg (abs_nonneg _) _) hVA.eventuallySubset).trans hQN.2
    exact (mul_le_mul_of_nonneg_left hM (by positivity)).trans (by norm_num;linarith)
  obtain ⟨hVI',hVeq⟩:=halfPlaneForce_fourth_moment V x hr' hInt
  have hVbound:(∫z in ball (0:E₂) 1,|V' z|^(4:ℕ))≤N:=by
    change (∫z in ball (0:E₂) 1,|halfPlaneForce V x r z|^(4:ℕ))≤N
    rw [hVeq]
    calc
      _≤r^6*N:=mul_le_mul_of_nonneg_left hMom (by positivity)
      _≤N:=by simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hr'.le hr1 : r^6≤1) hN
  have hLap(z:E₂)(hz:z∈ball (0:E₂) 1):|Δ w' z|^(4:ℕ)≤16*(E^8+|V' z|^(4:ℕ)):=by
    let y:=blowupAffine x r z
    have hy:=hdom z (ball_subset_ball (by norm_num) hz)
    have heq:=nativeOpenAxis_halfPlane_conformal_equation S T north c hy
    change -Δ w y=V y+hyperbolicEnergy p Y y at heq
    have hE0:r^2*hyperbolicEnergy p Y y≤E^2:=by
      have hh:=hEpoint z (ball_subset_closedBall hz)
      rw [←Real.sq_sqrt (hyperbolicEnergy_nonneg _ _ _),←mul_pow]
      exact pow_le_pow_left₀ (by positivity) hh 2
    have hE1:0≤r^2*hyperbolicEnergy p Y y:=mul_nonneg (sq_nonneg _) (hyperbolicEnergy_nonneg _ _ _)
    have hW:Δ w' z= -(r^2*hyperbolicEnergy p Y y+V' z):=by
      rw [blowupScalar_laplacian hU hw hy]
      change 1*r^2*Δ w y=_
      have heq':Δ w y= -(V y+hyperbolicEnergy p Y y):=by linarith
      rw [heq']
      unfold V' halfPlaneForce
      change 1*r^2*-(V y+hyperbolicEnergy p Y y)= -(r^2*hyperbolicEnergy p Y y+r^2*V y)
      ring
    rw [hW,abs_neg]
    have H0:|r^2*hyperbolicEnergy p Y y+V' z|≤E^2+|V' z|:=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg hE1];linarith)
    calc
      _≤(E^2+|V' z|)^4:=pow_le_pow_left₀ (abs_nonneg _) H0 _
      _≤16*((E^2)^4+|V' z|^4):=fourth_add_bound (sq_nonneg _) (abs_nonneg _)
      _=_:=by ring
  obtain ⟨v,hv,_,hlap⟩:=exists_smooth_disk_extension (by norm_num : (0:ℝ)<1)
    (by norm_num : (1:ℝ)<2) hw'
  have hI:IntegrableOn (fun z=>|Δ w' z|^(4:ℕ)) (ball 0 1):=by
    have hi:IntegrableOn (fun z:E₂=>|Δ v z|^(4:ℕ)) (ball 0 1) volume:=
      (((laplacian_continuous hv).abs.pow 4).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E₂) 1)).mono_set ball_subset_closedBall
    exact IntegrableOn.congr_fun hi (fun z hz=>by rw [hlap hz]) measurableSet_ball
  have hconst:IntegrableOn (fun _:E₂=>E^8) (ball 0 1):=integrableOn_const measure_ball_lt_top.ne
  have hsum:IntegrableOn (fun z=>16*(E^8+|V' z|^(4:ℕ))) (ball 0 1):=
    (hconst.add hVI').const_mul 16
  have hMOM:=setIntegral_mono_on hI hsum measurableSet_ball hLap
  rw [integral_const_mul,integral_add hconst hVI',setIntegral_const,smul_eq_mul,
    plane_ball_real_volume _ (by norm_num : (0:ℝ)≤1)] at hMOM
  have hDelt:(∫z in ball (0:E₂) 1,|Δ w' z|^(4:ℝ))≤N':=by
    rw [show (4:ℝ)=(4:ℕ) by norm_num]
    simp only [Real.rpow_natCast]
    dsimp [N'];linarith
  let Q':=fun z:E₂=>2*Λ*Real.exp (2*(w' z-p' z))
  have hQeq:∀z:E₂,Q' z=2*V' z:=by
    intro z
    let y:=blowupAffine x r z
    have hwp:w y-p y=nativeOpenAxisReflectedSigma S north c y:=by
      have H:=congrFun (nativeOpenAxis_halfPlane_conformal_eq S T north c) y
      change w y=nativeOpenAxisReflectedSigma S north c y+p y at H
      linarith
    change 2*Λ*Real.exp (2*((1*w y+Real.log r)-(1*p y+0)))=2*V' z
    rw [show 2*((1*w y+Real.log r)-(1*p y+0))=2*(w y-p y)+(Real.log r+Real.log r) by ring,
      hwp,Real.exp_add,Real.exp_add,Real.exp_log hr']
    change 2*Λ*(Real.exp (2*nativeOpenAxisReflectedSigma S north c y)*(r*r))=2*(r^2*V y)
    rw [hVeq0]
    change 2*Λ*(Real.exp (2*nativeOpenAxisReflectedSigma S north c y)*(r*r))=
      2*(r^2*(2*S.Λ*Real.exp (2*nativeOpenAxisReflectedSigma S north c y)/2))
    rw [hpar.1];ring
  obtain ⟨hQI,hQ0⟩:=HC (M:=2*E) (lam:=Λ) (by positivity) hΛ w' p' hw' hp' hDelt hosc
  have hQI':IntegrableOn Q' (ball 0 1):=hQI
  have h1:IntegrableOn (fun _:E₂=>(1:ℝ)) (ball 0 1):=integrableOn_const measure_ball_lt_top.ne
  have hQmajor:IntegrableOn (fun z=>2*(1+|V' z|^(4:ℕ))) (ball 0 1):=(h1.add hVI').const_mul 2
  have hQbound:=setIntegral_mono_on hQI' hQmajor measurableSet_ball
    (fun z _=>by rw [hQeq];linarith [abs_le_one_add_fourth (V' z),le_abs_self (V' z)])
  have hRHS:(∫z in ball (0:E₂) 1,2*(1+|V' z|^(4:ℕ)))=2*(Real.pi+(∫z in ball 0 1,|V' z|^(4:ℕ))):=by
    rw [integral_const_mul,integral_add h1 hVI',setIntegral_const,smul_eq_mul,
      plane_ball_real_volume _ (by norm_num : (0:ℝ)≤1)]
    ring
  rw [hRHS] at hQbound
  have hQM:(∫z in ball (0:E₂) 1,Q' z)≤2*(Real.pi+N):=by linarith
  have hQscale:Q' 0=r^2*Q x:=by
    rw [hQeq]
    unfold V' halfPlaneForce
    rw [blowupAffine_zero,hVeq0]
    ring
  change D^2*Q x≤K
  have heq:D^2*Q x=1024*Q' 0:=by
    rw [hQscale]
    dsimp [r];ring
  rw [heq]
  have hQ0':Q' 0≤Real.exp (2*(C+2*E))*(∫z in ball 0 1,Q' z)/Real.pi:=hQ0
  calc
    _≤1024*(Real.exp (2*(C+2*E))*(∫z in ball 0 1,Q' z)/Real.pi):=
      mul_le_mul_of_nonneg_left hQ0' (by norm_num)
    _≤1024*(Real.exp (2*(C+2*E))*(2*(Real.pi+N))/Real.pi):=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQM (Real.exp_nonneg _)) Real.pi_pos.le) (by norm_num)
    _=K:=by dsimp [K];ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
