/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorMatchedDiskInputs
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorLogDensityH1
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerCurrentGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskInteriorSourceExponential
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorMatchedDiskInputs
import Mathlib.Tactic

/-! # Genuine centered interior matched-density moments

The interior logarithmic density H1 estimate is on a rectangle
containing the actual common reference disk. Restriction and
translation give its centered L1 and Dirichlet inputs; the
all-orders local estimate with zero superharmonic source then
bounds powers of the actual positive matched density. The true
density equation is transported by the same affine chart.
No moment estimate for the physical potential Q is inferred here.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff Laplacian BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Actual centered density, in precisely the matched reference scale. -/
def nativeCornerInteriorDensity (S:Space)(T:GlobalTwist S)(left north:Bool)
    (r0 t:ℝ)(c:E₂):E₂→ℝ:=
  logCornerMatchedR S T left north r0 (nativeCornerRetainedReference S T left north r0 t)∘
    cornerInteriorCenterEquiv t c

/-- Actual physical potential in the same centered chart. -/
def nativeCornerInteriorPotential (S:Space)(left north:Bool)(r0 t:ℝ)(c:E₂):E₂→ℝ:=
  logCornerQ S left north r0∘cornerInteriorCenterEquiv t c

/-- Uniform moment bounds for the actual density, at every prescribed
positive power and every legitimate interior center. -/
theorem nativeCornerInterior_density_disk_moments {r0 η R k:ℝ}
    (hr:0<r0)(hry:r0≤Real.pi/2)(_hη:0<η)(hR:0<R)
    (hRη:4*R≤η/2)(hR1:4*R≤1/2)(_hRπ:4*R≤Real.pi/24)(hk:0<k):
    ∃tmin≥2,∃N≥0,∀ (S:Space)(T:GlobalTwist S)(left north:Bool)(t:ℝ),
      tmin≤t → r0≤S.μ*Real.pi/2 →
      ∀c∈cornerPackedRect (-1/2) (1/2) η (Real.pi/2-η),
      let u:=nativeCornerInteriorDensity S T left north r0 t c
      let Q:=nativeCornerInteriorPotential S left north r0 t c
      ContDiffOn ℝ ∞ u (ball 0 (4*R))∧ContDiffOn ℝ ∞ Q (ball 0 (4*R))∧
      (∀z∈ball 0 (4*R),0<u z∧0≤Q z∧Δ u z= -Q z*u z)∧
      (IntegrableOn (fun z=>|Real.log (u z)|) (ball 0 R)∧
        (∫z in ball (0:E₂) R,|Real.log (u z)|)≤N)∧
      (IntegrableOn (fun z=>u z^k) (ball 0 R)∧(∫z in ball (0:E₂) R,u z^k)≤N):=by
  let l:=min (η/2) (Real.pi/10)
  let v:=max (Real.pi/2-η/2) (Real.pi/3)
  let K:=cornerPackedRect (-1) 1 l v
  have hl:0<l:=lt_min (by linarith) (by positivity)
  have hv:v<Real.pi/2:=max_lt (by linarith) (by linarith [Real.pi_pos])
  have hlv:l<v:=(le_min_iff.mp (le_refl l)).2.trans_lt
    ((show Real.pi/10<Real.pi/3 by linarith [Real.pi_pos]).trans_le (le_max_right _ _))
  have hlD:l≤Real.pi/8-Real.pi/512:=(min_le_right _ _).trans (by linarith [Real.pi_pos])
  have hvD:Real.pi/8+Real.pi/512≤v:=(show Real.pi/8+Real.pi/512≤Real.pi/3 by linarith [Real.pi_pos]).trans
    (le_max_right _ _)
  obtain ⟨t0,ht0,C0,hC0,H0⟩:=nativeCorner_interior_logDensity_H1_bound
    (a:=-1) (b:=1) (l:=l) (u:=v) (by norm_num) hl hlv hv
    (by linarith [Real.pi_lt_four]) (by linarith [Real.pi_lt_four]) hlD hvD
  let L:=C0+volume.real (ball (0:E₂) R)
  have hL:0≤L:=by unfold L;positivity
  obtain ⟨C1,hC1,H1⟩:=disk_small_source_conformal_exponential hR hC0 (Mq:=0)
    (by norm_num) hL hk
  refine ⟨max t0 2,le_max_right _ _,max L C1,hL.trans (le_max_left _ _),?_⟩
  intro S T left north t ht hrx c hc u Q
  let m:=nativeCornerRetainedReference S T left north r0 t
  let f:=cornerNormalizedPull 1 t (fun p=>Real.log (logCornerR S T left north r0 p))
  let Φ:=horizonAffine (c 0) (c 1) false
  let g:=fun z:E₂=>f (Φ z)-m
  let p: E₂→ℝ:= -g
  have ht2:2≤t:=(le_max_right _ _).trans ht
  have htx:t0≤t:=(le_max_left _ _).trans ht
  have hx:r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hy:r0<Real.pi:=by linarith [Real.pi_pos]
  have bcoord(z:E₂)(hz:z∈closedBall 0 (4*R)):
      Φ z∈K∧0≤(cornerInteriorCenterEquiv t c z).1∧
      (cornerInteriorCenterEquiv t c z).2∈Ioo 0 (Real.pi/2):=by
    have hnorm:‖z‖≤4*R:=by simpa [mem_closedBall,dist_zero_right] using hz
    have h0:=abs_le.mp ((microscopic_coordinate_abs_le z 0).trans hnorm)
    have h1:=abs_le.mp ((microscopic_coordinate_abs_le z 1).trans hnorm)
    have hc0:c 0∈Icc (-1/2:ℝ) (1/2):=hc.1
    have hc1:c 1∈Icc η (Real.pi/2-η):=hc.2
    have HΦ:=horizonAffine_coords (c 0) (c 1) false z
    simp only [Bool.false_eq_true,ite_false] at HΦ
    rw [cornerInteriorCenterEquiv_apply]
    refine ⟨?_,by dsimp;linarith [hc0.1,h0.1],
      ⟨by dsimp;linarith [hc1.1,h1.1],by dsimp;linarith [hc1.2,h1.2]⟩⟩
    change (Φ z) 0∈Icc (-1:ℝ) 1 ∧ (Φ z) 1∈Icc l v
    rw [HΦ.1,HΦ.2]
    exact ⟨⟨by linarith [h0.1,hc0.1],by linarith [h0.2,hc0.2]⟩,
      ⟨(min_le_left _ _).trans (by linarith [h1.1,hc1.1]),
      (show c 1+z 1≤Real.pi/2-η/2 by linarith [h1.2,hc1.2]).trans (le_max_left _ _)⟩⟩
  have hsub:ball c (4*R)⊆K:=by
    intro z hz
    have he:Φ (z-c)=z:=by
      change horizonAffine (c 0) (c 1) false (z-c)=z
      rw [center_affine_eq_add];abel
    have hmem:z-c∈closedBall (0:E₂) (4*R):=by
      rw [mem_closedBall,dist_zero_right]
      have H:‖z-c‖<4*R:=by simpa [mem_ball,dist_eq_norm] using hz
      exact H.le
    rw [←he]
    exact (bcoord (z-c) hmem).1
  have hdom(z:E₂)(hz:z∈closedBall 0 (4*R)):
      logCornerMap S.μ left north r0 (cornerInteriorCenterEquiv t c z)∈Exterior:=
    logCornerMap_interior S.μ_pos hr hx hy left north (bcoord z hz).2.1 (bcoord z hz).2.2
  have hlogs(z:E₂)(hz:z∈closedBall 0 (4*R)):
      ContDiffAt ℝ ∞ (fun w=>Real.log (logCornerR S T left north r0 w))
        (cornerInteriorCenterEquiv t c z):=
    (logCornerR_smooth S T left north r0).contDiffAt.log
      (logCornerR_pos S T left north r0 (hdom z hz)).ne'
  have hfs(z:E₂)(hz:z∈closedBall 0 (4*R)):ContDiffAt ℝ ∞ f (Φ z):=
    cornerNormalizedPull_smoothAt 1 t (hlogs z hz)
  have hgs(z:E₂)(hz:z∈closedBall 0 (4*R)):ContDiffAt ℝ ∞ g z:=
    ((hfs z hz).comp z (horizonAffine_smooth (c 0) (c 1) false).contDiffAt).sub contDiffAt_const
  have hps(z:E₂)(hz:z∈closedBall 0 (4*R)):ContDiffAt ℝ ∞ p z:=(hgs z hz).neg
  have hpOn:ContDiffOn ℝ ∞ p (ball 0 (4*R)):=
    fun z hz=>(hps z (ball_subset_closedBall hz)).contDiffWithinAt
  have hgOn:ContDiffOn ℝ ∞ g (ball 0 (4*R)):=
    fun z hz=>(hgs z (ball_subset_closedBall hz)).contDiffWithinAt
  obtain ⟨hgI,hgM,hvI,hvM⟩:=H0 S T left north r0 t hr hrx hry htx
  have pmoment:=center_disk_moment c (R:=R) (K:=K) (N:=C0)
    (fun z hz=>hsub (ball_subset_ball (by linarith) hz))
    (fun z=>sq_nonneg (f z-m)) hvI hvM
  have gmoment:=center_disk_moment c (R:=3*R) (K:=K) (N:=C0)
    (fun z hz=>hsub (ball_subset_ball (by linarith) hz))
    (fun z=>sq_nonneg ‖planarGradient f z‖) hgI hgM
  have eqP:(fun z=>g z^2)=(fun z=>(f z-m)^2)∘Φ:=by rfl
  rw [←eqP] at pmoment
  have hgInt:IntegrableOn (fun z=>|g z|) (ball 0 R):=
    ((hgOn.continuousOn.mono (closedBall_subset_ball (by linarith))).abs.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hgL:(∫z in ball (0:E₂) R,|g z|)≤L:=by
    have hi:IntegrableOn (fun _:E₂=>(1:ℝ)) (ball 0 R):=integrableOn_const measure_ball_lt_top.ne
    have J:=setIntegral_mono_on hgInt (hi.add pmoment.1) measurableSet_ball
      (fun z _=>by change |g z|≤1+(g z)^2;rw [←sq_abs];nlinarith [sq_nonneg (|g z|-1/2)])
    change (∫z in ball 0 R,|g z|)≤∫z in ball 0 R,1+g z^2 at J
    rw [integral_add hi pmoment.1,integral_const,smul_eq_mul,mul_one] at J
    simp only [measureReal_def,Measure.restrict_apply_univ] at J
    dsimp [L,measureReal_def]
    linarith [J,pmoment.2]
  have hgE(z:E₂)(hz:z∈ball 0 (3*R)):gradSq p z=‖planarGradient f (Φ z)‖^2:=by
    have hz4:z∈closedBall (0:E₂) (4*R):=ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hz
    have hp0:ContDiffAt ℝ ∞ f (Φ z):=hfs z hz4
    have E:gradSq p z=gradSq (f∘Φ) z:=by
      unfold gradSq
      apply Finset.sum_congr rfl
      intro i _
      unfold partialDeriv
      change (fderiv ℝ (-g) z (stdBasis i))^2=(fderiv ℝ (f∘Φ) z (stdBasis i))^2
      rw [fderiv_neg,neg_apply]
      change (-(fderiv ℝ (fun w:E₂=>(f∘Φ) w-m) z (stdBasis i)))^2=_
      rw [fderiv_sub_const]
      ring
    rw [E,horizonAffine_gradSq _ _ _ (hp0.differentiableAt (by simp))]
    exact (planarGradient_sq_eq_gradSq f (Φ z)).symm
  have hE:diskDirichletEnergy p 0 R≤C0:=by
    rw [diskDirichletEnergy_eq_gradSq,setIntegral_congr_fun measurableSet_ball hgE]
    exact gmoment.2
  have hpL:(∫z in ball (0:E₂) R,|p z|)≤L:=by
    simpa only [p,Pi.neg_apply,abs_neg] using hgL
  obtain ⟨hExpI,hExpM⟩:=H1 p (fun _=>0) hpOn contDiff_const.contDiffOn
    (by intro z hz;simp) (by simp) (by simp [div_nonneg surfaceMass_pos.le (by positivity : 0≤2*k)]) hE hpL
  have hlogU(z:E₂)(hz:z∈ball 0 (4*R)):Real.log (u z)=g z:=by
    have hRpos:=logCornerR_pos S T left north r0 (hdom z (ball_subset_closedBall hz))
    change Real.log (logCornerMatchedR S T left north r0 m (cornerInteriorCenterEquiv t c z))=_
    unfold logCornerMatchedR
    rw [Real.log_div hRpos.ne' (Real.exp_pos m).ne',Real.log_exp]
    change _=Real.log (logCornerR S T left north r0 (cornerShiftEquiv t (Φ z)))/1-m
    rw [div_one]
    rfl
  have hu0:ContDiff ℝ ∞ (logCornerMatchedR S T left north r0 m):=logCornerMatchedR_smooth S T left north r0 m
  have hQ0:ContDiff ℝ ∞ (logCornerQ S left north r0):=by
    unfold logCornerQ
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (logCornerSigma_smooth_reflected S left north hr)))
  have huPull:ContDiffOn ℝ ∞ u (ball 0 (4*R)):=by
    unfold u nativeCornerInteriorDensity
    rw [cornerInteriorCenter_pull]
    intro z _
    exact ((cornerNormalizedPull_smoothAt 1 t hu0.contDiffAt).comp z
      (horizonAffine_smooth (c 0) (c 1) false).contDiffAt).contDiffWithinAt
  have hQPull:ContDiffOn ℝ ∞ Q (ball 0 (4*R)):=by
    unfold Q nativeCornerInteriorPotential
    rw [cornerInteriorCenter_pull]
    intro z _
    exact ((cornerNormalizedPull_smoothAt 1 t hQ0.contDiffAt).comp z
      (horizonAffine_smooth (c 0) (c 1) false).contDiffAt).contDiffWithinAt
  have hpde(z:E₂)(hz:z∈ball 0 (4*R)):0<u z∧0≤Q z∧Δ u z= -Q z*u z:=by
    have hExterior:=hdom z (ball_subset_closedBall hz)
    have hRpos:=logCornerR_pos S T left north r0 hExterior
    have huPos:0<u z:=div_pos hRpos (Real.exp_pos _)
    have hQpos:0≤Q z:=by
      change 0≤logCornerQ S left north r0 (cornerInteriorCenterEquiv t c z)
      unfold logCornerQ
      exact mul_nonneg (mul_nonneg (by norm_num) S.Λ_pos.le) (Real.exp_nonneg _)
    refine ⟨huPos,hQpos,?_⟩
    have hLap:=logCornerMatched_density_equation S T left north hr m hExterior
    rw [←logCornerMatched_Q_eq] at hLap
    have hE:Δ u z=conformalLaplacian 1 (logCornerMatchedR S T left north r0 m)
        (cornerInteriorCenterEquiv t c z):=by
      unfold u nativeCornerInteriorDensity
      rw [cornerInteriorCenter_pull,horizonAffine_laplacian _ _ _ (cornerNormalizedPull_smoothAt 1 t hu0.contDiffAt),
        cornerNormalizedPull_laplacian 1 t hu0.contDiffAt,div_one]
      rfl
    rw [hE]
    change _= -logCornerQ S left north r0 (cornerInteriorCenterEquiv t c z)*
      logCornerMatchedR S T left north r0 m (cornerInteriorCenterEquiv t c z)
    linarith [hLap]
  have hsmall:ball (0:E₂) R⊆ball 0 (4*R):=ball_subset_ball (by linarith)
  have hLogEq:∀z∈ball (0:E₂) R,|Real.log (u z)|=|g z|:=fun z hz=>congrArg abs (hlogU z (hsmall hz))
  have hLogI:IntegrableOn (fun z=>|Real.log (u z)|) (ball 0 R):=
    hgInt.congr_fun (fun z hz=>(hLogEq z hz).symm) measurableSet_ball
  have hLogB:(∫z in ball (0:E₂) R,|Real.log (u z)|)≤L:=
    (setIntegral_congr_fun measurableSet_ball hLogEq).trans_le hgL
  have hPowEq:∀z∈ball (0:E₂) R,u z^k=Real.exp (k*((fun _:E₂=>0) z-p z)):=by
    intro z hz
    rw [Real.rpow_def_of_pos (hpde z (hsmall hz)).1,hlogU z (hsmall hz)]
    simp [p,mul_comm]
  have hPowI:IntegrableOn (fun z=>u z^k) (ball 0 R):=
    hExpI.congr_fun (fun z hz=>(hPowEq z hz).symm) measurableSet_ball
  have hPowB:(∫z in ball (0:E₂) R,u z^k)≤C1:=
    (setIntegral_congr_fun measurableSet_ball hPowEq).trans_le hExpM
  exact ⟨huPull,hQPull,hpde,⟨hLogI,hLogB.trans (le_max_left _ _)⟩,
    ⟨hPowI,hPowB.trans (le_max_right _ _)⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
