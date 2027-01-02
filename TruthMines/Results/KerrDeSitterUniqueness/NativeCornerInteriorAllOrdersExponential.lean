/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorMatchedDiskInputs
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskInteriorSourceExponential
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorMatchedDiskInputs
import Mathlib.Tactic

/-! # All finite exponential moments on compact interior corner windows

The actual local source masses are uniformly small at a sufficiently
small radius. The actual matched q/p disk inputs then give every
prescribed finite conformal exponential order. The bounded axis
correction and the true matched scale transfer this to the original
corner potential, without an atom-free hypothesis or a weak limit.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem nativeCorner_interior_conformal_exponential_uniform {Λ r0 δ B d Mmax η k:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hη:0<η)(hη':η<Real.pi/4)(hk:0<k):
    ∃tmin≥2,∃R>0,∃C≥0,4*R≤η/2∧4*R≤1/2∧4*R≤Real.pi/24∧∀(S:Space)(T:GlobalTwist S)(left north:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀c∈cornerPackedRect (-1/2) (1/2) η (Real.pi/2-η),
      let σ:=nativeCornerInteriorSigma S T left north r0 t c
      let Q:=logCornerQ S left north r0∘cornerInteriorCenterEquiv t c
      IntegrableOn (fun z=>Real.exp (k*σ z)) (ball 0 R)∧
      (∫z in ball 0 R,Real.exp (k*σ z))≤C∧
      MemLp Q (ENNReal.ofReal (k/2)) (volume.restrict (ball 0 R))∧
      IntegrableOn (fun z=>Q z^(k/2)) (ball 0 R)∧
      (∫z in ball 0 R,Q z^(k/2))≤C:=by
  obtain ⟨t0,ht0,H0⟩:=nativeCorner_interior_source_smallBall_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax hη hη'
  let ε:=surfaceMass/(2*k)
  have hε:0<ε:=div_pos surfaceMass_pos (by positivity)
  obtain ⟨ρ,hρ,Hρ⟩:=H0 ε hε
  let R:=min (ρ/2) (min (η/8) (min (1/8) (Real.pi/96)))
  have hR:0<R:=lt_min (by positivity) (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  have hRρ:2*R≤ρ:=by
    have H:R≤ρ/2:=min_le_left _ _
    linarith
  have hRη:4*R≤η/2:=by
    have H:R≤η/8:=(min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hR1:4*R≤1/2:=by
    have H:R≤1/8:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hRπ:4*R≤Real.pi/24:=by
    have H:R≤Real.pi/96:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨t1,_ht1,N,hN,H1⟩:=nativeCorner_interior_matched_disk_inputs
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hη hR hRη hR1 hRπ
  obtain ⟨t2,_ht2,L,hL,H2⟩:=nativeCorner_normalized_window_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax
  obtain ⟨C0,hC0,HC⟩:=disk_small_source_conformal_exponential hR hN hN hN hk
  let Cσ:=Real.exp (k*retainedCorrectionBound B)*C0
  let CQ:=(2*Λ*L)^(k/2)*Cσ
  let tmin:=max t0 (max t1 t2)
  have hCσ:0≤Cσ:=by dsimp [Cσ];positivity
  refine ⟨tmin,ht0.trans (le_max_left _ _),R,hR,max Cσ CQ,hCσ.trans (le_max_left _ _),hRη,hR1,hRπ,?_⟩
  intro S T left north t ht hS hrx hb hM c hc σ Q
  let q:=nativeCornerInteriorQ S T left north r0 B t c
  let p:=nativeCornerInteriorP S T left north r0 t c
  let m:=nativeCornerRetainedReference S T left north r0 t
  let x:=horizonAffine t 0 false c
  let upper:=cornerInteriorUpper c
  let F:=if upper then logCornerHorizonSourcePlane S T left north r0
    else logCornerAxisSourcePlane S T left north r0 B
  have ht0':t0≤t:=(le_max_left _ _).trans ht
  have ht1':t1≤t:=(le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have ht2':t2≤t:=(le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hsrc:=Hρ S T left north t ht0' hS hrx hb hM c hc
  obtain ⟨hp,hq,hneg,hqL,hpL,hpG,hEq,hSig⟩:=H1 S T left north t ht1' hS hrx hb hM c hc
  have hF:IntegrableOn F (closedBall x ρ)∧(0≤ᵐ[volume.restrict (closedBall x ρ)] F)∧(∫z in closedBall x ρ,F z)≤ε:=by
    by_cases e:upper=true
    · simpa [F,e,x] using hsrc.2
    · simpa [F,e,x] using hsrc.1
  let A:=horizonAffineEquiv (x 0) (x 1) false
  have hA(z:E₂):A z=x+z:=center_affine_eq_add x z
  have hpre:A⁻¹' ball x (2*R)=ball 0 (2*R):=by
    ext z
    change dist (A z) x<2*R↔dist z 0<2*R
    rw [hA,dist_eq_norm,dist_zero_right,show x+z-x=z by abel]
  have hpres:MeasurePreserving A volume volume:=horizonAffine_preserving _ _ _
  have hE:(∫z in ball (0:E₂) (2*R),-Δ q z)≤ε:=by
    have eq(z:E₂)(hz:z∈ball 0 (2*R)):-Δ q z=F (A z):=by
      rw [hEq z (ball_subset_ball (by linarith) hz),hA]
      change (if upper then logCornerHorizonSourcePlane S T left north r0 (x+z)
        else logCornerAxisSourcePlane S T left north r0 B (x+z))=F (x+z)
      by_cases e:upper=true <;> simp [F,e]
    rw [setIntegral_congr_fun measurableSet_ball eq,←hpre]
    have hcv:(∫z in A⁻¹' ball x (2*R),F (A z))=∫z in ball x (2*R),F z:=by
      conv_rhs=>rw [←hpres.map_eq,setIntegral_map_equiv]
    rw [hcv]
    exact (setIntegral_mono_set hF.1 hF.2.1
      (Eventually.of_forall (ball_subset_closedBall.trans (closedBall_subset_closedBall hRρ)))).trans hF.2.2
  obtain ⟨hi,hC⟩:=HC p q hp hq (fun z hz=>hneg z (ball_subset_ball (by linarith) hz))
    hqL hE hpG hpL
  have hce:Continuous (cornerInteriorCenterEquiv t c):=by
    rw [show (cornerInteriorCenterEquiv t c:E₂→OrbitPlane)=
      (fun z=>(t+(c 0+z 0),c 1+z 1)) from funext (cornerInteriorCenterEquiv_apply t c)]
    exact (continuous_const.add (continuous_const.add (EuclideanSpace.proj (𝕜:=ℝ) 0).continuous)).prodMk
      (continuous_const.add (EuclideanSpace.proj (𝕜:=ℝ) 1).continuous)
  have hσC:ContinuousOn σ (closedBall 0 R):=
    (((logCornerSigma_smooth_reflected S left north hr).continuous.sub continuous_const).comp hce).continuousOn
  have hσi:IntegrableOn (fun z=>Real.exp (k*σ z)) (ball 0 R):=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hσC)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hσb:(∫z in ball 0 R,Real.exp (k*σ z))≤Cσ:=by
    calc
      _≤∫z in ball 0 R,Real.exp (k*retainedCorrectionBound B)*Real.exp (k*(q z-p z)):=by
        apply setIntegral_mono_on hσi (hi.const_mul _) measurableSet_ball
        intro z hz
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have J:=hSig z (ball_subset_ball (by linarith) hz)
        nlinarith [mul_le_mul_of_nonneg_left J hk.le]
      _≤Cσ:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hC (Real.exp_nonneg _)
  have hm:Real.exp m≤L:=(H2 S T left north upper t ht2' hS hrx hb hM).2.2.2.2.2.2
  have hQeq(z:E₂):Q z=2*Λ*Real.exp m*Real.exp (2*σ z):=by
    change logCornerQ S left north r0 (cornerInteriorCenterEquiv t c z)=_
    rw [logCornerMatched_Q_eq S left north r0 m,hS]
    rfl
  have hQ0(z:E₂):0≤Q z:=by rw [hQeq];positivity
  have hQpow(z:E₂):Q z^(k/2)=(2*Λ*Real.exp m)^(k/2)*Real.exp (k*σ z):=by
    rw [hQeq,Real.mul_rpow (by positivity) (Real.exp_nonneg _),←Real.exp_mul]
    congr 1;congr 1;ring
  have hQi:IntegrableOn (fun z=>Q z^(k/2)) (ball 0 R):=by
    simp_rw [hQpow]
    exact hσi.const_mul _
  have hQb:(∫z in ball 0 R,Q z^(k/2))≤CQ:=by
    simp_rw [hQpow]
    rw [integral_const_mul]
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity))
      hσb (integral_nonneg fun _=>Real.exp_nonneg _) (by positivity)
  have hQc:ContinuousOn Q (closedBall 0 R):=by
    rw [show Q=(fun z=>2*Λ*Real.exp m*Real.exp (2*σ z)) from funext hQeq]
    exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hσC))
  have hQlp:MemLp Q (ENNReal.ofReal (k/2)) (volume.restrict (ball 0 R)):=by
    have hk2:0<k/2:=by positivity
    apply (integrable_norm_rpow_iff ((hQc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
      (by simp [hk2]) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hk2.le,Real.norm_eq_abs,abs_of_nonneg (hQ0 _),IntegrableOn] using hQi
  exact ⟨hσi,hσb.trans (le_max_left _ _),hQlp,hQi,hQb.trans (le_max_right _ _)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
