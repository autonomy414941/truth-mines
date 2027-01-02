/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerSectorFourth
import Mathlib.Tactic

/-! Complete corner part of Theorem F. The two large-coordinate
sectors cover the actual physical quarter. The angular-radial
sector uses the genuine interchange isometry, and the
complementary lapse derivative is converted back to the same v. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem flat_fourth_of_fifth {R N:ℝ}(hN:0≤N){h:E₂→ℝ}
    (hm:Measurable h)(h0:∀z,0≤h z)
    (hM:flatPotentialMomentFive h≤ENNReal.ofReal N):
    IntegrableOn (fun z=>h z^4) (ball 0 R)∧
      (∫z in ball (0:E₂) R,h z^4)≤volume.real (ball (0:E₂) R)+N:=by
  have HB:FlatLpMomentBound h 5 N:=FlatLpMomentBound.of_nonnegative_lintegral (by norm_num) hN hm h0 hM
  have hI:Integrable (fun z=>h z^5):=by
    have H:=(integrable_norm_rpow_iff hm.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr (by norm_num:0<(5:ℝ))).ne' ENNReal.ofReal_ne_top).mpr HB.2.1
    rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤5)] at H
    simpa only [Real.norm_eq_abs,abs_of_nonneg (h0 _),show (5:ℝ)=(↑(5:ℕ):ℝ) by norm_num,Real.rpow_natCast] using H
  have hI5:IntegrableOn (fun z=>h z^5) (ball 0 R):=hI.integrableOn
  have h5:(∫z,h z^5)≤N:=by
    simpa only [abs_of_nonneg (h0 _),show (5:ℝ)=(↑(5:ℕ):ℝ) by norm_num,Real.rpow_natCast] using HB.2.2
  have h5B:(∫z in ball (0:E₂) R,h z^5)≤N:=
    (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun z=>pow_nonneg (h0 z) _) hI).trans h5
  have hC:IntegrableOn (fun _=>(1:ℝ)) (ball (0:E₂) R):=integrableOn_const measure_ball_lt_top.ne
  have hd(z:E₂):h z^4≤1+h z^5:=by
    by_cases hz:h z≤1
    · have H:h z^4≤1:=pow_le_one₀ (h0 z) hz
      linarith [pow_nonneg (h0 z) 5]
    · have H:h z^4≤h z^5:=by
        calc
          _=1*h z^4:=by ring
          _≤h z*h z^4:=mul_le_mul_of_nonneg_right (le_of_not_ge hz) (pow_nonneg (h0 z) 4)
          _=_:=by ring
      linarith
  have hI4:IntegrableOn (fun z=>h z^4) (ball 0 R):=by
    refine (hC.add hI5).mono' ((hm.pow_const 4).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (pow_nonneg (h0 z) _)]
    exact hd z
  refine ⟨hI4,?_⟩
  have H:=integral_mono hI4 (hC.add hI5) hd
  change (∫z in ball (0:E₂) R,h z^4)≤∫z in ball (0:E₂) R,1+h z^5 at H
  rw [integral_add hC hI5,setIntegral_const,smul_eq_mul,mul_one] at H
  exact H.trans (add_le_add le_rfl h5B)

private theorem nonnegative_add_fourth {a b:ℝ}(ha:0≤a)(hb:0≤b):
    (a+b)^4≤16*(a^4+b^4):=by
  have H:a+b≤2*max a b:=by linarith [le_max_left a b,le_max_right a b]
  have hmax:(max a b)^4≤a^4+b^4:=by
    rcases le_total a b with h|h
    · rw [max_eq_right h];exact le_add_of_nonneg_left (pow_nonneg ha _)
    · rw [max_eq_left h];exact le_add_of_nonneg_right (pow_nonneg hb _)
  calc
    _≤(2*max a b)^4:=pow_le_pow_left₀ (add_nonneg ha hb) H _
    _=16*(max a b)^4:=by ring
    _≤_:=mul_le_mul_of_nonneg_left hmax (by norm_num)

theorem fixedSpin_corner_physical_regular_log_gradient_fourth_bound {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,∃K≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀right north:Bool,
      let v:=fun z:E₂=>cornerPhysicalVLog S right north (z 0,z 1)
      let D:=physicalDensityQuarterWindow R
      IntegrableOn (fun z=>‖fderiv ℝ v z‖^4) D∧(∫z in D,‖fderiv ℝ v z‖^4)≤K:=by
  obtain ⟨R,hR,hR8,NH,hNH,NQ,hNQ,B,hB,L,hL,b,hb,H⟩:=
    fixedSpin_corner_physical_F_pointwise (A:=A) hΛ hJ hδ hδπ
  obtain ⟨C,hC,HC⟩:=corner_sector_fourth_of_local_inverse hR hNQ hNH hB hL hb
  let V:ℝ:=volume.real (ball (0:E₂) R)+NH
  have hV:0≤V:=by dsimp[V];positivity
  let K:=C+16*(V+C)
  have hK:0≤K:=by dsimp[K];positivity
  refine ⟨R/2,by positivity,K,hK,?_⟩
  intro S T hS hT hAl hAr right north v D
  let q:=fun z:E₂=>cornerPhysicalDensityProfile S right north (z 0,z 1)
  let ell:=fun z=>Real.log (q z)-v z
  let h:=cornerFlatFDrift S right north R
  let Vp:=cornerFlatFPotential S right north R
  obtain ⟨hsource,hsourceS,hqd,hpoint⟩:=H S T hS hT hAl hAr right north
  let K1:=D∩{z|z 0≤z 1}
  let K2:=axisNormalSwapIso ⁻¹' K1
  have hDm:MeasurableSet D:=physicalDensityQuarterWindow_measurable _
  have hK1m:MeasurableSet K1:=hDm.inter (isClosed_le
    (EuclideanSpace.proj (0:Fin 2)).continuous (EuclideanSpace.proj (1:Fin 2)).continuous).measurableSet
  have hK2m:MeasurableSet K2:=axisNormalSwapIso.continuous.measurable hK1m
  have hswap(z:E₂):axisNormalSwapIso (axisNormalSwapIso z)=z:=by ext i;fin_cases i <;> rfl
  have hK2D:K2⊆D:=by
    intro z hz
    have H0:=axisNormalSwapIso_mem_quarter (show axisNormalSwapIso z∈D from hz.1)
    rwa [hswap] at H0
  have hcover:K1∪K2=D:=by
    apply le_antisymm (union_subset inter_subset_left hK2D)
    intro z hz
    by_cases H0:z 0≤z 1
    · exact Or.inl ⟨hz,H0⟩
    · exact Or.inr ⟨axisNormalSwapIso_mem_quarter hz,le_of_not_ge H0⟩
  have hKD:K1⊆closedBall (0:E₂) (R/2):=fun _ hz=>hz.1.1
  let dV:=fun z=>‖fderiv ℝ v z‖
  let dS:=fun z=>‖fderiv ℝ (ell∘axisNormalSwapIso) z‖
  have ⟨hV1,hVM⟩:=HC Vp h dV K1 hsource (measurable_fderiv ℝ _).norm
    (fun _=>norm_nonneg _) hK1m hKD (fun z hz hr=>⟨(hpoint z hz.1 hz.2 hr).1,(hpoint z hz.1 hz.2 hr).2.1⟩)
  have ⟨hS1,hSM⟩:=HC (Vp∘axisNormalSwapIso) (h∘axisNormalSwapIso) dS K1 hsourceS
    (measurable_fderiv ℝ _).norm (fun _=>norm_nonneg _) hK1m hKD
    (fun z hz hr=>⟨(hpoint z hz.1 hz.2 hr).2.2.1,(hpoint z hz.1 hz.2 hr).2.2.2⟩)
  have hDsub:D⊆physicalDensityQuarterWindow R:=by
    intro z hz
    exact ⟨closedBall_subset_closedBall (by linarith) hz.1,hz.2⟩
  have qs:ContDiff ℝ ∞ q:=(cornerPhysicalDensityProfile_smooth S right north).comp euclideanPlane.contDiff
  have vs:ContDiff ℝ ∞ v:=(cornerPhysicalVLog_smooth S right north).comp euclideanPlane.contDiff
  have hDiff(z:E₂)(hz:z∈D):DifferentiableAt ℝ (fun w=>Real.log (q w)) z:=
    (((qs.differentiable (by simp) z).hasFDerivAt).log (hqd z (hDsub hz)).1.ne').differentiableAt
  have hEd(z:E₂)(hz:z∈D):DifferentiableAt ℝ ell z:=(hDiff z hz).sub (vs.differentiable (by simp) z)
  let dE:=fun z=>‖fderiv ℝ ell z‖
  have heq:EqOn ((fun z=>dS z^4)∘axisNormalSwapIso) (fun z=>dE z^4) K2:=by
    intro z hz
    change ‖fderiv ℝ (ell∘axisNormalSwapIso) (axisNormalSwapIso z)‖^4=‖fderiv ℝ ell z‖^4
    rw [axisNormalSwapIso_fderiv_norm (by rw [hswap]; exact hEd z (hK2D hz)),hswap]
  have hemb:MeasurableEmbedding (axisNormalSwapIso:E₂→E₂):=
    axisNormalSwapIso.toHomeomorph.measurableEmbedding
  have hIcomp:IntegrableOn ((fun z=>dS z^4)∘axisNormalSwapIso) K2:=
    (axisNormalSwapIso.measurePreserving.integrableOn_comp_preimage hemb).2 hS1
  have hE2:IntegrableOn (fun z=>dE z^4) K2:=hIcomp.congr_fun heq hK2m
  have hEM:(∫z in K2,dE z^4)≤C:=by
    rw [←setIntegral_congr_fun hK2m heq]
    change (∫z in axisNormalSwapIso ⁻¹' K1,(fun y=>dS y^4) (axisNormalSwapIso z))≤C
    rw [←hemb.setIntegral_map (fun z=>dS z^4) K1,axisNormalSwapIso.measurePreserving.map_eq]
    exact hSM
  obtain ⟨hH4,hHM⟩:=flat_fourth_of_fifth (R:=R) hNH hsource.drift_measurable hsource.drift_nonneg hsource.drift_moment
  have hK2ball:K2⊆ball (0:E₂) R:=fun z hz=>closedBall_subset_ball (by linarith) (hK2D hz).1
  have hHM2:(∫z in K2,h z^4)≤V:=
    (setIntegral_mono_set hH4 (Eventually.of_forall fun z=>pow_nonneg (hsource.drift_nonneg z) _) hK2ball.eventuallySubset).trans hHM
  have hDr(z:E₂)(hz:z∈K2):dV z≤h z+dE z:=by
    have hD:=hK2D hz
    have E:fderiv ℝ ell z=fderiv ℝ (fun w=>Real.log (q w)) z-fderiv ℝ v z:=
      ((hDiff z hD).hasFDerivAt.sub (vs.differentiable (by simp) z).hasFDerivAt).fderiv
    have E':fderiv ℝ v z=fderiv ℝ (fun w=>Real.log (q w)) z-fderiv ℝ ell z:=by rw [E];abel
    dsimp[dV,dE]
    have hh:‖fderiv ℝ (fun w=>Real.log (q w)) z‖=h z:=(hqd z (hDsub hD)).2
    rw [E',←hh]
    exact norm_sub_le _ _
  have hDp(z:E₂)(hz:z∈K2):dV z^4≤16*(h z^4+dE z^4):=
    (pow_le_pow_left₀ (norm_nonneg _) (hDr z hz) _).trans
      (nonnegative_add_fourth (hsource.drift_nonneg z) (norm_nonneg _))
  have hDomI:IntegrableOn (fun z=>16*(h z^4+dE z^4)) K2:=
    ((hH4.mono_set hK2ball).add hE2).const_mul _
  have hV2:IntegrableOn (fun z=>dV z^4) K2:=by
    refine hDomI.mono' (((measurable_fderiv ℝ v).norm.pow_const 4).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hK2m] with z hz
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hDp z hz
  have hVM2:(∫z in K2,dV z^4)≤16*(V+C):=by
    have Hm:=setIntegral_mono_on hV2 hDomI hK2m hDp
    rw [integral_const_mul,integral_add (hH4.mono_set hK2ball) hE2] at Hm
    exact Hm.trans (mul_le_mul_of_nonneg_left (add_le_add hHM2 hEM) (by norm_num))
  have hVD:IntegrableOn (fun z=>dV z^4) D:=by rw [←hcover];exact hV1.union hV2
  refine ⟨hVD,?_⟩
  have hsplit:K1∪(K2\K1)=D:=by rw [union_sdiff_self,hcover]
  change (∫z in D,dV z^4)≤K
  rw [←hsplit,setIntegral_union disjoint_sdiff_right (hK2m.diff hK1m) hV1 (hV2.mono_set sdiff_subset)]
  have Hm:(∫z in K2\K1,dV z^4)≤∫z in K2,dV z^4:=
    setIntegral_mono_set hV2 (Eventually.of_forall fun _=>pow_nonneg (norm_nonneg _) _) sdiff_subset.eventuallySubset
  exact add_le_add hVM (Hm.trans hVM2)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
