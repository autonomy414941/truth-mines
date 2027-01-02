/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualOrdinaryLambdaL4
import all TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxialLiftL1
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalDensity
import Mathlib.Tactic

/-! # Conditional physical half-window cover for the fourth gradient

The actual ordinary-axis moment is already available. The only
remaining input here is the actual corner quarter-window moment.
Genuine affine coordinate changes, the horizontal even reflection,
and the uniform physical modulus floor give one fixed radius at
every longitudinal center. The corner estimate is not inferred.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped ENNReal ContDiff Topology
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem fourth_moment_pullback (e:E₂≃ᵐ E₂)
    (he:MeasurePreserving e volume volume){D K:Set E₂}(hD:MeasurableSet D)
    (hsub:MapsTo e D K)(F H:E₂→ℝ)(hF0:∀z,0≤F z)
    (hI:IntegrableOn F K)(hEq:EqOn H (F∘e) D){M:ℝ}(hM:(∫z in K,F z)≤M):
    IntegrableOn H D ∧ (∫z in D,H z)≤M:=by
  have hIp:IntegrableOn (F∘e) (e ⁻¹' K):=
    (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hI
  have hId:IntegrableOn (F∘e) D:=hIp.mono_set hsub
  have hEqI:(∫z in e ⁻¹' K,(F∘e) z)=∫z in K,F z:=by
    change (∫z in e ⁻¹' K,F (e z))=_
    rw [←e.measurableEmbedding.setIntegral_map F K,he.map_eq]
  refine ⟨hId.congr_fun hEq.symm hD,?_⟩
  rw [setIntegral_congr_fun hD hEq]
  have hsub':D⊆e ⁻¹' K:=hsub
  exact (setIntegral_mono_set hIp (Eventually.of_forall (fun z=>hF0 _))
    hsub'.eventuallySubset).trans (hEqI.le.trans hM)

private theorem horizon_affine_gradient_norm {f:E₂→ℝ}(hf:ContDiff ℝ ∞ f)
    (a:ℝ)(flip:Bool)(z:E₂):
    ‖fderiv ℝ (f∘horizonAffine a 0 flip) z‖=‖fderiv ℝ f (horizonAffine a 0 flip z)‖:=by
  have E:=horizonAffine_gradSq a 0 flip (f:=f) (z:=z) (hf.differentiable (by simp) _)
  rw [←gradientMagnitude_sq_eq_gradSq,←gradientMagnitude_sq_eq_gradSq] at E
  change ‖fderiv ℝ (f∘horizonAffine a 0 flip) z‖^2=
    ‖fderiv ℝ f (horizonAffine a 0 flip z)‖^2 at E
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt E

private theorem horizon_affine_origin_norm (flip:Bool)(z:E₂):
    ‖horizonAffine 0 0 flip z‖=‖z‖:=by
  have H:=horizonAffine_coords 0 0 flip z
  have E:‖horizonAffine 0 0 flip z‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two,H.1,H.2]
    cases flip <;> simp [Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (horizonAffine 0 0 flip z),norm_nonneg z]

private theorem horizon_affine_norm_bound {a:ℝ}(ha:0≤a)(flip:Bool)(z:E₂):
    ‖horizonAffine a 0 flip z‖≤a+‖z‖:=by
  have E:horizonAffine a 0 flip z=microscopicEuclidean (a,0)+horizonAffine 0 0 flip z:=by
    unfold horizonAffine
    have H:microscopicEuclidean (0,0)=0:=by ext i;fin_cases i <;> rfl
    rw [H,zero_add]
  rw [E]
  refine (norm_add_le _ _).trans ?_
  rw [horizon_affine_origin_norm]
  have H:‖microscopicEuclidean (a,0)‖≤a:=by
    simpa only [abs_of_nonneg ha,abs_zero,add_zero] using microscopicEuclidean_norm_le (a,0)
  exact add_le_add H le_rfl

private theorem packed_axis_v_germ (S:Space)(north:Bool)(c:ℝ){z:E₂}(hz:|z 1|<1/4):
    nativeUnitWindowAxialLog S north c=ᶠ[𝓝 z]
      (fun w:E₂=>axisPhysicalVLog S north c (w 0,w 1))∘axisNormalSwapIso:=by
  let U:Set E₂:={w| |w 1|<1/4}
  have hU:IsOpen U:=isOpen_lt (EuclideanSpace.proj (1:Fin 2)).continuous.abs continuous_const
  filter_upwards [hU.mem_nhds hz] with w hw
  have HH:axisNormalSwapIso w=microscopicEuclidean (w 1,w 0):=by
    rw [axisNormalSwapIso_apply,axisNormalSwap_apply]
  have E:=actual_axis_v_match S north c (w 1,w 0) (le_of_lt hw)
  change nativeUnitWindowAxialLog S north c w=
    axisPhysicalVLog S north c ((axisNormalSwapIso w) 0,(axisNormalSwapIso w) 1)
  rw [HH]
  change nativeUnitWindowAxialLog S north c w=axisPhysicalVLog S north c (w 1,w 0)
  rw [E]
  congr 1
  ext i;fin_cases i <;> rfl

private theorem packed_axis_v_gradient_norm (S:Space)(north:Bool)(c:ℝ){z:E₂}(hz:|z 1|<1/4):
    ‖fderiv ℝ (nativeUnitWindowAxialLog S north c) z‖=
      ‖fderiv ℝ (fun w:E₂=>axisPhysicalVLog S north c (w 0,w 1)) (axisNormalSwapIso z)‖:=by
  let f:=fun w:E₂=>axisPhysicalVLog S north c (w 0,w 1)
  have hf:ContDiff ℝ ∞ f:=(axisPhysicalVLog_smooth S north c).comp euclideanPlane.contDiff
  let e:=axisNormalSwapIso
  have he: nativeUnitWindowAxialLog S north c=ᶠ[𝓝 z]f∘e:=packed_axis_v_germ S north c hz
  rw [he.fderiv_eq]
  change ‖fderiv ℝ (f∘e.toContinuousLinearMap) z‖=‖fderiv ℝ f (e z)‖
  rw [fderiv_comp z (hf.differentiable (by simp) _) e.toContinuousLinearMap.differentiableAt,
    e.toContinuousLinearMap.fderiv]
  change ‖(fderiv ℝ f (e z)).comp (e:E₂→L[ℝ]E₂)‖=_
  rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

private theorem packed_corner_v_germ (S:Space)(right north:Bool)(c:ℝ){z:E₂}(hz:|z 1|<1/4):
    let a:=if right then S.μ*Real.pi-c else c
    nativeUnitWindowAxialLog S north c=ᶠ[𝓝 z]
      (fun w:E₂=>cornerPhysicalVLog S right north (w 0,w 1))∘horizonAffine a 0 right:=by
  intro a
  let U:Set E₂:={w| |w 1|<1/4}
  have hU:IsOpen U:=isOpen_lt (EuclideanSpace.proj (1:Fin 2)).continuous.abs continuous_const
  filter_upwards [hU.mem_nhds hz] with w hw
  let e:=horizonAffine a 0 right
  have hcoord:=horizonAffine_coords a 0 right w
  have h1:(e w) 1=w 1:=by simpa only [zero_add] using hcoord.2
  have hOrb:cornerPhysicalOrbit S right north ((e w) 0,(e w) 1)=nativeOpenAxisChart S north c w:=by
    rw [cornerPhysicalOrbit_coords,nativeOpenAxisChart_coords]
    change _= ((c+w 0)/S.μ,if north then w 1 else Real.pi-w 1)
    rw [h1]
    change (if right then Real.pi-(e w) 0/S.μ else (e w) 0/S.μ,
      if north then w 1 else Real.pi-w 1)=_
    rw [show (e w) 0=a+(if right then -w 0 else w 0) from hcoord.1]
    cases right <;> simp [a]
    field_simp [S.μ_pos.ne']
    ring
  have hs:0<sineRatio (w 1):=by
    rw [←cornerPositiveSineRatio_eq (le_of_lt hw)]
    exact cornerPositiveSineRatio_pos _
  change nativeUnitWindowAxialLog S north c w=cornerPhysicalVLog S right north ((e w) 0,(e w) 1)
  unfold nativeUnitWindowAxialLog regularLogV cornerPhysicalVLog
  rw [hOrb,h1,cornerPositiveSineRatio_eq (le_of_lt hw),Real.log_mul hs.ne' (vProfile_pos S _).ne']
  ring

private theorem packed_corner_v_gradient_norm (S:Space)(right north:Bool)(c:ℝ){z:E₂}(hz:|z 1|<1/4):
    let a:=if right then S.μ*Real.pi-c else c
    let f:=fun w:E₂=>cornerPhysicalVLog S right north (w 0,w 1)
    ‖fderiv ℝ (nativeUnitWindowAxialLog S north c) z‖=
      ‖fderiv ℝ f (horizonAffine a 0 right z)‖:=by
  intro a f
  have hf:ContDiff ℝ ∞ f:=(cornerPhysicalVLog_smooth S right north).comp euclideanPlane.contDiff
  have E:nativeUnitWindowAxialLog S north c=ᶠ[𝓝 z]f∘horizonAffine a 0 right:=
    packed_corner_v_germ S right north c hz
  rw [E.fderiv_eq]
  exact horizon_affine_gradient_norm hf a right z

/-- The actual horizontal even continuation of the corner moment.
The two closed quarters may overlap on the null vertical diameter;
the nonnegative union estimate requires no disjointness premise. -/
theorem cornerPhysicalVLog_signed_half_fourth (S:Space)(right north:Bool){Rc Kc:ℝ}(_hRc:0<Rc)(hKc:0≤Kc)
    (hC:let f:=fun z:E₂=>cornerPhysicalVLog S right north (z 0,z 1)
      IntegrableOn (fun z=>‖fderiv ℝ f z‖^4) (physicalDensityQuarterWindow Rc) ∧
      (∫ z in physicalDensityQuarterWindow Rc,‖fderiv ℝ f z‖^4)≤Kc):
    let f:=fun z:E₂=>cornerPhysicalVLog S right north (z 0,z 1)
    let D:=closedBall (0:E₂) Rc∩{z|0≤z 1}
    IntegrableOn (fun z=>‖fderiv ℝ f z‖^4) D∧(∫z in D,‖fderiv ℝ f z‖^4)≤2*Kc:=by
  intro f D
  let K:=physicalDensityQuarterWindow Rc
  let A:=D∩{z|z 0≤0}
  let e:=horizonAffineEquiv 0 0 true
  let F:=fun z=>‖fderiv ℝ f z‖^4
  have fs:ContDiff ℝ ∞ f:=(cornerPhysicalVLog_smooth S right north).comp euclideanPlane.contDiff
  have F0:∀z,0≤F z:=fun _=>pow_nonneg (norm_nonneg _) _
  have hD:MeasurableSet D:=measurableSet_closedBall.inter
    (isClosed_le continuous_const (EuclideanSpace.proj (1:Fin 2)).continuous).measurableSet
  have hA:MeasurableSet A:=hD.inter
    (isClosed_le (EuclideanSpace.proj (0:Fin 2)).continuous continuous_const).measurableSet
  have hmap:MapsTo e A K:=by
    intro z hz
    have H:=horizonAffine_coords 0 0 true z
    change horizonAffine 0 0 true z∈K
    refine ⟨?_,?_⟩
    · rw [mem_closedBall,dist_zero_right,horizon_affine_origin_norm]
      simpa only [dist_zero_right] using mem_closedBall.mp hz.1.1
    · change 0≤(horizonAffine 0 0 true z) 0∧0≤(horizonAffine 0 0 true z) 1
      rw [H.1,H.2]
      simp only [ite_true,zero_add]
      exact ⟨neg_nonneg.mpr (show z 0≤0 from hz.2),hz.1.2⟩
  have hEven:f∘horizonAffine 0 0 true=f:=by
    funext z
    have H:=horizonAffine_coords 0 0 true z
    change cornerPhysicalVLog S right north
      ((horizonAffine 0 0 true z) 0,(horizonAffine 0 0 true z) 1)=_
    rw [H.1,H.2]
    simpa only [ite_true,zero_add] using (cornerPhysicalVLog_even S right north).1 (z 0) (z 1)
  have hEq:EqOn F (F∘e) A:=by
    intro z hz
    change ‖fderiv ℝ f z‖^4=‖fderiv ℝ f (horizonAffine 0 0 true z)‖^4
    have J:=horizon_affine_gradient_norm fs 0 true z
    rw [hEven] at J
    rw [J]
  obtain ⟨hI,hM⟩:=fourth_moment_pullback e (horizonAffine_preserving 0 0 true)
    hA hmap F F F0 hC.1 hEq hC.2
  have hID:IntegrableOn F D:=((fs.continuous_fderiv (by simp)).norm.pow 4).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:E₂) Rc) |>.mono_set inter_subset_left
  have hcover:D⊆K∪A:=by
    intro z hz
    by_cases h0:0≤z 0
    · exact Or.inl ⟨hz.1,h0,hz.2⟩
    · exact Or.inr ⟨hz,le_of_not_ge h0⟩
  have H:(∫⁻ z in D,ENNReal.ofReal (F z))≤
      (∫⁻ z in K,ENNReal.ofReal (F z))+(∫⁻ z in A,ENNReal.ofReal (F z)):=
    (lintegral_mono_set hcover).trans (lintegral_union_le _ _ _)
  rw [←ofReal_integral_eq_lintegral_ofReal hID (Eventually.of_forall F0),
    ←ofReal_integral_eq_lintegral_ofReal hC.1 (Eventually.of_forall F0),
    ←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall F0)] at H
  have H':ENNReal.ofReal (∫z in D,F z)≤ENNReal.ofReal (2*Kc):=by
    refine H.trans ?_
    rw [show 2*Kc=Kc+Kc by ring,ENNReal.ofReal_add hKc hKc]
    exact add_le_add (ENNReal.ofReal_le_ofReal hC.2) (ENNReal.ofReal_le_ofReal hM)
  exact ⟨hID,(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 H'⟩

/-- The real physical upper half-window estimate conditional only
on the common actual corner quarter-window moment. -/
theorem fixedSpin_unitWindow_axial_gradient_fourth_of_corner {Λ J A δ Rc Kc:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hRc:0<Rc)(hKc:0≤Kc)
    (hCorner:∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀right north:Bool,
      let f:=fun z:E₂=>cornerPhysicalVLog S right north (z 0,z 1)
      IntegrableOn (fun z=>‖fderiv ℝ f z‖^4) (physicalDensityQuarterWindow Rc)∧
      (∫z in physicalDensityQuarterWindow Rc,‖fderiv ℝ f z‖^4)≤Kc):
    ∃RF>0,∃NF≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→
      S.horizonAreaRight≤A→∀(north:Bool)(c:ℝ),c∈Icc 0 (S.μ*Real.pi)→
      let D:=flatUpperHalfDisk RF
      let f:=nativeUnitWindowAxialLog S north c
      IntegrableOn (fun z=>‖fderiv ℝ f z‖^4) D∧(∫z in D,‖fderiv ℝ f z‖^4)≤NF:=by
  obtain ⟨margin,hm,hmcap,Ra,hRa,hRam,hRa16,Ka,hKa,Ha⟩:=
    fixedSpin_axis_physical_regular_log_gradient_fourth_bound (A:=A) hΛ hJ hδ hδπ
      (Rcap:=Rc/32) (by positivity)
  obtain ⟨ε,hε,Hfloor⟩:=fixedSpin_modulus_floor hΛ hJ
  let RF:=min Ra (min (Rc/16) (min (ε/8) (1/8)))
  have hRF:0<RF:=by dsimp[RF];positivity
  have hRFra:RF≤Ra:=min_le_left _ _
  have hRFrc:RF≤Rc/16:=(min_le_right _ _).trans (min_le_left _ _)
  have hRFε:RF≤ε/8:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRF8:RF≤1/8:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let NF:=max Ka (2*Kc)
  refine ⟨RF,hRF,NF,hKa.trans (le_max_left _ _),?_⟩
  intro S T hS hT hAl hAr north c hc D f
  let L:=S.μ*Real.pi
  have hspin:actualSpin S=J:=(T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).trans hT
  have hL:ε≤L:=Hfloor S hS hspin
  have hRFL:RF≤L/8:=by linarith
  have hD:MeasurableSet D:=flatUpperHalfDisk_measurable RF
  have hband(z:E₂)(hz:z∈D):|z 1|<1/4:=by
    have H:=microscopic_coordinate_abs_le z 1
    linarith [mem_ball_zero_iff.mp hz.1]
  have hNear:∀right:Bool,(if right then L-c else c)≤4*margin→
      IntegrableOn (fun z=>‖fderiv ℝ f z‖^4) D∧(∫z in D,‖fderiv ℝ f z‖^4)≤NF:=by
    intro right hr
    let a:=if right then L-c else c
    have ha:0≤a:=by cases right <;> simp [a,L,hc.1,sub_nonneg.mpr hc.2]
    let e:=horizonAffineEquiv a 0 right
    let F:=fun z:E₂=>‖fderiv ℝ (fun w:E₂=>cornerPhysicalVLog S right north (w 0,w 1)) z‖^4
    let K:=closedBall (0:E₂) Rc∩{z|0≤z 1}
    have F0:∀z,0≤F z:=fun _=>pow_nonneg (norm_nonneg _) _
    obtain ⟨hI,hM⟩:=cornerPhysicalVLog_signed_half_fourth S right north hRc hKc
      (hCorner S T hS hT hAl hAr right north)
    have hMap:MapsTo e D K:=by
      intro z hz
      have H:=horizon_affine_norm_bound ha right z
      change horizonAffine a 0 right z∈K
      refine ⟨mem_closedBall.mpr (by rw [dist_zero_right];linarith [H,mem_ball_zero_iff.mp hz.1,hr,hmcap,hRFrc]),
        ?_⟩
      change 0≤(horizonAffine a 0 right z) 1
      rw [(horizonAffine_coords a 0 right z).2,zero_add]
      exact (show 0<z 1 from hz.2).le
    have hEq:EqOn (fun z=>‖fderiv ℝ f z‖^4) (F∘e) D:=by
      intro z hz
      change ‖fderiv ℝ f z‖^4=‖fderiv ℝ
        (fun w:E₂=>cornerPhysicalVLog S right north (w 0,w 1)) (horizonAffine a 0 right z)‖^4
      rw [packed_corner_v_gradient_norm S right north c (hband z hz)]
    exact fourth_moment_pullback e (horizonAffine_preserving a 0 right) hD hMap
      F _ F0 hI hEq (hM.trans (le_max_right _ _))
  by_cases hcl:4*margin≤c
  · by_cases hcr:c+4*margin≤L
    · let K:=ball (0:E₂) Ra∩{z|0≤z 0}
      let e:=axisNormalSwapIso.toMeasurableEquiv
      let F:=fun z:E₂=>‖fderiv ℝ (fun w:E₂=>axisPhysicalVLog S north c (w 0,w 1)) z‖^4
      have F0:∀z,0≤F z:=fun _=>pow_nonneg (norm_nonneg _) _
      obtain ⟨_,_,hI,hM⟩:=Ha S T hS hT hAl hAr north c hcl hcr
      have hMap:MapsTo e D K:=by
        intro z hz
        change axisNormalSwapIso z∈K
        refine ⟨?_,?_⟩
        · rw [mem_ball_zero_iff,axisNormalSwapIso.norm_map]
          exact (mem_ball_zero_iff.mp hz.1).trans_le hRFra
        · rw [axisNormalSwapIso_apply,axisNormalSwap_apply]
          change 0≤z 1
          exact (show 0<z 1 from hz.2).le
      have hEq:EqOn (fun z=>‖fderiv ℝ f z‖^4) (F∘e) D:=by
        intro z hz
        change ‖fderiv ℝ f z‖^4=‖fderiv ℝ
          (fun w:E₂=>axisPhysicalVLog S north c (w 0,w 1)) (axisNormalSwapIso z)‖^4
        rw [packed_axis_v_gradient_norm S north c (hband z hz)]
      exact fourth_moment_pullback e axisNormalSwapIso.measurePreserving hD hMap F _ F0 hI hEq
        (hM.trans (le_max_left _ _))
    · exact hNear true (by simp only [ite_true];linarith)
  · exact hNear false (by simp only [Bool.false_eq_true,ite_false];linarith)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
