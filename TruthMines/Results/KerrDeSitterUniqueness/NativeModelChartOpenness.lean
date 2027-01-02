/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderNonmodelContinuation
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMeanZeroChartRigidity
public import Mathlib.Topology.Order.IntermediateValue

/-! # Local openness of the actual model image

The genuine all-background augmented-map uniqueness theorem applies to
any mean-matched realized chart. A continuous realized model curve whose
left area is strictly decreasing supplies a local representative at each
nearby prescribed area, by the ordinary intermediate value theorem.
This proves relative openness in the realized mean-zero chart space,
including at a confluent parameter, under precisely these curve inputs.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 350000

open Set Filter
open scoped NNReal ContDiff Topology
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α

/-- Every actual native chart of the same fixed reference mean is a
zero for the fixed-background augmented map with vanishing auxiliary
coefficients, independently of the fixed correction-column data. -/
theorem nativeHolderAugmentedMap_zero_of_mean_equal {F₀:RegularTrialFields}{μ₀:ℝ}
    (C:(j:Fin 3)→HolderCornerFixedData F₀ μ₀ j.succ)
    (hα:0<α)(ha:α≤1)(S:Space)(T:GlobalTwist S)(r₀:X)
    (hmean:rectangleIntegralCLM (nativeHolderFields (n:=m+2) ha S T 0)=rectangleIntegralCLM r₀):
    let u:=nativeHolderFields (n:=m+2) ha S T
    holderAugmentedMap C hα ha S.Λ T.J r₀ ((u,(S.μ⁻¹,0)),S.horizonAreaLeft)=0:=by
  let u:=nativeHolderFields (n:=m+2) ha S T
  dsimp only
  rw [holderAugmentedMap_beta_zero,nativeHolderRegularResidual_zero]
  have hB:holderBoundaryRows ha r₀ (u,S.horizonAreaLeft)=
      holderBoundaryRows ha (u 0) (u,S.horizonAreaLeft):=by
    funext i
    fin_cases i
    · rfl
    · rfl
    · change rectangleIntegralCLM (u 0-r₀)=rectangleIntegralCLM (u 0-u 0)
      rw [map_sub,map_sub,hmean]
    · rfl
  rw [hB,nativeHolderBoundaryRows_zero]
  rfl

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

open TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
open TruthMines.Results.KerrDeSitterUniqueness.TimeScale

namespace TruthMines.Results.KerrDeSitterUniqueness

private abbrev halfHolder : ℝ≥0 := 1/2
private abbrev ChartFields := Fin 4→EvenPeriodic2 5 halfHolder
private abbrev AuxUnknown := ChartFields×(ℝ×(Fin 3→ℝ))
private abbrev AugmentedInput := AuxUnknown×ℝ

private theorem half_pos' : 0<halfHolder := by norm_num [halfHolder]
private theorem half_lt_one' : halfHolder<1 := by norm_num [halfHolder]

private def chartLeftArea : MeanZeroHolderSpace→ℝ:=
  ((fun z:EvenPeriodic2 5 halfHolder×EvenPeriodic2 5 halfHolder=>
    holderHorizonArea half_lt_one'.le 0 z.1 z.2) ∘ (fun u:ChartFields=>(u 1,u 2))) ∘
    (fun z:MeanZeroHolderSpace=>z.1)

private def chartLift (z:MeanZeroHolderSpace):AugmentedInput:=
  ((z.1,(z.2,0)),chartLeftArea z)

set_option backward.isDefEq.respectTransparency true in
private theorem chartLeftArea_continuous : Continuous chartLeftArea:=by
  have h₀:Continuous (fun z:MeanZeroHolderSpace=>z.1):=continuous_fst
  have h₁:Continuous (fun u:ChartFields=>u (1:Fin 4)):=continuous_apply 1
  have h₂:Continuous (fun u:ChartFields=>u (2:Fin 4)):=continuous_apply 2
  have hpair:Continuous (fun u:ChartFields=>(u 1,u 2)):=h₁.prodMk h₂
  have hA:Continuous (fun z:EvenPeriodic2 5 halfHolder×EvenPeriodic2 5 halfHolder=>
      holderHorizonArea half_lt_one'.le 0 z.1 z.2):=
    (holderHorizonArea_smooth (m:=5) (α:=halfHolder) half_lt_one'.le 0).continuous
  unfold chartLeftArea
  exact (hA.comp hpair).comp h₀

private theorem chartLift_continuous : Continuous chartLift:=
  (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).prodMk chartLeftArea_continuous

private theorem chartLeftArea_actual (R:Space)(Q:GlobalTwist R):
    chartLeftArea (meanZeroHolderChart R Q)=R.horizonAreaLeft:=
  (nativeHolderArea_eq_areas (n:=5) half_lt_one'.le (meanZeroNormalize R) (meanZeroTwist R Q)).1.trans
    (rescale_areaLeft R (meanZeroScale_pos R))

private theorem chartLift_actual (R:Space)(Q:GlobalTwist R):
    chartLift (meanZeroHolderChart R Q)=
      ((nativeHolderFields (n:=5) half_lt_one'.le (meanZeroNormalize R) (meanZeroTwist R Q),
        ((meanZeroNormalize R).μ⁻¹,0)),(meanZeroNormalize R).horizonAreaLeft):=by
  unfold chartLift
  have e:(meanZeroNormalize R).horizonAreaLeft=R.horizonAreaLeft:=rescale_areaLeft R (meanZeroScale_pos R)
  rw [chartLeftArea_actual,e]
  rfl

private theorem normalizedChart_augmented_zero {F₀:RegularTrialFields}{μ₀:ℝ}
    (C:(j:Fin 3)→HolderCornerFixedData F₀ μ₀ j.succ)
    (S:Space)(T:GlobalTwist S)(R:Space)(Q:GlobalTwist R)
    (hΛ:R.Λ=S.Λ)(hJ:Q.J=T.J):
    let S₀:=meanZeroNormalize S
    let T₀:=meanZeroTwist S T
    let u₀:=nativeHolderFields (n:=5) half_lt_one'.le S₀ T₀
    holderAugmentedMap (m:=3) C half_pos' half_lt_one'.le S₀.Λ T₀.J (u₀ 0)
      (chartLift (meanZeroHolderChart R Q))=0:=by
  dsimp only
  let R₀:=meanZeroNormalize R
  let Q₀:=meanZeroTwist R Q
  let S₀:=meanZeroNormalize S
  let T₀:=meanZeroTwist S T
  let u₀:=nativeHolderFields (n:=5) half_lt_one'.le S₀ T₀
  have hmean:rectangleIntegralCLM (nativeHolderFields (n:=5) half_lt_one'.le R₀ Q₀ 0)=
      rectangleIntegralCLM (u₀ 0):=
    (meanZeroHolderChart_mean R Q).trans (meanZeroHolderChart_mean S T).symm
  have H:=nativeHolderAugmentedMap_zero_of_mean_equal (m:=3) C half_pos' half_lt_one'.le R₀ Q₀ (u₀ 0) hmean
  have eΛ:R₀.Λ=S₀.Λ:=hΛ
  have eJ:Q₀.J=T₀.J:=hJ
  change holderAugmentedMap (m:=3) C half_pos' half_lt_one'.le S₀.Λ T₀.J (u₀ 0)
    (chartLift (meanZeroHolderChart R Q))=0
  rw [chartLift_actual,←eΛ,←eJ]
  exact H

/-- Local uniqueness by the literal left area among actual same-charge
normalized charts. This is the original native IFT, restricted to its
genuine zero set with a common mean. -/
private theorem native_chart_local_area_injective (S:Space)(T:GlobalTwist S)(hJ:T.J≠0):
    ∃ O:Set MeanZeroHolderSpace,IsOpen O∧meanZeroHolderChart S T∈O∧
      ∀ R:Space,∀ Q:GlobalTwist R,∀ R':Space,∀ Q':GlobalTwist R',
        R.Λ=S.Λ→Q.J=T.J→R'.Λ=S.Λ→Q'.J=T.J→
        meanZeroHolderChart R Q∈O→meanZeroHolderChart R' Q'∈O→
        chartLeftArea (meanZeroHolderChart R Q)=chartLeftArea (meanZeroHolderChart R' Q')→
        meanZeroHolderChart R Q=meanZeroHolderChart R' Q':=by
  let S₀:=meanZeroNormalize S
  let T₀:=meanZeroTwist S T
  let u₀:=nativeHolderFields (n:=5) half_lt_one'.le S₀ T₀
  let C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S₀ T₀) S₀.μ j.succ:=
    fun j=>Classical.choice (holderCornerFixedData_exists (nativeRegularFields S₀ T₀) S₀.μ_pos.ne' j.succ)
  have hTne:T₀.J≠0:=hJ
  have hSpin:actualSpin S₀=T₀.J:=T₀.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have hidx:=nativeHorizonIndexAtMostOne S₀ (by rw [hSpin];exact hTne)
  obtain ⟨ψ,_,_,_,huniq⟩:=nativeHolder_unique_area_branch_all (m:=3) half_pos' half_lt_one' S₀ T₀ C hidx hTne
  let G:=holderAugmentedMap (m:=3) C half_pos' half_lt_one'.le S₀.Λ T₀.J (u₀ 0)
  have hUni:{w:AugmentedInput|G w=0↔ψ w.2=w.1} ∈
      𝓝 (((u₀,(S₀.μ⁻¹,0)),S₀.horizonAreaLeft):AugmentedInput):=huniq
  obtain ⟨U,hsub,hU,hpU⟩:=mem_nhds_iff.mp hUni
  refine ⟨chartLift ⁻¹' U,hU.preimage chartLift_continuous,?_,?_⟩
  · change chartLift (meanZeroHolderChart S T)∈U
    rw [chartLift_actual]
    exact hpU
  · intro R Q R' Q' hΛ hJ' hΛ' hJ'' hR hR' harea
    have hzero:G (chartLift (meanZeroHolderChart R Q))=0:=
      normalizedChart_augmented_zero C S T R Q hΛ hJ'
    have hzero':G (chartLift (meanZeroHolderChart R' Q'))=0:=
      normalizedChart_augmented_zero C S T R' Q' hΛ' hJ''
    have h1:(ψ (chartLift (meanZeroHolderChart R Q)).2)=(chartLift (meanZeroHolderChart R Q)).1:=
      (hsub hR).mp hzero
    have h2:(ψ (chartLift (meanZeroHolderChart R' Q')).2)=(chartLift (meanZeroHolderChart R' Q')).1:=
      (hsub hR').mp hzero'
    have hparam:(chartLift (meanZeroHolderChart R Q)).2=(chartLift (meanZeroHolderChart R' Q')).2:=harea
    have hc:(chartLift (meanZeroHolderChart R Q)).1=(chartLift (meanZeroHolderChart R' Q')).1:=by
      rw [←h1,←h2,hparam]
    apply Prod.ext
    · exact congrArg (fun w:AuxUnknown=>w.1) hc
    · exact congrArg (fun w:AuxUnknown=>w.2.1) hc

/-- The actual normalized model chart has an open neighborhood in which
every genuine same-charge realization is a model. The parameter interval
must extend to both sides of the chosen parameter. No smoothness of the
curve beyond continuity and the strict area ordering is needed here. -/
theorem native_meanZero_model_chart_neighborhood
    (S:Space)(T:GlobalTwist S)(hJ:T.J≠0)
    {l r d₀:ℝ}(hld:l<d₀)(hdr:d₀<r)
    (Φ:ℝ→MeanZeroHolderSpace)(hΦ:ContinuousOn Φ (Icc l r))
    (hanti:StrictAntiOn (fun d=>holderHorizonArea (m:=5) (α:=(1/2:ℝ≥0))
      (by norm_num) 0 ((Φ d).1 1) ((Φ d).1 2)) (Icc l r))
    (hbase:Φ d₀=meanZeroHolderChart S T)
    (hmodel:∀d∈Icc l r,∃ R:Space,∃ Q:GlobalTwist R,
      R.Λ=S.Λ∧Q.J=T.J∧IsModel R∧meanZeroHolderChart R Q=Φ d):
    ∃ O:Set MeanZeroHolderSpace,IsOpen O∧meanZeroHolderChart S T∈O∧
      ∀ R:Space,∀ Q:GlobalTwist R,R.Λ=S.Λ→Q.J=T.J→
        meanZeroHolderChart R Q∈O→IsModel R:=by
  obtain ⟨U,hU,hbaseU,huniq⟩:=native_chart_local_area_injective S T hJ
  have hΦat:ContinuousAt Φ d₀:=
    hΦ.continuousAt (mem_of_superset (Ioo_mem_nhds hld hdr) Ioo_subset_Icc_self)
  have hnear:{d:ℝ|Φ d∈U}∈𝓝 d₀:=
    hΦat.tendsto.eventually (hU.mem_nhds (show Φ d₀∈U from hbase.symm ▸ hbaseU))
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp hnear
  let η:ℝ:=min (ε/2) (min ((d₀-l)/2) ((r-d₀)/2))
  have hη:0<η:=lt_min (half_pos hε) (lt_min (half_pos (sub_pos.mpr hld)) (half_pos (sub_pos.mpr hdr)))
  have hηε:η<ε:=(min_le_left _ _).trans_lt (half_lt_self hε)
  have hηl:η≤(d₀-l)/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hηr:η≤(r-d₀)/2:=(min_le_right _ _).trans (min_le_right _ _)
  have hI:Icc (d₀-η) (d₀+η)⊆Icc l r:=by
    intro d hd
    exact ⟨by linarith [hd.1],by linarith [hd.2]⟩
  have hIU(d:ℝ)(hd:d∈Icc (d₀-η) (d₀+η)):Φ d∈U:=by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hd.1],by linarith [hd.2]⟩
  have hanti':StrictAntiOn (fun d=>chartLeftArea (Φ d)) (Icc (d₀-η) (d₀+η)):=
    hanti.mono hI
  have hd0:d₀∈Icc (d₀-η) (d₀+η):=⟨by linarith,by linarith⟩
  have hlmem:d₀-η∈Icc (d₀-η) (d₀+η):=⟨le_rfl,by linarith⟩
  have hrmem:d₀+η∈Icc (d₀-η) (d₀+η):=⟨by linarith,le_rfl⟩
  have hlow:chartLeftArea (Φ (d₀+η))<chartLeftArea (Φ d₀):=hanti' hd0 hrmem (by linarith)
  have hhigh:chartLeftArea (Φ d₀)<chartLeftArea (Φ (d₀-η)):=hanti' hlmem hd0 (by linarith)
  let O:=U∩chartLeftArea ⁻¹' Ioo (chartLeftArea (Φ (d₀+η))) (chartLeftArea (Φ (d₀-η)))
  refine ⟨O,hU.inter (isOpen_Ioo.preimage chartLeftArea_continuous),?_,?_⟩
  · exact ⟨hbaseU,hbase ▸ ⟨hlow,hhigh⟩⟩
  · intro R Q hΛ hJ' hmem
    have hcontI:ContinuousOn (fun d=>chartLeftArea (Φ d)) (Icc (d₀-η) (d₀+η)):=
      chartLeftArea_continuous.comp_continuousOn (hΦ.mono hI)
    obtain ⟨d,hd,hdarea⟩:=intermediate_value_Icc' (by linarith : d₀-η≤d₀+η) hcontI
      (show chartLeftArea (meanZeroHolderChart R Q)∈Icc
        (chartLeftArea (Φ (d₀+η))) (chartLeftArea (Φ (d₀-η))) from
          ⟨hmem.2.1.le,hmem.2.2.le⟩)
    obtain ⟨R',Q',hΛ',hJ'',hm,heq⟩:=hmodel d (hI hd)
    have hU':meanZeroHolderChart R' Q'∈U:=heq.symm ▸ hIU d hd
    have haeq:chartLeftArea (meanZeroHolderChart R Q)=chartLeftArea (meanZeroHolderChart R' Q'):=by
      rw [heq]
      exact hdarea.symm
    have hchart:=huniq R Q R' Q' hΛ hJ' hΛ' hJ'' hmem.1 hU' haeq
    exact meanZeroHolderChart_model_of_eq R R' Q Q' (hJ'.trans hJ''.symm) hchart hm

end TruthMines.Results.KerrDeSitterUniqueness
end
