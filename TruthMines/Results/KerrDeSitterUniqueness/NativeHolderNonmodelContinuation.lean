/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderUnconditionalIndexInverse
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMeanZeroHolderChart

/-! # Persistence of non-models in the actual local area step

The closed chart image is used only through a genuine membership test on
the fixed-spin window. The reconstructed implicit branch has its exact
native fourth-order twist chart and preserves the actual mean-zero row.
No continuity of the proof records is required.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 350000
open Set Filter
open scoped NNReal ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
open TruthMines.Results.KerrDeSitterUniqueness.HorizonReversal
open TruthMines.Results.KerrDeSitterUniqueness.TimeScale
open TruthMines.Core.Analysis.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness

/-- The genuine normalized chart can be kept outside a closed set while
the smaller left area increases and the right area decreases. -/
theorem native_local_left_area_step_avoiding_closed_chart
    (S:Space)(T:GlobalTwist S)(hJ:T.J≠0)
    (hmean:rectangleIntegralCLM (nativeHolderFields (n:=5) (α:=(1/2:ℝ≥0))
      (by norm_num) S T 0)=0)
    (hgap:S.horizonAreaLeft<S.horizonAreaRight)
    (M:Set MeanZeroHolderSpace)(hM:IsClosed M)
    (hnot:meanZeroHolderChart S T∉M):
    ∃ S':Space,∃ T':GlobalTwist S',S'.Λ=S.Λ∧T'.J=T.J∧
      meanZeroHolderChart S' T'∉M∧
      S.horizonAreaLeft<S'.horizonAreaLeft∧
      S'.horizonAreaLeft<S'.horizonAreaRight∧
      S'.horizonAreaRight<S.horizonAreaRight:=by
  let α:ℝ≥0:=1/2
  have hα:0<α:=by norm_num [α]
  have ha:α<1:=by norm_num [α]
  let C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T) S.μ j.succ:=
    fun j=>Classical.choice (holderCornerFixedData_exists (nativeRegularFields S T) S.μ_pos.ne' j.succ)
  let X:=EvenPeriodic2 5 α
  let D:=((Fin 4→X)×(ℝ×(Fin 3→ℝ)))
  let V:=((Fin 4→EvenPeriodic2 3 α)×(Fin 4→ℝ))
  let u₀:Fin 4→X:=nativeHolderFields (n:=5) ha.le S T
  let z₀:D:=(u₀,(S.μ⁻¹,0))
  let A₀:=S.horizonAreaLeft
  let L:D→L[ℝ]V:=fderiv ℝ (holderUnknownMap (m:=3) C hα ha.le S.Λ T.J (u₀ 0) A₀) z₀
  have hInv:=nativeHolder_bordered_invertible_nonzeroSpin (m:=3) hα ha S T C hJ
  obtain ⟨ψ,hψ,he,hB⟩:=nativeHolder_local_reconstructed_chart_branch (m:=3)
    (by decide) hα ha S T C hInv
  have hzero:∀ᶠ a in 𝓝 A₀,holderAugmentedMap C hα ha.le S.Λ T.J (u₀ 0) (ψ a,a)=0:=
    hB.mono (fun _ h=>h.2.2.1)
  have hr(p:OrbitPlane):u₀ 0 p=(nativeRegularFields S T).r p:=
    (nativeHolderFields_values (n:=5) ha.le S T p).1
  have ha0(p:OrbitPlane):u₀ 1 p=(nativeRegularFields S T).a p:=
    (nativeHolderFields_values (n:=5) ha.le S T p).2.1
  have hz:∀j,(u₀,S.μ⁻¹)∈holderCornerDomain (m:=3) (C j) ha.le:=
    fun j=>holderCornerDomain_background (m:=3) (C j) ha.le hr ha0 rfl
  have htan:L (deriv ψ A₀)=areaBorderDirection (m:=3) (α:=α):=
    holderUnknownMap_branch_tangent C hα ha.le S.Λ T.J (u₀ 0) z₀ A₀ ψ hψ he hz hzero
  have vs:∀i,ContDiff ℝ ∞ ((deriv ψ A₀).1 i:OrbitPlane→ℝ):=
    nativeHolder_fieldBorder_contDiff_infty (m:=3) hα ha S T C (deriv ψ A₀) (congrArg Prod.fst htan)
  let B:ℝ→ℝ:=fun a=>holderHorizonArea ha.le Real.pi ((ψ a).1 1) ((ψ a).1 2)
  have hB0:B A₀=S.horizonAreaRight:=by
    unfold B A₀
    rw [he]
    exact (nativeHolderArea_eq_areas (n:=5) ha.le S T).2
  have hBder:HasDerivAt B
      (-surfaceGravityProfile S (0,0)/surfaceGravityProfile S (Real.pi,0)) A₀:=
    (nativeHolderBranch_firstLaw (m:=3) hα ha.le S T C ψ hψ he hzero vs).2
  have hd:-surfaceGravityProfile S (0,0)/surfaceGravityProfile S (Real.pi,0)<0:=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (surfaceGravityProfile_pos S (0,0)))
      (surfaceGravityProfile_pos S (Real.pi,0))
  have hgap':A₀<B A₀:=by rw [hB0]; exact hgap
  have hs:=strict_area_step_of_negative_rate hgap' hBder hd
  let z:ℝ→MeanZeroHolderSpace:=fun a=>((ψ a).1,(ψ a).2.1)
  have hz0:z A₀=meanZeroHolderChart S T:=by
    rw [meanZeroHolderChart_eq_native S T hmean]
    unfold z
    rw [he]
  have hzc:ContinuousAt z A₀:=
    hψ.continuousAt.fst.prodMk hψ.continuousAt.snd.fst
  have hav:∀ᶠ a in 𝓝 A₀,z a∉M:=
    hzc.tendsto.eventually (hM.isOpen_compl.mem_nhds (show z A₀∈Mᶜ from hz0.symm ▸ hnot))
  obtain ⟨a,⟨hGood,hStrict⟩,hAvoid⟩:=
    (((hB.filter_mono nhdsWithin_le_nhds).and hs).and (hav.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨_,_,_,_,_,hmean',S',hμ,hΛ,_,_,_,_,hleft,hright,T',hJ',hfields⟩:=hGood
  have hmeanT':rectangleIntegralCLM (nativeHolderFields (n:=5) ha.le S' T' 0)=0:=by
    rw [hfields,hmean']
    exact hmean
  have hchart:meanZeroHolderChart S' T'=z a:=by
    rw [meanZeroHolderChart_eq_native S' T' hmeanT']
    change (nativeHolderFields (n:=5) ha.le S' T',S'.μ⁻¹)=z a
    rw [hfields,hμ,inv_inv]
  refine ⟨S',T',hΛ,hJ',hchart.symm ▸ hAvoid,?_,?_,?_⟩
  · rw [hleft]; exact hStrict.1
  · rw [hleft,hright]; exact hStrict.2.1
  · rw [hright,←hB0]; exact hStrict.2.2

/-- Once the closed model chart criterion is available, the actual upward
left-area step stays non-model in its original fixed-spin window. -/
theorem native_local_left_area_step_nonmodel_of_closed_chart
    {Λ J a b:ℝ}(hJ:J≠0)(M:Set MeanZeroHolderSpace)(hM:IsClosed M)
    (hchar:∀ S:Space,∀ T:GlobalTwist S,fixedSpinWindow Λ J a b S→
      (IsModel S↔meanZeroHolderChart S T∈M))
    (S:Space)(hS:fixedSpinWindow Λ J a b S)(hn:¬IsModel S)
    (hgap:S.horizonAreaLeft<S.horizonAreaRight):
    ∃ S':Space,S'.Λ=Λ∧actualSpin S'=J∧¬IsModel S'∧
      smallerArea S<smallerArea S'∧largerArea S'<largerArea S:=by
  let S₀:=meanZeroNormalize S
  have hS₀:fixedSpinWindow Λ J a b S₀:=(meanZeroNormalize_window_iff S Λ J a b).mpr hS
  have hn₀:¬IsModel S₀:=fun h=>hn ((meanZeroNormalize_model_iff S).mp h)
  have hL:S₀.horizonAreaLeft=S.horizonAreaLeft:=rescale_areaLeft S (meanZeroScale_pos S)
  have hR:S₀.horizonAreaRight=S.horizonAreaRight:=rescale_areaRight S (meanZeroScale_pos S)
  have hgap₀:S₀.horizonAreaLeft<S₀.horizonAreaRight:=by rwa [hL,hR]
  obtain ⟨T₀⟩:=globalTwist_exists S₀
  have mid:Real.pi/2∈Ioo (0:ℝ) Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have hT₀:T₀.J=J:=(T₀.komar _ mid).symm.trans hS₀.2.1
  have hTne:T₀.J≠0:=hT₀.symm ▸ hJ
  have hmean:rectangleIntegralCLM (nativeHolderFields (n:=5) (α:=(1/2:ℝ≥0)) (by norm_num) S₀ T₀ 0)=0:=by
    rw [rectangleIntegralCLM_apply]
    have h(p:OrbitPlane):nativeHolderFields (n:=5) (α:=(1/2:ℝ≥0)) (by norm_num) S₀ T₀ 0 p=
        regularRhoLog S₀ p:=(nativeHolderFields_values (n:=5) (α:=(1/2:ℝ≥0)) (by norm_num) S₀ T₀ p).1
    simp_rw [h]
    exact meanZeroNormalize_mean S
  have hnot:meanZeroHolderChart S₀ T₀∉M:=fun h=>hn₀ ((hchar S₀ T₀ hS₀).mpr h)
  obtain ⟨S',T',hΛ,hJ',hout,hinc,hord,hdec⟩:=
    native_local_left_area_step_avoiding_closed_chart S₀ T₀ hTne hmean hgap₀ M hM hnot
  have hJs:actualSpin S'=J:=(T'.komar _ mid).trans (hJ'.trans hT₀)
  have hi:smallerArea S<smallerArea S':=by
    simpa [smallerArea,min_eq_left hgap.le,min_eq_left hord.le,hL] using hinc
  have hdec':largerArea S'<largerArea S:=by
    simpa [largerArea,max_eq_right hord.le,max_eq_right hgap.le,hR] using hdec
  have hS':fixedSpinWindow Λ J a b S':=
    ⟨hΛ.trans hS₀.1,hJs,hS.2.2.1.trans hi.le,hdec'.le.trans hS.2.2.2⟩
  exact ⟨S',hS'.1,hJs,fun hm=>hout ((hchar S' T' hS').mp hm),hi,hdec'⟩

/-- Spin reversal is handled by the literal native horizon swap. Only
the two actual closed model chart criteria at signed spins J and -J
are required. -/
theorem native_local_smaller_area_step_nonmodel_of_closed_charts
    {Λ J a b:ℝ}(hJ:J≠0)
    (hM:∀ j:ℝ,j=J∨j= -J→∃ M:Set MeanZeroHolderSpace,IsClosed M∧
      ∀ S:Space,∀ T:GlobalTwist S,fixedSpinWindow Λ j a b S→
        (IsModel S↔meanZeroHolderChart S T∈M))
    (S:Space)(hS:fixedSpinWindow Λ J a b S)(hn:¬IsModel S):
    ∃ S':Space,S'.Λ=Λ∧actualSpin S'=J∧¬IsModel S'∧
      smallerArea S<smallerArea S'∧largerArea S'<largerArea S:=by
  rcases nonmodel_strict_area_order S hn with hL|hR
  · obtain ⟨M,hclosed,hchar⟩:=hM J (Or.inl rfl)
    exact native_local_left_area_step_nonmodel_of_closed_chart hJ M hclosed hchar S hS hn hL.1
  · let S₁:=swap S
    have hS₁:fixedSpinWindow Λ (-J) a b S₁:=by
      unfold S₁ fixedSpinWindow
      rw [swapped_actualSpin,swapped_smallerArea,swapped_largerArea,hS.2.1]
      exact ⟨hS.1,rfl,hS.2.2⟩
    have hn₁:¬IsModel S₁:=fun h=>hn ((swapped_model_iff S).mp h)
    have hg:S₁.horizonAreaLeft<S₁.horizonAreaRight:=by
      simpa only [S₁,swapped_areaLeft,swapped_areaRight] using hR.1
    obtain ⟨M,hclosed,hchar⟩:=hM (-J) (Or.inr rfl)
    obtain ⟨R,hΛ,hJR,hnR,hi,hd⟩:=
      native_local_left_area_step_nonmodel_of_closed_chart (neg_ne_zero.mpr hJ)
        M hclosed hchar S₁ hS₁ hn₁ hg
    refine ⟨swap R,hΛ,?_,fun h=>hnR ((swapped_model_iff R).mp h),?_,?_⟩
    · rw [swapped_actualSpin,hJR,neg_neg]
    · simpa only [S₁,swapped_smallerArea] using hi
    · simpa only [S₁,swapped_largerArea] using hd

end TruthMines.Results.KerrDeSitterUniqueness
end
