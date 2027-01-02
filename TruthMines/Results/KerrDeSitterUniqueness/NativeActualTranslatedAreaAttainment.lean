/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderFamilyCompactness
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedLimitRegularBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripCurveEquality
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSecondBlowupC1Limit
import Mathlib.Tactic

/-! Attainment of the true pole distance infimum over the actual
translated-limit family. Finite rectangle intrinsic geodesics
approximate the infimum, the midpoint recenter stays in the actual
family, and the common pointed subsequence is followed by an interior
curve subsequence. The limiting metric is the genuine weighted area
metric, whose lapse normalization does not change its density. Only
the intrinsic isometry and polar time bounds are asserted here, not
smooth poles or geometric splitting. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric Filter Function
open scoped Topology ContDiff NNReal ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- True distance in the infinite strip between its two collapsed
polar axes. The fixed representatives of the poles are (0,0) and
(0,pi); all curves are the native area chains. -/
def translatedCylinderPoleDistance (J:ℝ)(v:Fin 4→E₂→ℝ):ℝ:=
  finiteAreaDistance 1 (translatedCylinderComparisonFields J v)
    infiniteAreaStrip (0,0) (0,Real.pi)

/-- Real infimum of the distances of actual realized translated
limits, not of a wider family of formal stationary fields. -/
def actualTranslatedCylinderPoleInfimum (η Λ J a0 A:ℝ):ℝ:=
  sInf (translatedCylinderPoleDistance J '' ActualTranslatedCylinderLimitFamily η Λ J a0 A)

private theorem translatedArea_strip_signed {η:ℝ}(hη:0<η):
    MapsTo microscopicEuclidean infiniteAreaStrip (nativeCornerStrip (-η) (Real.pi+η)):=by
  intro p hp
  change -η<p.2∧p.2<Real.pi+η
  exact ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩

private theorem translatedArea_density_continuous {η J:ℝ}(hη:0<η)
    {v:Fin 4→E₂→ℝ}(hv:∀i,ContDiffOn ℝ ∞ (v i) (nativeCornerStrip (-η) (Real.pi+η))):
    ContinuousOn (completionDensity (translatedCylinderComparisonFields J v)) infiniteAreaStrip:=by
  let hmap:=translatedArea_strip_signed hη
  change ContinuousOn (fun p:OrbitPlane=>v 1 (microscopicEuclidean p)*Real.sin p.2*
    Real.exp (v 2 (microscopicEuclidean p))) infiniteAreaStrip
  exact (((hv 1).continuousOn.comp microscopicEuclidean_smooth.continuous.continuousOn hmap).mul
    (Real.continuous_sin.comp continuous_snd).continuousOn).mul
    (Real.continuous_exp.comp_continuousOn ((hv 2).continuousOn.comp
      microscopicEuclidean_smooth.continuous.continuousOn hmap))

/-- The actual area density is invariant under the positive lapse
renormalization in the recentering operation. -/
theorem translatedCylinderCompletionDensity_recenter (J:ℝ)(v:Fin 4→E₂→ℝ)(s:ℝ)(p:OrbitPlane):
    completionDensity (translatedCylinderComparisonFields J (recenterTranslatedCylinder v s)) p=
      completionDensity (translatedCylinderComparisonFields J v) (p+(s,0)):=by
  have he:microscopicEuclidean (p+(s,0))=microscopicEuclidean p+microscopicEuclidean (s,0):=by
    rw [←microscopicEuclideanCLM_apply,←microscopicEuclideanCLM_apply p,
      ←microscopicEuclideanCLM_apply (s,0),map_add]
  change recenterTranslatedCylinder v s 1 (microscopicEuclidean p)*Real.sin p.2*
      Real.exp (recenterTranslatedCylinder v s 2 (microscopicEuclidean p))=
    v 1 (microscopicEuclidean (p+(s,0)))*Real.sin (p+(s,0)).2*
      Real.exp (v 2 (microscopicEuclidean (p+(s,0))))
  rw [he]
  simp [recenterTranslatedCylinder]

/-- Actual compact-interior density convergence follows from the two
true regular value limits on the packed image of the compact set. -/
private theorem translatedArea_density_convergence {η J:ℝ}(hη:0<η)
    {w:ℕ→Fin 4→E₂→ℝ}{v:Fin 4→E₂→ℝ}
    (hv:∀i,ContDiffOn ℝ ∞ (v i) (nativeCornerStrip (-η) (Real.pi+η)))
    (hconv:TranslatedCylinderJetConvergence η w v)
    (K:Set OrbitPlane)(hK:IsCompact K)(hKU:K⊆infiniteAreaStrip):
    TendstoUniformlyOn (fun n=>completionDensity (translatedCylinderComparisonFields J (w n)))
      (completionDensity (translatedCylinderComparisonFields J v)) atTop K:=by
  let L:=microscopicEuclidean '' K
  have hL:IsCompact L:=hK.image microscopicEuclidean_smooth.continuous
  have hLU:L⊆nativeCornerStrip (-η) (Real.pi+η):=by
    rintro z ⟨p,hp,rfl⟩
    exact translatedArea_strip_signed hη (hKU hp)
  have h1:ContinuousOn (v 1) L:=(hv 1).continuousOn.mono hLU
  have h2:ContinuousOn (v 2) L:=(hv 2).continuousOn.mono hLU
  have h3:ContinuousOn (fun z:E₂=>z 1) L:=(EuclideanSpace.proj (1:Fin 2)).continuous.continuousOn
  have hself:TendstoUniformlyOn (fun (_:ℕ) (z:E₂)=>z 1) (fun z:E₂=>z 1) atTop L:=by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro e he
    exact Eventually.of_forall fun _ _ _=>by simpa using he
  have hpair:=SecondHalfPlaneC1Limit.uniform_pair (hconv 1 L hL hLU).1
    (SecondHalfPlaneC1Limit.uniform_pair (hconv 2 L hL hLU).1 hself)
  let g:ℝ×ℝ×ℝ→ℝ:=fun a=>a.1*Real.sin a.2.2*Real.exp a.2.1
  have hg:Continuous g:=(continuous_fst.mul (Real.continuous_sin.comp continuous_snd.snd)).mul
    (Real.continuous_exp.comp continuous_snd.fst)
  have H:=compact_uniform_comp hL (h1.prodMk (h2.prodMk h3)) hpair hg
  exact (H.comp microscopicEuclidean).mono (fun p hp=>⟨p,hp,rfl⟩)

private theorem area_uniform_reindex {X Y:Type*}[PseudoMetricSpace Y]
    {K:Set X}{u:ℕ→X→Y}{v:X→Y}
    (h:TendstoUniformlyOn u v atTop K){ψ:ℕ→ℕ}(hψ:StrictMono ψ):
    TendstoUniformlyOn (fun n=>u (ψ n)) v atTop K:=by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e he
  exact hψ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp h e he)

/-- The literal actual translated-limit family contains a member
attaining its real global pole-distance infimum. The curve realizes
all actual interior distances and has the genuine collapsed pole
distances and polar bounds. Local Lipschitz regularity is retained,
with no assertion of smoothness at the poles. -/
theorem actualTranslatedCylinderLimitFamily_infimum_attained {η Λ J a0 A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0<a0)
    (hFamilyNonempty:(ActualTranslatedCylinderLimitFamily η Λ J a0 A).Nonempty):
    let D:=actualTranslatedCylinderPoleInfimum η Λ J a0 A
    ∃v∈ActualTranslatedCylinderLimitFamily η Λ J a0 A,
      ∃c>0,∃C≥c,∃γ:AreaUnitInterval→OrbitPlane,
        a0/(2*Real.pi)≤D∧
        (∀p∈infiniteAreaStrip,c*Real.sin p.2≤completionDensity (translatedCylinderComparisonFields J v) p∧
          completionDensity (translatedCylinderComparisonFields J v) p≤C*Real.sin p.2)∧
        2*c≤D∧D≤2*C∧translatedCylinderPoleDistance J v=D∧
        (∀τ:ℝ,0<τ→τ<1/2→∃L≥0,∀s t,s∈areaInteriorInterval τ→t∈areaInteriorInterval τ→
          dist (γ s) (γ t)≤L*|s.val-t.val|)∧
        (∀s:AreaUnitInterval,0<s.val→s.val<1→0<(γ s).2∧(γ s).2<Real.pi∧
          c*(1-Real.cos (γ s).2)≤D*s.val∧D*s.val≤C*(1-Real.cos (γ s).2)∧
          c*(1+Real.cos (γ s).2)≤D-D*s.val∧D-D*s.val≤C*(1+Real.cos (γ s).2)∧
          finiteAreaDistance 1 (translatedCylinderComparisonFields J v) infiniteAreaStrip (0,0) (γ s)=D*s.val∧
          finiteAreaDistance 1 (translatedCylinderComparisonFields J v) infiniteAreaStrip (γ s) (0,Real.pi)=D*(1-s.val))∧
        ∀s t:AreaUnitInterval,0<s.val→s.val<1→0<t.val→t.val<1→
          finiteAreaDistance 1 (translatedCylinderComparisonFields J v) infiniteAreaStrip (γ s) (γ t)=D*|s.val-t.val|:=by
  classical
  intro D
  let Family:=ActualTranslatedCylinderLimitFamily η Λ J a0 A
  let E:=translatedCylinderPoleDistance J '' Family
  have hEne:E.Nonempty:=hFamilyNonempty.image _
  have hElo(x:ℝ)(hx:x∈E):a0/(2*Real.pi)≤x:=by
    obtain ⟨v,hv,rfl⟩:=hx
    exact (actualTranslatedCylinderLimitFamily_equations hη ha0.le hv).2.2
  have hEbd:BddBelow E:=⟨a0/(2*Real.pi),hElo⟩
  have hDlo:a0/(2*Real.pi)≤D:=le_csInf hEne hElo
  have hInf(v:Fin 4→E₂→ℝ)(hv:v∈Family):D≤translatedCylinderPoleDistance J v:=
    csInf_le hEbd ⟨v,hv,rfl⟩
  obtain ⟨c,hc,C,hC,HC⟩:=fixedSpin_translatedLimit_density_comparison (A:=A) hΛ hJ hδ hδπ hη
  have Hden(v:Fin 4→E₂→ℝ)(hv:v∈Family):
      ∀p∈infiniteAreaStrip,c*Real.sin p.2≤completionDensity (translatedCylinderComparisonFields J v) p∧
        completionDensity (translatedCylinderComparisonFields J v) p≤C*Real.sin p.2:=by
    obtain ⟨_,_,Q,hQ⟩:=hv
    exact HC Q.S Q.T Q.c Q.cosmological Q.spin Q.left_ceiling Q.right_ceiling
      Q.left_escape Q.right_escape v hQ
  have Hreg(v:Fin 4→E₂→ℝ)(hv:v∈Family):
      ContinuousOn (completionDensity (translatedCylinderComparisonFields J v)) infiniteAreaStrip:=
    translatedArea_density_continuous hη hv.1
  let e(n:ℕ):ℝ:=1/((n:ℝ)+1)
  have he(n:ℕ):0<e n:=by dsimp[e];positivity
  have hSelect(n:ℕ):∃v∈Family,translatedCylinderPoleDistance J v<D+e n:=by
    obtain ⟨_,⟨v,hv,rfl⟩,h⟩:=exists_lt_of_csInf_lt hEne (show sInf E<D+e n by
      exact lt_add_of_pos_right D (he n))
    exact ⟨v,hv,h⟩
  choose v hv hvnear using hSelect
  let F(n:ℕ):AreaMetric.Fields:=translatedCylinderComparisonFields J (v n)
  let dR(n:ℕ)(R:ℝ):ℝ:=finiteAreaDistance 1 (F n) (finiteAreaStrip R) (0,0) (0,Real.pi)
  have hGeod(n:ℕ):∃R>0,D≤dR n R∧dR n R<D+2*e n∧
      ∃γ:Icc (0:ℝ) (dR n R)→finiteAreaStrip R,
        (∀s t,finiteAreaDistance 1 (F n) (finiteAreaStrip R) (γ s).val (γ t).val=|s.val-t.val|)∧
        ∀t,c*(1-Real.cos (γ t).val.2)≤t.val∧t.val≤C*(1-Real.cos (γ t).val.2)∧
          c*(1+Real.cos (γ t).val.2)≤dR n R-t.val∧
          dR n R-t.val≤C*(1+Real.cos (γ t).val.2):=by
    obtain ⟨R,hR,hl,hu,γ,_ends,hisom,hb⟩:=infiniteAreaStrip_near_minimizing_geodesic hc
      (hc.le.trans hC) (he n) (Hreg (v n) (hv n))
      (fun p hp=>(Hden (v n) (hv n) p hp).1) (fun p hp=>(Hden (v n) (hv n) p hp).2)
    have hl':D≤dR n R:=(hInf (v n) (hv n)).trans hl
    change dR n R<translatedCylinderPoleDistance J (v n)+e n at hu
    exact ⟨R,hR,hl',by linarith [hvnear n],γ,hisom,hb⟩
  choose R _hR hdl hdu γ hisom hb using hGeod
  let d(n:ℕ):ℝ:=dR n (R n)
  have hd(n:ℕ):0≤d n:=ENNReal.toReal_nonneg
  have he0:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have he2:Tendsto (fun n=>D+2*e n) atTop (𝓝 D):=by
    simpa only [mul_zero,add_zero] using (he0.const_mul (2:ℝ)).const_add D
  have hD:Tendsto d atTop (𝓝 D):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he2
      (Eventually.of_forall hdl) (Eventually.of_forall fun n=>(hdu n).le)
  let a(n:ℕ):ℝ:=(areaScaledPoint (hd n) (γ n) areaParameterMidpoint).1
  let W(n:ℕ):Fin 4→E₂→ℝ:=recenterTranslatedCylinder (v n) (a n)
  have hW(n:ℕ):W n∈Family:=actualTranslatedCylinderLimitFamily_recenter hΛ hJ hδ hδπ
    hη hηπ ha0.le (hv n) (a n)
  obtain ⟨ψ,hψ,G,hG,hconv⟩:=actualTranslatedCylinderLimitFamily_seqcompact hΛ hJ hδ hδπ hη hηπ ha0.le W hW
  have hregn(n:ℕ):ContinuousOn (completionDensity (F n)) (finiteAreaStrip (R n)):=
    (Hreg (v n) (hv n)).mono (finiteAreaStrip_subset (R n))
  have hlon(n:ℕ)(p:OrbitPlane)(hp:p∈finiteAreaStrip (R n)):
      c*Real.sin p.2≤completionDensity (F n) p:=
    (Hden (v n) (hv n) p (finiteAreaStrip_subset _ hp)).1
  obtain ⟨φ,hφ,curve,hcurve,_hDlo,_hDhi,_polar⟩:=finiteAreaStrip_recentered_subseq
    hc (hc.le.trans hC) (fun n=>F (ψ n)) (fun n=>R (ψ n)) (fun n=>d (ψ n))
    (fun n=>hd (ψ n)) (fun n=>γ (ψ n)) (fun n=>hregn (ψ n))
    (fun n=>hlon (ψ n)) (fun n=>hisom (ψ n)) (fun n=>hb (ψ n)) (hD.comp hψ.tendsto_atTop)
  let j(n:ℕ):ℕ:=ψ (φ n)
  have hj:StrictMono j:=hψ.comp hφ
  have hweight(K:Set OrbitPlane)(hK:IsCompact K)(hKU:K⊆(univ:Set ℝ)×ˢIoo 0 Real.pi):
      TendstoUniformlyOn (fun n z=>completionDensity (F (j n))
        (z+((areaScaledPoint (hd (j n)) (γ (j n)) areaParameterMidpoint).1,0)))
        (completionDensity (translatedCylinderComparisonFields J G)) atTop K:=by
    have H:=translatedArea_density_convergence (J:=J) hη hG.1 hconv K hK
      (fun p hp=>⟨(hKU hp).1,Ioo_subset_Icc_self (hKU hp).2⟩)
    have H':=area_uniform_reindex H hφ
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp H' ε hε] with n hn z hz
    have ee:completionDensity (translatedCylinderComparisonFields J (W (j n))) z=
        completionDensity (F (j n))
          (z+((areaScaledPoint (hd (j n)) (γ (j n)) areaParameterMidpoint).1,0)):=
      translatedCylinderCompletionDensity_recenter J (v (j n)) (a (j n)) z
    rw [←ee]
    exact hn z hz
  have hcurve' (τ:ℝ)(ht:0<τ)(ht':τ<1/2):
      TendstoUniformlyOn (fun n=>areaRecenteredPoint (hd (j n)) (γ (j n))) curve atTop
        (areaInteriorInterval τ):=(hcurve τ ht ht').1
  obtain ⟨hDc,hDC,heq,hpolar,his⟩:=finiteAreaStrip_recentered_limit_isometric hc (hc.le.trans hC)
    (fun n=>F (j n)) (translatedCylinderComparisonFields J G) (fun n=>R (j n)) (fun n=>d (j n))
    (fun n=>hd (j n)) (fun n=>γ (j n)) (fun n=>hregn (j n))
    (Hreg G hG) (fun n=>hlon (j n))
    (fun p hp=>(Hden G hG p hp).1) (fun p hp=>(Hden G hG p hp).2)
    (fun n=>hisom (j n)) (fun n=>hb (j n)) (hD.comp hj.tendsto_atTop)
    curve hcurve' hweight (hInf G hG)
  exact ⟨G,hG,c,hc,C,hC,curve,hDlo,Hden G hG,hDc,hDC,heq,
    fun τ ht ht'=>(hcurve τ ht ht').2,hpolar,his⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
