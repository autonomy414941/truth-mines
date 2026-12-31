/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogOverlapTail
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCurvatureEnergy

/-!
# Actual comparison of the full coupled energy on overlapping tails

The compact affine cross-chart tube gives the same uniform
comparison for the true logarithmic curvature and transport fields.
Both signs use one bound; there is no singular coordinate Jacobian
or radius-dependent loss.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i j:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i) (B:p.PreparedPiece (g:=g) Ω j)

lemma affineFromLog_decompose (Γ:E4→ℝ) (sgn:ℝ) (z:E):
    (p.chart i).chartAffineFromLog Γ sgn z=
      A.logBase z+(sgn*z 0) • e 0+
        (sgn*(p.chart i).chartCalibration Γ (A.logBase z)*Real.exp (-z 1)) • e 1:=by
  have hb:=A.logBase_coord_zero z
  funext a
  refine Fin.cases ?_ (fun b=>?_) a
  · simp [hb.1,e]
  · refine Fin.cases ?_ (fun j=>?_) b
    · rw [show (0:I4).succ=(1:I) by decide,(p.chart i).chartAffineFromLog_radial,A.calibration_base]
      simp [hb.2,e]
    · rw [(p.chart i).chartAffineFromLog_angular Γ sgn _ (by fin_cases j <;> decide) (by fin_cases j <;> decide)]
      have he:=congrFun (A.angularProjection_base z) j
      change A.logBase z j.succ.succ=z j.succ.succ at he
      simp [he,e,show j.succ.succ≠(0:I) by fin_cases j <;> decide,
        show j.succ.succ≠(1:I) by fin_cases j <;> decide]

theorem overlapRegion_energy_bound {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0):
    ∃ T≥0,∃ C≥0,∀ z∈A.overlapRegion (j:=j) T,∀ sgn:ℝ,sgn=1∨sgn= -1→
      A.P.logFieldEnergy Γ sgn z≤
       C*B.P.logFieldEnergy Γ sgn ((p.chart i).helicalBlockMap (p.chart j) Ω 0 z) ∧
      A.P.logCurvatureEnergy Γ sgn z≤
       C*B.P.logCurvatureEnergy Γ sgn ((p.chart i).helicalBlockMap (p.chart j) Ω 0 z):=by
  let c:=p.chart i
  let d:=p.chart j
  let K:=p.commonBase i j
  have hK:IsCompact K:=p.commonBase_compact i j
  have hKP:K⊆A.P.W:=fun _ hb=>A.base_in_regular (p.commonBase_sub i j hb)
  have hKQ:MapsTo (c.helicalChartMap d Ω 0) K B.P.W:=fun _ hb=>
    B.base_in_regular (p.commonBase_sub j i (p.commonBase_chartMap i j Ω hb))
  obtain ⟨U,hU,hKU,R,hR,hRP,hRQ,hWP,hov,hm,htrans⟩:=
    A.P.exists_crossChart_tube B.P A.periodic B.periodic hK
      (fun _ hb=>(p.baseSpacetime_zero i (p.commonBase_sub i j hb)).1)
      hKP (p.commonBase_overlap i j Ω) hKQ
  let K':Set E:=(fun x:E×(ℝ×ℝ)=>x.1+x.2.1 • e 0+x.2.2 • e 1) ''
    (K×ˢ (Icc (-HorizonShell4.period Ω) (HorizonShell4.period Ω)×ˢ Icc (-R/2) (R/2)))
  have hKc:IsCompact K':=(hK.prod (isCompact_Icc.prod isCompact_Icc)).image
    ((continuous_fst.add ((continuous_fst.comp continuous_snd).smul continuous_const)).add
      ((continuous_snd.comp continuous_snd).smul continuous_const))
  have hK'W:K'⊆radialCylinder U R:=by
    rintro x ⟨⟨b,v,r⟩,⟨hb,_,hr⟩,rfl⟩
    have hb1:b 1=0:=(p.baseSpacetime_zero i (p.commonBase_sub i j hb)).2
    have h0:radialScale 0 (b+v • e 0+r • e 1)=b+v • e 0:=by
      funext a
      by_cases ha:a=1
      · subst a;simp [hb1,e]
      · rw [radialScale_other 0 _ ha];simp [e,ha]
    refine ⟨?_,?_⟩
    · rw [h0];exact (htrans b v).mp (hKU hb)
    · change |(b+v • e 0+r • e 1) 1|<R
      rw [show (b+v • e 0+r • e 1) 1=r by simp [hb1,e],abs_lt]
      exact ⟨by linarith [hr.1,hR],by linarith [hr.2,hR]⟩
  obtain ⟨C,hC,hcmp⟩:=A.P.variation_overlap_energy_bound B.P hg hΩ 0
    hU hR hRP hRQ hWP hm hov hKc hK'W
  obtain ⟨C',hC',hcurv⟩:=A.P.curvature_overlap_energy_bound B.P hg hΩ 0
    hU hR hRP hRQ hWP hm hov hKc hK'W
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn
    ((c.chartCalibration_smooth hg.smooth_Γ A.P.W_sub).continuousOn.mono hKP)
  let M':ℝ:=max 1 M
  have htend:Tendsto (fun t:ℝ=>M'*Real.exp (-t)) atTop (𝓝 0):=by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul M'
  obtain ⟨T,hT⟩:=eventually_atTop.mp (htend.eventually
    (gt_mem_nhds (show 0<R/2 by linarith)))
  refine ⟨max T 0,le_max_right _ _,C+C',add_nonneg hC hC',?_⟩
  intro z hz sgn hs
  let b:=A.logBase z
  let r:=sgn*c.chartCalibration Γ b*Real.exp (-z 1)
  have hb:b∈K:=hz.1
  have hpos:c.chartCalibration Γ b>0:=c.chartCalibration_pos hg A.P.W_sub (hKP hb)
  have hMb:c.chartCalibration Γ b≤M':=by
    calc
      _=‖c.chartCalibration Γ b‖:=by rw [Real.norm_eq_abs,abs_of_pos hpos]
      _≤M:=hM b hb
      _≤M':=le_max_right _ _
  have hsmall:c.chartCalibration Γ b*Real.exp (-z 1)<R/2:=
    (mul_le_mul_of_nonneg_right hMb (Real.exp_pos _).le).trans_lt
      (hT (z 1) ((le_max_left _ _).trans hz.2.2))
  have hrabs:|r|=c.chartCalibration Γ b*Real.exp (-z 1):=by
    unfold r
    rw [abs_mul,abs_mul,show |sgn|=1 by rcases hs with rfl|rfl <;> norm_num,
      one_mul,abs_of_pos hpos,abs_of_pos (Real.exp_pos _)]
  have hr:r∈Icc (-R/2) (R/2):=by
    have h:=abs_lt.mp (hrabs.symm ▸ hsmall)
    exact ⟨by linarith [h.1],h.2.le⟩
  have hv:z 0∈Icc (0:ℝ) (HorizonShell4.period Ω):=hz.2.1
  have hv':sgn*z 0∈Icc (-HorizonShell4.period Ω) (HorizonShell4.period Ω):=by
    rcases hs with rfl|rfl
    · simp only [one_mul];exact ⟨by linarith [hv.1,HorizonShell4.period_pos hΩ],hv.2⟩
    · rw [neg_one_mul];exact ⟨by linarith [hv.2],by linarith [hv.1,HorizonShell4.period_pos hΩ]⟩
  let y:=c.chartAffineFromLog Γ sgn z
  have he:y=b+(sgn*z 0) • e 0+r • e 1:=A.affineFromLog_decompose Γ sgn z
  have hy:y∈K':=⟨(b,sgn*z 0,r),⟨hb,hv',hr⟩,he.symm⟩
  have hr0:y 1≠0:=by
    change c.chartAffineFromLog Γ sgn z 1≠0
    rw [c.chartAffineFromLog_radial,A.calibration_base]
    exact mul_ne_zero (mul_ne_zero (by rcases hs with rfl|rfl <;> norm_num) hpos.ne') (Real.exp_ne_zero _)
  have hstrip:=c.radialCylinder_is_helicalStrip hR (hWP.trans A.P.W_sub) (hK'W hy)
  have h:=hcmp y hy hr0
  rw [A.logOverlap_affine B hg hb sgn hstrip] at h
  have h':=hcurv y hy hr0
  rw [A.logOverlap_affine B hg hb sgn hstrip] at h'
  exact ⟨h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC')
    (B.P.logFieldEnergy_nonneg Γ sgn _)),h'.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC) (B.P.logCurvatureEnergy_nonneg Γ sgn _))⟩

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
