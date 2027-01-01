/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMoserLogCaccioppoli3
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMoserBallPoincare
import Mathlib.Tactic

/-! # Qualitative weak Harnack lower bound in three dimensions

The logarithmic energy, ball mean Poincaré inequality and local Moser
bound give a quantitative positive lower bound from a positive-measure
superlevel set. See MIT 18.156 (Spring 2016), De Giorgi--Nash--Moser
lectures, Lemmas 3.2--3.3 and Theorem 3.3, pp. 7--8. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal RealInnerProductSpace
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.MoserLocal

/-- A real positive bounded conductivity supersolution is uniformly
positive on the smaller ball if its fixed positive superlevel set has
uniformly positive ordinary Euclidean volume. Constants depend only
on the stated radius, ellipticity and positive-measure data. -/
theorem weighted_supersolution_positive_measure_lower {R κ δ μ:ℝ}
    (hR:0<R)(hκ:1≤κ)(hδ:0<δ)(hδ1:δ≤1)(hμ:0<μ):
    ∃b>0,∀(c:E)(a h:E→ℝ),
      ContDiffOn ℝ ∞ a (ball c (4*R))→ContDiffOn ℝ ∞ h (ball c (4*R))→
      (∀z∈ball c (4*R),1/κ≤a z∧a z≤κ∧0<h z∧h z≤1∧conductivityDiv a h z≤0)→
      ∀K:Set E,MeasurableSet K→K⊆ball c (2*R)→μ≤volume.real K→
      (∀z∈K,δ≤h z)→∀z∈closedBall c R,b≤h z:=by
  obtain ⟨N,hN,HN⟩:=conductivityNegLog_caccioppoli_uniform hR hκ
  obtain ⟨P,hP,HP⟩:=ball_mean_poincare (R:=2*R) (by positivity)
  obtain ⟨A,hA,HA⟩:=weighted_positive_subsolution_local_bound hR hκ
  let V:=volume.real (ball (0:E) (2*R))
  let F:=P*N
  let D:=-Real.log δ
  let J:=D+Real.sqrt (F/μ)
  let W:=2*F+2*J^2*V
  have hF:0≤F:=mul_nonneg hP hN
  have hD:0≤D:=neg_nonneg.mpr (Real.log_nonpos hδ.le hδ1)
  have hJ:0≤J:=add_nonneg hD (Real.sqrt_nonneg _)
  refine ⟨Real.exp (-(A*Real.sqrt W)),Real.exp_pos _,?_⟩
  intro c a h ha hh hp K hK hKB hvol hgood
  let B:=ball c (2*R)
  let U:=ball c (4*R)
  let w:=conductivityNegLog h
  let m:=(∫ z in B,w z)/volume.real B
  have hBU:B⊆U:=ball_subset_ball (by linarith)
  have hpos:∀z∈U,0<h z:=fun z hz=>(hp z hz).2.2.1
  have hw:ContDiffOn ℝ ∞ w U:=conductivityNegLog_smoothOn h hh hpos
  have hw0:∀z∈U,0≤w z:=fun z hz=>neg_nonneg.mpr (Real.log_nonpos
    (hpos z hz).le (hp z hz).2.2.2.1)
  have he:=HN c a h ha hh (fun z hz=>⟨(hp z hz).1,(hp z hz).2.1,
    hpos z hz,(hp z hz).2.2.2.2⟩)
  have hwp:ContDiffOn ℝ ∞ w (ball c (2*(2*R))):=by
    convert hw using 2
    ring
  have Hdev:=HP c w hwp
  change IntegrableOn (fun z=>(w z-m)^2) B ∧
    (∫ z in B,(w z-m)^2)≤P*(∫z in B,gradSq w z) at Hdev
  have hdev:∫ z in B,(w z-m)^2≤F:=Hdev.2.trans
    (mul_le_mul_of_nonneg_left he.2 hP)
  have hm0:0≤m:=div_nonneg (setIntegral_nonneg measurableSet_ball
    (fun z hz=>hw0 z (hBU hz))) measureReal_nonneg
  have hV:volume.real B=V:=by
    unfold B V
    rw [measureReal_def,Measure.addHaar_ball_center volume c,measureReal_def]
  have hKfin:volume K≠(⊤ : ℝ≥0∞):=ne_of_lt (lt_of_le_of_lt (measure_mono hKB) measure_ball_lt_top)
  have hMean:m≤J:=by
    by_cases hmd:m≤D
    · exact hmd.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    have hmd':0<m-D:=sub_pos.mpr (lt_of_not_ge hmd)
    have hpoint:∀z∈K,(m-D)^2≤(w z-m)^2:=by
      intro z hz
      have hlog:=Real.log_le_log hδ (hgood z hz)
      have hwd:w z≤D:=neg_le_neg hlog
      nlinarith only [hwd,hmd',mul_nonneg (sub_nonneg.mpr hwd) (by linarith : 0≤2*m-w z-D)]
    have H1:(m-D)^2*volume.real K≤∫ z in K,(w z-m)^2:=by
      calc
        _=∫ _ in K,(m-D)^2:=by rw [setIntegral_const];ring
        _≤_:=setIntegral_mono_on (integrableOn_const hKfin) (Hdev.1.mono_set hKB) hK hpoint
    have H2:∫ z in K,(w z-m)^2≤F:=(setIntegral_mono_set Hdev.1
      (Eventually.of_forall fun z=>sq_nonneg (w z-m)) (Eventually.of_forall hKB)).trans hdev
    have H3:(m-D)^2*μ≤F:=(mul_le_mul_of_nonneg_left hvol (sq_nonneg _)).trans (H1.trans H2)
    have H4:(m-D)^2≤F/μ:=(le_div_iff₀ hμ).2 H3
    have H5:0≤F/μ:=div_nonneg hF hμ.le
    have H6:=Real.sq_sqrt H5
    have H7: m-D≤Real.sqrt (F/μ):=by
      by_contra! H
      have hmul:=mul_pos (sub_pos.mpr H) (add_pos_of_pos_of_nonneg hmd' (Real.sqrt_nonneg (F/μ)))
      nlinarith only [hmul,H4,H6]
    unfold J
    linarith
  have hW2:IntegrableOn (fun z=>w z^2) B:=
    ((hw.continuousOn.pow 2).mono (closedBall_subset_ball (by linarith : 2*R<4*R))).integrableOn_compact
      (isCompact_closedBall c (2*R)) |>.mono_set ball_subset_closedBall
  have hWmom:∫ z in B,w z^2≤W:=by
    have hconst:IntegrableOn (fun _:E=>2*m^2) B:=integrableOn_const measure_ball_lt_top.ne
    have H0:∫ z in B,w z^2≤∫ z in B,2*(w z-m)^2+2*m^2:=
      setIntegral_mono_on hW2 ((Hdev.1.const_mul 2).add hconst) measurableSet_ball
        (fun z _=>by nlinarith only [sq_nonneg (w z-2*m)])
    rw [integral_add (Hdev.1.const_mul 2) hconst,integral_const_mul,setIntegral_const] at H0
    change _≤2*(∫ z in B,(w z-m)^2)+volume.real B*(2*m^2) at H0
    rw [hV] at H0
    have Hsq:=pow_le_pow_left₀ hm0 hMean 2
    unfold W
    exact H0.trans (add_le_add (mul_le_mul_of_nonneg_left hdev (by norm_num))
      (by nlinarith only [mul_le_mul_of_nonneg_left Hsq (show 0≤V by exact measureReal_nonneg)]))
  have hpw:∀z∈B,1/κ≤a z∧a z≤κ∧0≤w z∧0≤conductivityDiv a w z:=by
    intro z hz
    have hzU:=hBU hz
    have H:=hp z hzU
    have hA0:0≤a z:=(div_nonneg zero_le_one (by linarith : 0≤κ)).trans H.1
    have hg:0≤gradSq w z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
    have H':=conductivityNegLog_subsolution isOpen_ball a h ha hh hpos hzU H.2.2.2.2
    exact ⟨H.1,H.2.1,hw0 z hzU,(mul_nonneg hA0 hg).trans H'⟩
  intro z hz
  have H:=HA c a w (ha.mono hBU) (hw.mono hBU) hW2 hpw z hz
  have H':w z≤A*Real.sqrt W:=H.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hWmom) hA)
  have hzU: z∈U:=closedBall_subset_ball (by linarith : R<4*R) hz
  calc
    _≤Real.exp (-w z):=Real.exp_le_exp.mpr (neg_le_neg H')
    _=h z:=by unfold w conductivityNegLog;rw [neg_neg,Real.exp_log (hpos z hzU)]

/-- Superlevel-set formulation of the same estimate. -/
theorem weighted_supersolution_superlevel_lower {R κ δ μ:ℝ}
    (hR:0<R)(hκ:1≤κ)(hδ:0<δ)(hδ1:δ≤1)(hμ:0<μ):
    ∃b>0,∀(c:E)(a h:E→ℝ),
      ContDiffOn ℝ ∞ a (ball c (4*R))→ContDiffOn ℝ ∞ h (ball c (4*R))→
      (∀z∈ball c (4*R),1/κ≤a z∧a z≤κ∧0<h z∧h z≤1∧conductivityDiv a h z≤0)→
      μ≤volume.real (ball c (2*R)∩{z|δ≤h z})→
      ∀z∈closedBall c R,b≤h z:=by
  classical
  obtain ⟨b,hb,H⟩:=weighted_supersolution_positive_measure_lower hR hκ hδ hδ1 hμ
  refine ⟨b,hb,?_⟩
  intro c a h ha hh hp hvol
  let B:=ball c (2*R)
  let K:=B∩{z|δ≤h z}
  have hC:ContinuousOn h B:=hh.continuousOn.mono (ball_subset_ball (by linarith))
  have hK:MeasurableSet K:=by
    let g:=B.piecewise h (fun _=>0)
    have hg:Measurable g:=hC.measurable_piecewise continuous_zero.continuousOn measurableSet_ball
    have HE:K=B∩g⁻¹' Ici δ:=by
      ext z
      simp only [K,mem_inter_iff,mem_ofPred_eq,mem_preimage,mem_Ici]
      constructor
      · rintro ⟨hz,hδz⟩
        exact ⟨hz,by simpa [g,hz] using hδz⟩
      · rintro ⟨hz,hδz⟩
        exact ⟨hz,by simpa [g,hz] using hδz⟩
    rw [HE]
    exact measurableSet_ball.inter (hg measurableSet_Ici)
  exact H c a h ha hh hp K hK inter_subset_left hvol (fun z hz=>hz.2)

end TruthMines.Results.KerrDeSitterUniqueness.MoserLocal
end
