/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
import Mathlib.Tactic

/-! # Native local Euclidean bounds for the oriented microscopic logarithm

The same-centre full-period weighted bounds give true unweighted
bounds on every fixed transverse window. Finite periodization then
controls each fixed Euclidean disk, and the actual Q equation gives
nonpositive Laplacian and vanishing source mass.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function InnerProductSpace
open scoped Topology ContDiff Interval Matrix
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem local_weighted_integral_bound {f:OrbitPlane→ℝ}{a b r:ℝ}
    (hr:0≤r)(hsub:Icc (-r) r⊆Icc a b)
    (hf:ContinuousOn f {p:OrbitPlane|p.2∈Icc a b})
    (hn:∀p∈{p:OrbitPlane|p.2∈Icc a b},0≤f p):
    (∫p in Icc (0:ℝ) 2×ˢ Icc (-r) r,f p)≤
      (1+r^2)*(∫p in Icc (0:ℝ) 2×ˢ Icc a b,microscopicWeight p.2*f p):=by
  let K:Set OrbitPlane:=Icc 0 2×ˢ Icc (-r) r
  let B:Set OrbitPlane:=Icc 0 2×ˢ Icc a b
  have hKB:K⊆B:=fun _ hp=>⟨hp.1,hsub hp.2⟩
  have fi:IntegrableOn f K:=(hf.mono (fun _ hp=>hsub hp.2)).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)
  have wi:IntegrableOn (fun p=>microscopicWeight p.2*f p) B:=
    (((microscopicWeight_continuous.comp continuous_snd).continuousOn.mul hf).mono
      (fun _ hp=>hp.2)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hK:MeasurableSet K:=measurableSet_Icc.prod measurableSet_Icc
  have H:(∫p in K,f p)≤∫p in K,(1+r^2)*(microscopicWeight p.2*f p):=by
    apply setIntegral_mono_on fi ((wi.mono_set hKB).const_mul _) hK
    intro p hp
    have E:=mul_le_mul_of_nonneg_right (microscopicWeight_lower hr hp.2) (hn p (hsub hp.2))
    rw [one_mul,mul_assoc] at E
    exact E
  rw [integral_const_mul] at H
  have J:(∫p in K,microscopicWeight p.2*f p)≤∫p in B,microscopicWeight p.2*f p:=by
    apply setIntegral_mono_set wi _ hKB.eventuallySubset
    have hB:MeasurableSet B:=measurableSet_Icc.prod measurableSet_Icc
    filter_upwards [ae_restrict_mem hB] with p hp
    exact mul_nonneg (microscopicWeight_pos _).le (hn p hp.2)
  exact H.trans (mul_le_mul_of_nonneg_left J (by positivity))

/-- Uniform eventual disk estimates, derived entirely from the
specified actual same-centre weighted hypotheses. -/
theorem orientedMicroscopicQ_disk_bounds
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(c:ℕ→ℝ)
    {a b u v C:ℝ}(ha:0<a)(hab:a≤b)(hb:b<Real.pi)(hu:a<u)(hv:v<b)
    (hc:∀n,c n∈Icc u v)
    (hlim:Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0))
    (hBound:∀n,(∫p in microscopicRect (S n) (c n) a b 2,microscopicWeight p.2*
      (|microscopicP (S n) (T n) (c n) (microscopicEuclidean p)|+
        |microscopicQ (S n) (T n) (c n) (microscopicEuclidean p)|))≤C)
    (hSource:∀n,(∫p in microscopicRect (S n) (c n) a b 2,microscopicWeight p.2*
      microscopicSource (S n) (T n) (c n) (microscopicEuclidean p))≤C*((S n).μ*Real.pi)^2)
    {R:ℝ}(hR:0<R):
    ∃M≥0,∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (orientedMicroscopicQ (S n) (T n) (c n)) (ball 0 (3*R))∧
      (∫z in ball (0:E₂) (2*R),|orientedMicroscopicQ (S n) (T n) (c n) z|)≤M∧
      (∀z∈ball (0:E₂) (3*R),Laplacian.laplacian (orientedMicroscopicQ (S n) (T n) (c n)) z≤0)∧
      (∫z in ball (0:E₂) (2*R),-Laplacian.laplacian (orientedMicroscopicQ (S n) (T n) (c n)) z)≤
        M*((S n).μ*Real.pi)^2:=by
  let r:ℝ:=3*R
  obtain ⟨N,hN⟩:=exists_nat_gt r
  have hr:0<r:=by dsimp [r];positivity
  have hN':r<2*(N:ℝ):=by linarith
  have hC:0≤C:=(setIntegral_nonneg (isClosed_Icc.prod isClosed_Icc).measurableSet
    (fun p _=>mul_nonneg (microscopicWeight_pos _).le (add_nonneg (abs_nonneg _) (abs_nonneg _)))).trans (hBound 0)
  let M:ℝ:=(2*(N:ℝ))*((1+r^2)*C)
  refine ⟨M,by dsimp [M];positivity,?_⟩
  have hδ:0<min (u-a) (b-v):=lt_min (sub_pos.mpr hu) (sub_pos.mpr hv)
  have hs:Tendsto (fun n=>(S n).μ*Real.pi*r) atTop (𝓝 0):=by simpa using hlim.mul_const r
  filter_upwards [hs.eventually (gt_mem_nhds hδ)] with n hn
  let Sn:=S n
  let Tn:=T n
  let cn:=c n
  let ell:=Sn.μ*Real.pi
  let A:ℝ:=(a-cn)/ell
  let B:ℝ:=(b-cn)/ell
  have ep:0<ell:=mul_pos Sn.μ_pos Real.pi_pos
  have AA:ell*r≤u-a:=hn.le.trans (min_le_left _ _)
  have BB:ell*r≤b-v:=hn.le.trans (min_le_right _ _)
  have hlo:A≤ -r:=(div_le_iff₀ ep).2 (by nlinarith [(hc n).1])
  have hhi:r≤B:=(le_div_iff₀ ep).2 (by nlinarith [(hc n).2])
  have sub:Icc (-r) r⊆Icc A B:=fun _ hp=>⟨hlo.trans hp.1,hp.2.trans hhi⟩
  have ar:cn+ell*A=a:=by dsimp [A];field_simp [ep.ne'];ring
  have br:cn+ell*B=b:=by dsimp [B];field_simp [ep.ne'];ring
  have ha':0<cn+ell*A:=ar.symm ▸ ha
  have hb':cn+ell*B<Real.pi:=br.symm ▸ hb
  have haR:0<cn+ell*(-r):=ha'.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hlo ep.le) _)
  have hbR:cn+ell*r<Real.pi:=(add_le_add_right (mul_le_mul_of_nonneg_left hhi ep.le) _).trans_lt hb'
  have hAB:A≤B:=div_le_div_of_nonneg_right (sub_le_sub_right hab _) ep.le
  let qE:=orientedMicroscopicQ Sn Tn cn
  let srcE:=orientedMicroscopicSource Sn Tn cn
  let q:OrbitPlane→ℝ:=orientedMicroscopicOrbitQ Sn Tn cn
  let src:OrbitPlane→ℝ:=fun p=>srcE (microscopicEuclidean p)
  let logF:OrbitPlane→ℝ:=fun p=>|orientedMicroscopicOrbitP Sn Tn cn p|+|q p|
  have logCont:ContinuousOn logF {p:OrbitPlane|p.2∈Icc A B}:=
    (orientedMicroscopicP_band_continuous Sn Tn cn ha' hb').abs.add
      (orientedMicroscopicQ_band_continuous Sn Tn cn ha' hb').abs
  have srcCont:ContinuousOn src {p:OrbitPlane|p.2∈Icc A B}:=
    orientedMicroscopicSource_band_continuous Sn Tn cn ha' hb'
  have qCont:ContinuousOn q {p:OrbitPlane|p.2∈Icc (-r) r}:=
    orientedMicroscopicQ_band_continuous Sn Tn cn haR hbR
  have srcNonneg(p:OrbitPlane):0≤src p:=microscopicSource_nonneg Sn Tn cn _
  have hLog:(∫p in Icc (0:ℝ) 2×ˢ Icc A B,microscopicWeight p.2*logF p)≤C:=by
    have E:=orientedMicroscopicLog_integral Sn Tn cn hAB ha' hb'
      microscopicWeight microscopicWeight_continuous
    exact E.trans_le (hBound n)
  have hSrc:(∫p in Icc (0:ℝ) 2×ˢ Icc A B,microscopicWeight p.2*src p)≤C*ell^2:=by
    have E:=orientedMicroscopicSource_integral Sn Tn cn hAB ha' hb'
      microscopicWeight microscopicWeight_continuous
    exact E.trans_le (hSource n)
  let K:Set OrbitPlane:=Icc 0 2×ˢ Icc (-r) r
  have logBound:(∫p in K,logF p)≤(1+r^2)*C:=
    (local_weighted_integral_bound hr.le sub logCont (fun p _=>add_nonneg (abs_nonneg _) (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hLog (by positivity))
  have srcBound:(∫p in K,src p)≤(1+r^2)*(C*ell^2):=
    (local_weighted_integral_bound hr.le sub srcCont (fun p _=>srcNonneg p)).trans
      (mul_le_mul_of_nonneg_left hSrc (by positivity))
  have qInt:IntegrableOn (fun p=>|q p|) K:=
    (qCont.abs.mono (fun _ hp=>hp.2)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have logInt:IntegrableOn logF K:=
    (logCont.mono (fun _ hp=>sub hp.2)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have qBound:(∫p in K,|q p|)≤(1+r^2)*C:=
    (setIntegral_mono_on qInt logInt (measurableSet_Icc.prod measurableSet_Icc)
      (fun p _=>le_add_of_nonneg_left (abs_nonneg _))).trans logBound
  have hyBand(y:ℝ)(hy:y∈Icc (-r) r):cn+ell*y∈Ioo 0 Real.pi:=
    ⟨haR.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hy.1 ep.le) _),
      (add_le_add_right (mul_le_mul_of_nonneg_left hy.2 ep.le) _).trans_lt hbR⟩
  have qp(x y:ℝ)(hy:y∈Icc (-r) r):|q (x+2,y)|=|q (x,y)|:=
    congrArg abs (orientedMicroscopicQ_periodic Sn Tn cn x y (hyBand y hy))
  have sp(x y:ℝ)(hy:y∈Icc (-r) r):src (x+2,y)=src (x,y):=
    orientedMicroscopicSource_periodic Sn Tn cn x y (hyBand y hy)
  let box:Set OrbitPlane:=Icc (-2*(N:ℝ)) (2*(N:ℝ))×ˢ Icc (-r) r
  have qBox:(∫p in box,|q p|)≤M:=by
    change (∫p in Icc (-2*(N:ℝ)) (2*(N:ℝ))×ˢ Icc (-r) r,|q p|)≤M
    rw [microscopic_period_rectangle (by linarith : -r≤r) (f:=fun p=>|q p|) qCont.abs qp N]
    exact mul_le_mul_of_nonneg_left qBound (by positivity)
  have srcBox:(∫p in box,src p)≤M*ell^2:=by
    change (∫p in Icc (-2*(N:ℝ)) (2*(N:ℝ))×ˢ Icc (-r) r,src p)≤M*ell^2
    rw [microscopic_period_rectangle (by linarith : -r≤r) (srcCont.mono (fun _ hp=>sub hp)) sp N]
    calc
      _≤(2*(N:ℝ))*((1+r^2)*(C*ell^2)):=mul_le_mul_of_nonneg_left srcBound (by positivity)
      _=M*ell^2:=by dsimp [M];ring
  have preSub:microscopicEuclidean ⁻¹' ball (0:E₂) (2*R)⊆box:=by
    intro p hp
    have hp':‖microscopicEuclidean p‖<2*R:=by simpa only [mem_preimage,mem_ball,dist_zero_right] using hp
    have H0:|p.1|≤‖microscopicEuclidean p‖:=microscopic_coordinate_abs_le (microscopicEuclidean p) 0
    have H1:|p.2|≤‖microscopicEuclidean p‖:=microscopic_coordinate_abs_le (microscopicEuclidean p) 1
    have hx:|p.1|≤2*(N:ℝ):=H0.trans (by dsimp [r] at hN';linarith)
    have hy:|p.2|≤r:=H1.trans (by dsimp [r];linarith)
    obtain ⟨lo,hi⟩:=abs_le.mp hx
    exact ⟨⟨by linarith only [lo],hi⟩,abs_le.mp hy⟩
  have qiBox:IntegrableOn (fun p=>|q p|) box:=
    (qCont.abs.mono (fun _ hp=>hp.2)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have siBox:IntegrableOn src box:=
    (srcCont.mono (fun _ hp=>sub hp.2)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have qMass:(∫z in ball (0:E₂) (2*R),|qE z|)≤M:=by
    rw [microscopicEuclidean_integral]
    exact (setIntegral_mono_set qiBox (Eventually.of_forall fun _=>abs_nonneg _) preSub.eventuallySubset).trans qBox
  have sMass:(∫z in ball (0:E₂) (2*R),srcE z)≤M*ell^2:=by
    rw [microscopicEuclidean_integral]
    exact (setIntegral_mono_set siBox (Eventually.of_forall srcNonneg) preSub.eventuallySubset).trans srcBox
  have hpBand(z:E₂)(hz:z∈ball (0:E₂) (3*R)):microscopicPoint Sn cn z∈microscopicPolarBand:=by
    have hz':‖z‖<3*R:=by simpa only [mem_ball,dist_zero_right] using hz
    have yB:(z 1)∈Icc (-r) r:=abs_le.mp ((microscopic_coordinate_abs_le z 1).trans (by dsimp [r];linarith))
    exact hyBand (z 1) yB
  have qSmooth:ContDiffOn ℝ ∞ qE (ball 0 (3*R)):=by
    unfold qE orientedMicroscopicQ
    exact (microscopicPull_smoothOn Sn cn (microscopic_target_q_smooth Sn Tn)).comp
      (microscopicOrient_smooth Sn).contDiffOn (fun z hz=>by
        change (microscopicPoint Sn cn (microscopicOrient Sn z)).2∈Ioo 0 Real.pi
        rw [microscopicOrient_polar]
        exact hpBand z hz)
  have heq(z:E₂)(hz:z∈ball (0:E₂) (3*R)):
      -Laplacian.laplacian qE z=srcE z:=orientedMicroscopic_q_equation Sn Tn cn (hpBand z hz)
  refine ⟨qSmooth,qMass,?_,?_⟩
  · intro z hz
    have H:=heq z hz
    have N:0≤srcE z:=microscopicSource_nonneg Sn Tn cn _
    linarith
  · calc
      _=∫z in ball (0:E₂) (2*R),srcE z:=setIntegral_congr_fun measurableSet_ball
        (fun z hz=>heq z (ball_subset_ball (by linarith) hz))
      _≤M*ell^2:=sMass

end RadialLift
end TruthMines.Results.KerrDeSitterUniqueness
