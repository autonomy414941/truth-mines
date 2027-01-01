/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0C1Limit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerShiftedVirasoro
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakPoissonL1Limit
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHarmonicDensityDriftBootstrap
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerHalfPlaneSystem
import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorTwistDecay
import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteRegularConstraintJets
import Mathlib.Tactic

/-! # Static interior regularity in the vanishing-density limit

The actual shifted logarithmic axial equation is expressed in terms
of the D0-normalized density. On compact positive angular sets its
twist and cosmological sources vanish in ordinary L1. Compact-local
C1 convergence of the actual value and derivative fields therefore
passes to the genuine weak drift equation and the native interior
smooth regularity theorem. No boundary regularity is assumed.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def cornerStaticDrift (q p:E₂→ℝ)(z:E₂):ℝ:=
  -(∑i:Fin 2,partialDeriv i q z/q z*partialDeriv i p z)

theorem nativeCornerD0NormalizedP_smoothAt (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t:ℝ)
    {z:E₂}(hz:logCornerMap S.μ left north r0 (cornerShiftEquiv t z)∈Exterior):
    ContDiffAt ℝ ∞ (nativeCornerD0NormalizedP S T left north r0 t) z:=by
  unfold nativeCornerD0NormalizedP nativeCornerShiftedRawP
  exact (cornerNormalizedPull_smoothAt 1 t
    (corner_orbit_fields_smoothAt S T left north r0 hz).1).sub contDiffAt_const

/-- The actual axial equation after translating and subtracting the
constant half log density moment; the raw twist source retains its
original normalization. -/
theorem nativeCornerD0NormalizedP_equation (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(t:ℝ)
    (hD:0<nativeCornerDensityMoment S T left north r0 t){z:E₂}
    (hz:logCornerMap S.μ left north r0 (cornerShiftEquiv t z)∈Exterior):
    let q:=nativeCornerD0NormalizedDensity S T left north r0 t
    let p:=nativeCornerD0NormalizedP S T left north r0 t
    Δ p z=cornerStaticDrift q p z-
      2*logCornerTwistSource S T left north r0 (cornerShiftEquiv t z)-
      logCornerQ S left north r0 (cornerShiftEquiv t z)/2:=by
  intro q p
  let w:=cornerShiftEquiv t z
  let v:=microscopicEuclidean w
  let R:=logCornerR S T left north r0
  let P:=logCornerP S T left north r0
  let D:=nativeCornerDensityMoment S T left north r0 t
  have hv:euclideanPlane v=w:=microscopicEuclidean_plane _
  have hdom:v∈logCornerDifferenceDomain S left north r0:=by
    change logCornerMap S.μ left north r0 (euclideanPlane v)∈Exterior
    rwa [hv]
  obtain ⟨hsP,_,_,hsF⟩:=corner_orbit_fields_smoothAt S T left north r0 hz
  have hsR:ContDiffAt ℝ ∞ R w:=(logCornerR_smooth S T left north r0).contDiffAt
  have hR:0<R w:=logCornerR_pos S T left north r0 hz
  have hs:ContDiffAt ℝ ∞ p z:=nativeCornerD0NormalizedP_smoothAt S T left north r0 t hz
  have hraw:ContDiffAt ℝ ∞ (cornerNormalizedPull 1 t P) z:=cornerNormalizedPull_smoothAt 1 t hsP
  have pd(i:Fin 2):partialDeriv i p=partialDeriv i (cornerNormalizedPull 1 t P):=by
    funext x
    change partialDeriv i (fun y=>cornerNormalizedPull 1 t P y-Real.log D/2) x=_
    unfold partialDeriv
    rw [fderiv_sub_const]
  have pdv(i:Fin 2):partialDeriv i p z=partialDeriv i (P∘euclideanPlane) v:=by
    rw [pd,cornerNormalizedPull_partial 1 t (hsP.differentiableAt (by simp)),div_one,
      plane_partial (show DifferentiableAt ℝ P (euclideanPlane v) by rw [hv];exact hsP.differentiableAt (by simp)),hv]
  have hΔ:Δ p z=Δ (P∘euclideanPlane) v:=by
    rw [euclidean_laplacian_eq_partial_sum hs,
      show (∑i:Fin 2,partialDeriv i (partialDeriv i p) z)=
          ∑i:Fin 2,partialDeriv i (partialDeriv i (cornerNormalizedPull 1 t P)) z from
        Finset.sum_congr rfl (fun i _=>by rw [pd]),
      ←euclidean_laplacian_eq_partial_sum hraw,cornerNormalizedPull_laplacian 1 t hsP,div_one,
      cornerPacked_laplacian (show ContDiffAt ℝ ∞ P (euclideanPlane v) by rwa [hv]),hv]
  have fd(i:Fin 2):partialDeriv i ((fun x=>Real.log (R x))∘euclideanPlane) v=
      partialDeriv i q z/q z:=by
    rw [plane_partial (show DifferentiableAt ℝ (fun x=>Real.log (R x)) (euclideanPlane v) by
      rw [hv];exact hsF.differentiableAt (by simp)),hv,orbD_log_at (hsR.differentiableAt (by simp)) hR.ne']
    have hq:partialDeriv i q z=orbD i R w/D:=
      cornerNormalizedPull_partial D t (hsR.differentiableAt (by simp)) i
    rw [hq,show q z=R w/D from rfl]
    field_simp [show D≠0 from hD.ne',hR.ne']
  have H:=nativeLogCorner_halfPlane_system S T left north hr hdom
  rw [hΔ,H.1]
  unfold halfPlanePSource halfPlaneDriftDot cornerStaticDrift
  rw [H.2.2.1,hv]
  simp only [Fin.sum_univ_two]
  rw [fd 0,fd 1,←pdv 0,←pdv 1,hv]

/-- Compact interior sets have one actual time window and a strictly
positive angular margin. -/
theorem nativeCorner_compact_principal_rect {K:Set E₂}
    (hK:IsCompact K)(hKU:K⊆nativeCornerStrip 0 (Real.pi/2)):
    ∃L≥0,∃η>0,η<Real.pi/4∧K⊆cornerPackedRect (-L) L η (Real.pi/2-η):=by
  by_cases hne:K.Nonempty
  · obtain ⟨B,hB⟩:=hK.isBounded.subset_closedBall (0:E₂)
    let L:=|B|+1
    let e:E₂→ℝ:=fun z=>min (z 1) (Real.pi/2-z 1)
    have ec:Continuous e:=(EuclideanSpace.proj (1:Fin 2)).continuous.min
      (continuous_const.sub (EuclideanSpace.proj (1:Fin 2)).continuous)
    obtain ⟨c,hc,hmin⟩:=hK.exists_isMinOn hne ec.continuousOn
    have hcθ:0<c 1∧c 1<Real.pi/2:=hKU hc
    have he:0<e c:=lt_min hcθ.1 (by linarith [hcθ.2])
    let η:=min (e c/2) (Real.pi/8)
    have hη:0<η:=lt_min (by positivity) (by positivity)
    have hηe:η≤e c/2:=min_le_left _ _
    refine ⟨L,by dsimp [L];positivity,η,hη,?_ ,?_⟩
    · exact (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    · intro z hz
      have hn:‖z‖≤B:=by simpa only [mem_closedBall,dist_zero_right] using hB hz
      have hl:|z 0|≤L:=(microscopic_coordinate_abs_le z 0).trans
        (hn.trans (by dsimp [L];linarith [le_abs_self B]))
      have hm:e c≤e z:=hmin hz
      have he0:e z≤z 1:=min_le_left _ _
      have he1:e z≤Real.pi/2-z 1:=min_le_right _ _
      exact ⟨abs_le.mp hl,⟨by linarith,by linarith⟩⟩
  · have he:K=∅:=Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨1,by norm_num,Real.pi/8,by positivity,by linarith [Real.pi_pos],?_⟩
    rw [he]
    exact empty_subset _

private theorem compact_uniform_l1 {K:Set E₂}(hK:IsCompact K)(q:ℕ→E₂→ℝ)(v:E₂→ℝ)
    (hq:∀ᶠ n in atTop,ContinuousOn (q n) K)(hv:ContinuousOn v K)
    (hlim:TendstoUniformlyOn q v atTop K):
    Tendsto (fun n=>∫z in K,|q n z-v z|) atTop (𝓝 0):=by
  let μ:=volume.restrict K
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  rw [show (0:ℝ)=∫ _z:E₂,(0:ℝ) ∂μ by simp]
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>1)
  · filter_upwards [hq] with n hn
    exact ((hn.sub hv).abs).aestronglyMeasurable hK.measurableSet
  · filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hlim) 1 (by norm_num)] with n hn
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₂)) hK.measurableSet] with x hx
    have H:=hn x hx
    rw [Real.dist_eq,abs_sub_comm] at H
    simpa [Real.norm_eq_abs] using H.le
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₂)) hK.measurableSet] with x hx
    simpa using ((hlim.tendsto_at hx).sub (tendsto_const_nhds (x:=v x))).abs

private theorem partial_norm_le (f:E₂→ℝ)(z:E₂)(i:Fin 2):
    |partialDeriv i f z|≤‖fderiv ℝ f z‖:=by
  have H:‖fderiv ℝ f z (stdBasis i)‖≤‖fderiv ℝ f z‖*‖stdBasis i‖:=
    ContinuousLinearMap.le_opNorm _ _
  simpa only [partialDeriv,Real.norm_eq_abs,norm_stdBasis,mul_one] using H

private theorem staticDrift_abs_le {q p:E₂→ℝ}{z:E₂}{m M:ℝ}
    (hm:0<m)(hM:0≤M)(hq:m≤q z)(hdq:‖fderiv ℝ q z‖≤M)(hdp:‖fderiv ℝ p z‖≤M):
    |cornerStaticDrift q p z|≤2*(M/m*M):=by
  have hqp:0<q z:=hm.trans_le hq
  have H(i:Fin 2):|partialDeriv i q z/q z*partialDeriv i p z|≤M/m*M:=by
    rw [abs_mul,abs_div,abs_of_pos hqp]
    have hdiv:|partialDeriv i q z|/q z≤M/m:=
      ((div_le_div_of_nonneg_right ((partial_norm_le q z i).trans hdq) hqp.le).trans
        (div_le_div_of_nonneg_left hM hm hq))
    exact mul_le_mul hdiv ((partial_norm_le p z i).trans hdp) (abs_nonneg _) (by positivity)
  unfold cornerStaticDrift
  rw [Fin.sum_univ_two,abs_neg]
  calc
    _≤|partialDeriv 0 q z/q z*partialDeriv 0 p z|+|partialDeriv 1 q z/q z*partialDeriv 1 p z|:=abs_add_le _ _
    _≤M/m*M+M/m*M:=add_le_add (H 0) (H 1)
    _=_:=by ring

private theorem staticDrift_continuousOn {K:Set E₂}{q p:E₂→ℝ}
    (hq:ContinuousOn q K)(hdq:ContinuousOn (fderiv ℝ q) K)(hdp:ContinuousOn (fderiv ℝ p) K)
    (hpos:∀z∈K,0<q z):ContinuousOn (cornerStaticDrift q p) K:=by
  have hi(i:Fin 2):ContinuousOn (fun z=>partialDeriv i q z/q z*partialDeriv i p z) K:=
    ((hdq.clm_apply continuousOn_const).div hq (fun z hz=>(hpos z hz).ne')).mul
      (hdp.clm_apply continuousOn_const)
  unfold cornerStaticDrift
  simp only [Fin.sum_univ_two]
  exact ((hi 0).add (hi 1)).neg

private theorem compact_static_drift_l1 {K:Set E₂}(hK:IsCompact K)
    (q p:ℕ→E₂→ℝ)(v w:E₂→ℝ)
    (hqn:∀ᶠ n in atTop,ContinuousOn (q n) K∧ContinuousOn (fderiv ℝ (q n)) K∧
      ContinuousOn (fderiv ℝ (p n)) K)
    (hv:ContinuousOn v K)(hvd:ContinuousOn (fderiv ℝ v) K)(hwd:ContinuousOn (fderiv ℝ w) K)
    (hpos:∀z∈K,0<v z)
    (hval:TendstoUniformlyOn q v atTop K)
    (hgrad:TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) (fderiv ℝ v) atTop K)
    (hpgrad:TendstoUniformlyOn (fun n=>fderiv ℝ (p n)) (fderiv ℝ w) atTop K):
    Tendsto (fun n=>∫z in K,|cornerStaticDrift (q n) (p n) z-cornerStaticDrift v w z|) atTop (𝓝 0):=by
  by_cases hne:K.Nonempty
  · obtain ⟨c,hc,hmin⟩:=hK.exists_isMinOn hne hv
    let m:=v c/2
    have hm:0<m:=by dsimp [m];positivity [hpos c hc]
    obtain ⟨B,hB⟩:=hK.exists_bound_of_continuousOn hvd
    obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hwd
    let M:=max 1 (max B C+1)
    have hM:0≤M:=by dsimp [M];linarith [le_max_left (1:ℝ) (max B C+1)]
    have hM0:B+1≤M:=by dsimp [M];linarith [le_max_left B C,le_max_right 1 (max B C+1)]
    have hM1:C+1≤M:=by dsimp [M];linarith [le_max_right B C,le_max_right 1 (max B C+1)]
    have hbnd:∀ᶠ n in atTop,∀z∈K,m≤q n z∧‖fderiv ℝ (q n) z‖≤M∧‖fderiv ℝ (p n) z‖≤M:=by
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hval) m hm,
        (Metric.tendstoUniformlyOn_iff.mp hgrad) 1 (by norm_num),
        (Metric.tendstoUniformlyOn_iff.mp hpgrad) 1 (by norm_num)] with n h0 h1 h2 z hz
      have H0:=h0 z hz
      rw [Real.dist_eq] at H0
      have H1:=h1 z hz
      have H2:=h2 z hz
      rw [dist_eq_norm,norm_sub_rev] at H1 H2
      have Hm:v c≤v z:=hmin hz
      refine ⟨by dsimp [m] at *;linarith [(abs_lt.mp H0).2],?_ ,?_⟩
      · calc
          ‖fderiv ℝ (q n) z‖=‖(fderiv ℝ (q n) z-fderiv ℝ v z)+fderiv ℝ v z‖:=by congr 1;abel
          _≤‖fderiv ℝ (q n) z-fderiv ℝ v z‖+‖fderiv ℝ v z‖:=norm_add_le _ _
          _≤M:=by linarith [hB z hz]
      · calc
          ‖fderiv ℝ (p n) z‖=‖(fderiv ℝ (p n) z-fderiv ℝ w z)+fderiv ℝ w z‖:=by congr 1;abel
          _≤‖fderiv ℝ (p n) z-fderiv ℝ w z‖+‖fderiv ℝ w z‖:=norm_add_le _ _
          _≤M:=by linarith [hC z hz]
    let μ:=volume.restrict K
    let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    let N:=4*(M/m*M)
    rw [show (0:ℝ)=∫ _z:E₂,(0:ℝ) ∂μ by simp]
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>N)
    · filter_upwards [hqn,hbnd] with n hn hnb
      exact (((staticDrift_continuousOn hn.1 hn.2.1 hn.2.2
        (fun z hz=>hm.trans_le (hnb z hz).1)).sub
        (staticDrift_continuousOn hv hvd hwd hpos)).abs).aestronglyMeasurable hK.measurableSet
    · filter_upwards [hbnd] with n hn
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₂)) hK.measurableSet] with z hz
      have Ha:=staticDrift_abs_le hm hM (hn z hz).1 (hn z hz).2.1 (hn z hz).2.2
      have Hm:v c≤v z:=hmin hz
      have Hq:m≤v z:=by dsimp [m];linarith [Hm,hpos c hc]
      have Hb:=staticDrift_abs_le hm hM Hq (by linarith [hB z hz]) (by linarith [hC z hz])
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (by dsimp [N];linarith)
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₂)) hK.measurableSet] with z hz
      have hi(i:Fin 2):Tendsto (fun n=>partialDeriv i (q n) z/q n z*partialDeriv i (p n) z)
          atTop (𝓝 (partialDeriv i v z/v z*partialDeriv i w z)):=by
        have dqi:=((ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).continuous.continuousAt.tendsto.comp
          (hgrad.tendsto_at hz))
        have dpi:=((ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).continuous.continuousAt.tendsto.comp
          (hpgrad.tendsto_at hz))
        exact (dqi.div (hval.tendsto_at hz) (hpos z hz).ne').mul dpi
      have H:(Tendsto (fun n=>cornerStaticDrift (q n) (p n) z) atTop (𝓝 (cornerStaticDrift v w z))):=by
        simpa only [cornerStaticDrift,Fin.sum_univ_two] using ((hi 0).add (hi 1)).neg
      simpa using (H.sub (tendsto_const_nhds (x:=cornerStaticDrift v w z))).abs
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- A genuine vanishing-density sequence has the static axial drift
equation on the interior whenever the stated actual local C1 limits
exist. The native weak-to-smooth theorem identifies the classical
interior equations; no boundary regularity is claimed. -/
theorem nativeCornerD0NormalizedP_static_limit
    {Λ r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 0))
    (v w:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip 0 (Real.pi/2)))
    (hw:ContDiffOn ℝ 1 w (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hHolder:∀z∈nativeCornerStrip 0 (Real.pi/2),∃r>0,closedBall z r⊆nativeCornerStrip 0 (Real.pi/2)∧
      ∃(Cv Cw:ℝ≥0),HolderOnWith Cv (1/3:ℝ≥0) (fderiv ℝ v) (closedBall z r)∧
        HolderOnWith Cw (1/3:ℝ≥0) (fderiv ℝ w) (closedBall z r))
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
      let p:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
      TendstoUniformlyOn q v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) (fderiv ℝ v) atTop K∧
      TendstoUniformlyOn p w atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (p n)) (fderiv ℝ w) atTop K):
    let U:=nativeCornerStrip 0 (Real.pi/2)
    ContDiffOn ℝ ∞ v U∧ContDiffOn ℝ ∞ w U∧
      (∀z∈U,Δ v z=0)∧∀z∈U,Δ w z=cornerStaticDrift v w z:=by
  intro U
  let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
  let p:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
  let F:=cornerStaticDrift v w
  let V:=fun n z=>logCornerTwistSource (S n) (T n) left north r0 (cornerShiftEquiv (t n) z)
  let Q:=fun n=>cornerNormalizedPull 1 (t n) (logCornerQ (S n) left north r0)
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hvc:ContinuousOn v U:=hv.continuousOn
  have hwc:ContinuousOn w U:=hw.continuousOn
  have hvd:ContinuousOn (fderiv ℝ v) U:=hv.continuousOn_fderiv_of_isOpen hU le_rfl
  have hwd:ContinuousOn (fderiv ℝ w) U:=hw.continuousOn_fderiv_of_isOpen hU le_rfl
  have hFc:ContinuousOn F U:=staticDrift_continuousOn hvc hvd hwd hpos
  have qs(n:ℕ):ContDiff ℝ ∞ (q n):=nativeCornerD0NormalizedDensity_smooth _ _ _ _ _ _
  obtain ⟨tmin,_,_,_,_,_,Hpos⟩:=nativeCornerD0NormalizedDensity_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax (L:=0) le_rfl left north
  have hDpos:∀ᶠ n in atTop,0<nativeCornerDensityMoment (S n) (T n) left north r0 (t n):=by
    filter_upwards [ht.eventually_ge_atTop tmin,hclass] with n hn hc
    exact (Hpos (S n) (T n) (t n) hn hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).1
  have hgeom:∀K:Set E₂,IsCompact K→K⊆U→∀ᶠ n in atTop,∀z∈K,
      logCornerMap (S n).μ left north r0 (cornerShiftEquiv (t n) z)∈Exterior:=by
    intro K hK hKU
    obtain ⟨L,hL,η,hη,hη',hsub⟩:=nativeCorner_compact_principal_rect hK hKU
    filter_upwards [ht.eventually_ge_atTop (L+1),hclass] with n hn hc z hz
    have hrx:r0<(S n).μ*Real.pi:=by linarith [hc.2.1,mul_pos (S n).μ_pos Real.pi_pos]
    have hθ:0<z 1∧z 1<Real.pi/2:=hKU hz
    have hx:z 0∈Icc (-L) L:=(hsub hz).1
    apply logCornerMap_interior (S n).μ_pos hr hrx (by linarith [Real.pi_pos]) left north
    · rw [cornerShiftEquiv_apply]
      change 0≤t n+z 0
      linarith [hx.1]
    · rwa [cornerShiftEquiv_apply]
  have hps:∀K:Set E₂,IsCompact K→K⊆U→∀ᶠ n in atTop,∀z∈K,ContDiffAt ℝ ∞ (p n) z:=by
    intro K hK hKU
    filter_upwards [hgeom K hK hKU] with n hn z hz
    exact nativeCornerD0NormalizedP_smoothAt _ _ _ _ _ _ (hn z hz)
  have hqL1:∀K:Set E₂,IsCompact K→K⊆U→Tendsto (fun n=>∫z in K,|q n z-v z|) atTop (𝓝 0):=by
    intro K hK hKU
    exact compact_uniform_l1 hK q v (Eventually.of_forall fun n=>(qs n).continuous.continuousOn)
      (hvc.mono hKU) (hlim K hK hKU).1
  have hpL1:∀K:Set E₂,IsCompact K→K⊆U→Tendsto (fun n=>∫z in K,|p n z-w z|) atTop (𝓝 0):=by
    intro K hK hKU
    exact compact_uniform_l1 hK p w ((hps K hK hKU).mono fun n hn z hz=>(hn z hz).continuousAt.continuousWithinAt)
      (hwc.mono hKU) (hlim K hK hKU).2.2.1
  have hqsrc:∀K:Set E₂,IsCompact K→K⊆U→Tendsto (fun n=>∫z in K,|Δ (q n) z-0|) atTop (𝓝 0):=by
    intro K hK hKU
    obtain ⟨L,hL,η,hη,hη',hsub⟩:=nativeCorner_compact_principal_rect hK hKU
    let E:=cornerPackedRect (-L) L (-(Real.pi/2)) Real.pi
    have hKE:K⊆E:=by
      intro z hz
      exact ⟨(hsub hz).1,⟨by linarith [(hKU hz).1,Real.pi_pos],by linarith [(hKU hz).2,Real.pi_pos]⟩⟩
    obtain ⟨hi,hm⟩:=nativeCornerD0NormalizedDensity_signed_source_tendsto_zero
      hΛ hr hry hrδ hδ hδπ hB hd hMmax (p:=1) (by norm_num) hL left north S T t ht hclass hD
    simp only [Real.rpow_one] at hi hm
    simp only [sub_zero]
    exact squeeze_zero (fun _=>setIntegral_nonneg hK.measurableSet (fun _ _=>abs_nonneg _))
      (fun n=>setIntegral_mono_set (hi n) (Eventually.of_forall fun _=>abs_nonneg _)
        (Eventually.of_forall hKE)) hm
  have hvweak:∀φ,IsSmoothTestOn U φ→(∫z,v z*Δ φ z)=0:=by
    have H:=weak_poisson_of_compact_L1_source_limit hU q v (fun _=>0)
      (fun K hK hKU=>Eventually.of_forall fun n z hz=>(qs n).contDiffAt)
      (fun K hK hKU=>(hvc.mono hKU).integrableOn_compact hK)
      (fun K hK hKU=>integrableOn_zero) hqL1 hqsrc
    intro φ hφ
    simpa using H φ hφ
  have hpsrc:∀K:Set E₂,IsCompact K→K⊆U→Tendsto (fun n=>∫z in K,|Δ (p n) z-F z|) atTop (𝓝 0):=by
    intro K hK hKU
    obtain ⟨L,hL,η,hη,hη',hsub⟩:=nativeCorner_compact_principal_rect hK hKU
    let E:=cornerPackedRect (-L) L η (Real.pi/2-η)
    have hKQ:K⊆cornerPackedRect (-L) L 0 (Real.pi/2):=by
      intro z hz
      exact ⟨(hsub hz).1,⟨(hKU hz).1.le,(hKU hz).2.le⟩⟩
    have hpsK:=hps K hK hKU
    have hlimK:=hlim K hK hKU
    have hqn:∀ᶠ n in atTop,ContinuousOn (q n) K∧ContinuousOn (fderiv ℝ (q n)) K∧
        ContinuousOn (fderiv ℝ (p n)) K:=by
      filter_upwards [hpsK] with n hn
      exact ⟨(qs n).continuous.continuousOn,(qs n).continuous_fderiv (by simp) |>.continuousOn,
        fun z hz=>((hn z hz).fderiv_right (m:=∞) (by simp)).continuousAt.continuousWithinAt⟩
    have hdr:=compact_static_drift_l1 hK q p v w hqn (hvc.mono hKU) (hvd.mono hKU)
      (hwd.mono hKU) (fun z hz=>hpos z (hKU hz)) hlimK.1 hlimK.2.1 hlimK.2.2.2
    have hVi(n:ℕ)(z:E₂):0≤V n z:=logCornerTwistSource_nonneg _ _ _ _ _ _
    have hVest {ε:ℝ}(hε:0<ε):∀ᶠ n in atTop,IntegrableOn (V n) K∧(∫z in K,V n z)≤ε:=by
      obtain ⟨τ,_,H⟩:=nativeCorner_interior_twist_energy_uniform_decay
        hΛ hr hry hrδ hδ hδπ hB hd hMmax left north hL hη hη' hε
      filter_upwards [ht.eventually_ge_atTop τ,hclass] with n hn hc
      have E0:IntegrableOn (fun z=>‖planarGradient
          (logCornerTwistPlane (S n) (T n) left north r0∘horizonAffine (t n) 0 false) z‖^2) E∧
          IntegrableOn (V n) E∧
          (∫z in E,‖planarGradient (logCornerTwistPlane (S n) (T n) left north r0∘horizonAffine (t n) 0 false) z‖^2+V n z)≤ε:=
        H (S n) (T n) (t n) hn hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
      refine ⟨E0.2.1.mono_set hsub,?_⟩
      refine (setIntegral_mono_set E0.2.1 (Eventually.of_forall (hVi n)) (Eventually.of_forall hsub)).trans ?_
      refine (setIntegral_mono_on E0.2.1 (E0.1.add E0.2.1) (cornerPackedRect_compact _ _ _ _).measurableSet ?_).trans E0.2.2
      intro z hz
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hVlim:Tendsto (fun n=>∫z in K,V n z) atTop (𝓝 0):=by
      apply tendsto_order.2
      refine ⟨?_,?_⟩
      · intro a ha
        exact Eventually.of_forall fun n=>ha.trans_le (setIntegral_nonneg hK.measurableSet (fun z _=>hVi n z))
      · intro a ha
        exact (hVest (show 0<a/2 by positivity)).mono fun n hn=>hn.2.trans_lt (by linarith)
    obtain ⟨hQi,hQlim⟩:=nativeCorner_window_potential_moment_tendsto_zero
      hΛ hr hry hrδ hδ hδπ hB hd hMmax (p:=1) (by norm_num) hL left north S T t ht hclass hD
    simp only [Real.rpow_one] at hQi hQlim
    have hQK:∀ᶠ n in atTop,IntegrableOn (fun z=>|Q n z|) K:=
      hQi.mono fun n hn=>hn.mono_set hKQ
    have hQKlim:Tendsto (fun n=>∫z in K,|Q n z|) atTop (𝓝 0):=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQlim
        (Eventually.of_forall fun _=>setIntegral_nonneg hK.measurableSet (fun _ _=>abs_nonneg _))
        (hQi.mono fun n hn=>setIntegral_mono_set hn (Eventually.of_forall fun _=>abs_nonneg _)
          (Eventually.of_forall hKQ))
    have HB:Tendsto (fun n=>(∫z in K,|cornerStaticDrift (q n) (p n) z-F z|)+
        2*(∫z in K,V n z)+(1/2)*(∫z in K,|Q n z|)) atTop (𝓝 0):=by
      simpa using (hdr.add (hVlim.const_mul 2)).add (hQKlim.const_mul (1/2:ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HB
      (Eventually.of_forall fun _=>setIntegral_nonneg hK.measurableSet (fun _ _=>abs_nonneg _)) ?_
    filter_upwards [hgeom K hK hKU,hDpos,hpsK,hqn,hVest (ε:=1) (by norm_num),hQK] with n hg hdn hpn hqcn hvi hqi
    have qpos(z:E₂)(hz:z∈K):0<q n z:=div_pos (logCornerR_pos _ _ _ _ _ (hg z hz)) hdn
    have hi:IntegrableOn (fun z=>|cornerStaticDrift (q n) (p n) z-F z|) K:=
      (((staticDrift_continuousOn hqcn.1 hqcn.2.1 hqcn.2.2 qpos).sub (hFc.mono hKU)).abs).integrableOn_compact hK
    have hLi:IntegrableOn (fun z=>|Δ (p n) z-F z|) K:=by
      have hsecond(i:Fin 2):ContinuousOn (partialDeriv i (partialDeriv i (p n))) K:=by
        intro z hz
        have h0:ContDiffAt ℝ ∞ (partialDeriv i (p n)) z:=
          ((hpn z hz).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
        exact ((h0.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
      have hs:ContinuousOn (Δ (p n)) K:=((hsecond 0).add (hsecond 1)).congr fun z hz=>by
        rw [euclidean_laplacian_eq_partial_sum (hpn z hz),Fin.sum_univ_two]
        rfl
      exact ((hs.sub (hFc.mono hKU)).abs).integrableOn_compact hK
    calc
      _≤∫z in K,|cornerStaticDrift (q n) (p n) z-F z|+2*V n z+(1/2)*|Q n z|:=by
        apply setIntegral_mono_on hLi ((hi.add (hvi.1.const_mul 2)).add (hqi.const_mul (1/2))) hK.measurableSet
        intro z hz
        have he:=nativeCornerD0NormalizedP_equation (S n) (T n) left north hr (t n) hdn (hg z hz)
        change Δ (p n) z=cornerStaticDrift (q n) (p n) z-2*V n z-
          logCornerQ (S n) left north r0 (cornerShiftEquiv (t n) z)/2 at he
        rw [show logCornerQ (S n) left north r0 (cornerShiftEquiv (t n) z)=Q n z by
          simp [Q,cornerNormalizedPull]] at he
        rw [he,show cornerStaticDrift (q n) (p n) z-2*V n z-Q n z/2-F z=
          (cornerStaticDrift (q n) (p n) z-F z)+(-2*V n z)+(-(Q n z/2)) by ring]
        change |(cornerStaticDrift (q n) (p n) z-F z)+(-2*V n z)+(-(Q n z/2))|≤
          |cornerStaticDrift (q n) (p n) z-F z|+2*V n z+(1/2)*|Q n z|
        have Hneg:|-2*V n z|=2*V n z:=by
          rw [abs_mul,abs_of_nonneg (hVi n z)]
          norm_num
        have HQ:|-(Q n z/2)|=(1/2)*|Q n z|:=by
          rw [abs_neg,abs_div]
          norm_num [div_eq_mul_inv,mul_comm]
        have H1:=abs_add_le (cornerStaticDrift (q n) (p n) z-F z) (-2*V n z)
        have H2:=abs_add_le ((cornerStaticDrift (q n) (p n) z-F z)+(-2*V n z)) (-(Q n z/2))
        rw [Hneg] at H1
        rw [HQ] at H2
        linarith
      _=_:=by
        have H1:(∫z in K,|cornerStaticDrift (q n) (p n) z-F z|+2*V n z)=
            (∫z in K,|cornerStaticDrift (q n) (p n) z-F z|)+∫z in K,2*V n z:=
          integral_add hi (hvi.1.const_mul 2)
        have H2:(∫z in K,|cornerStaticDrift (q n) (p n) z-F z|+2*V n z+(1/2)*|Q n z|)=
            (∫z in K,|cornerStaticDrift (q n) (p n) z-F z|+2*V n z)+∫z in K,(1/2)*|Q n z|:=
          integral_add (hi.add (hvi.1.const_mul 2)) (hqi.const_mul (1/2))
        rw [H2,H1,integral_const_mul,integral_const_mul]
  have hpweak:=weak_poisson_of_compact_L1_source_limit hU p w F hps
    (fun K hK hKU=>(hwc.mono hKU).integrableOn_compact hK)
    (fun K hK hKU=>(hFc.mono hKU).integrableOn_compact hK) hpL1 hpsrc
  exact harmonic_density_drift_weak_smooth hU hv hw hpos hHolder hvweak hpweak

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
