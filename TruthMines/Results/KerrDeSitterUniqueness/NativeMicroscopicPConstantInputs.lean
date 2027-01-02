/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQConstantLimit
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskConstantLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripSequences
import Mathlib.Tactic

/-! # Actual vanishing-gradient inputs on the microscopic disks

The ordinary same-centre log bounds already proved alongside
the weighted estimates are transported using the orientation
identity and finite periodization. The oriented P Dirichlet
density is bounded by the actual local source of Q; the Riesz
identity converts the coordinate gradient into the derivative
operator norm appearing in the local disk theorem. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function InnerProductSpace
open scoped Topology ContDiff Interval Matrix BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem microscopic_eventual_transverse_band
    (S : ℕ→Space) (c : ℕ→ℝ) {a b u v r : ℝ}
    (ha : 0<a) (hb : b<Real.pi) (hu : a<u) (hv : v<b)
    (hc : ∀ n,c n∈Icc u v)
    (hlim : Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,0<c n+(S n).μ*Real.pi*(-r) ∧ c n+(S n).μ*Real.pi*r<Real.pi := by
  have hd : 0<min (u-a) (b-v) := lt_min (sub_pos.mpr hu) (sub_pos.mpr hv)
  have H : Tendsto (fun n=>(S n).μ*Real.pi*r) atTop (𝓝 0) := by simpa using hlim.mul_const r
  filter_upwards [H.eventually (gt_mem_nhds hd)] with n hn
  have hlo:=hn.le.trans (min_le_left _ _)
  have hhi:=hn.le.trans (min_le_right _ _)
  exact ⟨by nlinarith [(hc n).1],by nlinarith [(hc n).2]⟩

private theorem microscopicPoint_band_of_norm (S : Space) (c r : ℝ)
    (hlo : 0<c+S.μ*Real.pi*(-r)) (hhi : c+S.μ*Real.pi*r<Real.pi)
    {z : E₂} (hz : ‖z‖≤r) : microscopicPoint S c z∈microscopicPolarBand := by
  have hy := abs_le.mp ((microscopic_coordinate_abs_le z 1).trans hz)
  have ep : 0≤S.μ*Real.pi := (mul_pos S.μ_pos Real.pi_pos).le
  change c+S.μ*Real.pi*z 1∈Ioo (0:ℝ) Real.pi
  exact ⟨hlo.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hy.1 ep) _),
    (add_le_add_right (mul_le_mul_of_nonneg_left hy.2 ep) _).trans_lt hhi⟩

private theorem orientedMicroscopicP_periodic (S : Space) (T : GlobalTwist S)
    (c x y : ℝ) (hy : c+(S.μ*Real.pi)*y∈Ioo 0 Real.pi) :
    orientedMicroscopicOrbitP S T c (x+2,y)=orientedMicroscopicOrbitP S T c (x,y) := by
  unfold orientedMicroscopicOrbitP orientedMicroscopicP
  by_cases H:surfaceGravityProfile S (Real.pi,0)≤surfaceGravityProfile S (0,0)
  · simpa [microscopicOrient,H] using microscopicP_periodic S T c x y hy
  · simp only [Function.comp_apply,microscopicOrient,H,ite_false,microscopicReverse_euclidean]
    have hh:=microscopicP_periodic S T c (1-x-2) y hy
    rw [show 1-x-2+2=1-x by ring] at hh
    rw [show 1-(x+2)=1-x-2 by ring]
    exact hh.symm

private theorem orientedMicroscopicP_smooth_ball (S : Space) (T : GlobalTwist S)
    (c r : ℝ) (hlo : 0<c+S.μ*Real.pi*(-r)) (hhi : c+S.μ*Real.pi*r<Real.pi) :
    ContDiffOn ℝ ∞ (orientedMicroscopicP S T c) (ball 0 r) := by
  unfold orientedMicroscopicP
  exact (microscopicPull_smoothOn S c (microscopic_target_p_smooth S T)).comp
    (microscopicOrient_smooth S).contDiffOn (fun z hz=>by
      change (microscopicPoint S c (microscopicOrient S z)).2∈Ioo 0 Real.pi
      rw [microscopicOrient_polar]
      exact microscopicPoint_band_of_norm S c r hlo hhi
        (by simpa only [mem_ball,dist_zero_right] using (mem_ball.mp hz).le))

/-- Actual smoothness and absolute mean bounds on every fixed
Euclidean disk. The supplied ordinary full-period logarithmic
estimate is exactly the one in microscopic_sequence_centres. -/
theorem orientedMicroscopicP_local_bounds (S : ℕ→Space) (T : ∀ n,GlobalTwist (S n)) (c : ℕ→ℝ)
    {a b u v : ℝ} (ha : 0<a) (hb : b<Real.pi) (hu : a<u) (hv : v<b)
    (hc : ∀ n,c n∈Icc u v)
    (hlim : Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0))
    (hLog : ∀ r≥0,∃ C≥0,∀ᶠ n in atTop,microscopicLocalLog (S n) (T n) (c n) r≤C)
    {R : ℝ} (hR : 0<R) :
    ∃ M≥0,∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (orientedMicroscopicP (S n) (T n) (c n)) (ball 0 (4*R))∧
        (∫ z in ball (0:E₂) R,|orientedMicroscopicP (S n) (T n) (c n) z|)≤M := by
  let r : ℝ:=4*R
  have hr : 0<r:=by dsimp [r];positivity
  obtain ⟨N,hN⟩:=exists_nat_gt r
  have hN' : r<2*(N:ℝ):=by linarith
  obtain ⟨C,hC,hEv⟩:=hLog r hr.le
  refine ⟨2*(N:ℝ)*C,by positivity,?_⟩
  filter_upwards [hEv,microscopic_eventual_transverse_band S c (r:=r) ha hb hu hv hc hlim] with n hn hbnd
  let Sn:=S n
  let Tn:=T n
  let cn:=c n
  let ell:=Sn.μ*Real.pi
  let pE:=orientedMicroscopicP Sn Tn cn
  let p:=orientedMicroscopicOrbitP Sn Tn cn
  let q:=orientedMicroscopicOrbitQ Sn Tn cn
  have ep : 0<ell:=mul_pos Sn.μ_pos Real.pi_pos
  have hband(y:ℝ)(hy:y∈Icc (-r) r):cn+ell*y∈Ioo 0 Real.pi:=
    ⟨hbnd.1.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hy.1 ep.le) _),
      (add_le_add_right (mul_le_mul_of_nonneg_left hy.2 ep.le) _).trans_lt hbnd.2⟩
  have pCont:ContinuousOn p {z:OrbitPlane|z.2∈Icc (-r) r}:=
    orientedMicroscopicP_band_continuous Sn Tn cn hbnd.1 hbnd.2
  have qCont:ContinuousOn q {z:OrbitPlane|z.2∈Icc (-r) r}:=
    orientedMicroscopicQ_band_continuous Sn Tn cn hbnd.1 hbnd.2
  let K:Set OrbitPlane:=Icc 0 2×ˢ Icc (-r) r
  have hJ : (∫ z in K,|p z|+|q z|)≤C:=by
    have E:=orientedMicroscopicLog_integral Sn Tn cn (by linarith : -r≤r) hbnd.1 hbnd.2
      (fun _=>1) continuous_const
    simpa only [one_mul] using (show (∫ z in K,1*(|p z|+|q z|))≤C from E.trans_le
      (by simpa only [one_mul,microscopicLocalLog] using hn))
  have pInt:IntegrableOn (fun z=>|p z|) K:=(pCont.abs.mono (fun _ hz=>hz.2)).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)
  have hBoth:IntegrableOn (fun z=>|p z|+|q z|) K:=
    ((pCont.abs.add qCont.abs).mono (fun _ hz=>hz.2)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have pMass :(∫ z in K,|p z|)≤C:=
    (setIntegral_mono_on pInt hBoth (measurableSet_Icc.prod measurableSet_Icc)
      (fun z _=>le_add_of_nonneg_right (abs_nonneg _))).trans hJ
  have pp(x y:ℝ)(hy:y∈Icc (-r) r):|p (x+2,y)|=|p (x,y)|:=
    congrArg abs (orientedMicroscopicP_periodic Sn Tn cn x y (hband y hy))
  let box:Set OrbitPlane:=Icc (-2*(N:ℝ)) (2*(N:ℝ))×ˢ Icc (-r) r
  have pBox:(∫ z in box,|p z|)≤2*(N:ℝ)*C:=by
    change (∫ z in Icc (-2*(N:ℝ)) (2*(N:ℝ))×ˢ Icc (-r) r,|p z|)≤_
    rw [microscopic_period_rectangle (by linarith : -r≤r) (f:=fun z=>|p z|) pCont.abs pp N]
    exact mul_le_mul_of_nonneg_left pMass (by positivity)
  have preSub:microscopicEuclidean ⁻¹' ball (0:E₂) R⊆box:=by
    intro z hz
    have H:‖microscopicEuclidean z‖<R:=by simpa only [mem_preimage,mem_ball,dist_zero_right] using hz
    have hx:|z.1|≤2*(N:ℝ):=(microscopic_coordinate_abs_le (microscopicEuclidean z) 0).trans (by dsimp [r] at hN';linarith)
    have hy:|z.2|≤r:=(microscopic_coordinate_abs_le (microscopicEuclidean z) 1).trans (by dsimp [r];linarith)
    obtain ⟨h1,h2⟩:=abs_le.mp hx
    exact ⟨⟨by linarith only [h1],h2⟩,abs_le.mp hy⟩
  have piBox:IntegrableOn (fun z=>|p z|) box:=(pCont.abs.mono (fun _ hz=>hz.2)).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)
  refine ⟨orientedMicroscopicP_smooth_ball Sn Tn cn r hbnd.1 hbnd.2,?_⟩
  rw [microscopicEuclidean_integral]
  exact (setIntegral_mono_set piBox (Eventually.of_forall fun _=>abs_nonneg _) preSub.eventuallySubset).trans pBox

private theorem microscopic_gradient_norm_sq (f : E₂→ℝ) (z : E₂) :
    ‖fderiv ℝ f z‖^2=∑ i:Fin 2,(partialDeriv i f z)^2 := by
  let L:=fderiv ℝ f z
  let v:E₂:=(InnerProductSpace.toDual ℝ _).symm L
  have hv_norm : ‖v‖=‖L‖:=(InnerProductSpace.toDual ℝ _).symm.norm_map L
  have hcoord (i:Fin 2):partialDeriv i f z=v i:=by
    have h1:L (stdBasis i)=inner ℝ v (stdBasis i):=by simp [v]
    rw [partialDeriv,h1,EuclideanSpace.inner_single_right]
    simp
  have H:(∑ i:Fin 2,(partialDeriv i f z)^2)=‖v‖^2:=by
    simp_rw [hcoord,EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    simp [Real.norm_eq_abs,sq_abs]
  rw [H,hv_norm]

/-- The true local P Dirichlet energy tends to zero: no
replacement of the derivative norm by a proxy is involved. -/
theorem orientedMicroscopicP_disk_energy_zero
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
    Tendsto (fun n=>diskDirichletEnergy (orientedMicroscopicP (S n) (T n) (c n)) 0 R) atTop (𝓝 0) := by
  obtain ⟨M,hM,hEv⟩:=orientedMicroscopicQ_disk_bounds S T c ha hab hb hu hv hc hlim hBound hSource
    (R:=2*R) (by positivity)
  have hU:Tendsto (fun n=>M*((S n).μ*Real.pi)^2) atTop (𝓝 0):=by
    simpa using (hlim.pow 2).const_mul M
  apply squeeze_zero' (Eventually.of_forall fun _=>diskDirichletEnergy_nonneg _ _ _) _ hU
  filter_upwards [hEv,microscopic_eventual_transverse_band S c (r:=4*R) ha hb hu hv hc hlim] with n hn hbnd
  let Sn:=S n
  let Tn:=T n
  let cn:=c n
  let p:=orientedMicroscopicP Sn Tn cn
  let q:=orientedMicroscopicQ Sn Tn cn
  let src:=orientedMicroscopicSource Sn Tn cn
  have hbPoint (z:E₂)(hz:z∈ball 0 (4*R)):microscopicPoint Sn cn z∈microscopicPolarBand:=
    microscopicPoint_band_of_norm Sn cn _ hbnd.1 hbnd.2 (by simpa only [mem_ball,dist_zero_right] using (mem_ball.mp hz).le)
  have pSmooth:ContDiffOn ℝ ∞ p (ball 0 (4*R)):=
    orientedMicroscopicP_smooth_ball Sn Tn cn _ hbnd.1 hbnd.2
  have gCont:ContinuousOn (fun z=>gradientMagnitude p z^2) (closedBall 0 (3*R)):=
    ((pSmooth.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).norm.pow 2).mono
      (closedBall_subset_ball (by linarith))
  have gi:IntegrableOn (fun z=>gradientMagnitude p z^2) (ball 0 (3*R)):=
    (gCont.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  let box:Set OrbitPlane:=Icc (-(4*R)) (4*R)×ˢ Icc (-(4*R)) (4*R)
  have siBox:IntegrableOn (fun z=>src (microscopicEuclidean z)) box:=
    ((orientedMicroscopicSource_band_continuous Sn Tn cn hbnd.1 hbnd.2).mono
       (fun _ hz=>hz.2)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have preSub:microscopicEuclidean ⁻¹' ball (0:E₂) (4*R)⊆box:=by
    intro z hz
    have H:‖microscopicEuclidean z‖<4*R:=by simpa only [mem_preimage,mem_ball,dist_zero_right] using hz
    have H0:|z.1|≤‖microscopicEuclidean z‖:=microscopic_coordinate_abs_le (microscopicEuclidean z) 0
    have H1:|z.2|≤‖microscopicEuclidean z‖:=microscopic_coordinate_abs_le (microscopicEuclidean z) 1
    exact ⟨abs_le.mp (H0.trans H.le),abs_le.mp (H1.trans H.le)⟩
  have si:IntegrableOn src (ball (0:E₂) (4*R)):=
    (microscopicEuclidean_integrableOn src _).2 (siBox.mono_set preSub)
  have hS : (∫ z in ball (0:E₂) (4*R),src z)≤M*((S n).μ*Real.pi)^2:=by
    calc
      _=∫z in ball (0:E₂) (4*R),-Laplacian.laplacian q z:=
        setIntegral_congr_fun measurableSet_ball (fun z hz=>(orientedMicroscopic_q_equation Sn Tn cn (hbPoint z hz)).symm)
      _≤_:=by simpa only [show 2*(2*R)=4*R by ring,q,Sn,Tn,cn] using hn.2.2.2
  have hsub:ball (0:E₂) (3*R)⊆ball 0 (4*R):=ball_subset_ball (by linarith)
  unfold diskDirichletEnergy
  calc
    _≤∫ z in ball (0:E₂) (3*R),src z:=by
      apply setIntegral_mono_on gi (si.mono_set hsub) measurableSet_ball
      intro z hz
      unfold gradientMagnitude
      rw [microscopic_gradient_norm_sq]
      exact orientedMicroscopicDirichlet_le_source Sn Tn cn (hbPoint z (hsub hz))
    _≤∫z in ball (0:E₂) (4*R),src z:=
      setIntegral_mono_set si (Eventually.of_forall fun z=>microscopicSource_nonneg Sn Tn cn _) hsub.eventuallySubset
    _≤_:=hS

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
