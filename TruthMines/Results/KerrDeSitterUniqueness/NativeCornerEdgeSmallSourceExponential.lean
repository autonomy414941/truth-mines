/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedEdgeSubcritical
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskInteriorSourceExponential
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorMatchedDiskInputs

/-! # Small-source exponential control on actual translated edge disks

The observation disk stays in the original matched edge chart. No trace
bound is needed when the source mass is already below the threshold. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- True fixed-radius endpoint estimates under a small mass condition,
in the same matched gauge as the original observation disk. -/
theorem nativeCornerMatchedEdge_small_source_exponential {Λ r0 δ B d Mmax r k:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hr':0<r)(hrsmall:r≤(Real.pi/64)/8)(hk:0<k):
    ∃tmin≥2,∃C≥0,∀(S:Space)(T:GlobalTwist S)(left north upper:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀s:ℝ, |s|≤2*(Real.pi/64) →
      let c:=microscopicEuclidean (s,0)
      let q:=nativeCornerMatchedEdgeQ S T left north upper r0 B t
      let σ:=nativeCornerMatchedEdgeSigma S T left north upper r0 t
      let Q:=cornerMatchedEdgePull upper t (logCornerQ S left north r0)
      (∫z in ball c (2*r),-Δ q z)≤surfaceMass/(2*k) →
      IntegrableOn (fun z=>Real.exp (k*σ z)) (ball c r) ∧
      (∫z in ball c r,Real.exp (k*σ z))≤C ∧
      IntegrableOn (fun z=>|Q z|^(k/2)) (ball c r) ∧
      (∫z in ball c r,|Q z|^(k/2))≤C:=by
  let R:=Real.pi/64
  have hR:0<R:=by dsimp [R];positivity
  have hR34:3*R≤4*(Real.pi/64):=by dsimp [R];linarith [Real.pi_pos]
  obtain ⟨t0,ht0,N,hN,H0⟩:=nativeCornerMatchedEdge_disk_bounds hΛ hr hry hrδ hδ hδπ hB hd hMmax
  obtain ⟨t1,ht1,L,hL,H1⟩:=nativeCorner_normalized_window_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax
  obtain ⟨C0,hC0,HC⟩:=disk_small_source_conformal_exponential hr' hN hN hN hk
  let Cσ:=Real.exp (k*retainedCorrectionBound B)*C0
  let CQ:=(2*Λ*L)^(k/2)*Cσ
  let tmin:=max t0 t1
  have hCσ:0≤Cσ:=by dsimp [Cσ];positivity
  refine ⟨tmin,ht0.trans (le_max_left _ _),max Cσ CQ,hCσ.trans (le_max_left _ _),?_⟩
  intro S T left north upper t ht hS hrx hb hM s hs c q σ Q hmass
  let p:=nativeCornerMatchedEdgeP S T left north upper r0 t
  let m:=nativeCornerRetainedReference S T left north r0 t
  obtain ⟨hq,hp,hneg,hqI,hpI,hgI⟩:=H0 S T left north upper t ((le_max_left _ _).trans ht) hS hrx hb hM
  have hc:‖c‖≤2*R:= (by
    have J:=microscopicEuclidean_norm_le ((s,0):OrbitPlane)
    simpa [c] using J.trans (by simpa [R] using hs))
  let A:=horizonAffineEquiv s 0 false
  have hA(z:E₂):A z=c+z:=by
    change horizonAffine (c 0) (c 1) false z=c+z
    exact center_affine_eq_add c z
  have hsub4:closedBall c (4*r)⊆ball (0:E₂) (3*R):=by
    intro z hz
    have hnorm:‖z-c‖≤4*r:=by simpa [mem_closedBall,dist_eq_norm] using hz
    have htri:=norm_add_le (z-c) c
    rw [sub_add_cancel] at htri
    apply mem_ball_zero_iff.mpr
    linarith [show r≤R/8 from hrsmall]
  have sub (v:ℝ)(hv:v≤4*r):ball c v⊆ball (0:E₂) (3*R):=
    fun z hz=>hsub4 (closedBall_subset_closedBall hv (ball_subset_closedBall hz))
  have hpre (v:ℝ):A⁻¹' ball c v=ball 0 v:=by
    ext z
    change dist (A z) c<v↔dist z 0<v
    rw [hA,dist_eq_norm,dist_zero_right,show c+z-c=z by abel]
  have hpres:MeasurePreserving A volume volume:=horizonAffine_preserving _ _ _
  have cv (F:E₂→ℝ)(v:ℝ):(∫z in ball 0 v,F (A z))=∫z in ball c v,F z:=by
    rw [←hpre v]
    conv_rhs=>rw [←hpres.map_eq,setIntegral_map_equiv]
  have hmap (v:ℝ)(hv:v≤4*r){z:E₂}(hz:z∈ball 0 v):A z∈ball (0:E₂) (3*R):=
    sub v hv (by rw [←hpre v] at hz;exact hz)
  let q':=q∘horizonAffine s 0 false
  let p':=p∘horizonAffine s 0 false
  have hq':ContDiffOn ℝ ∞ q' (ball 0 (4*r)):=
    fun z hz=>((hq.contDiffAt (isOpen_ball.mem_nhds
      (ball_subset_ball hR34 (hmap _ le_rfl hz)))).comp z
      (horizonAffine_smooth s 0 false).contDiffAt).contDiffWithinAt
  have hp':ContDiffOn ℝ ∞ p' (ball 0 (4*r)):=
    fun z hz=>((hp.contDiffAt (isOpen_ball.mem_nhds
      (ball_subset_ball hR34 (hmap _ le_rfl hz)))).comp z
      (horizonAffine_smooth s 0 false).contDiffAt).contDiffWithinAt
  have hLap (v:ℝ)(hv:v≤4*r)(z:E₂)(hz:z∈ball 0 v):Δ q' z=Δ q (A z):=
    horizonAffine_laplacian s 0 false
      (hq.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hR34 (hmap v hv hz))))
  have hneg':∀z∈ball 0 (2*r),Δ q' z≤0:=fun z hz=>by
    rw [hLap _ (by linarith) _ hz]
    exact hneg _ (hmap _ (by linarith) hz)
  have hE':(∫z in ball 0 (2*r),-Δ q' z)≤surfaceMass/(2*k):=by
    rw [setIntegral_congr_fun measurableSet_ball (fun z hz=>by rw [hLap _ (by linarith) _ hz]),
      cv (fun z=>-Δ q z)]
    exact hmass
  have hqL:(∫z in ball 0 (2*r),|q' z|)≤N:=by
    change (∫z in ball 0 (2*r),|q (A z)|)≤N
    rw [cv (fun z=>|q z|)]
    exact (setIntegral_mono_set hqI.1 (Eventually.of_forall (fun _=>abs_nonneg _))
      (Eventually.of_forall (sub _ (by linarith)))).trans hqI.2
  have hpL:(∫z in ball 0 r,|p' z|)≤N:=by
    change (∫z in ball 0 r,|p (A z)|)≤N
    rw [cv (fun z=>|p z|)]
    exact (setIntegral_mono_set hpI.1 (Eventually.of_forall (fun _=>abs_nonneg _))
      (Eventually.of_forall (sub _ (by linarith)))).trans hpI.2
  have hpG:diskDirichletEnergy p' 0 r≤N:=by
    unfold diskDirichletEnergy
    simp_rw [gradientMagnitude_sq_eq_gradSq]
    rw [setIntegral_congr_fun measurableSet_ball (fun z hz=>horizonAffine_gradSq s 0 false
      ((hp.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hR34
        (hmap _ (by linarith) hz)))).differentiableAt (by simp)))]
    change (∫z in ball 0 (3*r),gradSq p (A z))≤N
    rw [cv (gradSq p)]
    exact (setIntegral_mono_set hgI.1 (Eventually.of_forall (gradSq_nonneg p))
      (Eventually.of_forall (sub _ (by linarith)))).trans hgI.2
  obtain ⟨hI,hC⟩:=HC p' q' hp' hq' hneg' hqL hE' hpG hpL
  have hx:r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hy:r0<Real.pi:=by linarith [Real.pi_pos]
  have hbr:∀z∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north z|≤B:=by
    intro z hz
    apply hb north z
    cases north <;> simp [relativeAxisCollar,relativeAxisCollarLower,relativeAxisCollarUpper] at hz ⊢
    · exact ⟨hz.1,by linarith [hz.2.1],hz.2.2⟩
    · exact ⟨hz.1,hz.2.1,hz.2.2.trans hrδ⟩
  have hσC:Continuous σ:=by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply (cornerMatchedEdgePull_smoothAt upper t (f:=logCornerMatchedSigma S left north r0 m) ?_).continuousAt
    exact ((logCornerSigma_smooth_reflected S left north hr).sub contDiff_const).contDiffAt
  have hσi:IntegrableOn (fun z=>Real.exp (k*σ z)) (ball c r):=
    ((Real.continuous_exp.comp (continuous_const.mul hσC)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hσi':IntegrableOn (fun z=>Real.exp (k*σ (A z))) (ball 0 r):=by
    rw [←hpre r]
    exact (hpres.integrableOn_comp_preimage A.measurableEmbedding).mpr hσi
  have hσb:(∫z in ball c r,Real.exp (k*σ z))≤Cσ:=by
    rw [←cv (fun z=>Real.exp (k*σ z)) r]
    calc
      _≤∫z in ball 0 r,Real.exp (k*retainedCorrectionBound B)*Real.exp (k*(q' z-p' z)):=by
        apply setIntegral_mono_on hσi' (hI.const_mul _) measurableSet_ball
        intro z hz
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have J:=nativeCornerMatchedEdge_sigma_upper S T left north upper hr hx hy hB hbr
          (R:=3*R) (by dsimp [R];linarith [Real.pi_pos]) (ht0.trans ((le_max_left _ _).trans ht))
          (ball_subset_closedBall (hmap _ (by linarith) hz))
        change σ (A z)≤q' z-p' z+retainedCorrectionBound B at J
        nlinarith [mul_le_mul_of_nonneg_left J hk.le]
      _≤Cσ:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hC (Real.exp_nonneg _)
  have hm:Real.exp m≤L:=(H1 S T left north upper t ((le_max_right _ _).trans ht) hS hrx hb hM).2.2.2.2.2.2
  have hQeq(z:E₂):Q z=2*Λ*Real.exp m*Real.exp (2*σ z):=by
    change logCornerQ S left north r0 (cornerMatchedEdgeEquiv upper t z)=_
    rw [logCornerMatched_Q_eq S left north r0 m,hS]
    rfl
  have hQ0(z:E₂):0≤Q z:=by rw [hQeq];positivity
  have hQpow(z:E₂):|Q z|^(k/2)=(2*Λ*Real.exp m)^(k/2)*Real.exp (k*σ z):=by
    rw [abs_of_nonneg (hQ0 _),hQeq,Real.mul_rpow (by positivity) (Real.exp_nonneg _),←Real.exp_mul]
    congr 1;congr 1;ring
  have hQi:IntegrableOn (fun z=>|Q z|^(k/2)) (ball c r):=by simp_rw [hQpow];exact hσi.const_mul _
  have hQb:(∫z in ball c r,|Q z|^(k/2))≤CQ:=by
    simp_rw [hQpow]
    rw [integral_const_mul]
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity))
      hσb (integral_nonneg fun _=>Real.exp_nonneg _) (by positivity)
  exact ⟨hσi,hσb.trans (le_max_left _ _),hQi,hQb.trans (le_max_right _ _)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
