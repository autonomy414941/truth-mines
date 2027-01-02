/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialAxialProductDrift
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialNormalHolderMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalDriftHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalDriftHolder
import Mathlib.Tactic

/-! The finite radial-dimension-two Hardy moment in the first
regular axial logarithm bootstrap. The signed meridian logarithm
has gradient Holder exponent 15/16, so the true normal quotient
has finite ordinary twentieth moment. Bounded linear drift and
that source give the actual lifted C1,1-n/20 estimate. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff NNReal ENNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n k:ℕ}

/-- The actual radial Hardy and linear-drift estimates for the
specified dimension-two normal block. The lift and its norm
identities are explicit; the scalar equation is the actual product
equation, with the true smooth normal derivative quotient. -/
theorem radial_axialProduct_holder_twenty (hn:3≤n)(hn4:n≤4)
    {R M B Pcap Tcap:ℝ}(hR:0<R)(hM:0≤M)(hB:0≤B)(hP:0≤Pcap)(hT:0≤Tcap)
    (H:ℝ≥0)(split:Euclidean n→Euclidean 2×Euclidean k)
    (hm:MeasurePreserving split volume ((volume:Measure (Euclidean 2)).prod volume))
    (hNorm:∀z,‖(split z).1‖≤‖z‖∧‖(split z).2‖≤‖z‖)
    (P:Euclidean n→OrbitPlane)(Pc:Continuous P)(i:Fin 2)
    (hπnorm:∀z,‖microscopicEuclidean (P z)‖=‖z‖)
    (hπrad:∀z,microscopicEuclidean (P z) i=‖(split z).1‖):
    ∃C:ℝ≥0,∀(q v Q T g:OrbitPlane→ℝ),
      ContDiff ℝ ∞ q→ContDiff ℝ ∞ (q∘P)→ContDiff ℝ ∞ (v∘P)→Continuous g→
      (∀p,orbD i q p=microscopicEuclidean p i*g p)→
      (∀z∈ball (0:E₂) (2*R),0<q (euclideanPlane z))→
      (∀z∈closedBall (0:E₂) R,‖fderiv ℝ (fun w:E₂=>Real.log (q (euclideanPlane w))) z‖≤B)→
      HolderOnWith H (15/16:ℝ≥0) (fderiv ℝ (fun w:E₂=>Real.log (q (euclideanPlane w)))) (closedBall 0 R)→
      (∀z,‖fderiv ℝ (q∘P) z‖=‖fderiv ℝ (q∘euclideanPlane) (microscopicEuclidean (P z))‖)→
      (∀z∈closedBall (0:Euclidean n) R,|v (P z)|≤M)→
      (∀z∈ball (0:Euclidean n) R,|Q (P z)|≤Pcap∧|T (P z)|≤Tcap)→
      (∀z∈ball (0:Euclidean n) R,
        Δ (fun w=>q (P w)*v (P w)) z=conductivityDiv (v∘P) (q∘P) z-
          q (P z)*Q (P z)/2-2*q (P z)*T (P z)-g (P z))→
      (∀z∈closedBall (0:Euclidean n) (R/32),|v (P z)|≤(C:ℝ)∧
        ‖fderiv ℝ (v∘P) z‖≤(C:ℝ))∧
      HolderOnWith C (Real.toNNReal (1-(n:ℝ)/20)) (fderiv ℝ (v∘P)) (closedBall 0 (R/32)):=by
  obtain ⟨N,hN,HN⟩:=radialBlock_normalQuotient_memLp
    (n:=2) (β:=15/16) (H:=H) (p:=20) (R:=R)
    (by norm_num) (by norm_num) (by norm_num) hR (by norm_num) (by norm_num)
    split hm hNorm
  let A:=Pcap/2+2*Tcap
  let U:=volume.real (ball (0:Euclidean n) R)
  let J:ℝ:=(2:ℝ)^(20:ℝ)*(A^(20:ℝ)*U+N)
  have hA:0≤A:=by dsimp [A];positivity
  have hU:0≤U:=measureReal_nonneg
  have hJ:0≤J:=by dsimp[J];positivity
  have hnp:(n:ℝ)<20:=by
    have Hn:(n:ℝ)≤4:=by exact_mod_cast hn4
    linarith
  have hpq:(20:ℝ).HolderConjugate (20/19:ℝ):=by rw [Real.holderConjugate_iff];norm_num
  obtain ⟨C,HC⟩:=euclidean_linearDrift_C1_holder_bound hn hnp hpq hR hM
    (show 0≤4*B by positivity) hJ
  refine ⟨C,?_⟩
  intro q v Q T g qs qLs vLs gs hder hpos hdr hHold hqnorm hv hQT hEq
  let qL:=q∘P
  let vL:=v∘P
  let G:=fun z=>g (P z)/q (P z)
  let l:=fun z:E₂=>Real.log (q (euclideanPlane z))
  have q2s:ContDiff ℝ ∞ (q∘euclideanPlane):=qs.comp euclideanPlane.contDiff
  have ls:ContDiffOn ℝ 1 l (ball 0 (2*R)):=by
    exact (q2s.of_le (by simp)).contDiffOn.log (fun z hz=>(hpos z hz).ne')
  have hπC(z:Euclidean n)(hz:z∈closedBall 0 R):microscopicEuclidean (P z)∈closedBall 0 R:=by
    rw [mem_closedBall,dist_zero_right] at hz ⊢
    rwa [hπnorm]
  have hposC(z:E₂)(hz:z∈closedBall 0 R):0<q (euclideanPlane z):=hpos z
    (closedBall_subset_ball (by linarith) hz)
  have hposL(z:Euclidean n)(hz:z∈closedBall 0 R):0<qL z:=by
    change 0<q (P z)
    simpa only [microscopicEuclidean_plane] using hposC _ (hπC z hz)
  have hpartial(z:E₂)(hz:z∈closedBall 0 R):partialDeriv i l z=
      orbD i q (euclideanPlane z)/q (euclideanPlane z):=by
    have HH:=packed_logDensity_partial qs i (hposC z hz)
    rw [microscopicEuclidean_leftInv] at HH
    exact HH
  have hzero:∀z∈closedBall (0:E₂) R,z i=0→partialDeriv i l z=0:=by
    intro z hz hi
    rw [hpartial z hz,hder,microscopicEuclidean_leftInv,hi,zero_mul,zero_div]
  have hGm:Measurable G:=(gs.comp Pc).measurable.div (qs.continuous.comp Pc).measurable
  have hG:=HN i (0:E₂) (by simp) l ls hHold hzero (fun z=>microscopicEuclidean (P z)) G
    hGm.aestronglyMeasurable
    (fun z hz=>⟨hπC z (ball_subset_closedBall hz),hπrad z⟩) (by
      intro z hz hne
      have hC:=hπC z (ball_subset_closedBall hz)
      rw [hpartial _ hC,microscopicEuclidean_plane,hder,hπrad]
      have hp0:‖(split z).1‖≠0:=norm_ne_zero_iff.mpr hne
      dsimp [G]
      field_simp [hp0,(hposL z (ball_subset_closedBall hz)).ne'])
  change MemLp G (ENNReal.ofReal (20:ℝ)) (volume.restrict (ball 0 R))∧_ at hG
  let f:=fun z=>A+|G z|
  let :IsFiniteMeasure (volume.restrict (ball (0:Euclidean n) R)):=isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hf:MemLp f (ENNReal.ofReal (20:ℝ)) (volume.restrict (ball 0 R)):=(memLp_const A).add hG.1.norm
  have hGi:IntegrableOn (fun z=>|G z|^(20:ℝ)) (ball 0 R):=by
    have HH:=(integrable_norm_rpow_iff hG.1.aestronglyMeasurable
      (by norm_num : ENNReal.ofReal (20:ℝ)≠0) ENNReal.ofReal_ne_top).2 hG.1
    change Integrable (fun z=>|G z|^(20:ℝ)) (volume.restrict (ball 0 R))
    simpa only [ENNReal.toReal_ofReal (by norm_num : 0≤(20:ℝ)),Real.norm_eq_abs] using HH
  have hfi:IntegrableOn (fun z=>|f z|^(20:ℝ)) (ball 0 R):=by
    have HH:=(integrable_norm_rpow_iff hf.aestronglyMeasurable
      (by norm_num : ENNReal.ofReal (20:ℝ)≠0) ENNReal.ofReal_ne_top).2 hf
    change Integrable (fun z=>|f z|^(20:ℝ)) (volume.restrict (ball 0 R))
    simpa only [ENNReal.toReal_ofReal (by norm_num : 0≤(20:ℝ)),Real.norm_eq_abs] using HH
  have hconst:IntegrableOn (fun _:Euclidean n=>A^(20:ℝ)) (ball 0 R):=
    integrableOn_const measure_ball_lt_top.ne
  have hFM:(∫z in ball 0 R,|f z|^(20:ℝ))≤J:=by
    have H0:=setIntegral_mono_on hfi ((hconst.add hGi).const_mul ((2:ℝ)^(20:ℝ))) measurableSet_ball
      (fun z _=>by
        change (abs (A + |G z|))^(20:ℝ)≤_
        rw [abs_of_nonneg (add_nonneg hA (abs_nonneg _))]
        exact nonnegative_sum_rpow_bound hA (abs_nonneg _) (by norm_num))
    change (∫z in ball 0 R,|f z|^(20:ℝ))≤(∫z in ball 0 R,(2:ℝ)^(20:ℝ)*(A^(20:ℝ)+|G z|^(20:ℝ))) at H0
    rw [integral_const_mul,integral_add hconst hGi,setIntegral_const,smul_eq_mul] at H0
    change _≤(2:ℝ)^(20:ℝ)*(U*A^(20:ℝ)+(∫ z in ball 0 R,|G z|^(20:ℝ))) at H0
    rw [mul_comm U] at H0
    exact H0.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hG.2) (by positivity))
  have hDrift(z:Euclidean n)(hz:z∈ball 0 R):|Δ vL z|≤4*B*‖fderiv ℝ vL z‖+|f z|:=by
    have hC:=ball_subset_closedBall hz
    have hqz:=hposL z hC
    have H0:‖fderiv ℝ qL z‖/qL z≤B:=by
      rw [hqnorm z]
      change ‖fderiv ℝ (q∘euclideanPlane) (microscopicEuclidean (P z))‖/q (P z)≤B
      rw [←packed_logDensity_norm qs (show 0<q (P z) from hqz)]
      exact hdr _ (hπC z hC)
    have E:=axialProduct_euclidean_drift_bound qLs vLs hqz hB hn4 H0 (hEq z hz)
    have hF:0≤f z:=add_nonneg hA (abs_nonneg _)
    rw [abs_of_nonneg hF]
    have H1:=hQT z hz
    change |Δ vL z|≤_ at E
    change |Δ vL z|≤4*B*‖fderiv ℝ vL z‖+(A+|g (P z)/q (P z)|)
    dsimp [A] at *
    linarith only [E,H1.1,H1.2]
  exact HC 0 vL f vLs hv hf hFM hDrift

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
