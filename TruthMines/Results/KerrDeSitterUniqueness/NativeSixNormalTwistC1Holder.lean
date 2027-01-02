/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialNormalHolderMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalDriftHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAngularCoupledSourceAlgebra
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalDriftHolder
import Mathlib.Tactic

/-! # Six-normal fourth-twist source estimate

The two meridional derivative quotients have an ordinary L12 moment
on the actual six-dimensional normal block, since
12(1−4/5)=12/5<6. They multiply the bounded fourth-twist field.
The remaining first derivatives are genuine bounded drift terms.
The verified linear-drift estimate therefore applies in dimensions
seven and eight. All lower-field and value bounds are explicit inputs.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped ENNReal NNReal ContDiff Topology Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- The actual signed meridional data required for the Hardy
quotients. The positivity and normal derivative conditions are
explicit on the larger ball and the closed meridian, respectively. -/
structure SixNormalMeridianData (i:Fin 2)(q v:Euclidean 2→ℝ)(R W:ℝ)(H:ℝ≥0):Prop where
  q_smooth:ContDiff ℝ ∞ q
  v_smooth:ContDiff ℝ ∞ v
  q_positive:∀x∈ball 0 (2*R),0<q x
  log_gradient:∀x∈closedBall 0 R,‖fderiv ℝ (fun y=>Real.log (q y)) x‖≤W
  axial_gradient:∀x∈closedBall 0 R,‖fderiv ℝ v x‖≤W
  log_holder:HolderOnWith H (4/5:ℝ≥0) (fderiv ℝ (fun y=>Real.log (q y))) (closedBall 0 R)
  axial_holder:HolderOnWith H (4/5:ℝ≥0) (fderiv ℝ v) (closedBall 0 R)
  log_normal_zero:∀x∈closedBall 0 R,x i=0→partialDeriv i (fun y=>Real.log (q y)) x=0
  axial_normal_zero:∀x∈closedBall 0 R,x i=0→partialDeriv i v x=0

structure SixNormalTwistC1Data {n:ℕ}(Z:Euclidean n→ℝ)(r:ℝ)(C:ℝ≥0):Prop where
  value_gradient:∀x∈closedBall 0 r,|Z x|≤C∧‖fderiv ℝ Z x‖≤C
  gradient_holder:HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ Z) (closedBall 0 r)

/-- The true quotient-driven equation. The lifted fields are
smooth; the two quotient terms may be singular in estimates, but
the equation uses their actual measurable regular values. -/
theorem sixNormalTwist_C1_of_quotient_data {n b:ℕ}(hn:3≤n)(hn8:n≤8)
    {R M W:ℝ}{H:ℝ≥0}(hR:0<R)(hR1:R≤1)(hM:0≤M)(hW:0≤W)
    (split:Euclidean n→Euclidean 6×Euclidean b)
    (hm:MeasurePreserving split volume ((volume:Measure (Euclidean 6)).prod volume))
    (hNorm:∀z,‖(split z).1‖≤‖z‖∧‖(split z).2‖≤‖z‖)
    (i:Fin 2)(π:Euclidean n→Euclidean 2)
    (hπ:∀z∈ball (0:Euclidean n) R,π z∈closedBall 0 R∧π z i=‖(split z).1‖):
    ∃C:ℝ≥0,∀(q v:Euclidean 2→ℝ)(Q V Z Gq Gv:Euclidean n→ℝ),
      SixNormalMeridianData i q v R W H→
      ContDiff ℝ ∞ Q→ContDiff ℝ ∞ V→ContDiff ℝ ∞ Z→
      (∀z∈closedBall 0 R,|Z z|≤M)→
      (∀z∈ball 0 R,Q z=q (π z)∧V z=v (π z)∧
        ‖fderiv ℝ Q z‖=‖fderiv ℝ q (π z)‖∧
        ‖fderiv ℝ V z‖=‖fderiv ℝ v (π z)‖)→
      AEStronglyMeasurable Gq (volume.restrict (ball 0 R))→
      AEStronglyMeasurable Gv (volume.restrict (ball 0 R))→
      (∀z∈ball 0 R,(split z).1≠0→
        Gq z=partialDeriv i (fun x=>Real.log (q x)) (π z)/(π z i)∧
        Gv z=partialDeriv i v (π z)/(π z i))→
      (∀z∈ball 0 R,Δ Z z= -angularEuclideanDot Q Z z/Q z+
        4*angularEuclideanDot V Z z-4*Z z*(Gq z-4*Gv z))→
      SixNormalTwistC1Data Z (R/32) C:=by
  obtain ⟨N,hN,HN⟩:=radialBlock_normalQuotient_memLp (a:=6) (b:=b) (k:=n) (n:=2)
    (β:=4/5) (H:=H) (p:=12) (by norm_num) (by rw [←NNReal.coe_lt_coe];norm_num)
    (by norm_num) hR (by norm_num) (by norm_num) split hm hNorm
  let P:= (4*M)^(12:ℝ)*(2:ℝ)^12*(N+4^(12:ℝ)*N)
  have hP:0≤P:=by dsimp[P];positivity
  have hp:(n:ℝ)<12:=by have Hn:(n:ℝ)≤8:=by exact_mod_cast hn8
                       linarith
  have hpq:(12:ℝ).HolderConjugate (12/11:ℝ):=Real.holderConjugate_iff.mpr (by norm_num)
  obtain ⟨C,HC⟩:=euclidean_linearDrift_C1_holder_bound hn hp hpq hR hM
    (B:=5*W) (by positivity) hP
  refine ⟨C,?_⟩
  intro q v Q V Z Gq Gv Hd hQs hVs hZ hZM hLift hGqm hGvm hG hEq
  let l:=fun x=>Real.log (q x)
  have hls:ContDiffOn ℝ 1 l (ball 0 (2*R)):=
    (Hd.q_smooth.contDiffOn.log (fun x hx=>(Hd.q_positive x hx).ne')).of_le (by simp)
  obtain ⟨hqi,hqM⟩:=HN i 0 (by simp) l hls Hd.log_holder Hd.log_normal_zero π Gq hGqm hπ
    (fun z hz hnz=>(hG z hz hnz).1)
  obtain ⟨hvi,hvM⟩:=HN i 0 (by simp) v (Hd.v_smooth.contDiffOn.of_le (by simp))
    Hd.axial_holder Hd.axial_normal_zero π Gv hGvm hπ (fun z hz hnz=>(hG z hz hnz).2)
  have hqI:IntegrableOn (fun z=>|Gq z|^(12:ℝ)) (ball 0 R):=by
    have H:=(integrable_norm_rpow_iff hGqm (by norm_num : ENNReal.ofReal 12≠0) ENNReal.ofReal_ne_top).mpr hqi
    change Integrable _ (volume.restrict (ball 0 R))
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤12),Real.norm_eq_abs] using H
  have hvI:IntegrableOn (fun z=>|Gv z|^(12:ℝ)) (ball 0 R):=by
    have H:=(integrable_norm_rpow_iff hGvm (by norm_num : ENNReal.ofReal 12≠0) ENNReal.ofReal_ne_top).mpr hvi
    change Integrable _ (volume.restrict (ball 0 R))
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤12),Real.norm_eq_abs] using H
  let F:=fun z=>4*M*(|Gq z|+4*|Gv z|)
  let D:=fun z=>(4*M)^(12:ℝ)*(2:ℝ)^12*(|Gq z|^(12:ℝ)+4^(12:ℝ)*|Gv z|^(12:ℝ))
  have hF0(z:Euclidean n):0≤F z:=by dsimp[F];positivity
  have hqa:AEStronglyMeasurable (fun z=>|Gq z|) (volume.restrict (ball 0 R)):=
    continuous_abs.comp_aestronglyMeasurable hGqm
  have hva:AEStronglyMeasurable (fun z=>|Gv z|) (volume.restrict (ball 0 R)):=
    continuous_abs.comp_aestronglyMeasurable hGvm
  have hFm:AEStronglyMeasurable F (volume.restrict (ball 0 R)):=
    (hqa.add (hva.const_mul 4)).const_mul _
  have hFD(z:Euclidean n):|F z|^(12:ℝ)≤D z:=by
    have H:=nonnegative_sum_rpow_bound (abs_nonneg (Gq z))
      (show 0≤4*|Gv z| by positivity) (by norm_num : (0:ℝ)≤12)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) (abs_nonneg _)] at H
    rw [abs_of_nonneg (hF0 z)]
    calc
      _=(4*M)^(12:ℝ)*(|Gq z|+4*|Gv z|)^(12:ℝ):=Real.mul_rpow (by positivity) (by positivity)
      _≤(4*M)^(12:ℝ)*((2:ℝ)^12*(|Gq z|^(12:ℝ)+4^(12:ℝ)*|Gv z|^(12:ℝ))):=
        mul_le_mul_of_nonneg_left H (by positivity)
      _=D z:=by dsimp[D];ring
  have hDI:IntegrableOn D (ball 0 R):=
    (hqI.add (hvI.const_mul _)).const_mul _
  have hFI:IntegrableOn (fun z=>|F z|^(12:ℝ)) (ball 0 R):=
    hDI.mono' ((continuous_id.abs.rpow_const (fun _=>Or.inr (by norm_num))).comp_aestronglyMeasurable hFm)
      (Eventually.of_forall (fun z=>by rw [Real.norm_of_nonneg (by positivity)];exact hFD z))
  have hFmem:MemLp F (ENNReal.ofReal 12) (volume.restrict (ball 0 R)):=by
    apply (integrable_norm_rpow_iff hFm (by norm_num) ENNReal.ofReal_ne_top).mp
    change Integrable _ (volume.restrict (ball 0 R)) at hFI
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤12),Real.norm_eq_abs] using hFI
  have hFM:(∫ z in ball 0 R,|F z|^(12:ℝ))≤P:=by
    refine (integral_mono_ae hFI hDI (Eventually.of_forall hFD)).trans ?_
    unfold D P
    rw [integral_const_mul,integral_add hqI (hvI.const_mul _),integral_const_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hqM (mul_le_mul_of_nonneg_left hvM (by positivity))) (by positivity)
  have hDrift:∀z∈ball 0 R,|Δ Z z|≤5*W*‖fderiv ℝ Z z‖+|F z|:=by
    intro z hz
    obtain ⟨hQ,hV,hQD,hVD⟩:=hLift z hz
    have hmap:π z∈closedBall (0:Euclidean 2) R:=(hπ z hz).1
    have hp:0<q (π z):=Hd.q_positive _ (closedBall_subset_ball (by linarith) hmap)
    have hpQ:0<Q z:=hQ ▸ hp
    have hlog:‖angularLogDrift Q z‖≤W:=by
      rw [angularLogDrift,norm_smul,angularGradient_norm,hQD,hQ]
      have H: fderiv ℝ l (π z)=(q (π z))⁻¹ • fderiv ℝ q (π z):=
        ((Hd.q_smooth.differentiable (by simp) _).hasFDerivAt.log hp.ne').fderiv
      rw [←norm_smul,←H]
      exact Hd.log_gradient _ hmap
    have hA:= (angular_log_drift_abs_le hpQ Z).trans
      (mul_le_mul_of_nonneg_right hlog (norm_nonneg _))
    have hB:|angularEuclideanDot V Z z|≤W*‖fderiv ℝ Z z‖:=
      (angularEuclideanDot_abs_le V Z z).trans (by
        rw [hVD];exact mul_le_mul_of_nonneg_right (Hd.axial_gradient _ hmap) (norm_nonneg _))
    have hGd:|Gq z-4*Gv z|≤|Gq z|+4*|Gv z|:=by
      exact (abs_sub _ _).trans_eq (by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)])
    have hC:|4*Z z*(Gq z-4*Gv z)|≤F z:=by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hZM z (ball_subset_closedBall hz)) (by norm_num))
        hGd (abs_nonneg _) (by positivity)
    rw [hEq z hz,abs_of_nonneg (hF0 z)]
    calc
      _≤|-angularEuclideanDot Q Z z/Q z+4*angularEuclideanDot V Z z|+
          |4*Z z*(Gq z-4*Gv z)|:=abs_sub _ _
      _≤|-angularEuclideanDot Q Z z/Q z|+|4*angularEuclideanDot V Z z|+F z:=
        add_le_add (abs_add_le _ _) hC
      _≤W*‖fderiv ℝ Z z‖+4*(W*‖fderiv ℝ Z z‖)+F z:=by
        rw [neg_div,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
        exact add_le_add (add_le_add hA (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ)≤4))) le_rfl
      _=_:=by ring
  obtain ⟨hval,hHolder⟩:=HC 0 Z F hZ hZM hFmem hFM hDrift
  have hα:(1/3:ℝ≥0)≤Real.toNNReal (1-(n:ℝ)/12):=by
    rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ (by linarith : 0≤1-(n:ℝ)/12)]
    have H:(n:ℝ)≤8:=by exact_mod_cast hn8
    norm_num
    linarith
  have hdiam:∀x∈closedBall (0:Euclidean n) (R/32),∀y∈closedBall 0 (R/32),edist x y≤(1:ℝ≥0):=by
    intro x hx y hy
    have H:dist x y≤1:=by
      have hh:=dist_triangle x (0:Euclidean n) y
      rw [dist_comm (0:Euclidean n) y] at hh
      linarith [mem_closedBall.mp hx,mem_closedBall.mp hy]
    rw [edist_dist]
    exact (ENNReal.ofReal_le_ofReal H).trans_eq (by norm_num)
  exact ⟨hval,by simpa using hHolder.of_le hdiam hα⟩

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
