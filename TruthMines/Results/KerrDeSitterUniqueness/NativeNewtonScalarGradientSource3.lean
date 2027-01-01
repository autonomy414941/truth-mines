/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLocalWeakPoissonHolder
import Mathlib.Tactic

/-! # Scalar forcing as the actual divergence of a Hölder gradient in three dimensions

The sign of the Newton potential is chosen to match the positive
weak gradient pairing. No weak solution regularity is inferred in
this connector. The constructed vector is the packed coordinate
gradient of the actual C¹ Newton potential.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal NNReal Laplacian BigOperators
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private abbrev V₃:=Euclidean 3

private theorem coordinateGradient3_norm_sub_le (A B:V₃→L[ℝ]ℝ):
    ‖WithLp.toLp 2 (fun i:Fin 3=>A (stdBasis i))-
      WithLp.toLp 2 (fun i:Fin 3=>B (stdBasis i))‖≤
      Real.sqrt 3*‖A-B‖:=by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt (by norm_num : 0≤(3:ℝ))]
  calc
    _=∑i:Fin 3,((A-B) (stdBasis i))^2:=by
      apply Finset.sum_congr rfl
      intro i hi
      rfl
    _≤∑_i:Fin 3,‖A-B‖^2:=by
      apply Finset.sum_le_sum
      intro i hi
      rw [←sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      simpa only [norm_stdBasis,mul_one,Real.norm_eq_abs] using (A-B).le_opNorm (stdBasis i)
    _=_:=by simp

private theorem continuous_ball_memLp2 {f:V₃→ℝ}(hf:Continuous f)(c:V₃)(R:ℝ):
    MemLp f 2 (volume.restrict (ball c R)):=by
  let μ:=(volume:Measure V₃).restrict (ball c R)
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C,hC⟩:=(isCompact_closedBall c R).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure V₃)) measurableSet_ball] with x hx
    exact hC x (ball_subset_closedBall hx))

/-- Actual coordinate Green identity for a C¹ function and compact
smooth test. This is the literal first-derivative weak pairing. -/
private theorem coordinate_green_first3 {N φ:V₃→ℝ}{U:Set V₃}
    (hN:ContDiff ℝ 1 N)(hφ:IsSmoothTestOn U φ):
    (∫z,N z*Δ φ z)= -(∫z,∑i:Fin 3,partialDeriv i N z*partialDeriv i φ z):=by
  have hi(i:Fin 3):Integrable (fun z=>N z*partialDeriv i (partialDeriv i φ) z):=
    (hN.continuous.mul ((hφ.partialDeriv_test i).partialDeriv_test i).1.continuous).integrable_of_hasCompactSupport
      ((hφ.partialDeriv_test i).partialDeriv_test i).2.1.mul_left
  have hj(i:Fin 3):Integrable (fun z=>partialDeriv i N z*partialDeriv i φ z):=
    (((hN.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hφ.partialDeriv_test i).1.continuous).integrable_of_hasCompactSupport
        (hφ.partialDeriv_test i).2.1.mul_left
  simp_rw [euclidean_laplacian_eq_sum hφ.1,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _=>hi i),integral_finsetSum _ (fun i _=>hj i),←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi'
  have hφi:=hφ.partialDeriv_test i
  have ht:IsC1TestOn U (partialDeriv i φ):=⟨hφi.1.of_le (by simp),hφi.2⟩
  exact ht.integral_mul_fderiv (μ:=volume) hN (stdBasis i)

/-- For a scalar source with true local L¹ and L^{9/2} moments,
construct a globally C¹ Newton potential whose coordinate gradient
is locally L² and has exponent 1/3 Hölder regularity on the whole
closed ball. It realizes the actual positive weak source pairing
on every compact smooth test in the ball. -/
theorem scalarSource_gradient3_uniform {R:ℝ}(_hR:0<R)(c:Euclidean 3){Pbar:ℝ}(hPbar:0≤Pbar):
    ∃H:ℝ≥0,∀(F:Euclidean 3→ℝ),
      IntegrableOn F (ball c R)→
      MemLp F (ENNReal.ofReal (9/2:ℝ)) (volume.restrict (ball c R))→
      (∫z in ball c R,|F z|^(9/2:ℝ))^(2/9:ℝ)≤Pbar→
      ∃N:Euclidean 3→ℝ,ContDiff ℝ 1 N∧
        (∀i:Fin 3,MemLp (partialDeriv i N) 2 (volume.restrict (ball c R)))∧
        HolderOnWith H (1/3:ℝ≥0)
          (fun z=>WithLp.toLp 2 (fun i:Fin 3=>partialDeriv i N z)) (closedBall c R)∧
        ∀φ,IsSmoothTestOn (ball c R) φ→
          (∫z in ball c R,∑i:Fin 3,partialDeriv i N z*partialDeriv i φ z)=
            ∫z in ball c R,F z*φ z:=by
  have hpq:(9/2:ℝ).HolderConjugate (9/7:ℝ):=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num : (1:ℝ)<9/2)).mpr (by norm_num)
  obtain ⟨C,hC,hHolder⟩:=gamma_convolution_fderiv_holder (n:=3) (by decide)
    (p:=9/2) (q:=9/7) (by norm_num) hpq
  let H:ℝ≥0:=⟨Real.sqrt 3*C*Pbar,by positivity⟩
  refine ⟨H,?_⟩
  intro F hFI hF hPb
  let U:=ball c R
  let f0:=U.indicator (fun z=> -F z)
  have h0I:Integrable f0:=(integrable_indicator_iff measurableSet_ball).mpr hFI.neg
  have h0:MemLp f0 (ENNReal.ofReal (9/2:ℝ)) volume:=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hF.neg
  let N:=euclideanConvolution f0 (gamma 3)
  have hNC:ContDiff ℝ 1 N:=(gamma_convolution_C1 (n:=3) (by decide)
    (p:=9/2) (q:=9/7) (by norm_num) hpq h0 h0I).2.2.1
  have hDC:Continuous (fderiv ℝ N):=hNC.continuous_fderiv one_ne_zero
  let P:ℝ:=(∫z,|f0 z|^(9/2:ℝ))^(1/(9/2:ℝ))
  have hP:0≤P:=Real.rpow_nonneg (integral_nonneg fun _=>Real.rpow_nonneg (abs_nonneg _) _) _
  have hPbound:P≤Pbar:=by
    have hEq:(fun z=>|f0 z|^(9/2:ℝ))=U.indicator (fun z=>|F z|^(9/2:ℝ)):=by
      funext z
      by_cases hz:z∈U
      · simp [f0,hz]
      · simp [f0,hz,Real.zero_rpow (by norm_num: (9/2:ℝ)≠0)]
    dsimp [P]
    rw [hEq,integral_indicator measurableSet_ball,show (1/(9/2:ℝ))=2/9 by norm_num]
    exact hPb
  refine ⟨N,hNC,?_,?_,?_⟩
  · intro i
    exact continuous_ball_memLp2 (hDC.clm_apply continuous_const) c R
  · intro x hx y hy
    rw [edist_nndist,edist_nndist,←ENNReal.coe_rpow_of_nonneg _ (1/3:ℝ≥0).coe_nonneg,
      ←ENNReal.coe_mul,ENNReal.coe_le_coe]
    have J:dist (WithLp.toLp 2 (fun i:Fin 3=>partialDeriv i N x))
        (WithLp.toLp 2 (fun i:Fin 3=>partialDeriv i N y))≤(H:ℝ)*(dist x y)^((1/3:ℝ≥0):ℝ):=by
      rw [dist_eq_norm,dist_eq_norm]
      norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
      calc
        _≤Real.sqrt 3*‖fderiv ℝ N x-fderiv ℝ N y‖:=
          coordinateGradient3_norm_sub_le _ _
        _≤Real.sqrt 3*(C*P*‖x-y‖^(1/3:ℝ)):=by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          have Q:=hHolder f0 h0 h0I x y
          change ‖fderiv ℝ N x-fderiv ℝ N y‖≤C*P*‖x-y‖^(1-(3:ℝ)/(9/2)) at Q
          rw [show (1:ℝ)-3/(9/2)=1/3 by norm_num] at Q
          exact Q
        _≤Real.sqrt 3*(C*Pbar*‖x-y‖^(1/3:ℝ)):=by
          gcongr
        _=_:=by change _=Real.sqrt 3*C*Pbar*‖x-y‖^(1/3:ℝ);ring
    exact_mod_cast J
  · intro φ hφ
    have hW: (∫z,N z*Δ φ z)=∫z,f0 z*φ z:=
      (gamma_convolution_weak (n:=3) (by decide) h0I φ hφ.1 hφ.2.1).2
    have hGreen:=coordinate_green_first3 hNC hφ
    have hF0:(∫z,f0 z*φ z)= -(∫z in U,F z*φ z):=by
      have hfEq:(fun z=>f0 z*φ z)=U.indicator (fun z=> -(F z*φ z)):=by
        funext z
        by_cases hz:z∈U <;> simp [f0,hz,neg_mul]
      rw [hfEq,integral_indicator measurableSet_ball,integral_neg]
    have hgEq:(∫z in U,∑i:Fin 3,partialDeriv i N z*partialDeriv i φ z)=
        ∫z,∑i:Fin 3,partialDeriv i N z*partialDeriv i φ z:=by
      rw [←integral_indicator measurableSet_ball]
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz:z∈U
      · exact indicator_of_mem hz _
      · rw [indicator_of_notMem hz]
        symm
        exact Finset.sum_eq_zero fun i _=>by rw [(hφ.partialDeriv_test i).eq_zero_of_notMem hz,mul_zero]
    rw [hgEq]
    linarith [hW,hGreen,hF0]


/-- The original scalar-source interface, obtained from the
uniform one by taking the actual local L^{9/2} norm as the bound. -/
theorem scalarSource_gradient3 {R:ℝ}(_hR:0<R)(c:Euclidean 3)(F:Euclidean 3→ℝ)
    (hFI:IntegrableOn F (ball c R))
    (hF:MemLp F (ENNReal.ofReal (9/2:ℝ)) (volume.restrict (ball c R))):
    ∃N:Euclidean 3→ℝ,ContDiff ℝ 1 N∧
      (∀i:Fin 3,MemLp (partialDeriv i N) 2 (volume.restrict (ball c R)))∧
      (∃H:ℝ≥0,HolderOnWith H (1/3:ℝ≥0)
        (fun z=>WithLp.toLp 2 (fun i:Fin 3=>partialDeriv i N z)) (closedBall c R))∧
      ∀φ,IsSmoothTestOn (ball c R) φ→
        (∫z in ball c R,∑i:Fin 3,partialDeriv i N z*partialDeriv i φ z)=
          ∫z in ball c R,F z*φ z:=by
  let P:ℝ:=(∫z in ball c R,|F z|^(9/2:ℝ))^(2/9:ℝ)
  have hP:0≤P:=Real.rpow_nonneg (integral_nonneg fun _=>Real.rpow_nonneg (abs_nonneg _) _) _
  obtain ⟨H,Main⟩:=scalarSource_gradient3_uniform _hR c hP
  obtain ⟨N,hN,hN2,hNH,hweak⟩:=Main F hFI hF le_rfl
  exact ⟨N,hN,hN2,⟨H,hNH⟩,hweak⟩

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
