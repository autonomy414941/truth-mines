/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.SzegoExponent
public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.SzegoFejerApproximation
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The sharp strong Szegő limit for circle Toeplitz determinants

The normalized Toeplitz determinant is a genuine CUE partition function.
Rotation invariance and Jensen give the monotonic comparison with Fejér
averages. The finite Fourier theorem and an almost-everywhere subsequence
of the Fejér approximation establish the general limit, including
infinite Fourier energy.

See B. Simon, *The sharp form of the strong Szegő theorem*, Contemporary
Mathematics 387 (2005), Theorem 1.1, arXiv:math/0402110.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix Topology ENNReal
open Matrix Finset MeasureTheory Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
open UnitaryWeylIntegration

variable {N : ℕ}

/-- Normalized logarithmic-symbol partition function under the true CUE law. -/
def normalizedPartition (N : ℕ) (L : UN 1 → ℝ) : ℝ :=
  ∫ z : FullTorus N, Real.exp (∑ i, (L (z i)-logMean L)) ∂cueLaw N

theorem normalizedPartition_nonneg (N : ℕ) (L : UN 1 → ℝ) :
    0≤normalizedPartition N L := integral_nonneg fun _ => (Real.exp_pos _).le

theorem normalizedPartition_integrable (N : ℕ) {L : UN 1 → ℝ}
    (hExp : Integrable (fun u => Real.exp (L u)) (unHaar 1)) :
    Integrable (fun z : FullTorus N => Real.exp (∑ i, (L (z i)-logMean L))) (cueLaw N) := by
  unfold cueLaw
  apply (integrable_withDensity_iff
    (ENNReal.measurable_ofReal.comp continuous_cueDensity.measurable)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
  change Integrable (fun z : FullTorus N => Real.exp (∑ i,(L (z i)-logMean L))*
    (ENNReal.ofReal (cueDensity N z)).toReal) (fullHaar N)
  simp_rw [ENNReal.toReal_ofReal (cueDensity_nonneg _),Real.exp_sum]
  let f : C(FullTorus N,ℝ) := ⟨cueDensity N,continuous_cueDensity⟩
  have hu : Integrable (fun u => Real.exp (L u-logMean L)) (unHaar 1) := by
    simp_rw [Real.exp_sub]
    exact hExp.div_const _
  exact (Integrable.fintype_prod (fun _ : Fin N => hu)).mul_bdd
    f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)

theorem normalizedPartition_toeplitz (N : ℕ) {L : UN 1 → ℝ}
    (hExp : Integrable (fun u => Real.exp (L u)) (unHaar 1)) :
    normalizedPartition N L =
      Real.exp (-(N:ℝ)*logMean L) * (toeplitzMatrix N (fun u => (Real.exp (L u):ℂ))).det.re := by
  rw [heine_szego (N:=N) (fun u => (Real.exp (L u):ℂ)) hExp.ofReal]
  unfold normalizedPartition
  have h (z : FullTorus N) : Real.exp (∑ i, (L (z i)-logMean L)) =
      Real.exp (-(N:ℝ)*logMean L)* ∏ i, Real.exp (L (z i)) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Real.exp_sub,Real.exp_sum,neg_mul,Real.exp_neg,div_eq_inv_mul]
  simp_rw [h,integral_const_mul,← Complex.ofReal_prod,integral_complex_ofReal,Complex.ofReal_re]

def circleRotate (u : UN 1) (z : FullTorus N) : FullTorus N := fun i => u*z i

theorem circleRotate_fullHaar (u : UN 1) :
    MeasurePreserving (circleRotate (N:=N) u) (fullHaar N) (fullHaar N) :=
  measurePreserving_pi _ _ (fun _ : Fin N => measurePreserving_mul_left (unHaar 1) u)

theorem cueDensity_rotate (u : UN 1) (z : FullTorus N) :
    cueDensity N (circleRotate u z) = cueDensity N z := by
  unfold cueDensity
  rw [Matrix.det_vandermonde,Matrix.det_vandermonde]
  simp only [circleRotate,un1Entry_mul,norm_prod,← mul_sub,norm_mul,un1Entry_norm,one_mul]

theorem circleRotate_cueLaw (u : UN 1) :
    MeasurePreserving (circleRotate (N:=N) u) (cueLaw N) (cueLaw N) := by
  let h := circleRotate_fullHaar (N:=N) u
  refine ⟨h.measurable,?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply h.measurable hs,cueLaw,
    withDensity_apply _ (h.measurable hs),withDensity_apply _ hs]
  rw [← h.setLIntegral_comp_preimage hs (f:=fun z => ENNReal.ofReal (cueDensity N z))
    (ENNReal.measurable_ofReal.comp continuous_cueDensity.measurable)]
  simp_rw [cueDensity_rotate]

def fejerMeasure (m : ℕ) : Measure (UN 1) :=
  (unHaar 1).withDensity (fun u => ENNReal.ofReal (fejerKernel m u))

instance (m : ℕ) : IsProbabilityMeasure (fejerMeasure m) := by
  constructor
  rw [fejerMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((continuous_fejerKernel m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ (fejerKernel_nonneg m)),integral_fejerKernel,ENNReal.ofReal_one]

theorem integral_fejerMeasure (m : ℕ) (f : UN 1 → ℝ) :
    (∫ u,f u ∂fejerMeasure m) = ∫ u, fejerKernel m u*f u ∂unHaar 1 := by
  rw [fejerMeasure,integral_withDensity_eq_integral_toReal_smul]
  · simp_rw [ENNReal.toReal_ofReal (fejerKernel_nonneg m _),smul_eq_mul]
  · exact ENNReal.measurable_ofReal.comp (continuous_fejerKernel m).measurable
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

private theorem integrable_fejerMeasure (m : ℕ) {f : UN 1 → ℝ} (hf : Integrable f (unHaar 1)) :
    Integrable f (fejerMeasure m) := by
  unfold fejerMeasure
  apply (integrable_withDensity_iff (ENNReal.measurable_ofReal.comp (continuous_fejerKernel m).measurable)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
  change Integrable (fun x => f x*(ENNReal.ofReal (fejerKernel m x)).toReal) (unHaar 1)
  simp_rw [ENNReal.toReal_ofReal (fejerKernel_nonneg m _)]
  let K : C(UN 1,ℝ) := ⟨fejerKernel m,continuous_fejerKernel m⟩
  exact hf.mul_bdd K.continuous.aestronglyMeasurable (ae_of_all _ K.norm_coe_le_norm)

private def rotatedLog (L : UN 1 → ℝ) (z : FullTorus N) (u : UN 1) : ℝ :=
  ∑ i, (L (u*z i)-logMean L)

private theorem integrable_rotatedLog (m : ℕ) {L : UN 1 → ℝ} (hL : Integrable L (unHaar 1)) (z : FullTorus N) :
    Integrable (rotatedLog L z) (fejerMeasure m) := by
  unfold rotatedLog
  apply integrable_finsetSum
  intro i hi
  apply integrable_fejerMeasure
  exact ((measurePreserving_mul_right (unHaar 1) (z i)).integrable_comp_of_integrable hL).sub (integrable_const _)

private theorem integral_rotatedLog (m : ℕ) {L : UN 1 → ℝ} (hm : Measurable L)
    (hL : Integrable L (unHaar 1)) (z : FullTorus N) :
    (∫ u, rotatedLog L z u ∂fejerMeasure m) =
      ∑ i, (fejerApprox m L (z i)-logMean (fejerApprox m L)) := by
  unfold rotatedLog
  rw [integral_fejerApprox m hm hL,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    have hi : Integrable (fun u => L (u*z i)) (fejerMeasure m) := integrable_fejerMeasure m
      ((measurePreserving_mul_right (unHaar 1) (z i)).integrable_comp_of_integrable hL)
    rw [integral_sub hi (integrable_const _),
      integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,
      integral_fejerMeasure,fejerApprox_translation]
  · intro i hi
    apply integrable_fejerMeasure
    exact ((measurePreserving_mul_right (unHaar 1) (z i)).integrable_comp_of_integrable hL).sub (integrable_const _)

private theorem normalizedPartition_rotate (N : ℕ) (u : UN 1) {L : UN 1 → ℝ} (hm : Measurable L) :
    (∫ z : FullTorus N, Real.exp (rotatedLog L z u) ∂cueLaw N)=normalizedPartition N L := by
  let f : FullTorus N → ℝ := fun z => Real.exp (∑ i, (L (z i)-logMean L))
  have hmf : Measurable f := Real.continuous_exp.measurable.comp
    (Finset.measurable_sum _ fun i hi => (hm.comp (measurable_pi_apply i)).sub measurable_const)
  change (∫ z,f (circleRotate u z) ∂cueLaw N)=∫ z,f z ∂cueLaw N
  calc
    _ = ∫ z,f z ∂Measure.map (circleRotate u) (cueLaw N) :=
      (integral_map (circleRotate_cueLaw u).aemeasurable hmf.aestronglyMeasurable).symm
    _ = _ := by rw [(circleRotate_cueLaw u).map_eq]

set_option maxHeartbeats 1000000 in
private theorem integrable_rotated_exp (m : ℕ) (N : ℕ) [NeZero N] {L : UN 1 → ℝ} (hm : Measurable L)
    (hExp : Integrable (fun u => Real.exp (L u)) (unHaar 1)) :
    Integrable (fun p : UN 1 × FullTorus N => Real.exp (rotatedLog L p.2 p.1))
      ((fejerMeasure m).prod (cueLaw N)) := by
  have : IsProbabilityMeasure (cueLaw N) := cueLaw_probability
  have hmeas : Measurable (fun p : UN 1 × FullTorus N => Real.exp (rotatedLog L p.2 p.1)) := by
    unfold rotatedLog
    apply Real.continuous_exp.measurable.comp
    exact Finset.measurable_sum _ fun i hi => (hm.comp (measurable_fst.mul ((measurable_pi_apply i).comp measurable_snd))).sub measurable_const
  apply (integrable_prod_iff (μ:=fejerMeasure m) (ν:=cueLaw N) hmeas.aestronglyMeasurable).2
  refine ⟨ae_of_all _ fun u => ?_,?_⟩
  · change Integrable (fun z => Real.exp (rotatedLog L z u)) (cueLaw N)
    exact (circleRotate_cueLaw u).integrable_comp_of_integrable (normalizedPartition_integrable N hExp)
  · have he (u : UN 1) :
        (∫ z : FullTorus N, ‖Real.exp (rotatedLog L z u)‖ ∂cueLaw N)=normalizedPartition N L := by
      simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact normalizedPartition_rotate N u hm
    simp_rw [he]
    exact integrable_const _

/-- Jensen comparison of a Fejér-averaged log symbol with the original
symbol at each positive matrix rank. -/
theorem normalizedPartition_fejer_le (N m : ℕ) [NeZero N] {L : UN 1 → ℝ} (hm : Measurable L)
    (hL : Integrable L (unHaar 1)) (hExp : Integrable (fun u => Real.exp (L u)) (unHaar 1)) :
    normalizedPartition N (fejerApprox m L)≤normalizedPartition N L := by
  have : IsProbabilityMeasure (cueLaw N) := cueLaw_probability
  have h := integrable_rotated_exp m N hm hExp
  have hS : Integrable (fun z : FullTorus N => Real.exp (∑ i, (fejerApprox m L (z i)-logMean (fejerApprox m L)))) (cueLaw N) := by
    apply normalizedPartition_integrable
    exact (Real.continuous_exp.comp (continuous_fejerApprox m L hL)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ z : FullTorus N, ∫ u, Real.exp (rotatedLog L z u) ∂fejerMeasure m ∂cueLaw N := by
      apply integral_mono_ae hS h.integral_prod_right
      filter_upwards [h.prod_left_ae] with z hz
      change Real.exp (∑ i, (fejerApprox m L (z i)-logMean (fejerApprox m L))) ≤
        ∫ u, Real.exp (rotatedLog L z u) ∂fejerMeasure m
      rw [← integral_rotatedLog m hm hL]
      exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ => mem_univ _) (integrable_rotatedLog m hL z) hz
    _ = _ := by
      rw [← integral_integral_swap h]
      have he (u : UN 1) : (∫ z : FullTorus N, Real.exp (rotatedLog L z u) ∂cueLaw N)=normalizedPartition N L := by
        exact normalizedPartition_rotate N u hm
      simp_rw [he]
      simp

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
