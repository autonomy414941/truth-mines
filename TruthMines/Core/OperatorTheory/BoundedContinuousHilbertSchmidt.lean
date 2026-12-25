/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Hilbert--Schmidt compactness for bounded continuous representatives
Goldfeld--Jacquet, Lemma 7.2, citing Lang, SL2(R), XII §3 Thm. 6.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology InnerProductSpace ContinuousLinearMap
open scoped Classical BigOperators InnerProductSpace ComplexConjugate BoundedContinuousFunction
namespace TruthMines.Core.OperatorTheory

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private def basisPartial (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F) (s : Finset ι) :
    E →L[ℂ] F := ∑ i∈s,InnerProductSpace.rankOne ℂ (T (b i)) (b i)

omit [CompleteSpace E] [CompleteSpace F] in
private theorem basisPartial_tendsto_apply (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F) (x : E) :
    Tendsto (fun s=>basisPartial b T s x) atTop (𝓝 (T x)) := by
  have h := T.hasSum (b.hasSum_repr x)
  simpa only [basisPartial,sum_apply,rankOne_apply,b.repr_apply_apply,map_smul,HasSum,SummationFilter.unconditional] using h

omit [CompleteSpace E] [CompleteSpace F] in
private theorem basisPartial_bound (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    (s : Finset ι) (x : E) :
    ‖basisPartial b T s x‖ ≤ Real.sqrt (∑ i∈s,‖T (b i)‖^2)*‖x‖ := by
  calc
    _ ≤ ∑ i∈s,‖⟪b i,x⟫_ℂ‖*‖T (b i)‖ := by
      simp only [basisPartial,sum_apply,rankOne_apply]
      exact (norm_sum_le _ _).trans (by simp only [norm_smul];exact le_rfl)
    _ ≤ Real.sqrt (∑ i∈s,‖⟪b i,x⟫_ℂ‖^2)*Real.sqrt (∑ i∈s,‖T (b i)‖^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ ‖x‖*Real.sqrt (∑ i∈s,‖T (b i)‖^2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have h := Real.sqrt_le_sqrt (b.orthonormal.sum_inner_products_le (s:=s) x)
      rwa [Real.sqrt_sq (norm_nonneg _)] at h
    _ = _ := mul_comm _ _

omit [CompleteSpace E] [CompleteSpace F] in
private theorem basisPartial_compact (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F) (s : Finset ι) :
    IsCompactOperator (basisPartial b T s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [basisPartial] using (isCompactOperator_zero : IsCompactOperator (0:E→L[ℂ]F))
  | insert a s ha ih =>
    rw [basisPartial,Finset.sum_insert ha]
    have h : IsCompactOperator (InnerProductSpace.rankOne ℂ (T (b a)) (b a)) := by
      let L : ℂ →L[ℂ] F := (ContinuousLinearMap.id ℂ ℂ).smulRight (T (b a))
      have he : InnerProductSpace.rankOne ℂ (T (b a)) (b a) = L.comp (innerSL ℂ (b a)) := by
        ext x
        rfl
      rw [he]
      exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (b a))).clm_comp L
    exact h.add ih

/-- A square-summable family of images of an actual Hilbert basis gives a
compact operator by operator-norm approximation by finite-rank operators. -/
theorem compact_of_hilbertBasis_summable_sq (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    (ha : Summable (fun i=>‖T (b i)‖^2)) : IsCompactOperator T := by
  classical
  let a (i : ι) := ‖T (b i)‖^2
  let C := ∑' i,a i
  let B (s : Finset ι) := Real.sqrt (C-∑ i∈s,a i)
  have htail (s : Finset ι) : 0≤C-∑ i∈s,a i :=
    sub_nonneg.mpr (ha.sum_le_tsum s (fun _ _=>sq_nonneg _))
  have hdiff (s : Finset ι) : ‖T-basisPartial b T s‖≤B s := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    change ‖T x-basisPartial b T s x‖≤B s*‖x‖
    have hlim : Tendsto (fun t : Finset ι=>‖basisPartial b T t x-basisPartial b T s x‖)
        atTop (𝓝 ‖T x-basisPartial b T s x‖) :=
      ((basisPartial_tendsto_apply b T x).sub tendsto_const_nhds).norm
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop s] with t ht
    have hsum : basisPartial b T (t\s)+basisPartial b T s=basisPartial b T t :=
      Finset.sum_sdiff ht
    change ‖basisPartial b T t x-basisPartial b T s x‖≤B s*‖x‖
    rw [←hsum,add_apply,add_sub_cancel_right]
    have hle : (∑ i∈t\s,a i) ≤ C-∑ i∈s,a i := by
      apply le_sub_iff_add_le.mpr
      rw [Finset.sum_sdiff ht]
      exact ha.sum_le_tsum t (fun _ _=>sq_nonneg _)
    exact (basisPartial_bound b T (t\s) x).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (norm_nonneg _))
  have hB : Tendsto B atTop (𝓝 0) := by
    have hs : Tendsto (fun s : Finset ι=>∑ i∈s,a i) atTop (𝓝 C) := ha.hasSum
    have h : Tendsto (fun s : Finset ι=>Real.sqrt (C-∑ i∈s,a i)) atTop (𝓝 (Real.sqrt (C-C))) :=
      (tendsto_const_nhds.sub hs).sqrt
    simpa [B] using h
  have ht : Tendsto (basisPartial b T) atTop (𝓝 T) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
    · intro s;exact norm_nonneg _
    · intro s; change ‖basisPartial b T s-T‖≤B s;rw [norm_sub_rev];exact hdiff s
  exact isCompactOperator_of_tendsto ht (Eventually.of_forall (basisPartial_compact b T))

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [IsFiniteMeasure ν]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem eval_sum_sq_bound (A : E →L[ℂ] (X →ᵇ ℂ)) (b : HilbertBasis ι ℂ E)
    (s : Finset ι) (q : X) :
    ∑ i∈s,‖A (b i) q‖^2 ≤ ‖A‖^2 := by
  let L : E →L[ℂ] ℂ := (BoundedContinuousFunction.evalCLM ℂ q).comp A
  let z := L.adjoint 1
  have hL : ‖L‖ ≤ ‖A‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    exact ((A x).norm_coe_le_norm q).trans (A.le_opNorm x)
  have hz : ‖z‖≤‖A‖ := by
    calc
      _ ≤ ‖L.adjoint‖*‖(1:ℂ)‖ := L.adjoint.le_opNorm _
      _ = ‖L‖ := by simp [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ _ := hL
  have h := b.orthonormal.sum_inner_products_le (s:=s) z
  have he (i : ι) : ‖A (b i) q‖=‖⟪b i,z⟫_ℂ‖ := by
    rw [norm_inner_symm]
    change ‖L (b i)‖=‖⟪L.adjoint 1,b i⟫_ℂ‖
    rw [adjoint_inner_left]
    simp [RCLike.inner_apply]
  simp_rw [he]
  exact h.trans (pow_le_pow_left₀ (norm_nonneg _) hz 2)

private theorem boundedContinuous_toL2_sum_sq_le
    (A : E →L[ℂ] (X →ᵇ ℂ)) (b : HilbertBasis ι ℂ E) (s : Finset ι) :
    (∑ i∈s,‖(BoundedContinuousFunction.toLp 2 ν ℂ) (A (b i))‖^2)≤ν.real univ*‖A‖^2 := by
  let T := (BoundedContinuousFunction.toLp 2 ν ℂ).comp A
  have he (i : ι) : ‖T (b i)‖^2=∫ q,‖A (b i) q‖^2 ∂ν := by
    let y := T (b i)
    have h := L2.integrable_inner (𝕜:=ℂ) y y
    rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re h]
    apply integral_congr_ae
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 ν ℂ (A (b i))] with q hq
    change y q=A (b i) q at hq
    rw [hq,inner_self_eq_norm_sq_to_K,←RCLike.ofReal_pow,RCLike.ofReal_re]
  change (∑ i∈s,‖T (b i)‖^2)≤ν.real univ*‖A‖^2
  simp_rw [he]
  have hi (i : ι) : Integrable (fun q=>‖A (b i) q‖^2) ν := by
    apply Integrable.mono' (integrable_const (‖A (b i)‖^2))
      ((A (b i)).continuous.norm.pow 2).aestronglyMeasurable
    filter_upwards [] with q
    change ‖‖A (b i) q‖^2‖≤‖A (b i)‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((A (b i)).norm_coe_le_norm q) 2
  rw [←integral_finsetSum s (fun i _=>hi i)]
  calc
    _ ≤ ∫ _q : X,‖A‖^2 ∂ν := integral_mono_ae
      (integrable_finsetSum s fun i _=>hi i)
      (integrable_const _) (Eventually.of_forall (eval_sum_sq_bound A b s))
    _ = _ := by simp [Measure.real]

/-- Goldfeld--Jacquet, Lemma 7.2. Every bounded operator into bounded continuous
functions on a finite Borel measure space gives square-summable images of
every Hilbert basis under the actual inclusion into L². -/
theorem boundedContinuous_toL2_summable_sq
    (A : E →L[ℂ] (X →ᵇ ℂ)) (b : HilbertBasis ι ℂ E) :
    Summable fun i=>‖(BoundedContinuousFunction.toLp 2 ν ℂ) (A (b i))‖^2 :=
  summable_of_sum_le (c:=ν.real univ*‖A‖^2) (fun _=>sq_nonneg _)
    (boundedContinuous_toL2_sum_sq_le ν A b)

/-- Quantitative Hilbert--Schmidt bound for the actual included operator. -/
theorem boundedContinuous_toL2_tsum_sq_le
    (A : E →L[ℂ] (X →ᵇ ℂ)) (b : HilbertBasis ι ℂ E) :
    (∑' i,‖(BoundedContinuousFunction.toLp 2 ν ℂ) (A (b i))‖^2)≤ν.real univ*‖A‖^2 :=
  Real.tsum_le_of_sum_le (fun _=>sq_nonneg _) (boundedContinuous_toL2_sum_sq_le ν A b)

/-- The actual bounded-continuous inclusion of this Hilbert operator into
L² is compact. No finite-dimensional hypothesis on the input is needed. -/
theorem boundedContinuous_toL2_compact (A : E →L[ℂ] (X →ᵇ ℂ)) :
    IsCompactOperator ((BoundedContinuousFunction.toLp 2 ν ℂ).comp A) := by
  obtain ⟨w,b,_⟩ := exists_hilbertBasis (𝕜:=ℂ) (E:=E)
  exact compact_of_hilbertBasis_summable_sq b _ (boundedContinuous_toL2_summable_sq ν A b)

end TruthMines.Core.OperatorTheory
end
