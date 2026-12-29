module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Function.L2Space
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionAction
public import TruthMines.Core.MeasureTheory.GaugeTheory.ContinuousSlabIntegralKernel
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Strict positivity of the finite pure-gauge Wilson link kernel

The actual normalized Wilson kinetic convolution on a finite product of
the existing `SU(N)` Haar spaces has a continuous kernel representative.
The norm-convergent rank-one expansion gives compactness and positivity;
matrix entry coordinates separate points and Stone–Weierstrass proves
strictness for every nonzero Haar-L² input at positive coupling.
This is the kinetic step in Lüscher's transfer construction (DESY 76/54,
Eq. (22)); the physical Gauss projection is in WilsonPhysicalTransfer.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set InnerProductSpace
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Pointwise

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

noncomputable section

universe u v

private def coordWord {X : Type u} [TopologicalSpace X] {I : Type v}
    (x : I → C(X, ℂ)) {n : ℕ} (w : Fin n → I) : C(X, ℂ) :=
  ∏ j, x (w j)

private def coordWords {X : Type u} [TopologicalSpace X] {I : Type v}
    (x : I → C(X, ℂ)) : Submonoid C(X, ℂ) where
  carrier := {g | ∃ (n : ℕ) (w : Fin n → I), coordWord x w = g}
  one_mem' := ⟨0, Fin.elim0, by simp [coordWord]⟩
  mul_mem' := by
    rintro f g ⟨k, a, rfl⟩ ⟨l, b, rfl⟩
    refine ⟨k + l, Fin.addCases a b, ?_⟩
    unfold coordWord
    rw [Fin.prod_univ_add]
    simp

private theorem coord_mem_words {X : Type u} [TopologicalSpace X] {I : Type v}
    (x : I → C(X, ℂ)) (i : I) : x i ∈ coordWords x :=
  ⟨1, fun _ => i, by simp [coordWord]⟩

/-- A continuous, everywhere nonzero multiplier preserves totality of the
coordinate words. In the Wilson application the letters are the real and
imaginary parts of the entries and the multiplier is the positive half-action. -/
private theorem eq_zero_of_weighted_coordinate_moments
    {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular] {I : Type v}
    (x : I → C(X, ℂ)) (hreal : ∀ i, star (x i) = x i)
    (hsep : ∀ a b : X, a ≠ b → ∃ i, x i a ≠ x i b)
    (M : C(X, ℂ)) (hM : ∀ a, M a ≠ 0) (f : Lp ℂ 2 μ)
    (hmom : ∀ (n : ℕ) (w : Fin n → I),
      ⟪f, ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ (M * coordWord x w)⟫_ℂ = 0) :
    f = 0 := by
  let iLp : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ
  let P : C(X, ℂ) →L[ℂ] ℂ :=
    (innerSL ℂ f).comp (iLp.comp (ContinuousLinearMap.mul ℂ C(X, ℂ) M))
  let A := StarAlgebra.adjoin ℂ (Set.range x)
  have hclosureWords : Submonoid.closure (Set.range x ∪ star (Set.range x)) ≤ coordWords x := by
    refine Submonoid.closure_le.2 ?_
    rintro a (⟨i, rfl⟩ | ha)
    · exact coord_mem_words x i
    · change star a ∈ Set.range x at ha
      obtain ⟨i, hi⟩ := ha
      have hai : a = x i := by
        simpa only [star_star, hreal i] using (congrArg star hi).symm
      exact hai ▸ coord_mem_words x i
  have hAk : A.toSubalgebra.toSubmodule ≤ P.ker := by
    rw [show A = StarAlgebra.adjoin ℂ (Set.range x) from rfl,
      StarAlgebra.adjoin_eq_span, Submodule.span_le]
    intro g hg
    obtain ⟨n, w, rfl⟩ := hclosureWords hg
    exact hmom n w
  have hAsep : A.SeparatesPoints := by
    intro a b hab
    obtain ⟨i, hi⟩ := hsep a b hab
    have hiA : x i ∈ A := StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self i)
    exact ⟨_, ⟨x i, hiA, rfl⟩, hi⟩
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hAsep
  have hPk (g : C(X, ℂ)) : P g = 0 := by
    have hg : g ∈ A.topologicalClosure := by simp [htop]
    have hgc : g ∈ closure (A : Set C(X, ℂ)) := hg
    have hz : g ∈ (P.ker : Set C(X, ℂ)) := closure_minimal
      (show (A : Set C(X, ℂ)) ⊆ (P.ker : Set C(X, ℂ)) from hAk) P.isClosed_ker hgc
    exact hz
  let invM : C(X, ℂ) := ⟨fun a => (M a)⁻¹, M.continuous.inv₀ hM⟩
  have hmul (g : C(X, ℂ)) : M * (invM * g) = g := by
    ext a
    change M a * ((M a)⁻¹ * g a) = g a
    rw [← mul_assoc, mul_inv_cancel₀ (hM a), one_mul]
  have hrange : Set.range iLp ⊆ ((innerSL ℂ f).ker : Set (Lp ℂ 2 μ)) := by
    rintro g ⟨a, rfl⟩
    have he : ⟪f, iLp (M * (invM * a))⟫_ℂ = 0 := hPk (invM * a)
    change ⟪f, iLp a⟫_ℂ = 0
    simpa only [hmul] using he
  have hD : DenseRange iLp :=
    ContinuousMap.toLp_denseRange (p := (2 : ℝ≥0∞)) ℂ μ ℂ (by norm_num)
  have hff : f ∈ ((innerSL ℂ f).ker : Set (Lp ℂ 2 μ)) :=
    closure_minimal hrange (innerSL ℂ f).isClosed_ker (hD f)
  change ⟪f, f⟫_ℂ = 0 at hff
  exact inner_self_eq_zero.mp hff


private theorem norm_coordWord_le_one
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [Nonempty X] {I : Type v}
    (x : I → C(X, ℂ)) (hx : ∀ i, ‖x i‖ ≤ 1) {n : ℕ} (w : Fin n → I) :
    ‖coordWord x w‖ ≤ 1 := by
  classical
  unfold coordWord
  exact (Finset.norm_prod_le Finset.univ (fun j => x (w j))).trans (by
    simpa only [Finset.prod_const_one] using
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hx (w j))))

section Operator

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {I : Type v} [Fintype I]

private def weightedWord (x : I → C(X, ℂ)) (M : C(X, ℂ))
    {n : ℕ} (w : Fin n → I) : C(X, ℂ) :=
  M * coordWord x w

private def weightedVector (x : I → C(X, ℂ)) (M : C(X, ℂ))
    {n : ℕ} (w : Fin n → I) : Lp ℂ 2 μ :=
  ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ (weightedWord x M w)

private def seriesCoeff (a : ℝ) (n : ℕ) : ℝ :=
  a ^ n / (n.factorial : ℝ)

private def regularizingTerm (x : I → C(X, ℂ)) (M : C(X, ℂ))
    (a : ℝ) (n : ℕ) : Lp ℂ 2 μ →L[ℂ] C(X, ℂ) := by
  classical
  exact (seriesCoeff a n : ℂ) •
    ∑ w : Fin n → I, (innerSL ℂ (weightedVector μ x M w)).smulRight (weightedWord x M w)

omit [MeasurableSpace X] [BorelSpace X] [Fintype I] in
private theorem weightedWord_norm_le (x : I → C(X, ℂ)) (M : C(X, ℂ))
    (hx : ∀ i, ‖x i‖ ≤ 1) {n : ℕ} (w : Fin n → I) :
    ‖weightedWord x M w‖ ≤ ‖M‖ := by
  apply (norm_mul_le _ _).trans
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_coordWord_le_one x hx w)

private def regularizingOperator (x : I → C(X, ℂ)) (M : C(X, ℂ)) (a : ℝ) :
    Lp ℂ 2 μ →L[ℂ] C(X, ℂ) :=
  ∑' n : ℕ, regularizingTerm μ x M a n

private def tensorOperator (x : I → C(X, ℂ)) (M : C(X, ℂ)) (a : ℝ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ).comp (regularizingOperator μ x M a)

open ContinuousSlabIntegralKernel

private abbrev Words (I : Type v) := Σ n : ℕ, Fin n → I

private theorem seriesCoeff_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ seriesCoeff a n :=
  div_nonneg (pow_nonneg ha _) (Nat.cast_nonneg _)

private theorem summable_wordMass (I : Type v) [Fintype I] {a : ℝ} (ha : 0 ≤ a) (B : ℝ) :
    Summable (fun w : Words I => seriesCoeff a w.1 * B ^ 2) := by
  classical
  refine (summable_sigma_of_nonneg fun w => mul_nonneg (seriesCoeff_nonneg ha w.1)
    (sq_nonneg B)).2 ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  have hRow (n : ℕ) : (∑' _ : Fin n → I, seriesCoeff a n * B ^ 2) =
      seriesCoeff (a * Fintype.card I) n * B ^ 2 := by
    rw [tsum_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, seriesCoeff, mul_pow]
    ring
  simp only [hRow]
  exact (NormedSpace.expSeries_div_summable (a * (Fintype.card I : ℝ))).mul_right _

private def wordKernel (x : I → C(X, ℂ)) (M : C(X, ℂ)) (a : ℝ) (w : Words I) :
    C(X × X, ℂ) :=
  (seriesCoeff a w.1 : ℂ) • FiniteKernelTrace.outerKernel (weightedWord x M w.2)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem summable_wordKernel (x : I → C(X, ℂ)) (M : C(X, ℂ))
    (hx : ∀ i, ‖x i‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    Summable (wordKernel x M a) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (summable_wordMass I ha ‖M‖)
  intro w
  rw [wordKernel, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (seriesCoeff_nonneg ha _)]
  refine mul_le_mul_of_nonneg_left ?_ (seriesCoeff_nonneg ha _)
  let b := weightedWord x M w.2
  have hb (z : X) : ‖b z‖ ≤ ‖M‖ := (b.norm_coe_le_norm z).trans (weightedWord_norm_le x M hx _)
  refine (ContinuousMap.norm_le _ (sq_nonneg _)).2 fun z => ?_
  change ‖b z.1 * star (b z.2)‖ ≤ ‖M‖ ^ 2
  rw [norm_mul, norm_star, pow_two]
  exact mul_le_mul (hb _) (hb _) (norm_nonneg _) (norm_nonneg _)

/-- Regroup the continuous kernel series by word length to recover the
original operator definition on every L² input. -/
private theorem regularizingOperator_eq (x : I → C(X, ℂ)) (M : C(X, ℂ))
    (hx : ∀ i, ‖x i‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    regularizingOperator μ x M a = kernelToContinuous μ (∑' w, wordKernel x M a w) := by
  classical
  have h := (kernelToContinuous μ).hasSum (summable_wordKernel x M hx ha).hasSum
  rw [← h.tsum_eq, h.summable.tsum_sigma, regularizingOperator]
  congr 1
  funext n
  rw [tsum_fintype, regularizingTerm, Finset.smul_sum]
  simp only [wordKernel, FiniteKernelTrace.outerKernel, map_smul,
    kernelToContinuous_pairedKernel, weightedVector]

private theorem hasSum_tensorOperator (x : I → C(X, ℂ)) (M : C(X, ℂ))
    (hx : ∀ i, ‖x i‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    HasSum (fun w : Words I => (seriesCoeff a w.1 : ℂ) • rankOne ℂ
      (weightedVector μ x M w.2) (weightedVector μ x M w.2)) (tensorOperator μ x M a) := by
  rw [tensorOperator, regularizingOperator_eq μ x M hx ha]
  have h := (kernelToL2 μ).hasSum (summable_wordKernel x M hx ha).hasSum
  simp only [wordKernel, FiniteKernelTrace.outerKernel, map_smul,
    kernelToL2_pairedKernel] at h
  exact h

private theorem hasSum_quadratic (x : I → C(X, ℂ)) (M : C(X, ℂ))
    (hx : ∀ i, ‖x i‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) (f : Lp ℂ 2 μ) :
    HasSum (fun w : Words I =>
      ((seriesCoeff a w.1 * ‖⟪weightedVector μ x M w.2, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ))
      ⟪f, tensorOperator μ x M a f⟫_ℂ := by
  let H := Lp ℂ 2 μ
  let P : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ H f)
  have h := P.hasSum (hasSum_tensorOperator μ x M hx ha)
  refine h.congr_fun fun w => ?_
  symm
  change ⟪f, (seriesCoeff a w.1 : ℂ) •
    rankOne ℂ (weightedVector μ x M w.2) (weightedVector μ x M w.2) f⟫_ℂ = _
  rw [rankOne_apply, inner_smul_right, inner_smul_right,
    ← inner_conj_symm f (weightedVector μ x M w.2), Complex.ofReal_mul, Complex.ofReal_pow]
  exact congrArg (fun z : ℂ => (seriesCoeff a w.1 : ℂ) * z)
    (RCLike.mul_conj ⟪weightedVector μ x M w.2, f⟫_ℂ)

private def coordDot (x : I → C(X, ℂ)) (u v : X) : ℝ :=
  ∑ i, (x i u).re * (x i v).re

omit [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [Fintype I] in
private theorem star_coord_apply (x : I → C(X, ℂ))
    (hreal : ∀ i, star (x i) = x i) (i : I) (v : X) :
    star (x i v) = x i v :=
  congrArg (fun h : C(X, ℂ) => h v) (hreal i)

omit [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [Fintype I] in
private theorem ofReal_coord_re (x : I → C(X, ℂ))
    (hreal : ∀ i, star (x i) = x i) (i : I) (v : X) :
    ((x i v).re : ℂ) = x i v := by
  have h := congrArg Complex.im (star_coord_apply x hreal i v)
  have hz : (x i v).im = 0 := by
    change -(x i v).im = (x i v).im at h
    linarith
  exact Complex.ext (by simp) (by simp [hz])

omit [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] in
private theorem coordDot_pow (x : I → C(X, ℂ))
    (hreal : ∀ i, star (x i) = x i) (u v : X) (k : ℕ) :
    (coordDot x u v : ℂ)^k = ∑ w : Fin k → I, coordWord x w u * star (coordWord x w v) := by
  classical
  simp only [coordDot, Complex.ofReal_sum, Complex.ofReal_mul, ofReal_coord_re x hreal]
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [coordWord, ContinuousMap.prod_apply, Finset.prod_mul_distrib]
  rw [show star (∏ j, x (w j) v) = ∏ j, star (x (w j) v) from
    map_prod (starRingEnd ℂ) _ _]
  simp only [star_coord_apply x hreal]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem wordKernel_apply (x : I → C(X, ℂ)) (M : C(X, ℂ))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hreal : ∀ i, star (x i) = x i)
    {a : ℝ} (ha : 0 ≤ a) (u v : X) :
    (∑' w, wordKernel x M a w) (u, v) =
      (Real.exp (a * coordDot x u v) : ℂ) * (M u * star (M v)) := by
  classical
  have h := (ContinuousMap.evalCLM ℂ (u, v)).hasSum (summable_wordKernel x M hx ha).hasSum
  have he : HasSum (seriesCoeff (a * coordDot x u v)) (Real.exp (a * coordDot x u v)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  change (ContinuousMap.evalCLM ℂ (u, v)) _ = _
  have he' := (Complex.ofRealCLM.hasSum he).mul_right (M u * star (M v))
  simp only [Complex.ofRealCLM_apply] at he'
  rw [← h.tsum_eq, h.summable.tsum_sigma, ← he'.tsum_eq]
  congr 1
  funext k
  rw [tsum_fintype]
  calc
    _ = (seriesCoeff a k : ℂ) *
        ((∑ w : Fin k → I, coordWord x w u * star (coordWord x w v)) * (M u * star (M v))) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      simp only [ContinuousMap.evalCLM_apply, wordKernel, weightedWord,
        FiniteKernelTrace.outerKernel, FiniteKernelTrace.pairedOuterKernel, ContinuousMap.coe_mk,
        ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.mul_apply, star_mul]
      ring
    _ = _ := by
      rw [← coordDot_pow x hreal u v k]
      simp only [seriesCoeff, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_mul, mul_pow]
      ring

/-- Compactness follows by taking finite partial sums of the same rank-one series. -/
private theorem compact_tensorOperator (x : I → C(X, ℂ)) (M : C(X, ℂ))
    (hx : ∀ i, ‖x i‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    IsCompactOperator (tensorOperator μ x M a) := by
  classical
  let K := compactOperator (RingHom.id ℂ) (Lp ℂ 2 μ) (Lp ℂ 2 μ)
  have hr (v : Lp ℂ 2 μ) : rankOne ℂ v v ∈ K := by
    let g := ContinuousLinearMap.toSpanSingleton ℂ v
    change IsCompactOperator (g.comp (innerSL ℂ v))
    exact (isCompactOperator_of_locallyCompactSpace_rng g).comp_clm _
  refine isCompactOperator_of_tendsto (hasSum_tensorOperator μ x M hx ha)
    (Filter.Eventually.of_forall fun s => ?_)
  exact K.sum_mem fun w _ => K.smul_mem _ (hr _)

private theorem tensorOperator_isPositive (x : I → C(X, ℂ)) (M : C(X, ℂ))
    (hx : ∀ i, ‖x i‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    (tensorOperator μ x M a).IsPositive := by
  apply (ContinuousLinearMap.isPositive_toLinearMap_iff _).1
  apply (LinearMap.isPositive_iff_complex _).2
  intro f
  let T := tensorOperator μ x M a
  have h := hasSum_quadratic μ x M hx ha f
  have hr := Complex.reCLM.hasSum h
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hr
  have hReal : (((⟪f, T f⟫_ℂ).re : ℝ) : ℂ) = ⟪f, T f⟫_ℂ :=
    (Complex.ofRealCLM.hasSum hr).unique h
  have hswap : ⟪T f, f⟫_ℂ = ⟪f, T f⟫_ℂ := by
    rw [← inner_conj_symm (T f) f]
    exact RCLike.conj_eq_iff_re.2 hReal
  change (((⟪T f, f⟫_ℂ).re : ℝ) : ℂ) = ⟪T f, f⟫_ℂ ∧ 0 ≤ (⟪T f, f⟫_ℂ).re
  rw [hswap]
  refine ⟨hReal, ?_⟩
  rw [← hr.tsum_eq]
  exact tsum_nonneg fun w => mul_nonneg (seriesCoeff_nonneg ha _) (sq_nonneg _)

section Strict

variable [T2Space X] [SecondCountableTopology X] [μ.WeaklyRegular]

/-- The exponential transfer-kernel operator has no null vector when its
entry coordinates separate points and its continuous action multiplier never vanishes. -/
private theorem tensorOperator_quadratic_pos (x : I → C(X, ℂ)) (M : C(X, ℂ))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hreal : ∀ i, star (x i) = x i)
    (hsep : ∀ u v : X, u ≠ v → ∃ i, x i u ≠ x i v)
    (hM : ∀ u, M u ≠ 0) {a : ℝ} (ha : 0 < a) {f : Lp ℂ 2 μ} (hf : f ≠ 0) :
    0 < (⟪f, tensorOperator μ x M a f⟫_ℂ).re := by
  classical
  obtain ⟨n, w, hw⟩ : ∃ (n : ℕ) (w : Fin n → I), ⟪weightedVector μ x M w, f⟫_ℂ ≠ 0 := by
    by_contra h
    apply hf
    apply eq_zero_of_weighted_coordinate_moments μ x hreal hsep M hM f
    intro n w
    apply inner_eq_zero_symm.mp
    by_contra hne
    exact h ⟨n, w, hne⟩
  have hs := Complex.reCLM.hasSum (hasSum_quadratic μ x M hx ha.le f)
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hs
  have hc : 0 < seriesCoeff a n :=
    div_pos (pow_pos ha _) (by exact_mod_cast Nat.factorial_pos _)
  rw [← hs.tsum_eq]
  exact lt_of_lt_of_le (mul_pos hc (pow_pos (norm_pos_iff.mpr hw) 2))
    (hs.summable.le_tsum (⟨n, w⟩ : Words I)
      fun _ _ => mul_nonneg (seriesCoeff_nonneg ha.le _) (sq_nonneg _))

end Strict
end Operator

section FiniteSUN

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped Matrix

private abbrev SunEntryIndex (E : Type v) (N : ℕ) := E × Fin N × Fin N × Fin 2

private def sunEntry {E : Type v} {N : ℕ} (i : SunEntryIndex E N) : C(E → SUN N, ℂ) :=
  ⟨fun U => (cPart i.2.2.2 ((U i.1).1 i.2.1 i.2.2.1) : ℂ),
    Complex.continuous_ofReal.comp ((continuous_cPart _).comp
      ((continuous_apply i.2.2.1).comp ((continuous_apply i.2.1).comp
        ((continuous_apply i.1).subtype_val))))⟩

private theorem sunEntry_star {E : Type v} {N : ℕ} (i : SunEntryIndex E N) :
    star (sunEntry i) = sunEntry i := by
  ext U
  change (starRingEnd ℂ) ((cPart i.2.2.2 ((U i.1).1 i.2.1 i.2.2.1) : ℝ) : ℂ) = _
  simp [sunEntry]

private theorem norm_sunEntry_le_one {E : Type v} [Fintype E] {N : ℕ} (i : SunEntryIndex E N) :
    ‖sunEntry i‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ (by norm_num)).2 fun U => ?_
  change ‖(cPart _ ((U i.1).1 i.2.1 i.2.2.1) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (abs_cPart_le_norm _ _).trans
    (entry_norm_bound_of_unitary ((Matrix.mem_specialUnitaryGroup_iff.mp (U i.1).2).1) _ _)

private theorem sunEntry_separates {E : Type v} {N : ℕ} {U V : E → SUN N} (h : U ≠ V) :
    ∃ i : SunEntryIndex E N, sunEntry i U ≠ sunEntry i V := by
  classical
  by_contra hn
  push Not at hn
  apply h
  funext e
  apply Subtype.ext
  ext i j
  apply Complex.ext
  · simpa [sunEntry, cPart] using hn (e, i, j, 0)
  · simpa [sunEntry, cPart] using hn (e, i, j, 1)

private theorem coordDot_sunEntry {E : Type v} [Fintype E] {N : ℕ} (U V : E → SUN N) :
    coordDot (@sunEntry E N) U V = ∑ e, (((U e) * (V e)⁻¹).1.trace).re := by
  classical
  simp only [coordDot, sunEntry, ContinuousMap.coe_mk, Complex.ofReal_re, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun e _ => (re_trace_mul_inv_eq_sum_cPart (U e) (V e)).symm

/-- Product of the existing normalized Haar laws, indexed by spatial links. -/
abbrev sunProductHaar (N : ℕ) (E : Type v) [Fintype E] :
    Measure (E → SUN N) := Measure.pi (fun _ : E => sunHaar N)

abbrev WilsonLinkL2 (N : ℕ) (E : Type v) [Fintype E] :=
  Lp ℂ 2 (sunProductHaar N E)

theorem continuous_sun_trace_re {N : ℕ} : Continuous (fun a : SUN N => a.1.trace.re) := by
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => ?_)
  exact (continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)

/-- The normalized Wilson kinetic energy between consecutive spatial link configurations. -/
def wilsonKernelEnergy {E : Type v} [Fintype E] {N : ℕ} (U V : E → SUN N) : ℝ :=
  ∑ e, (1 - (((U e) * (V e)⁻¹).1.trace).re / N)

private theorem wilson_exponent {E : Type v} [Fintype E] {N : ℕ} (U V : E → SUN N) (β : ℝ) :
    -β * (Fintype.card E : ℝ) + (β / N) * coordDot (@sunEntry E N) U V =
      -β * wilsonKernelEnergy U V := by
  rw [coordDot_sunEntry, wilsonKernelEnergy, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.sum_div]
  ring

/-- The finite transfer with a continuous kernel representative on Haar-L² inputs.
The regularizing series is internal; the public integral equation below
characterizes the operator at nonnegative coupling. -/
@[no_expose] def wilsonTransferContinuous {E : Type v} [Fintype E] {N : ℕ} (β : ℝ)
    (M : C(E → SUN N, ℂ)) : WilsonLinkL2 N E →L[ℂ] C(E → SUN N, ℂ) :=
  (Real.exp (-β * (Fintype.card E : ℝ)) : ℂ) •
    regularizingOperator (sunProductHaar N E) (@sunEntry E N) M (β / N)

/-- The normalized Wilson kernel as a bounded operator on product Haar L². -/
def wilsonTransferL2 {E : Type v} [Fintype E] {N : ℕ} (β : ℝ)
    (M : C(E → SUN N, ℂ)) : WilsonLinkL2 N E →L[ℂ] WilsonLinkL2 N E :=
  (ContinuousMap.toLp (2 : ℝ≥0∞) (sunProductHaar N E) ℂ).comp (wilsonTransferContinuous β M)

private theorem wilsonTransferL2_eq {E : Type v} [Fintype E] {N : ℕ} (β : ℝ)
    (M : C(E → SUN N, ℂ)) :
    wilsonTransferL2 β M = (Real.exp (-β * (Fintype.card E : ℝ)) : ℂ) •
      tensorOperator (sunProductHaar N E) (@sunEntry E N) M (β / N) := by
  apply ContinuousLinearMap.ext
  intro f
  exact (ContinuousMap.toLp (2 : ℝ≥0∞) (sunProductHaar N E) ℂ).map_smul _ _

/-- The positive product-Haar transfer is the integral operator of the actual
normalized Wilson kernel. The external factors are the spatial multipliers. -/
theorem wilsonTransferContinuous_eq_integral {E : Type v} [Fintype E] {N : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (M : C(E → SUN N, ℂ)) (f : WilsonLinkL2 N E) (U : E → SUN N) :
    wilsonTransferContinuous β M f U =
      ∫ V, (Real.exp (-β * wilsonKernelEnergy U V) : ℂ) * (M U * star (M V) * f V)
        ∂(sunProductHaar N E) := by
  let c : ℝ := Real.exp (-β * (Fintype.card E : ℝ))
  change (c : ℂ) * regularizingOperator (sunProductHaar N E) (@sunEntry E N) M (β / N) f U = _
  rw [regularizingOperator_eq _ _ _ norm_sunEntry_le_one (div_nonneg hβ (Nat.cast_nonneg _)),
    ContinuousSlabIntegralKernel.kernelToContinuous_apply, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun V => ?_
  dsimp only [c]
  rw [wordKernel_apply (@sunEntry E N) M norm_sunEntry_le_one sunEntry_star
    (div_nonneg hβ (Nat.cast_nonneg N)) U V]
  rw [mul_assoc _ (M U * star (M V)), ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    wilson_exponent]

/-- Strict positivity of the Wilson transfer quadratic form on the genuine
finite product of normalized (SU(N)) Haar spaces (without Gauss projection). -/
theorem wilsonTransferL2_quadratic_pos {E : Type v} [Fintype E] {N : ℕ} [NeZero N] {β : ℝ}
    (hβ : 0 < β) (M : C(E → SUN N, ℂ)) (hM : ∀ U, M U ≠ 0)
    {f : WilsonLinkL2 N E} (hf : f ≠ 0) :
    0 < (⟪f, wilsonTransferL2 β M f⟫_ℂ).re := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h := tensorOperator_quadratic_pos (sunProductHaar N E) (@sunEntry E N) M
    norm_sunEntry_le_one sunEntry_star (fun _ _ huv => sunEntry_separates huv) hM (div_pos hβ hN) hf
  rw [wilsonTransferL2_eq, smul_apply, inner_smul_right]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (Real.exp_pos _) h

open scoped ComplexOrder in
theorem wilsonTransferL2_isPositive {E : Type v} [Fintype E] {N : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (M : C(E → SUN N, ℂ)) :
    (wilsonTransferL2 β M).IsPositive := by
  rw [wilsonTransferL2_eq]
  exact (tensorOperator_isPositive (sunProductHaar N E) (@sunEntry E N) M norm_sunEntry_le_one
      (div_nonneg hβ (Nat.cast_nonneg _))).smul_of_nonneg
    (by
      change (0 : ℂ) ≤ (Real.exp (-β * (Fintype.card E : ℝ)) : ℂ)
      exact RCLike.ofReal_nonneg.2 (Real.exp_pos _).le)

theorem wilsonTransferL2_isCompactOperator {E : Type v} [Fintype E] {N : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (M : C(E → SUN N, ℂ)) :
    IsCompactOperator (wilsonTransferL2 β M) := by
  rw [wilsonTransferL2_eq]
  exact (compact_tensorOperator (sunProductHaar N E) (@sunEntry E N) M norm_sunEntry_le_one
    (div_nonneg hβ (Nat.cast_nonneg _))).smul (Real.exp (-β * (Fintype.card E : ℝ)) : ℂ)

end FiniteSUN

/-- The same words give both the sup-norm series for the continuous Wilson kernel
and the operator-norm series on product Haar L². -/
theorem wilsonKernelContinuousExpansion {E : Type v} [Fintype E] {N : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (M : C((E → SUN N), ℂ)) :
    ∃ (W : Type v) (a : W → ℝ) (b : W → C((E → SUN N), ℂ))
      (K : C((E → SUN N) × (E → SUN N), ℂ)),
      (∀ w, 0 ≤ a w) ∧ Summable (fun w => a w * ‖b w‖ ^ 2) ∧
        HasSum (fun w => (a w : ℂ) • rankOne ℂ
          (ContinuousMap.toLp (2 : ℝ≥0∞) (sunProductHaar N E) ℂ (b w))
          (ContinuousMap.toLp (2 : ℝ≥0∞) (sunProductHaar N E) ℂ (b w))) (wilsonTransferL2 β M) ∧
        HasSum (fun w => (a w : ℂ) • FiniteKernelTrace.pairedOuterKernel (b w) (b w)) K ∧
        ∀ U V, K (U, V) =
          (Real.exp (-β * wilsonKernelEnergy U V) : ℂ) * (M U * star (M V)) := by
  let I := SunEntryIndex E N
  let d : ℝ := β / N
  let c : ℝ := Real.exp (-β * (Fintype.card E : ℝ))
  let b : Words I → C((E → SUN N), ℂ) := fun w => weightedWord (@sunEntry E N) M w.2
  have hd : 0 ≤ d := div_nonneg hβ (Nat.cast_nonneg _)
  have hc : 0 ≤ c := Real.exp_nonneg _
  have ha (w : Words I) : 0 ≤ c * seriesCoeff d w.1 := mul_nonneg hc (seriesCoeff_nonneg hd _)
  refine ⟨Words I, fun w => c * seriesCoeff d w.1, b,
    (c : ℂ) • ∑' w, wordKernel (@sunEntry E N) M d w, ha, ?_, ?_, ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun w => mul_nonneg (ha w) (sq_nonneg _)) ?_
      ((summable_wordMass I hd ‖M‖).mul_left c)
    intro w
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (weightedWord_norm_le _ _ norm_sunEntry_le_one _) _) (ha w)
  · rw [wilsonTransferL2_eq]
    simpa only [Complex.ofReal_mul, smul_smul, weightedVector, b] using
      (hasSum_tensorOperator (sunProductHaar N E) (@sunEntry E N) M norm_sunEntry_le_one hd).const_smul
        (c : ℂ)
  · simpa only [Complex.ofReal_mul, wordKernel, smul_smul, FiniteKernelTrace.outerKernel] using
      (summable_wordKernel (@sunEntry E N) M norm_sunEntry_le_one hd).hasSum.const_smul (c : ℂ)
  · intro U V
    rw [ContinuousMap.smul_apply, smul_eq_mul, wordKernel_apply _ _ norm_sunEntry_le_one sunEntry_star hd,
      ← mul_assoc, ← Complex.ofReal_mul]
    dsimp only [c, d]
    rw [← Real.exp_add, wilson_exponent]

/-- The normalized kinetic Wilson kernel has a uniformly absolutely summable
positive feature expansion.  Reuse the same matrix-entry words as in the
operator-norm construction. -/
theorem wilsonKernelSquareExpansion {E : Type v} [Fintype E] {N : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (M : C((E → SUN N), ℂ)) :
    ∃ (W : Type v) (a : W → ℝ) (b : W → C((E → SUN N), ℂ)),
      (∀ w, 0 ≤ a w) ∧ Summable (fun w => a w * ‖b w‖ ^ 2) ∧
        HasSum (fun w => (a w : ℂ) • rankOne ℂ
          (ContinuousMap.toLp (2 : ℝ≥0∞) (sunProductHaar N E) ℂ (b w))
          (ContinuousMap.toLp (2 : ℝ≥0∞) (sunProductHaar N E) ℂ (b w))) (wilsonTransferL2 β M) ∧
        ∀ U V, HasSum (fun w => (a w : ℂ) * (b w U * star (b w V)))
          ((Real.exp (-β * wilsonKernelEnergy U V) : ℂ) * (M U * star (M V))) := by
  obtain ⟨W, a, b, K, ha, hb, ht, hk, he⟩ := wilsonKernelContinuousExpansion hβ M
  refine ⟨W, a, b, ha, hb, ht, fun U V => ?_⟩
  simpa only [Function.comp_apply, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
    smul_eq_mul, FiniteKernelTrace.pairedOuterKernel, ContinuousMap.coe_mk, he] using
    (ContinuousMap.evalCLM ℂ (U, V)).hasSum hk

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
