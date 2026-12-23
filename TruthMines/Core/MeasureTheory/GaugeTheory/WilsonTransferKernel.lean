module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Function.L2Space
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionAction
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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

set_option maxHeartbeats 800000 in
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

set_option maxHeartbeats 800000 in
private theorem regularizingTerm_norm_bound (x : I → C(X, ℂ)) (M : C(X, ℂ))
    (hx : ∀ i, ‖x i‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ‖regularizingTerm μ x M a n‖ ≤
      (‖(ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ)‖ * ‖M‖ ^ 2) *
        seriesCoeff (a * (Fintype.card I : ℝ)) n := by
  classical
  let J : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ
  let F := fun w : Fin n → I =>
    (innerSL ℂ (weightedVector μ x M w)).smulRight (weightedWord x M w)
  have hcoeff : 0 ≤ seriesCoeff a n := by
    exact div_nonneg (pow_nonneg ha _) (Nat.cast_nonneg _)
  have hV (w : Fin n → I) : ‖weightedVector μ x M w‖ ≤ ‖J‖ * ‖M‖ :=
    (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (weightedWord_norm_le x M hx w)
      (norm_nonneg _))
  have hF (w : Fin n → I) : ‖F w‖ ≤ ‖J‖ * ‖M‖ ^ 2 := by
    dsimp only [F]
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    calc
      _ ≤ (‖J‖ * ‖M‖) * ‖M‖ :=
        mul_le_mul (hV w) (weightedWord_norm_le x M hx w) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    ‖regularizingTerm μ x M a n‖ =
        seriesCoeff a n * ‖∑ w, F w‖ := by
      change ‖(seriesCoeff a n : ℂ) • ∑ w, F w‖ = _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcoeff]
    _ ≤ seriesCoeff a n * ∑ w, ‖F w‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hcoeff
    _ ≤ seriesCoeff a n * ∑ _w : Fin n → I, ‖J‖ * ‖M‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hF w)) hcoeff
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, seriesCoeff, mul_pow, J]
      ring

private theorem summable_regularizingTerm (x : I → C(X, ℂ)) (M : C(X, ℂ))
    (hx : ∀ i, ‖x i‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    Summable (regularizingTerm μ x M a) := by
  apply Summable.of_norm
  have hsum := (NormedSpace.expSeries_div_summable (a * (Fintype.card I : ℝ))).mul_left
    (‖(ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ)‖ * ‖M‖ ^ 2)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (regularizingTerm_norm_bound μ x M hx ha) hsum

private def regularizingOperator (x : I → C(X, ℂ)) (M : C(X, ℂ)) (a : ℝ) :
    Lp ℂ 2 μ →L[ℂ] C(X, ℂ) :=
  ∑' n : ℕ, regularizingTerm μ x M a n

private def tensorOperator (x : I → C(X, ℂ)) (M : C(X, ℂ)) (a : ℝ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ).comp (regularizingOperator μ x M a)

omit [Nonempty X] in
set_option maxHeartbeats 800000 in
private theorem inner_regularizingTerm (x : I → C(X, ℂ)) (M : C(X, ℂ))
    (a : ℝ) (k : ℕ) (f : Lp ℂ 2 μ) :
    ⟪f, ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ (regularizingTerm μ x M a k f)⟫_ℂ =
      ((seriesCoeff a k * ∑ w : Fin k → I, ‖⟪weightedVector μ x M w, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let J : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ
  let F := fun w : Fin k → I =>
    (innerSL ℂ (weightedVector μ x M w)).smulRight (weightedWord x M w)
  have hw (w : Fin k → I) :
      ⟪f, J (F w f)⟫_ℂ = (‖⟪weightedVector μ x M w, f⟫_ℂ‖ ^ 2 : ℝ) := by
    change ⟪f, J (⟪weightedVector μ x M w, f⟫_ℂ • weightedWord x M w)⟫_ℂ = _
    rw [map_smul, inner_smul_right]
    change ⟪weightedVector μ x M w, f⟫_ℂ * ⟪f, weightedVector μ x M w⟫_ℂ = _
    rw [← inner_conj_symm f (weightedVector μ x M w)]
    rw [Complex.ofReal_pow]
    exact RCLike.mul_conj (⟪weightedVector μ x M w, f⟫_ℂ)
  change ⟪f, J (((seriesCoeff a k : ℂ) • ∑ w, F w) f)⟫_ℂ = _
  rw [smul_apply, sum_apply, map_smul,
    map_sum, inner_smul_right, inner_sum]
  simp_rw [hw, ← Complex.ofReal_sum, ← Complex.ofReal_mul]

set_option maxHeartbeats 900000 in
private theorem hasSum_tensorOperator_quadratic (x : I → C(X, ℂ)) (M : C(X, ℂ))
    (hx : ∀ i, ‖x i‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) (f : Lp ℂ 2 μ) :
    HasSum (fun k => seriesCoeff a k * ∑ w : Fin k → I, ‖⟪weightedVector μ x M w, f⟫_ℂ‖ ^ 2)
      (⟪f, tensorOperator μ x M a f⟫_ℂ).re := by
  let J : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ
  let P : (Lp ℂ 2 μ →L[ℂ] C(X, ℂ)) →L[ℂ] ℂ :=
    (innerSL ℂ f).comp (J.comp (ContinuousLinearMap.apply ℂ C(X, ℂ) f))
  have h := P.hasSum (summable_regularizingTerm μ x M hx ha).hasSum
  change HasSum (fun k => ⟪f, J (regularizingTerm μ x M a k f)⟫_ℂ)
    (⟪f, tensorOperator μ x M a f⟫_ℂ) at h
  simp only [J, inner_regularizingTerm] at h
  simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.hasSum h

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

omit [Nonempty X] [Fintype I] in
private theorem inner_weightedVector_integral (x : I → C(X, ℂ)) (M : C(X, ℂ))
    {k : ℕ} (w : Fin k → I) (f : Lp ℂ 2 μ) :
    ⟪weightedVector μ x M w, f⟫_ℂ = ∫ v, star (weightedWord x M w v) * f v ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ)
      (weightedWord x M w)] with v hv
  have h : weightedVector μ x M w v = weightedWord x M w v := hv
  rw [RCLike.inner_apply', h]
  rfl

omit [Nonempty X] in
set_option maxHeartbeats 900000 in
private theorem regularizingTerm_apply_integral (x : I → C(X, ℂ)) (M : C(X, ℂ))
    (hreal : ∀ i, star (x i) = x i) (a : ℝ) (k : ℕ) (f : Lp ℂ 2 μ) (u : X) :
    regularizingTerm μ x M a k f u =
      ∫ v, (seriesCoeff (a * coordDot x u v) k : ℂ) * (M u * star (M v) * f v) ∂μ := by
  classical
  let g : (Fin k → I) → X → ℂ := fun w v =>
    weightedWord x M w u * (star (weightedWord x M w v) * f v)
  have hg (w : Fin k → I) : Integrable (g w) μ := by
    refine ((L2.integrable_inner (𝕜 := ℂ) (weightedVector μ x M w) f).const_mul (weightedWord x M w u)).congr ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ)
        (weightedWord x M w)] with v hv
    dsimp only [g]
    have h : weightedVector μ x M w v = weightedWord x M w v := hv
    simp only [RCLike.inner_apply', h, starRingEnd_apply]
  calc
    _ = (seriesCoeff a k : ℂ) * ∑ w : Fin k → I, ∫ v, g w v ∂μ := by
      unfold regularizingTerm
      simp only [smul_apply, sum_apply, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [inner_weightedVector_integral, mul_comm]
      exact (integral_const_mul _ _).symm
    _ = ∫ v, (seriesCoeff a k : ℂ) * ∑ w : Fin k → I, g w v ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun w _ => hg w)]
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun v => ?_
      have heq :
          (∑ w : Fin k → I, g w v) =
            (M u * star (M v) * f v) * (coordDot x u v : ℂ)^k := by
        rw [coordDot_pow x hreal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [g, weightedWord, ContinuousMap.mul_apply, star_mul]
        ring
      change (seriesCoeff a k : ℂ) * (∑ w : Fin k → I, g w v) =
        (seriesCoeff (a * coordDot x u v) k : ℂ) * (M u * star (M v) * f v)
      rw [heq]
      simp only [seriesCoeff, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul,
        mul_pow]
      ring

omit [Nonempty X] [MeasurableSpace X] [BorelSpace X] in
private theorem abs_coordDot_le (x : I → C(X, ℂ)) (hx : ∀ i, ‖x i‖ ≤ 1) (u v : X) :
    |coordDot x u v| ≤ (Fintype.card I : ℝ) := by
  classical
  have h (i : I) (w : X) : |(x i w).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans ((ContinuousMap.norm_coe_le_norm (x i) w).trans (hx i))
  calc
    _ ≤ ∑ i, |(x i u).re * (x i v).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : I, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, ← one_mul (1 : ℝ)]
      exact mul_le_mul (h i u) (h i v) (abs_nonneg _) zero_le_one
    _ = _ := by simp

set_option maxHeartbeats 1000000 in
/-- The norm-convergent operator series is the genuine integral with the
exponential kernel, for every (L^2) input and not only continuous inputs. -/
private theorem regularizingOperator_apply_integral
    (x : I → C(X, ℂ)) (M : C(X, ℂ)) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hreal : ∀ i, star (x i) = x i) {a : ℝ} (ha : 0 ≤ a) (f : Lp ℂ 2 μ) (u : X) :
    regularizingOperator μ x M a f u =
      ∫ v, (Real.exp (a * coordDot x u v) : ℂ) * (M u * star (M v) * f v) ∂μ := by
  let A := a * (Fintype.card I : ℝ)
  have hA : 0 ≤ A := mul_nonneg ha (Nat.cast_nonneg _)
  let t : ℕ → X → ℂ := fun k v =>
    (seriesCoeff (a * coordDot x u v) k : ℂ) * (M u * star (M v) * f v)
  let b : ℕ → X → ℝ := fun k v => seriesCoeff A k * (‖M‖ ^ 2 * ‖f v‖)
  have hX (v : X) : |a * coordDot x u v| ≤ A := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (abs_coordDot_le x hx u v) ha
  have hbound (k : ℕ) : ∀ᵐ v ∂μ, ‖t k v‖ ≤ b k v := by
    refine Filter.Eventually.of_forall fun v => ?_
    have hpow : |seriesCoeff (a * coordDot x u v) k| ≤ seriesCoeff A k := by
      unfold seriesCoeff
      have hf : |(k.factorial : ℝ)| = (k.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_div, abs_pow, hf]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hX v) _) (Nat.cast_nonneg _)
    have hmul : ‖M u * star (M v) * f v‖ ≤ ‖M‖ ^ 2 * ‖f v‖ := by
      rw [norm_mul, norm_mul, norm_star, pow_two]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (ContinuousMap.norm_coe_le_norm M u) (ContinuousMap.norm_coe_le_norm M v)
          (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    dsimp only [t, b]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hpow hmul (norm_nonneg _) (div_nonneg (pow_nonneg hA _) (Nat.cast_nonneg _))
  have hD : Continuous (coordDot x u) := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Complex.continuous_re.comp (x i).continuous)
  have hmeas (k : ℕ) : AEStronglyMeasurable (t k) μ := by
    have hC : Continuous (fun v => (seriesCoeff (a * coordDot x u v) k : ℂ)) :=
      Complex.continuous_ofReal.comp (((continuous_const.mul hD).pow k).div_const _)
    have hM : Continuous (fun v => M u * star (M v)) :=
      continuous_const.mul (continuous_star.comp M.continuous)
    refine ((hC.mul hM).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).congr
      (Filter.Eventually.of_forall fun v => ?_)
    exact mul_assoc _ _ _
  have hsB : Summable (seriesCoeff A) := NormedSpace.expSeries_div_summable A
  have hbS : ∀ᵐ v ∂μ, Summable (fun k => b k v) :=
    Filter.Eventually.of_forall fun v => hsB.mul_right _
  have hbI : Integrable (fun v => ∑' k, b k v) μ := by
    have hf : Integrable (fun v => ‖f v‖) μ := ((Lp.memLp f).integrable (by norm_num)).norm
    simp_rw [b, tsum_mul_right]
    exact (hf.const_mul (‖M‖ ^ 2)).const_mul _
  have hactual : ∀ᵐ v ∂μ, HasSum (fun k => t k v)
      ((Real.exp (a * coordDot x u v) : ℂ) * (M u * star (M v) * f v)) := by
    refine Filter.Eventually.of_forall fun v => ?_
    have hsExp : HasSum (seriesCoeff (a * coordDot x u v)) (Real.exp (a * coordDot x u v)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    exact (Complex.ofRealCLM.hasSum hsExp).mul_right _
  have hkernel := hasSum_integral_of_dominated_convergence b hmeas hbound hbS hbI hactual
  let P : (Lp ℂ 2 μ →L[ℂ] C(X, ℂ)) →L[ℂ] ℂ :=
    (ContinuousMap.evalCLM ℂ u).comp (ContinuousLinearMap.apply ℂ C(X, ℂ) f)
  have h := P.hasSum (summable_regularizingTerm μ x M hx ha).hasSum
  change HasSum (fun k => regularizingTerm μ x M a k f u)
    (regularizingOperator μ x M a f u) at h
  exact h.unique (by simpa only [t, regularizingTerm_apply_integral μ x M hreal] using hkernel)

private theorem compact_regularizingOperator
    (x : I → C(X, ℂ)) (M : C(X, ℂ)) (hx : ∀ i, ‖x i‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    IsCompactOperator (regularizingOperator μ x M a) := by
  classical
  let K := compactOperator (RingHom.id ℂ) (Lp ℂ 2 μ) C(X, ℂ)
  have hr (k : ℕ) (w : Fin k → I) :
      (innerSL ℂ (weightedVector μ x M w)).smulRight (weightedWord x M w) ∈ K := by
    let g : ℂ →L[ℂ] C(X, ℂ) := ContinuousLinearMap.toSpanSingleton ℂ (weightedWord x M w)
    change IsCompactOperator (g.comp (innerSL ℂ (weightedVector μ x M w)))
    exact (isCompactOperator_of_locallyCompactSpace_rng g).comp_clm _
  have ht (k : ℕ) : regularizingTerm μ x M a k ∈ K := by
    unfold regularizingTerm
    exact K.smul_mem _ (K.sum_mem fun w _ => hr k w)
  refine isCompactOperator_of_tendsto (summable_regularizingTerm μ x M hx ha).hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun n => ?_)
  exact K.sum_mem fun k _ => ht k

private theorem tensorOperator_isPositive (x : I → C(X, ℂ)) (M : C(X, ℂ))
    (hx : ∀ i, ‖x i‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    (tensorOperator μ x M a).IsPositive := by
  apply (ContinuousLinearMap.isPositive_toLinearMap_iff _).1
  apply (LinearMap.isPositive_iff_complex _).2
  intro f
  let T := tensorOperator μ x M a
  let J : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ
  let P : (Lp ℂ 2 μ →L[ℂ] C(X, ℂ)) →L[ℂ] ℂ :=
    (innerSL ℂ f).comp (J.comp (ContinuousLinearMap.apply ℂ C(X, ℂ) f))
  have h := P.hasSum (summable_regularizingTerm μ x M hx ha).hasSum
  change HasSum (fun k => ⟪f, J (regularizingTerm μ x M a k f)⟫_ℂ) (⟪f, T f⟫_ℂ) at h
  simp only [J, inner_regularizingTerm] at h
  have hReal := hasSum_tensorOperator_quadratic μ x M hx ha f
  have hRealEq : (((⟪f, T f⟫_ℂ).re : ℝ) : ℂ) = ⟪f, T f⟫_ℂ :=
    (Complex.ofRealCLM.hasSum hReal).unique h
  have hswap : ⟪T f, f⟫_ℂ = ⟪f, T f⟫_ℂ := by
    rw [← inner_conj_symm (T f) f]
    exact RCLike.conj_eq_iff_re.2 hRealEq
  change (((⟪T f, f⟫_ℂ).re : ℝ) : ℂ) = ⟪T f, f⟫_ℂ ∧ 0 ≤ (⟪T f, f⟫_ℂ).re
  rw [hswap]
  refine ⟨hRealEq, ?_⟩
  rw [← hReal.tsum_eq]
  exact tsum_nonneg fun k =>
    mul_nonneg (div_nonneg (pow_nonneg ha _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

section Strict

variable [T2Space X] [SecondCountableTopology X] [μ.WeaklyRegular]

set_option maxHeartbeats 900000 in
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
  let b : (n : ℕ) → ℝ := fun n =>
    seriesCoeff a n * ∑ w : Fin n → I, ‖⟪weightedVector μ x M w, f⟫_ℂ‖ ^ 2
  have hsum : HasSum b (⟪f, tensorOperator μ x M a f⟫_ℂ).re :=
    hasSum_tensorOperator_quadratic μ x M hx ha.le f
  have hco (k : ℕ) : 0 < seriesCoeff a k :=
    div_pos (pow_pos ha _) (by exact_mod_cast Nat.factorial_pos _)
  have hnon (k : ℕ) : 0 ≤ b k :=
    mul_nonneg (hco k).le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hn : 0 < b n :=
    mul_pos (hco n) (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨w, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hw) _⟩)
  rw [← hsum.tsum_eq]
  exact hn.trans_le (hsum.summable.le_tsum n fun k _ => hnon k)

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

set_option maxHeartbeats 900000 in
/-- The positive product-Haar transfer is the integral operator of the actual
normalized Wilson kernel. The external factors are the spatial multipliers. -/
theorem wilsonTransferContinuous_eq_integral {E : Type v} [Fintype E] {N : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (M : C(E → SUN N, ℂ)) (f : WilsonLinkL2 N E) (U : E → SUN N) :
    wilsonTransferContinuous β M f U =
      ∫ V, (Real.exp (-β * wilsonKernelEnergy U V) : ℂ) * (M U * star (M V) * f V)
        ∂(sunProductHaar N E) := by
  let c : ℝ := Real.exp (-β * (Fintype.card E : ℝ))
  change (c : ℂ) * regularizingOperator (sunProductHaar N E) (@sunEntry E N) M (β / N) f U = _
  rw [regularizingOperator_apply_integral (sunProductHaar N E) (@sunEntry E N) M
    norm_sunEntry_le_one sunEntry_star (div_nonneg hβ (Nat.cast_nonneg _))]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun V => ?_
  change (c : ℂ) * ((Real.exp ((β / N) * coordDot (@sunEntry E N) U V) : ℂ) *
      (M U * star (M V) * f V)) = _
  rw [← mul_assoc, ← Complex.ofReal_mul]
  dsimp only [c]
  rw [← Real.exp_add, wilson_exponent]

set_option maxHeartbeats 900000 in
/-- Strict positivity of the Wilson transfer quadratic form on the genuine
finite product of normalized (SU(N)) Haar spaces (without Gauss projection). -/
theorem wilsonTransferL2_quadratic_pos {E : Type v} [Fintype E] {N : ℕ} [NeZero N] {β : ℝ}
    (hβ : 0 < β) (M : C(E → SUN N, ℂ)) (hM : ∀ U, M U ≠ 0)
    {f : WilsonLinkL2 N E} (hf : f ≠ 0) :
    0 < (⟪f, wilsonTransferL2 β M f⟫_ℂ).re := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h := tensorOperator_quadratic_pos (sunProductHaar N E) (@sunEntry E N) M
    norm_sunEntry_le_one sunEntry_star (fun _ _ huv => sunEntry_separates huv) hM (div_pos hβ hN) hf
  let J : C(E → SUN N, ℂ) →L[ℂ] WilsonLinkL2 N E := ContinuousMap.toLp _ _ _
  change 0 < (⟪f, J ((Real.exp (-β * (Fintype.card E : ℝ)) : ℂ) •
    regularizingOperator (sunProductHaar N E) (@sunEntry E N) M (β / N) f)⟫_ℂ).re
  rw [map_smul, inner_smul_right]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (Real.exp_pos _) h

open scoped ComplexOrder in
theorem wilsonTransferL2_isPositive {E : Type v} [Fintype E] {N : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (M : C(E → SUN N, ℂ)) :
    (wilsonTransferL2 β M).IsPositive := by
  let c : ℂ := (Real.exp (-β * (Fintype.card E : ℝ)) : ℂ)
  let J : C(E → SUN N, ℂ) →L[ℂ] WilsonLinkL2 N E := ContinuousMap.toLp _ _ _
  have hh : wilsonTransferL2 β M = c • tensorOperator (sunProductHaar N E)
      (@sunEntry E N) M (β / N) := by
    apply ContinuousLinearMap.ext
    intro f
    change J (c • regularizingOperator (sunProductHaar N E) (@sunEntry E N) M (β / N) f) =
      c • J (regularizingOperator (sunProductHaar N E) (@sunEntry E N) M (β / N) f)
    exact J.map_smul _ _
  rw [hh]
  exact (tensorOperator_isPositive (sunProductHaar N E) (@sunEntry E N) M norm_sunEntry_le_one
      (div_nonneg hβ (Nat.cast_nonneg _))).smul_of_nonneg
    (by
      change (0 : ℂ) ≤ (Real.exp (-β * (Fintype.card E : ℝ)) : ℂ)
      exact RCLike.ofReal_nonneg.2 (Real.exp_pos _).le)

theorem wilsonTransferL2_isCompactOperator {E : Type v} [Fintype E] {N : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (M : C(E → SUN N, ℂ)) :
    IsCompactOperator (wilsonTransferL2 β M) := by
  have h := compact_regularizingOperator (sunProductHaar N E) (@sunEntry E N) M norm_sunEntry_le_one
      (div_nonneg hβ (Nat.cast_nonneg N))
  exact (h.smul (Real.exp (-β * (Fintype.card E : ℝ)) : ℂ)).clm_comp
    (ContinuousMap.toLp (2 : ℝ≥0∞) (sunProductHaar N E) ℂ)

end FiniteSUN

set_option maxHeartbeats 1200000 in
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
  classical
  let I := SunEntryIndex E N
  let W := Σ n : ℕ, Fin n → I
  let d : ℝ := β / N
  let c : ℝ := Real.exp (-β * (Fintype.card E : ℝ))
  let a : W → ℝ := fun w => c * seriesCoeff d w.1
  let b : W → C((E → SUN N), ℂ) := fun w => weightedWord (@sunEntry E N) M w.2
  have hd : 0 ≤ d := div_nonneg hβ (Nat.cast_nonneg _)
  have hc : 0 ≤ c := Real.exp_nonneg _
  have ha (w : W) : 0 ≤ a w := mul_nonneg hc (div_nonneg (pow_nonneg hd _) (Nat.cast_nonneg _))
  have hb (w : W) : ‖b w‖ ≤ ‖M‖ := weightedWord_norm_le _ _ norm_sunEntry_le_one _
  have hDom : Summable (fun w : W => a w * ‖M‖ ^ 2) := by
    refine (summable_sigma_of_nonneg fun w => mul_nonneg (ha w) (sq_nonneg _)).2
      ⟨fun n => (hasSum_fintype (fun w : Fin n → I => a ⟨n, w⟩ * ‖M‖ ^ 2)).summable, ?_⟩
    have hRow (n : ℕ) :
        (∑' w : Fin n → I, a ⟨n, w⟩ * ‖M‖ ^ 2) =
          c * ‖M‖ ^ 2 * seriesCoeff (d * Fintype.card I) n := by
      rw [tsum_fintype]
      simp only [a, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, seriesCoeff, mul_pow]
      ring
    simpa only [hRow, seriesCoeff] using (NormedSpace.expSeries_div_summable (d * (Fintype.card I : ℝ))).mul_left
      (c * ‖M‖ ^ 2)
  have hOperator : HasSum (fun w => (a w : ℂ) • rankOne ℂ
      (ContinuousMap.toLp (2 : ℝ≥0∞) (sunProductHaar N E) ℂ (b w))
      (ContinuousMap.toLp (2 : ℝ≥0∞) (sunProductHaar N E) ℂ (b w)))
      (wilsonTransferL2 β M) := by
    let H := WilsonLinkL2 N E
    let J : C((E → SUN N), ℂ) →L[ℂ] H :=
      ContinuousMap.toLp (2 : ℝ≥0∞) (sunProductHaar N E) ℂ
    let G : W → H →L[ℂ] H := fun w => (a w : ℂ) • rankOne ℂ (J (b w)) (J (b w))
    have hn (w : W) : ‖G w‖ ≤ ‖J‖ ^ 2 * (a w * ‖M‖ ^ 2) := by
      dsimp only [G]
      rw [norm_smul, norm_rankOne, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ha w), ← pow_two]
      have hJb : ‖J (b w)‖ ≤ ‖J‖ * ‖M‖ := (J.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hb w) (norm_nonneg _))
      calc
        _ ≤ a w * (‖J‖ * ‖M‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hJb _) (ha w)
        _ = _ := by ring
    have hG : Summable G := Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hn (hDom.mul_left (‖J‖ ^ 2)))
    let A : (H →L[ℂ] C((E → SUN N), ℂ)) →L[ℂ] (H →L[ℂ] H) :=
      ContinuousLinearMap.compL ℂ H C((E → SUN N), ℂ) H J
    have hOpRow (n : ℕ) : (∑' w : Fin n → I, G ⟨n, w⟩) =
        A ((c : ℂ) • regularizingTerm (sunProductHaar N E) (@sunEntry E N) M d n) := by
      rw [tsum_fintype, regularizingTerm, map_smul, map_smul, map_sum, smul_smul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro w _
      apply ContinuousLinearMap.ext
      intro f
      change (a ⟨n, w⟩ : ℂ) • (⟪J (b ⟨n, w⟩), f⟫_ℂ • J (b ⟨n, w⟩)) =
        ((c : ℂ) * (seriesCoeff d n : ℂ)) •
          J (⟪weightedVector (sunProductHaar N E) (@sunEntry E N) M w, f⟫_ℂ •
            weightedWord (@sunEntry E N) M w)
      rw [map_smul, ← Complex.ofReal_mul]
      rfl
    have htScalar := A.hasSum (((summable_regularizingTerm (sunProductHaar N E) (@sunEntry E N) M
      norm_sunEntry_le_one hd).hasSum).const_smul (c : ℂ))
    have hEq : (∑' w, G w) = wilsonTransferL2 β M := by
      rw [hG.tsum_sigma]
      simp_rw [hOpRow]
      exact htScalar.tsum_eq
    exact hEq ▸ hG.hasSum
  refine ⟨W, a, b, ha, Summable.of_nonneg_of_le (fun w => mul_nonneg (ha w) (sq_nonneg _))
    (fun w => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb w) _) (ha w)) hDom, hOperator, ?_⟩
  intro U V
  let F : W → ℂ := fun w => (a w : ℂ) * (b w U * star (b w V))
  have hF (w : W) : ‖F w‖ ≤ a w * ‖M‖ ^ 2 := by
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha w),
      norm_mul, norm_star, pow_two]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul ((ContinuousMap.norm_coe_le_norm (b w) U).trans (hb w))
        ((ContinuousMap.norm_coe_le_norm (b w) V).trans (hb w)) (norm_nonneg _) (norm_nonneg _)) (ha w)
  have hS : Summable F := Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hDom)
  have hGroup (n : ℕ) : (∑' w : Fin n → I, F ⟨n, w⟩) =
      (c : ℂ) * ((seriesCoeff (d * coordDot (@sunEntry E N) U V) n : ℂ) * (M U * star (M V))) := by
    rw [tsum_fintype]
    calc
      _ = (c : ℂ) * ((seriesCoeff d n : ℂ) *
          ((∑ w : Fin n → I, coordWord (@sunEntry E N) w U *
            star (coordWord (@sunEntry E N) w V)) * (M U * star (M V)))) := by
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        simp only [F, a, b, Complex.ofReal_mul, weightedWord, ContinuousMap.mul_apply, star_mul]
        ring
      _ = _ := by
        rw [← coordDot_pow (@sunEntry E N) sunEntry_star U V n]
        simp only [seriesCoeff, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, mul_pow]
        ring
  have hsExp : HasSum (seriesCoeff (d * coordDot (@sunEntry E N) U V))
      (Real.exp (d * coordDot (@sunEntry E N) U V)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hScalar := ((Complex.ofRealCLM.hasSum hsExp).mul_right (M U * star (M V))).mul_left (c : ℂ)
  have he : (∑' w, F w) =
      (Real.exp (-β * wilsonKernelEnergy U V) : ℂ) * (M U * star (M V)) := by
    rw [hS.tsum_sigma]
    simp_rw [hGroup]
    rw [show (∑' n, (c : ℂ) *
        ((seriesCoeff (d * coordDot (@sunEntry E N) U V) n : ℂ) * (M U * star (M V)))) =
        (c : ℂ) * ((Real.exp (d * coordDot (@sunEntry E N) U V) : ℂ) * (M U * star (M V)))
      from hScalar.tsum_eq]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    dsimp only [c, d]
    rw [← Real.exp_add, wilson_exponent]
  exact he ▸ hS.hasSum


end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
