module

public import TruthMines.Analysis.OperatorInterpolation.Statement
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Instances.Rat

/-!
# Proof of the Riesz–Thorin Interpolation Theorem

Proves `riesz_thorin_interpolation_proof` (Riesz 1926; Thorin 1939; Folland 1999, Section 6.5,
Theorem 6.27) for arbitrary measure spaces `(X, μ)` and `(Y, ν)` and exponents
`1 ≤ p₀, p₁, q₀, q₁ ≤ ∞`, using Hadamard's three-lines theorem
(`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'`), pointwise rational-grid boundary
extension for `q = ∞`, finite-measure-support simple-function duality via `SimpleFunc.approxOn`
and dominated convergence for `q < ∞`, and `LinearMap.extendOfNorm` on `Lp.simpleFunc.coeToLp`
for the unique bounded linear extension when `p ≠ ∞`.
-/

set_option autoImplicit false

open MeasureTheory Complex Complex.HadamardThreeLines
open scoped ENNReal NNReal

namespace TruthMines.Analysis.OperatorInterpolation.Proof

attribute [local instance] Lp.simpleFunc.module Lp.simpleFunc.normedSpace Lp.simpleFunc.isBoundedSMul

universe u v

/-! ### Exponent arithmetic and Hölder conjugates -/

private lemma interp_ge_one {r₀ r₁ r : ℝ≥0∞} {θ : ℝ}
    (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹) :
    1 ≤ r ∧ r ≠ 0 ∧ r.toReal⁻¹ = (1 - θ) * r₀.toReal⁻¹ + θ * r₁.toReal⁻¹ ∧
      (r = ∞ ↔ r₀ = ∞ ∧ r₁ = ∞) := by
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hr₀_inv_le : r₀⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hr₀
  have hr₁_inv_le : r₁⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hr₁
  have hr_inv_le : r⁻¹ ≤ 1 := by
    rw [hr]
    calc ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹
        ≤ ENNReal.ofReal (1 - θ) * 1 + ENNReal.ofReal θ * 1 := by gcongr
      _ = ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ := by simp
      _ = 1 := by
          rw [← ENNReal.ofReal_add (le_of_lt h1θ_pos) (le_of_lt hθ₀), sub_add_cancel,
            ENNReal.ofReal_one]
  have hr_ge : 1 ≤ r := ENNReal.inv_le_one.mp hr_inv_le
  have hr_ne0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr_ge)
  have hr₀_inv_ne_top : r₀⁻¹ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hr₀_inv_le
  have hr₁_inv_ne_top : r₁⁻¹ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hr₁_inv_le
  have htoReal : r.toReal⁻¹ = (1 - θ) * r₀.toReal⁻¹ + θ * r₁.toReal⁻¹ := by
    have h := congrArg ENNReal.toReal hr
    rw [ENNReal.toReal_inv,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr₀_inv_ne_top)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr₁_inv_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (le_of_lt h1θ_pos), ENNReal.toReal_ofReal (le_of_lt hθ₀),
      ENNReal.toReal_inv, ENNReal.toReal_inv] at h
    exact h
  have htop_iff : r = ∞ ↔ r₀ = ∞ ∧ r₁ = ∞ := by
    rw [← ENNReal.inv_eq_zero, hr, add_eq_zero, mul_eq_zero, mul_eq_zero]
    have h1 : ENNReal.ofReal (1 - θ) ≠ 0 := (ENNReal.ofReal_pos.mpr h1θ_pos).ne'
    have h2 : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ₀).ne'
    simp only [h1, h2, false_or, ENNReal.inv_eq_zero]
  exact ⟨hr_ge, hr_ne0, htoReal, htop_iff⟩

private noncomputable def conjExp (q : ℝ≥0∞) : ℝ≥0∞ := (1 - q⁻¹)⁻¹

private lemma conjExp_one : conjExp 1 = ∞ := by
  simp [conjExp]

private lemma conjExp_top : conjExp ∞ = 1 := by
  simp [conjExp]

private lemma conjExp_ge_one (q : ℝ≥0∞) : 1 ≤ conjExp q := by
  simp only [conjExp]
  exact ENNReal.inv_le_one.mp (by rw [inv_inv]; exact tsub_le_self)

private lemma conjExp_toReal_inv {q : ℝ≥0∞} (hq : 1 ≤ q) :
    (conjExp q).toReal⁻¹ = 1 - q.toReal⁻¹ := by
  by_cases hq1 : q = 1
  · subst hq1; simp [conjExp]
  · by_cases hq_top : q = ∞
    · subst hq_top; simp [conjExp]
    · have hq_inv_le : q⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq
      have hq_inv_ne_top : q⁻¹ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hq_inv_le
      have h := congrArg ENNReal.toReal (inv_inv (1 - q⁻¹))
      change (conjExp q)⁻¹.toReal = (1 - q⁻¹).toReal at h
      rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hq_inv_le ENNReal.one_ne_top,
        ENNReal.toReal_one, ENNReal.toReal_inv] at h
      exact h

private lemma conjExp_holderConjugate {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    conjExp q ≠ 0 ∧ conjExp q ≠ ∞ ∧ q.toReal.HolderConjugate (conjExp q).toReal := by
  have hq : 1 ≤ q := le_of_lt hq1
  have hq0 : q ≠ 0 := ne_of_gt (lt_trans zero_lt_one hq1)
  have hq_gt1 : 1 < q.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq1
  have hq_inv_lt : q⁻¹ < 1 := ENNReal.inv_lt_one.mpr hq1
  have hsub_pos : 0 < 1 - q⁻¹ := tsub_pos_of_lt hq_inv_lt
  have hsub_ne0 : 1 - q⁻¹ ≠ 0 := hsub_pos.ne'
  have hsub_ne_top : 1 - q⁻¹ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hconj0 : conjExp q ≠ 0 := ENNReal.inv_ne_zero.mpr hsub_ne_top
  have hconj_top : conjExp q ≠ ∞ := ENNReal.inv_ne_top.mpr hsub_ne0
  have hconj_pos : 0 < (conjExp q).toReal := ENNReal.toReal_pos hconj0 hconj_top
  have hinv_sum : q.toReal⁻¹ + (conjExp q).toReal⁻¹ = 1 := by
    rw [conjExp_toReal_inv hq]; ring
  have hconj_gt1 : 1 < (conjExp q).toReal := by
    have hinv_lt1 : (conjExp q).toReal⁻¹ < 1 := by
      rw [conjExp_toReal_inv hq]
      linarith [inv_pos.mpr (lt_trans zero_lt_one hq_gt1)]
    exact (inv_lt_one_iff₀.mp hinv_lt1).resolve_left (not_le.mpr hconj_pos)
  exact ⟨hconj0, hconj_top, Real.holderConjugate_iff.mpr ⟨hq_gt1, hinv_sum⟩⟩

/-! ### Hölder inequality in `eLpNorm` without `SigmaFinite` -/

private lemma lintegral_mul_enorm_le {Y : Type v} [MeasurableSpace Y] {ν : Measure Y}
    {q : ℝ≥0∞} (hq : 1 ≤ q) {u v : Y → ℂ}
    (hu : AEStronglyMeasurable u ν) (hv : AEStronglyMeasurable v ν) :
    ∫⁻ y, ‖u y * v y‖ₑ ∂ν ≤ eLpNorm u q ν * eLpNorm v (conjExp q) ν := by
  have hmul : (fun y => ‖u y * v y‖ₑ) = (fun y => ‖u y‖ₑ * ‖v y‖ₑ) := by
    funext y; exact enorm_mul _ _
  rw [hmul]
  by_cases hq1 : q = 1
  · subst hq1
    rw [conjExp_one, eLpNorm_one_eq_lintegral_enorm hu, eLpNorm_exponent_top hv]
    calc ∫⁻ y, ‖u y‖ₑ * ‖v y‖ₑ ∂ν
        ≤ ∫⁻ y, ‖u y‖ₑ * eLpNormEssSup v ν ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_le_eLpNormEssSup (f := v) (μ := ν)] with y hy
          gcongr
      _ = (∫⁻ y, ‖u y‖ₑ ∂ν) * eLpNormEssSup v ν := by
          rw [lintegral_mul_const'' _ hu.enorm]
  · by_cases hq_top : q = ∞
    · subst hq_top
      rw [conjExp_top, eLpNorm_exponent_top hu, eLpNorm_one_eq_lintegral_enorm hv]
      calc ∫⁻ y, ‖u y‖ₑ * ‖v y‖ₑ ∂ν
          ≤ ∫⁻ y, eLpNormEssSup u ν * ‖v y‖ₑ ∂ν := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := ν)] with y hy
            gcongr
        _ = eLpNormEssSup u ν * ∫⁻ y, ‖v y‖ₑ ∂ν := by
            rw [lintegral_const_mul'' _ hv.enorm]
    · have hq_gt1 : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
      have hq0 : q ≠ 0 := ne_of_gt (lt_trans zero_lt_one hq_gt1)
      obtain ⟨hq'0, hq'_top, hconj⟩ := conjExp_holderConjugate hq_gt1 hq_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_top hu,
        eLpNorm_eq_lintegral_rpow_enorm_toReal hq'0 hq'_top hv]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj hu.enorm hv.enorm

private lemma integrable_mul_of_memLp {Y : Type v} [MeasurableSpace Y] {ν : Measure Y}
    {q : ℝ≥0∞} (hq : 1 ≤ q) {u v : Y → ℂ}
    (hu : MemLp u q ν) (hv : MemLp v (conjExp q) ν) :
    Integrable (fun y => u y * v y) ν := by
  refine ⟨hu.aestronglyMeasurable.mul hv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  exact lt_of_le_of_lt
    (lintegral_mul_enorm_le hq hu.aestronglyMeasurable hv.aestronglyMeasurable)
    (ENNReal.mul_lt_top hu.eLpNorm_lt_top hv.eLpNorm_lt_top)

private lemma norm_integral_mul_le {Y : Type v} [MeasurableSpace Y] {ν : Measure Y}
    {q : ℝ≥0∞} (hq : 1 ≤ q) {u v : Y → ℂ}
    (hu : MemLp u q ν) (hv : MemLp v (conjExp q) ν) :
    ‖∫ y, u y * v y ∂ν‖ ≤ (eLpNorm u q ν * eLpNorm v (conjExp q) ν).toReal := by
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have hconv : ∫⁻ y, ENNReal.ofReal ‖u y * v y‖ ∂ν = ∫⁻ y, ‖u y * v y‖ₑ ∂ν := by
    refine lintegral_congr fun y => ofReal_norm _
  rw [hconv]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_lt_top.ne hv.eLpNorm_lt_top.ne)
    (lintegral_mul_enorm_le hq hu.aestronglyMeasurable hv.aestronglyMeasurable)

/-! ### Finite-measure-support simple functions and complex deformations -/

private noncomputable def sfIndicator {α : Type*} [MeasurableSpace α] (s : Set α) (hs : MeasurableSet s) :
    SimpleFunc α ℂ :=
  SimpleFunc.piecewise s hs (SimpleFunc.const α (1 : ℂ)) 0

private lemma sfIndicator_apply {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) (x : α) :
    sfIndicator s hs x = s.indicator (fun _ => (1 : ℂ)) x := by
  by_cases hx : x ∈ s
  · simp [sfIndicator, hx]
  · simp [sfIndicator, hx]

private lemma sfIndicator_support {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) :
    Function.support (sfIndicator s hs) = s := by
  ext x
  simp [Function.mem_support, sfIndicator_apply]

private lemma memLp_of_finSupport {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : ℝ≥0∞} (hr : 1 ≤ r) {f : SimpleFunc α ℂ} (hf : μ (Function.support f) < ∞) :
    MemLp f r μ := by
  have hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
    by_cases hne : f.range.Nonempty
    · refine ⟨f.range.sup' hne (fun c => ‖c‖), ?_, fun x => ?_⟩
      · obtain ⟨c, hc⟩ := hne
        exact le_trans (norm_nonneg c) (Finset.le_sup' (fun c => ‖c‖) hc)
      · exact Finset.le_sup' (fun c => ‖c‖) (SimpleFunc.mem_range_self f x)
    · exact ⟨0, le_refl 0, fun x => absurd ⟨f x, SimpleFunc.mem_range_self f x⟩ hne⟩
  obtain ⟨C, hC_nn, hC⟩ := hbdd
  rw [memLp_iff]
  by_cases hr_top : r = ∞
  · subst hr_top
    rw [eLpNorm_exponent_top f.aestronglyMeasurable]
    exact lt_of_le_of_lt
      (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hC))
      ENNReal.ofReal_lt_top
  · have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr)
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top f.aestronglyMeasurable]
    have hlt : ∫⁻ x, ‖f x‖ₑ ^ r.toReal ∂μ < ∞ := by
      have hle : ∫⁻ x, ‖f x‖ₑ ^ r.toReal ∂μ ≤
          ENNReal.ofReal C ^ r.toReal * μ (Function.support f) := by
        calc ∫⁻ x, ‖f x‖ₑ ^ r.toReal ∂μ
            ≤ ∫⁻ x, (Function.support f).indicator (fun _ => ENNReal.ofReal C ^ r.toReal) x ∂μ := by
              refine lintegral_mono fun x => ?_
              by_cases hx : x ∈ Function.support f
              · rw [Set.indicator_of_mem hx, ← ofReal_norm]
                exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hC x)) (le_of_lt hr_pos)
              · have hfx : f x = 0 := Function.notMem_support.mp hx
                rw [Set.indicator_of_notMem hx, hfx, enorm_zero, ENNReal.zero_rpow_of_pos hr_pos]
          _ = ENNReal.ofReal C ^ r.toReal * μ (Function.support f) := by
              have hsupp_meas : MeasurableSet (Function.support f) := by
                rw [SimpleFunc.support_eq]
                exact Finset.measurableSet_biUnion _ fun c _ => f.measurableSet_fiber c
              rw [lintegral_indicator_const hsupp_meas]
      exact lt_of_le_of_lt hle
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (le_of_lt hr_pos) ENNReal.ofReal_ne_top) hf)
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

private lemma sf_coe_sum {α : Type*} [MeasurableSpace α] {ι : Type*} (s : Finset ι)
    (g : ι → SimpleFunc α ℂ) (x : α) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SimpleFunc.coe_add, Pi.add_apply, ih]

private lemma sf_support_sum_subset {α : Type*} [MeasurableSpace α] {ι : Type*} (s : Finset ι)
    (g : ι → SimpleFunc α ℂ) :
    Function.support ⇑(∑ i ∈ s, g i) ⊆ ⋃ i ∈ s, Function.support (g i) := by
  intro x hx
  rw [Function.mem_support, sf_coe_sum] at hx
  by_contra hnot
  apply hx
  refine Finset.sum_eq_zero fun i hi => ?_
  by_contra hne
  exact hnot (Set.mem_biUnion hi hne)

private lemma T_zero_ae {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (T : SimpleFunc X ℂ → Y → ℂ)
    (hT_smul : ∀ (c : ℂ) (f : SimpleFunc X ℂ), μ (Function.support f) < ∞ →
      T (c • f) =ᵐ[ν] c • T f) :
    T 0 =ᵐ[ν] 0 := by
  have h0supp : μ (Function.support (0 : SimpleFunc X ℂ)) < ∞ := by simp
  have h := hT_smul 0 0 h0supp
  simpa using h

private lemma T_sum_smul_ae {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (T : SimpleFunc X ℂ → Y → ℂ)
    (hT_add : ∀ f g : SimpleFunc X ℂ, μ (Function.support f) < ∞ → μ (Function.support g) < ∞ →
      T (f + g) =ᵐ[ν] T f + T g)
    (hT_smul : ∀ (c : ℂ) (f : SimpleFunc X ℂ), μ (Function.support f) < ∞ →
      T (c • f) =ᵐ[ν] c • T f)
    {ι : Type*} (S : Finset ι) (a : ι → ℂ) (e : ι → SimpleFunc X ℂ)
    (he : ∀ i ∈ S, μ (Function.support (e i)) < ∞) :
    T (∑ i ∈ S, a i • e i) =ᵐ[ν] fun y => ∑ i ∈ S, a i * T (e i) y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact T_zero_ae T hT_smul
  | insert i s hi ih =>
    have hei : μ (Function.support (e i)) < ∞ := he i (Finset.mem_insert_self i s)
    have hes : ∀ j ∈ s, μ (Function.support (e j)) < ∞ :=
      fun j hj => he j (Finset.mem_insert_of_mem hj)
    have hsupp_ai : μ (Function.support (a i • e i)) < ∞ := by
      refine lt_of_le_of_lt (measure_mono ?_) hei
      intro x hx
      rw [Function.mem_support, SimpleFunc.coe_smul, Pi.smul_apply, smul_eq_mul] at hx
      exact right_ne_zero_of_mul hx
    have hsupp_s : μ (Function.support ⇑(∑ j ∈ s, a j • e j)) < ∞ := by
      refine lt_of_le_of_lt (measure_mono (sf_support_sum_subset s _)) ?_
      refine lt_of_le_of_lt (measure_biUnion_finset_le _ _) ?_
      refine ENNReal.sum_lt_top.mpr fun j hj => ?_
      refine lt_of_le_of_lt (measure_mono ?_) (hes j hj)
      intro x hx
      rw [Function.mem_support, SimpleFunc.coe_smul, Pi.smul_apply, smul_eq_mul] at hx
      exact right_ne_zero_of_mul hx
    rw [Finset.sum_insert hi]
    filter_upwards [hT_add (a i • e i) (∑ j ∈ s, a j • e j) hsupp_ai hsupp_s,
      hT_smul (a i) (e i) hei, ih hes] with y hadd hsmul hsum
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul
    rw [hadd, hsmul, hsum, Finset.sum_insert hi]

private noncomputable def deformCoeff (r : ℝ≥0∞) (γ : ℂ → ℂ) (c z : ℂ) : ℂ :=
  if r = ∞ then c
  else ((‖c‖ : ℂ) ^ ((r.toReal : ℂ) * γ z)) * (c / (‖c‖ : ℂ))

private noncomputable def deformSF {α : Type*} [MeasurableSpace α]
    (f : SimpleFunc α ℂ) (r : ℝ≥0∞) (γ : ℂ → ℂ) (z : ℂ) : SimpleFunc α ℂ :=
  ∑ c ∈ f.range.erase 0, deformCoeff r γ c z • sfIndicator (f ⁻¹' {c}) (f.measurableSet_fiber c)

private lemma deformSF_apply {α : Type*} [MeasurableSpace α]
    (f : SimpleFunc α ℂ) (r : ℝ≥0∞) (γ : ℂ → ℂ) (z : ℂ) (x : α) :
    deformSF f r γ z x = if f x = 0 then 0 else deformCoeff r γ (f x) z := by
  simp only [deformSF, sf_coe_sum]
  by_cases hfx : f x = 0
  · simp only [hfx, ite_true]
    refine Finset.sum_eq_zero fun c hc => ?_
    have hc0 : c ≠ 0 := Finset.ne_of_mem_erase hc
    simp [sfIndicator_apply, hfx, Ne.symm hc0]
  · simp only [hfx, ite_false]
    have hmem : f x ∈ f.range.erase 0 := Finset.mem_erase.mpr ⟨hfx, SimpleFunc.mem_range_self f x⟩
    rw [Finset.sum_eq_single (f x)]
    · simp [sfIndicator_apply]
    · intro c _ hne
      simp [sfIndicator_apply, Ne.symm hne]
    · intro hnot
      exact absurd hmem hnot

private lemma deformSF_support_subset {α : Type*} [MeasurableSpace α]
    (f : SimpleFunc α ℂ) (r : ℝ≥0∞) (γ : ℂ → ℂ) (z : ℂ) :
    Function.support (deformSF f r γ z) ⊆ Function.support f := by
  intro x hx
  rw [Function.mem_support, deformSF_apply] at hx
  rw [Function.mem_support]
  intro hfx
  rw [hfx] at hx
  simp at hx

private lemma deformSF_at_inv {α : Type*} [MeasurableSpace α]
    {f : SimpleFunc α ℂ} {r : ℝ≥0∞} (hr0 : r ≠ 0) {γ : ℂ → ℂ} {z : ℂ}
    (hγ : r ≠ ∞ → γ z = (r.toReal⁻¹ : ℂ)) :
    deformSF f r γ z = f := by
  ext x
  rw [deformSF_apply]
  by_cases hfx : f x = 0
  · simp [hfx]
  · simp only [hfx, ite_false, deformCoeff]
    by_cases hr_top : r = ∞
    · simp [hr_top]
    · simp only [hr_top, ite_false, hγ hr_top]
      rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hr0 hr_top).ne'),
        Complex.cpow_one,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hfx).ne')]

private lemma norm_deformCoeff {r : ℝ≥0∞} (hr_top : r ≠ ∞) {γ : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (z : ℂ) :
    ‖deformCoeff r γ c z‖ = ‖c‖ ^ (r.toReal * (γ z).re) := by
  simp only [deformCoeff, hr_top, ite_false, norm_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c),
    div_self (norm_pos_iff.mpr hc).ne', mul_one,
    Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hc)]
  congr 1
  simp [Complex.mul_re]

private lemma deformCoeff_differentiable {r : ℝ≥0∞} {γ : ℂ → ℂ} (hγ : Differentiable ℂ γ)
    {c : ℂ} (hc : c ≠ 0) :
    Differentiable ℂ (deformCoeff r γ c) := by
  by_cases hr_top : r = ∞
  · have hEq : deformCoeff r γ c = fun _ => c := by funext z; simp [deformCoeff, hr_top]
    rw [hEq]
    exact differentiable_const c
  · change Differentiable ℂ (fun z => deformCoeff r γ c z)
    simp only [deformCoeff, hr_top, ite_false]
    intro z
    have hpow : DifferentiableAt ℂ (fun w => ((‖c‖ : ℂ) ^ ((r.toReal : ℂ) * γ w))) z := by
      have hne : ((‖c‖ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hc).ne'
      have hfun : (fun w => ((‖c‖ : ℂ) ^ ((r.toReal : ℂ) * γ w))) =
          (fun w => Complex.exp (Complex.log (‖c‖ : ℂ) * ((r.toReal : ℂ) * γ w))) := by
        funext w
        exact Complex.cpow_def_of_ne_zero hne _
      rw [hfun]
      exact Complex.differentiable_exp.differentiableAt.comp z
        ((differentiableAt_const _).mul ((differentiableAt_const _).mul (hγ z)))
    exact hpow.mul (differentiableAt_const _)

private lemma deformCoeff_bdd_strip {r : ℝ≥0∞} {γ : ℂ → ℂ}
    (hγ : ∀ z ∈ verticalClosedStrip 0 1, 0 ≤ (γ z).re ∧ (γ z).re ≤ 1)
    {c : ℂ} (hc : c ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ verticalClosedStrip 0 1, ‖deformCoeff r γ c z‖ ≤ B := by
  by_cases hr_top : r = ∞
  · refine ⟨‖c‖, norm_nonneg c, fun z _ => ?_⟩
    simp [deformCoeff, hr_top]
  · refine ⟨max 1 (‖c‖ ^ r.toReal), le_trans zero_le_one (le_max_left _ _), fun z hz => ?_⟩
    rw [norm_deformCoeff hr_top hc z]
    have hre := hγ z hz
    have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hr_nn : 0 ≤ r.toReal := ENNReal.toReal_nonneg
    by_cases hc1 : 1 ≤ ‖c‖
    · refine le_trans ?_ (le_max_right 1 _)
      exact Real.rpow_le_rpow_of_exponent_le hc1 (by nlinarith)
    · refine le_trans ?_ (le_max_left 1 _)
      rw [← Real.rpow_zero ‖c‖]
      exact Real.rpow_le_rpow_of_exponent_ge hpos (le_of_lt (not_le.mp hc1)) (by nlinarith)

private lemma eLpNorm_deformSF_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : SimpleFunc α ℂ} {r s : ℝ≥0∞} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hf1 : eLpNorm f r μ = 1) (hrs : r = ∞ → s = ∞)
    {γ : ℂ → ℂ} {z : ℂ} (hγ : r ≠ ∞ → (γ z).re = s.toReal⁻¹) :
    eLpNorm (deformSF f r γ z) s μ ≤ 1 := by
  by_cases hr_top : r = ∞
  · have hs_top : s = ∞ := hrs hr_top
    subst hr_top hs_top
    have hdef : deformSF f ∞ γ z = f := by
      ext x; rw [deformSF_apply]; by_cases h : f x = 0 <;> simp [h, deformCoeff]
    rw [hdef, hf1]
  · have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr)
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
    by_cases hs_top : s = ∞
    · subst hs_top
      rw [eLpNorm_exponent_top (deformSF f r γ z).aestronglyMeasurable]
      have hbound : ∀ x, ‖deformSF f r γ z x‖ ≤ 1 := by
        intro x
        rw [deformSF_apply]
        by_cases hfx : f x = 0
        · simp [hfx]
        · simp only [hfx, ite_false]
          rw [norm_deformCoeff hr_top hfx z, hγ hr_top]
          simp
      exact (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hbound)).trans_eq
        ENNReal.ofReal_one
    · have hs0 : s ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hs)
      have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hs0 hs_top
        (deformSF f r γ z).aestronglyMeasurable]
      have hint_eq : ∫⁻ x, ‖deformSF f r γ z x‖ₑ ^ s.toReal ∂μ =
          ∫⁻ x, ‖f x‖ₑ ^ r.toReal ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [deformSF_apply]
        by_cases hfx : f x = 0
        · simp [hfx, ENNReal.zero_rpow_of_pos hs_pos, ENNReal.zero_rpow_of_pos hr_pos]
        · simp only [hfx, ite_false, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hs_pos),
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hr_pos)]
          congr 1
          rw [norm_deformCoeff hr_top hfx z, hγ hr_top,
            ← Real.rpow_mul (norm_nonneg _), mul_assoc,
            inv_mul_cancel₀ (ne_of_gt hs_pos), mul_one]
      rw [hint_eq]
      have hf_int : ∫⁻ x, ‖f x‖ₑ ^ r.toReal ∂μ = 1 := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top f.aestronglyMeasurable] at hf1
        have h := congrArg (fun a : ℝ≥0∞ => a ^ r.toReal) hf1
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hr_pos), ENNReal.rpow_one,
          ENNReal.one_rpow] at h
        exact h
      rw [hf_int, ENNReal.one_rpow]

/-! ### Case `q = ∞`: pointwise Hadamard on a countable rational boundary grid -/

private lemma riesz_thorin_q_top {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {p₀ p₁ p : ℝ≥0∞} {θ : ℝ} {M₀ M₁ : ℝ≥0}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (T : SimpleFunc X ℂ → Y → ℂ)
    (hT_meas : ∀ f : SimpleFunc X ℂ, μ (Function.support f) < ∞ → AEStronglyMeasurable (T f) ν)
    (hT_add : ∀ f g : SimpleFunc X ℂ, μ (Function.support f) < ∞ → μ (Function.support g) < ∞ →
      T (f + g) =ᵐ[ν] T f + T g)
    (hT_smul : ∀ (c : ℂ) (f : SimpleFunc X ℂ), μ (Function.support f) < ∞ →
      T (c • f) =ᵐ[ν] c • T f)
    (hT₀ : ∀ f : SimpleFunc X ℂ, μ (Function.support f) < ∞ →
      eLpNorm (T f) ∞ ν ≤ M₀ * eLpNorm f p₀ μ)
    (hT₁ : ∀ f : SimpleFunc X ℂ, μ (Function.support f) < ∞ →
      eLpNorm (T f) ∞ ν ≤ M₁ * eLpNorm f p₁ μ)
    (f : SimpleFunc X ℂ) (hf_supp : μ (Function.support f) < ∞) :
    eLpNorm (T f) ∞ ν ≤ ENNReal.ofReal ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) * eLpNorm f p μ := by
  obtain ⟨hp_ge1, hp0, hp_toReal, hp_top_iff⟩ := interp_ge_one hp₀ hp₁ hθ₀ hθ₁ hp
  have h1θ_nn : 0 ≤ 1 - θ := by linarith
  by_cases hf0 : eLpNorm f p μ = 0
  · have hfae0 : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp0).mp hf0
    have hfp₀0 : eLpNorm f p₀ μ = 0 :=
      (eLpNorm_eq_zero_iff (ne_of_gt (lt_of_lt_of_le zero_lt_one hp₀))).mpr hfae0
    have hle := hT₀ f hf_supp
    rw [hfp₀0, mul_zero] at hle
    exact hle.trans zero_le
  have hf_lt_top : eLpNorm f p μ < ∞ := (memLp_of_finSupport hp_ge1 hf_supp).eLpNorm_lt_top
  have hnorm_pos : 0 < (eLpNorm f p μ).toReal := ENNReal.toReal_pos hf0 hf_lt_top.ne
  -- Normalize to unit L^p norm
  let s : ℝ := (eLpNorm f p μ).toReal
  let f₁ : SimpleFunc X ℂ := ((s⁻¹ : ℝ) : ℂ) • f
  have hf₁_supp : μ (Function.support f₁) < ∞ := by
    refine lt_of_le_of_lt (measure_mono ?_) hf_supp
    intro x hx
    rw [Function.mem_support, SimpleFunc.coe_smul, Pi.smul_apply, smul_eq_mul] at hx
    exact right_ne_zero_of_mul hx
  have hf₁_norm : eLpNorm f₁ p μ = 1 := by
    change eLpNorm (((s⁻¹ : ℝ) : ℂ) • (f : X → ℂ)) p μ = 1
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      ← ENNReal.ofReal_toReal hf_lt_top.ne, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (ne_of_gt hnorm_pos), ENNReal.ofReal_one]
  suffices hunit : eLpNorm (T f₁) ∞ ν ≤ ENNReal.ofReal ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) by
    have hscale : T f =ᵐ[ν] ((s : ℂ)) • T f₁ := by
      have hf_eq : f = ((s : ℂ)) • f₁ := by
        ext x
        simp only [f₁, SimpleFunc.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
          ← Complex.ofReal_mul]
        rw [mul_inv_cancel₀ (ne_of_gt hnorm_pos), Complex.ofReal_one, one_mul]
      conv_lhs => rw [hf_eq]
      exact hT_smul (s : ℂ) f₁ hf₁_supp
    rw [eLpNorm_congr_ae hscale, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (le_of_lt hnorm_pos), ENNReal.ofReal_toReal hf_lt_top.ne,
      mul_comm]
    gcongr
  by_cases hp_top : p = ∞
  · obtain ⟨hp₀_top, hp₁_top⟩ := hp_top_iff.mp hp_top
    subst hp_top hp₀_top hp₁_top
    have h0 := hT₀ f₁ hf₁_supp
    have h1 := hT₁ f₁ hf₁_supp
    rw [hf₁_norm, mul_one] at h0 h1
    rw [← ENNReal.ofReal_coe_nnreal] at h0 h1
    have hmin : eLpNorm (T f₁) ∞ ν ≤ ENNReal.ofReal (min (M₀ : ℝ) (M₁ : ℝ)) := by
      by_cases hle : (M₀ : ℝ) ≤ M₁
      · rwa [min_eq_left hle]
      · rwa [min_eq_right (le_of_not_ge hle)]
    refine hmin.trans (ENNReal.ofReal_le_ofReal ?_)
    have hmin_nn : 0 ≤ min (M₀ : ℝ) (M₁ : ℝ) := le_min (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    calc min (M₀ : ℝ) (M₁ : ℝ)
        = (min (M₀ : ℝ) (M₁ : ℝ)) ^ ((1 - θ) + θ) := by rw [sub_add_cancel, Real.rpow_one]
      _ = (min (M₀ : ℝ) (M₁ : ℝ)) ^ (1 - θ) * (min (M₀ : ℝ) (M₁ : ℝ)) ^ θ := by
          by_cases hm0 : min (M₀ : ℝ) (M₁ : ℝ) = 0
          · simp [hm0, Real.zero_rpow (by linarith : 1 - θ ≠ 0),
              Real.zero_rpow (ne_of_gt hθ₀)]
          · exact Real.rpow_add (lt_of_le_of_ne hmin_nn (Ne.symm hm0)) _ _
      _ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ := by
          exact mul_le_mul (Real.rpow_le_rpow hmin_nn (min_le_left _ _) h1θ_nn)
            (Real.rpow_le_rpow hmin_nn (min_le_right _ _) (le_of_lt hθ₀))
            (Real.rpow_nonneg hmin_nn _) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  · -- p < ∞: Hadamard on verticalClosedStrip 0 1 via countable ℚ boundary grid
    let α : ℂ → ℂ := fun z => (1 - z) * (p₀.toReal⁻¹ : ℂ) + z * (p₁.toReal⁻¹ : ℂ)
    have hα_diff : Differentiable ℂ α :=
      ((differentiable_const 1).sub differentiable_id).mul_const _ |>.add
        (differentiable_id.mul_const _)
    have hα_re : ∀ z : ℂ, (α z).re = (1 - z.re) * p₀.toReal⁻¹ + z.re * p₁.toReal⁻¹ := by
      intro z; simp [α]
    have hα_strip : ∀ z ∈ verticalClosedStrip 0 1, 0 ≤ (α z).re ∧ (α z).re ≤ 1 := by
      intro z hz
      rw [hα_re]
      have h0 : 0 ≤ z.re := hz.1
      have h1 : z.re ≤ 1 := hz.2
      have hp₀_inv_le : p₀.toReal⁻¹ ≤ 1 := by
        by_cases htop : p₀ = ∞
        · simp [htop]
        · have : (1 : ℝ) ≤ p₀.toReal := by
            rw [← ENNReal.toReal_one]
            exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hp₀
          exact inv_le_one_of_one_le₀ this
      have hp₁_inv_le : p₁.toReal⁻¹ ≤ 1 := by
        by_cases htop : p₁ = ∞
        · simp [htop]
        · have : (1 : ℝ) ≤ p₁.toReal := by
            rw [← ENNReal.toReal_one]
            exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hp₁
          exact inv_le_one_of_one_le₀ this
      have hp₀_inv_nn : 0 ≤ p₀.toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
      have hp₁_inv_nn : 0 ≤ p₁.toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
      constructor <;> nlinarith
    let S := f₁.range.erase 0
    have hA_supp : ∀ c ∈ S, μ (Function.support (sfIndicator (f₁ ⁻¹' {c}) (f₁.measurableSet_fiber c))) < ∞ := by
      intro c hc
      rw [sfIndicator_support]
      refine lt_of_le_of_lt (measure_mono ?_) hf₁_supp
      intro x hx
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
      rw [Function.mem_support, hx]
      exact Finset.ne_of_mem_erase hc
    let Φ : ℂ → Y → ℂ := fun z y =>
      ∑ c ∈ S, deformCoeff p α c z * T (sfIndicator (f₁ ⁻¹' {c}) (f₁.measurableSet_fiber c)) y
    have hT_eq_Φ : ∀ z : ℂ, T (deformSF f₁ p α z) =ᵐ[ν] Φ z := fun z =>
      T_sum_smul_ae T hT_add hT_smul S (fun c => deformCoeff p α c z)
        (fun c => sfIndicator (f₁ ⁻¹' {c}) (f₁.measurableSet_fiber c)) hA_supp
    have hΦ_θ : T f₁ =ᵐ[ν] Φ (θ : ℂ) := by
      have hθ_eq : deformSF f₁ p α (θ : ℂ) = f₁ := by
        refine deformSF_at_inv hp0 fun _ => ?_
        simp only [α, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          ← Complex.ofReal_mul, ← Complex.ofReal_add]
        exact congrArg Complex.ofReal hp_toReal.symm
      rw [← hθ_eq]
      exact hT_eq_Φ (θ : ℂ)
    have hΦ_left_q : ∀ q : ℚ, ∀ᵐ y ∂ν, ‖Φ ((q : ℂ) * I) y‖ ≤ (M₀ : ℝ) := by
      intro q
      let z : ℂ := (q : ℂ) * I
      have hz_re : z.re = 0 := by simp [z]
      have hf_z_supp : μ (Function.support (deformSF f₁ p α z)) < ∞ :=
        lt_of_le_of_lt (measure_mono (deformSF_support_subset _ _ _ _)) hf₁_supp
      have hf_z_norm : eLpNorm (deformSF f₁ p α z) p₀ μ ≤ 1 :=
        eLpNorm_deformSF_le_one hp_ge1 hp₀ hf₁_norm (fun h => absurd h hp_top)
          (fun _ => by rw [hα_re, hz_re]; ring)
      have hle : eLpNorm (Φ z) ∞ ν ≤ ENNReal.ofReal (M₀ : ℝ) := by
        rw [← eLpNorm_congr_ae (hT_eq_Φ z), ENNReal.ofReal_coe_nnreal]
        exact (hT₀ _ hf_z_supp).trans (by simpa using mul_le_mul_right hf_z_norm (M₀ : ℝ≥0∞))
      have hΦ_sm : AEStronglyMeasurable (Φ z) ν :=
        (hT_meas _ hf_z_supp).congr (hT_eq_Φ z)
      rw [eLpNorm_exponent_top hΦ_sm] at hle
      filter_upwards [ae_le_eLpNormEssSup (f := Φ z) (μ := ν)] with y hy
      have hy' := hy.trans hle
      rw [← ofReal_norm] at hy'
      exact (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg M₀)).mp hy'
    have hΦ_right_q : ∀ q : ℚ, ∀ᵐ y ∂ν, ‖Φ (1 + (q : ℂ) * I) y‖ ≤ (M₁ : ℝ) := by
      intro q
      let z : ℂ := 1 + (q : ℂ) * I
      have hz_re : z.re = 1 := by simp [z]
      have hf_z_supp : μ (Function.support (deformSF f₁ p α z)) < ∞ :=
        lt_of_le_of_lt (measure_mono (deformSF_support_subset _ _ _ _)) hf₁_supp
      have hf_z_norm : eLpNorm (deformSF f₁ p α z) p₁ μ ≤ 1 :=
        eLpNorm_deformSF_le_one hp_ge1 hp₁ hf₁_norm (fun h => absurd h hp_top)
          (fun _ => by rw [hα_re, hz_re]; ring)
      have hle : eLpNorm (Φ z) ∞ ν ≤ ENNReal.ofReal (M₁ : ℝ) := by
        rw [← eLpNorm_congr_ae (hT_eq_Φ z), ENNReal.ofReal_coe_nnreal]
        exact (hT₁ _ hf_z_supp).trans (by simpa using mul_le_mul_right hf_z_norm (M₁ : ℝ≥0∞))
      have hΦ_sm : AEStronglyMeasurable (Φ z) ν :=
        (hT_meas _ hf_z_supp).congr (hT_eq_Φ z)
      rw [eLpNorm_exponent_top hΦ_sm] at hle
      filter_upwards [ae_le_eLpNormEssSup (f := Φ z) (μ := ν)] with y hy
      have hy' := hy.trans hle
      rw [← ofReal_norm] at hy'
      exact (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg M₁)).mp hy'
    have hae_bound : ∀ᵐ y ∂ν, ‖T f₁ y‖ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ := by
      filter_upwards [hΦ_θ, ae_all_iff.mpr hΦ_left_q, ae_all_iff.mpr hΦ_right_q] with y hyθ hy0 hy1
      rw [hyθ]
      let g : ℂ → ℂ := fun z => Φ z y
      have hg_diff : Differentiable ℂ g := by
        refine Differentiable.fun_sum fun c hc => ?_
        exact (deformCoeff_differentiable hα_diff (Finset.ne_of_mem_erase hc)).mul
          (differentiable_const _)
      have hg_bdd : BddAbove ((norm ∘ g) '' verticalClosedStrip 0 1) := by
        have hcb : ∀ c ∈ S, ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ verticalClosedStrip 0 1,
            ‖deformCoeff p α c z‖ ≤ B :=
          fun c hc => deformCoeff_bdd_strip hα_strip (Finset.ne_of_mem_erase hc)
        choose B _ hB using hcb
        refine ⟨∑ c ∈ S.attach, B c.1 c.2 *
          ‖T (sfIndicator (f₁ ⁻¹' {c.1}) (f₁.measurableSet_fiber c.1)) y‖, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        simp only [Function.comp_apply, g, Φ]
        calc ‖∑ c ∈ S, deformCoeff p α c z *
              T (sfIndicator (f₁ ⁻¹' {c}) (f₁.measurableSet_fiber c)) y‖
            ≤ ∑ c ∈ S, ‖deformCoeff p α c z *
              T (sfIndicator (f₁ ⁻¹' {c}) (f₁.measurableSet_fiber c)) y‖ := norm_sum_le _ _
          _ = ∑ c ∈ S.attach, ‖deformCoeff p α c.1 z‖ *
              ‖T (sfIndicator (f₁ ⁻¹' {c.1}) (f₁.measurableSet_fiber c.1)) y‖ := by
                rw [← Finset.sum_attach S]
                refine Finset.sum_congr rfl fun c _ => norm_mul _ _
          _ ≤ ∑ c ∈ S.attach, B c.1 c.2 *
              ‖T (sfIndicator (f₁ ⁻¹' {c.1}) (f₁.measurableSet_fiber c.1)) y‖ := by
                refine Finset.sum_le_sum fun c _ =>
                  mul_le_mul_of_nonneg_right (hB c.1 c.2 z hz) (norm_nonneg _)
      have hleft : ∀ z ∈ re ⁻¹' {(0 : ℝ)}, ‖g z‖ ≤ (M₀ : ℝ) := by
        intro z hz
        have hz_eq : z = (z.im : ℂ) * I := by
          apply Complex.ext
          · simp [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
            exact hz
          · simp
        rw [hz_eq]
        have hcont : Continuous (fun t : ℝ => ‖g ((t : ℂ) * I)‖) :=
          hg_diff.continuous.norm.comp (Complex.continuous_ofReal.mul continuous_const)
        have hclosed : IsClosed {t : ℝ | ‖g ((t : ℂ) * I)‖ ≤ (M₀ : ℝ)} :=
          isClosed_le hcont continuous_const
        have hdense : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
        have hall : ∀ t : ℝ, ‖g ((t : ℂ) * I)‖ ≤ (M₀ : ℝ) := by
          intro t
          have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ {t : ℝ | ‖g ((t : ℂ) * I)‖ ≤ (M₀ : ℝ)} := by
            rintro _ ⟨q, rfl⟩
            simpa [g] using hy0 q
          have hcl := closure_minimal hsub hclosed
          rw [hdense.closure_eq] at hcl
          exact hcl (Set.mem_univ t)
        exact hall z.im
      have hright : ∀ z ∈ re ⁻¹' {(1 : ℝ)}, ‖g z‖ ≤ (M₁ : ℝ) := by
        intro z hz
        have hz_eq : z = 1 + (z.im : ℂ) * I := by
          apply Complex.ext
          · simp [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
            exact hz
          · simp
        rw [hz_eq]
        have hcont : Continuous (fun t : ℝ => ‖g (1 + (t : ℂ) * I)‖) :=
          hg_diff.continuous.norm.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        have hclosed : IsClosed {t : ℝ | ‖g (1 + (t : ℂ) * I)‖ ≤ (M₁ : ℝ)} :=
          isClosed_le hcont continuous_const
        have hdense : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
        have hall : ∀ t : ℝ, ‖g (1 + (t : ℂ) * I)‖ ≤ (M₁ : ℝ) := by
          intro t
          have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ {t : ℝ | ‖g (1 + (t : ℂ) * I)‖ ≤ (M₁ : ℝ)} := by
            rintro _ ⟨q, rfl⟩
            simpa [g] using hy1 q
          have hcl := closure_minimal hsub hclosed
          rw [hdense.closure_eq] at hcl
          exact hcl (Set.mem_univ t)
        exact hall z.im
      have hmem_strip : (θ : ℂ) ∈ verticalClosedStrip 0 1 := by
        simp [verticalClosedStrip, le_of_lt hθ₀, le_of_lt hθ₁]
      have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' g hmem_strip
        hg_diff.diffContOnCl hg_bdd hleft hright
      simpa using hhad
    rw [eLpNorm_exponent_top (hT_meas f₁ hf₁_supp)]
    exact eLpNormEssSup_le_of_ae_bound hae_bound

/-! ### Case `q < ∞`: bilinear Hadamard bound and `L^q` duality without `SigmaFinite` -/

private lemma riesz_thorin_bilinear_unit {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {p₀ p₁ q₀ q₁ p q : ℝ≥0∞} {θ : ℝ} {M₀ M₁ : ℝ≥0}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (T : SimpleFunc X ℂ → Y → ℂ)
    (hT_add : ∀ f g : SimpleFunc X ℂ, μ (Function.support f) < ∞ → μ (Function.support g) < ∞ →
      T (f + g) =ᵐ[ν] T f + T g)
    (hT_smul : ∀ (c : ℂ) (f : SimpleFunc X ℂ), μ (Function.support f) < ∞ →
      T (c • f) =ᵐ[ν] c • T f)
    (hT₀ : ∀ f : SimpleFunc X ℂ, μ (Function.support f) < ∞ →
      eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (hT₁ : ∀ f : SimpleFunc X ℂ, μ (Function.support f) < ∞ →
      eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ)
    (f : SimpleFunc X ℂ) (hf_supp : μ (Function.support f) < ∞) (hf1 : eLpNorm f p μ = 1)
    (g : SimpleFunc Y ℂ) (hg_supp : ν (Function.support g) < ∞) (hg1 : eLpNorm g (conjExp q) ν = 1) :
    ‖∫ y, T f y * g y ∂ν‖ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ := by
  obtain ⟨hp_ge1, hp0, hp_toReal, hp_top_iff⟩ := interp_ge_one hp₀ hp₁ hθ₀ hθ₁ hp
  obtain ⟨hq_ge1, _, hq_toReal, _⟩ := interp_ge_one hq₀ hq₁ hθ₀ hθ₁ hq
  have hq'_ge1 : 1 ≤ conjExp q := conjExp_ge_one q
  have hq'0 : conjExp q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hq'_ge1)
  have hq'₀_ge1 : 1 ≤ conjExp q₀ := conjExp_ge_one q₀
  have hq'₁_ge1 : 1 ≤ conjExp q₁ := conjExp_ge_one q₁
  have hq'_toReal : (conjExp q).toReal⁻¹ =
      (1 - θ) * (conjExp q₀).toReal⁻¹ + θ * (conjExp q₁).toReal⁻¹ := by
    rw [conjExp_toReal_inv hq_ge1, conjExp_toReal_inv hq₀, conjExp_toReal_inv hq₁, hq_toReal]
    ring
  have hq'_top_iff : conjExp q = ∞ → conjExp q₀ = ∞ ∧ conjExp q₁ = ∞ := by
    intro htop
    have hq_inv1 : q.toReal⁻¹ = 1 := by
      have h := conjExp_toReal_inv hq_ge1
      rw [htop] at h; simp at h; linarith
    have hq₀_inv_le : q₀.toReal⁻¹ ≤ 1 := by
      by_cases ht : q₀ = ∞
      · simp [ht]
      · exact inv_le_one_of_one_le₀ (by rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top ht).mpr hq₀)
    have hq₁_inv_le : q₁.toReal⁻¹ ≤ 1 := by
      by_cases ht : q₁ = ∞
      · simp [ht]
      · exact inv_le_one_of_one_le₀ (by rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top ht).mpr hq₁)
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ₁
    have hq₀_inv1 : q₀.toReal⁻¹ = 1 := by nlinarith
    have hq₁_inv1 : q₁.toReal⁻¹ = 1 := by nlinarith
    have hq₀_eq1 : q₀ = 1 := by
      by_cases ht : q₀ = ∞
      · rw [ht] at hq₀_inv1; simp at hq₀_inv1
      · have hto : q₀.toReal = 1 := by
          have := inv_eq_one.mp hq₀_inv1; exact this
        rw [← ENNReal.ofReal_toReal ht, hto, ENNReal.ofReal_one]
    have hq₁_eq1 : q₁ = 1 := by
      by_cases ht : q₁ = ∞
      · rw [ht] at hq₁_inv1; simp at hq₁_inv1
      · have hto : q₁.toReal = 1 := inv_eq_one.mp hq₁_inv1
        rw [← ENNReal.ofReal_toReal ht, hto, ENNReal.ofReal_one]
    exact ⟨by rw [hq₀_eq1, conjExp_one], by rw [hq₁_eq1, conjExp_one]⟩
  let α : ℂ → ℂ := fun z => (1 - z) * (p₀.toReal⁻¹ : ℂ) + z * (p₁.toReal⁻¹ : ℂ)
  let β : ℂ → ℂ := fun z => (1 - z) * ((conjExp q₀).toReal⁻¹ : ℂ) + z * ((conjExp q₁).toReal⁻¹ : ℂ)
  have hα_diff : Differentiable ℂ α :=
    ((differentiable_const 1).sub differentiable_id).mul_const _ |>.add
      (differentiable_id.mul_const _)
  have hβ_diff : Differentiable ℂ β :=
    ((differentiable_const 1).sub differentiable_id).mul_const _ |>.add
      (differentiable_id.mul_const _)
  have hα_re : ∀ z : ℂ, (α z).re = (1 - z.re) * p₀.toReal⁻¹ + z.re * p₁.toReal⁻¹ := by
    intro z; simp [α]
  have hβ_re : ∀ z : ℂ, (β z).re = (1 - z.re) * (conjExp q₀).toReal⁻¹ + z.re * (conjExp q₁).toReal⁻¹ := by
    intro z; simp [β]
  have inv_toReal_le_one : ∀ r : ℝ≥0∞, 1 ≤ r → 0 ≤ r.toReal⁻¹ ∧ r.toReal⁻¹ ≤ 1 := by
    intro r hr
    refine ⟨inv_nonneg.mpr ENNReal.toReal_nonneg, ?_⟩
    by_cases ht : r = ∞
    · simp [ht]
    · exact inv_le_one_of_one_le₀
        (by rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top ht).mpr hr)
  have hα_strip : ∀ z ∈ verticalClosedStrip 0 1, 0 ≤ (α z).re ∧ (α z).re ≤ 1 := by
    intro z hz; rw [hα_re]
    have h0 := inv_toReal_le_one p₀ hp₀; have h1 := inv_toReal_le_one p₁ hp₁
    constructor <;> nlinarith [hz.1, hz.2]
  have hβ_strip : ∀ z ∈ verticalClosedStrip 0 1, 0 ≤ (β z).re ∧ (β z).re ≤ 1 := by
    intro z hz; rw [hβ_re]
    have h0 := inv_toReal_le_one (conjExp q₀) hq'₀_ge1
    have h1 := inv_toReal_le_one (conjExp q₁) hq'₁_ge1
    constructor <;> nlinarith [hz.1, hz.2]
  let Sf := f.range.erase 0
  let Sg := g.range.erase 0
  have hA_supp : ∀ c ∈ Sf, μ (Function.support (sfIndicator (f ⁻¹' {c}) (f.measurableSet_fiber c))) < ∞ := by
    intro c hc; rw [sfIndicator_support]
    refine lt_of_le_of_lt (measure_mono ?_) hf_supp
    intro x hx; rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    rw [Function.mem_support, hx]; exact Finset.ne_of_mem_erase hc
  have hB_supp : ∀ d ∈ Sg, ν (Function.support (sfIndicator (g ⁻¹' {d}) (g.measurableSet_fiber d))) < ∞ := by
    intro d hd; rw [sfIndicator_support]
    refine lt_of_le_of_lt (measure_mono ?_) hg_supp
    intro y hy; rw [Set.mem_preimage, Set.mem_singleton_iff] at hy
    rw [Function.mem_support, hy]; exact Finset.ne_of_mem_erase hd
  have hint_cd : ∀ c ∈ Sf, ∀ d ∈ Sg,
      Integrable (fun y => T (sfIndicator (f ⁻¹' {c}) (f.measurableSet_fiber c)) y *
        sfIndicator (g ⁻¹' {d}) (g.measurableSet_fiber d) y) ν := by
    intro c hc d hd
    have hu_memLp : MemLp (T (sfIndicator (f ⁻¹' {c}) (f.measurableSet_fiber c))) q₀ ν := by
      rw [memLp_iff]
      exact lt_of_le_of_lt (hT₀ _ (hA_supp c hc))
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (memLp_of_finSupport hp₀ (hA_supp c hc)).eLpNorm_lt_top)
    have hv_memLp : MemLp (sfIndicator (g ⁻¹' {d}) (g.measurableSet_fiber d)) (conjExp q₀) ν :=
      memLp_of_finSupport hq'₀_ge1 (hB_supp d hd)
    exact integrable_mul_of_memLp hq₀ hu_memLp hv_memLp
  let F : ℂ → ℂ := fun z =>
    ∑ c ∈ Sf, ∑ d ∈ Sg,
      deformCoeff p α c z * deformCoeff (conjExp q) β d z *
        ∫ y, T (sfIndicator (f ⁻¹' {c}) (f.measurableSet_fiber c)) y *
          sfIndicator (g ⁻¹' {d}) (g.measurableSet_fiber d) y ∂ν
  have hF_eq : ∀ z : ℂ, F z = ∫ y, T (deformSF f p α z) y * deformSF g (conjExp q) β z y ∂ν := by
    intro z
    have hT_ae := T_sum_smul_ae T hT_add hT_smul Sf (fun c => deformCoeff p α c z)
      (fun c => sfIndicator (f ⁻¹' {c}) (f.measurableSet_fiber c)) hA_supp
    have hint_ae : (fun y => T (deformSF f p α z) y * deformSF g (conjExp q) β z y) =ᵐ[ν]
        fun y => ∑ c ∈ Sf, ∑ d ∈ Sg,
          (deformCoeff p α c z * deformCoeff (conjExp q) β d z) *
            (T (sfIndicator (f ⁻¹' {c}) (f.measurableSet_fiber c)) y *
              sfIndicator (g ⁻¹' {d}) (g.measurableSet_fiber d) y) := by
      filter_upwards [hT_ae] with y hy
      change T (∑ c ∈ Sf, deformCoeff p α c z • sfIndicator (f ⁻¹' {c}) (f.measurableSet_fiber c)) y *
        (deformSF g (conjExp q) β z y) = _
      rw [hy]
      simp only [deformSF, sf_coe_sum, SimpleFunc.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [integral_congr_ae hint_ae, integral_finsetSum]
    · refine Finset.sum_congr rfl fun c hc => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun d hd => ?_
        rw [integral_const_mul]
      · intro d hd
        exact (hint_cd c hc d hd).const_mul _
    · intro c hc
      exact integrable_finsetSum Sg fun d hd => (hint_cd c hc d hd).const_mul _
  have hF_diff : Differentiable ℂ F := by
    refine Differentiable.fun_sum fun c hc => Differentiable.fun_sum fun d hd => ?_
    exact ((deformCoeff_differentiable hα_diff (Finset.ne_of_mem_erase hc)).mul
      (deformCoeff_differentiable hβ_diff (Finset.ne_of_mem_erase hd))).mul
      (differentiable_const _)
  have hF_bdd : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1) := by
    have hcb : ∀ c ∈ Sf, ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ verticalClosedStrip 0 1,
        ‖deformCoeff p α c z‖ ≤ B :=
      fun c hc => deformCoeff_bdd_strip hα_strip (Finset.ne_of_mem_erase hc)
    have hdb : ∀ d ∈ Sg, ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ verticalClosedStrip 0 1,
        ‖deformCoeff (conjExp q) β d z‖ ≤ D :=
      fun d hd => deformCoeff_bdd_strip hβ_strip (Finset.ne_of_mem_erase hd)
    choose B hB_nn hB using hcb
    choose D hD_nn hD using hdb
    refine ⟨∑ c ∈ Sf.attach, ∑ d ∈ Sg.attach,
      B c.1 c.2 * D d.1 d.2 *
        ‖∫ y, T (sfIndicator (f ⁻¹' {c.1}) (f.measurableSet_fiber c.1)) y *
          sfIndicator (g ⁻¹' {d.1}) (g.measurableSet_fiber d.1) y ∂ν‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, F]
    calc ‖∑ c ∈ Sf, ∑ d ∈ Sg, _‖
        ≤ ∑ c ∈ Sf, ‖∑ d ∈ Sg, _‖ := norm_sum_le _ _
      _ ≤ ∑ c ∈ Sf, ∑ d ∈ Sg, ‖_‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ = ∑ c ∈ Sf.attach, ∑ d ∈ Sg.attach,
          ‖deformCoeff p α c.1 z‖ * ‖deformCoeff (conjExp q) β d.1 z‖ *
            ‖∫ y, T (sfIndicator (f ⁻¹' {c.1}) (f.measurableSet_fiber c.1)) y *
              sfIndicator (g ⁻¹' {d.1}) (g.measurableSet_fiber d.1) y ∂ν‖ := by
          rw [← Finset.sum_attach Sf]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.sum_attach Sg]
          refine Finset.sum_congr rfl fun d _ => by rw [norm_mul, norm_mul]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
          have h1 := mul_le_mul (hB c.1 c.2 z hz) (hD d.1 d.2 z hz) (norm_nonneg _) (hB_nn c.1 c.2)
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hF_left : ∀ z ∈ re ⁻¹' {(0 : ℝ)}, ‖F z‖ ≤ (M₀ : ℝ) := by
    intro z hz
    have hz_re : z.re = 0 := hz
    rw [hF_eq z]
    have hf_z_supp : μ (Function.support (deformSF f p α z)) < ∞ :=
      lt_of_le_of_lt (measure_mono (deformSF_support_subset _ _ _ _)) hf_supp
    have hg_z_supp : ν (Function.support (deformSF g (conjExp q) β z)) < ∞ :=
      lt_of_le_of_lt (measure_mono (deformSF_support_subset _ _ _ _)) hg_supp
    have hf_z_norm : eLpNorm (deformSF f p α z) p₀ μ ≤ 1 :=
      eLpNorm_deformSF_le_one hp_ge1 hp₀ hf1 (fun h => (hp_top_iff.mp h).1)
        (fun _ => by rw [hα_re, hz_re]; ring)
    have hg_z_norm : eLpNorm (deformSF g (conjExp q) β z) (conjExp q₀) ν ≤ 1 :=
      eLpNorm_deformSF_le_one hq'_ge1 hq'₀_ge1 hg1 (fun h => (hq'_top_iff h).1)
        (fun _ => by rw [hβ_re, hz_re]; ring)
    have hT_le : eLpNorm (T (deformSF f p α z)) q₀ ν ≤ M₀ :=
      (hT₀ _ hf_z_supp).trans (by simpa using mul_le_mul_right hf_z_norm (M₀ : ℝ≥0∞))
    have hu_memLp : MemLp (T (deformSF f p α z)) q₀ ν := by
      rw [memLp_iff]; exact lt_of_le_of_lt hT_le ENNReal.coe_lt_top
    have hv_memLp : MemLp (deformSF g (conjExp q) β z) (conjExp q₀) ν :=
      memLp_of_finSupport hq'₀_ge1 hg_z_supp
    refine (norm_integral_mul_le hq₀ hu_memLp hv_memLp).trans ?_
    have hprod : eLpNorm (T (deformSF f p α z)) q₀ ν *
        eLpNorm (deformSF g (conjExp q) β z) (conjExp q₀) ν ≤ M₀ := by
      calc _ ≤ (M₀ : ℝ≥0∞) * 1 := by gcongr
        _ = M₀ := mul_one _
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top hprod).trans_eq rfl
  have hF_right : ∀ z ∈ re ⁻¹' {(1 : ℝ)}, ‖F z‖ ≤ (M₁ : ℝ) := by
    intro z hz
    have hz_re : z.re = 1 := hz
    rw [hF_eq z]
    have hf_z_supp : μ (Function.support (deformSF f p α z)) < ∞ :=
      lt_of_le_of_lt (measure_mono (deformSF_support_subset _ _ _ _)) hf_supp
    have hg_z_supp : ν (Function.support (deformSF g (conjExp q) β z)) < ∞ :=
      lt_of_le_of_lt (measure_mono (deformSF_support_subset _ _ _ _)) hg_supp
    have hf_z_norm : eLpNorm (deformSF f p α z) p₁ μ ≤ 1 :=
      eLpNorm_deformSF_le_one hp_ge1 hp₁ hf1 (fun h => (hp_top_iff.mp h).2)
        (fun _ => by rw [hα_re, hz_re]; ring)
    have hg_z_norm : eLpNorm (deformSF g (conjExp q) β z) (conjExp q₁) ν ≤ 1 :=
      eLpNorm_deformSF_le_one hq'_ge1 hq'₁_ge1 hg1 (fun h => (hq'_top_iff h).2)
        (fun _ => by rw [hβ_re, hz_re]; ring)
    have hT_le : eLpNorm (T (deformSF f p α z)) q₁ ν ≤ M₁ :=
      (hT₁ _ hf_z_supp).trans (by simpa using mul_le_mul_right hf_z_norm (M₁ : ℝ≥0∞))
    have hu_memLp : MemLp (T (deformSF f p α z)) q₁ ν := by
      rw [memLp_iff]; exact lt_of_le_of_lt hT_le ENNReal.coe_lt_top
    have hv_memLp : MemLp (deformSF g (conjExp q) β z) (conjExp q₁) ν :=
      memLp_of_finSupport hq'₁_ge1 hg_z_supp
    refine (norm_integral_mul_le hq₁ hu_memLp hv_memLp).trans ?_
    have hprod : eLpNorm (T (deformSF f p α z)) q₁ ν *
        eLpNorm (deformSF g (conjExp q) β z) (conjExp q₁) ν ≤ M₁ := by
      calc _ ≤ (M₁ : ℝ≥0∞) * 1 := by gcongr
        _ = M₁ := mul_one _
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top hprod).trans_eq rfl
  have hmem_strip : (θ : ℂ) ∈ verticalClosedStrip 0 1 := by
    simp [verticalClosedStrip, le_of_lt hθ₀, le_of_lt hθ₁]
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F hmem_strip
    hF_diff.diffContOnCl hF_bdd hF_left hF_right
  have hf_θ : deformSF f p α (θ : ℂ) = f := by
    refine deformSF_at_inv hp0 fun _ => ?_
    simp only [α, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact congrArg Complex.ofReal hp_toReal.symm
  have hg_θ : deformSF g (conjExp q) β (θ : ℂ) = g := by
    refine deformSF_at_inv hq'0 fun _ => ?_
    simp only [β, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact congrArg Complex.ofReal hq'_toReal.symm
  rw [hF_eq (θ : ℂ), hf_θ, hg_θ] at hhad
  simpa using hhad

private lemma integrable_const_indicator {Y : Type v} [MeasurableSpace Y] {ν : Measure Y}
    {E : Set Y} (hE_meas : MeasurableSet E) (hE_fin : ν E < ∞) (c : ℝ) :
    Integrable (E.indicator fun _ : Y => c) ν := by
  refine ⟨(measurable_const.indicator hE_meas).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hEq : (fun y => ‖E.indicator (fun _ => c) y‖ₑ) = E.indicator (fun _ => ‖c‖ₑ) := by
    funext y; by_cases hy : y ∈ E <;> simp [hy]
  rw [hEq, lintegral_indicator_const hE_meas]
  exact ENNReal.mul_lt_top enorm_lt_top hE_fin

/-- `L^q` duality on a finite-measure truncation set `E` where `h` is bounded:
if `‖∫ h * g‖ ≤ M * eLpNorm g (conjExp q) ν` for every finite-measure-support simple function `g`,
then `∫⁻ y in E, ‖h y‖ₑ ^ q.toReal ∂ν ≤ ENNReal.ofReal M ^ q.toReal`. -/
private lemma lintegral_set_rpow_le_of_dual {Y : Type v} [MeasurableSpace Y] {ν : Measure Y}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ∞) {M : ℝ} (hM : 0 ≤ M)
    {h : Y → ℂ} (hh_meas : Measurable h)
    {E : Set Y} (hE_meas : MeasurableSet E) (hE_fin : ν E < ∞)
    {B : ℝ} (hB_pos : 0 < B) (hB : ∀ y ∈ E, ‖h y‖ ≤ B)
    (hdual : ∀ g : SimpleFunc Y ℂ, ν (Function.support g) < ∞ →
      ‖∫ y, h y * g y ∂ν‖ ≤ M * (eLpNorm g (conjExp q) ν).toReal) :
    ∫⁻ y in E, ‖h y‖ₑ ^ q.toReal ∂ν ≤ ENNReal.ofReal M ^ q.toReal := by
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hq)
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hq_ge1 : 1 ≤ q.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hq_top).mpr hq
  have hint_hq : Integrable (E.indicator (fun y => ‖h y‖ ^ q.toReal)) ν := by
    refine Integrable.mono' (integrable_const_indicator hE_meas hE_fin (B ^ q.toReal))
      ((hh_meas.norm.pow_const _).indicator hE_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ E
    · simp only [Set.indicator_of_mem hy, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hB y hy) (le_of_lt hq_pos)
    · simp [Set.indicator_of_notMem hy]
  have hlint_eq_int : ∫⁻ y in E, ‖h y‖ₑ ^ q.toReal ∂ν =
      ENNReal.ofReal (∫ y, E.indicator (fun y => ‖h y‖ ^ q.toReal) y ∂ν) := by
    rw [← lintegral_indicator hE_meas,
      ofReal_integral_eq_lintegral_ofReal hint_hq
        (Filter.Eventually.of_forall fun y => by
          by_cases hy : y ∈ E
          · simp only [Pi.zero_apply, Set.indicator_of_mem hy]; exact Real.rpow_nonneg (norm_nonneg _) _
          · simp only [Pi.zero_apply, Set.indicator_of_notMem hy, le_refl])]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hq_pos)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.ofReal_zero]
  rw [hlint_eq_int, ENNReal.ofReal_rpow_of_nonneg hM (le_of_lt hq_pos)]
  refine ENNReal.ofReal_le_ofReal ?_
  let I : ℝ := ∫ y, E.indicator (fun y => ‖h y‖ ^ q.toReal) y ∂ν
  have hI_nn : 0 ≤ I := integral_nonneg fun y => by
    by_cases hy : y ∈ E
    · simp only [Pi.zero_apply, Set.indicator_of_mem hy]; exact Real.rpow_nonneg (norm_nonneg _) _
    · simp only [Pi.zero_apply, Set.indicator_of_notMem hy, le_refl]
  -- Construct measurable dual witness φ supported on E, bounded by R = B^(q-1)
  let R : ℝ := B ^ (q.toReal - 1)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hB_pos _
  let φ : Y → ℂ := E.indicator fun y =>
    if h y = 0 then 0
    else ((‖h y‖ ^ (q.toReal - 1) : ℝ) : ℂ) * (starRingEnd ℂ (h y) / (‖h y‖ : ℂ))
  have hφ_meas : Measurable φ := by
    refine Measurable.indicator ?_ hE_meas
    refine Measurable.ite (hh_meas (measurableSet_singleton (0 : ℂ)))
      measurable_const ?_
    exact (Complex.continuous_ofReal.measurable.comp (hh_meas.norm.pow_const _)).mul
      ((Complex.continuous_conj.measurable.comp hh_meas).div
        (Complex.continuous_ofReal.measurable.comp hh_meas.norm))
  have hφ_le_R : ∀ y, ‖φ y‖ ≤ R := by
    intro y
    by_cases hy : y ∈ E
    · simp only [φ, Set.indicator_of_mem hy]
      by_cases hy0 : h y = 0
      · simp [hy0, le_of_lt hR_pos]
      · simp only [hy0, ite_false, norm_mul, norm_div, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          Complex.norm_conj, abs_of_nonneg (norm_nonneg _),
          div_self (norm_pos_iff.mpr hy0).ne', mul_one]
        exact Real.rpow_le_rpow (norm_nonneg _) (hB y hy) (by linarith)
    · simp [φ, Set.indicator_of_notMem hy, le_of_lt hR_pos]
  have hprod_φ : ∀ y, h y * φ y = ((E.indicator (fun y => ‖h y‖ ^ q.toReal) y : ℝ) : ℂ) := by
    intro y
    by_cases hy : y ∈ E
    · simp only [φ, Set.indicator_of_mem hy]
      by_cases hy0 : h y = 0
      · simp [hy0, Real.zero_rpow (ne_of_gt hq_pos)]
      · simp only [hy0, ite_false]
        have hmul_conj : h y * starRingEnd ℂ (h y) = ((‖h y‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hnorm_ne : (‖h y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hy0).ne'
        calc h y * (((‖h y‖ ^ (q.toReal - 1) : ℝ) : ℂ) * (starRingEnd ℂ (h y) / (‖h y‖ : ℂ)))
            = ((‖h y‖ ^ (q.toReal - 1) : ℝ) : ℂ) * ((h y * starRingEnd ℂ (h y)) / (‖h y‖ : ℂ)) := by
                ring
          _ = ((‖h y‖ ^ (q.toReal - 1) : ℝ) : ℂ) * (((‖h y‖ ^ 2 : ℝ) : ℂ) / (‖h y‖ : ℂ)) := by
                rw [hmul_conj]
          _ = ((‖h y‖ ^ (q.toReal - 1) * ‖h y‖ : ℝ) : ℂ) := by
                rw [Complex.ofReal_mul]
                congr 1
                rw [sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ hnorm_ne]
          _ = ((‖h y‖ ^ q.toReal : ℝ) : ℂ) := by
                congr 1
                rw [← Real.rpow_add_one (norm_pos_iff.mpr hy0).ne', sub_add_cancel]
    · simp [φ, Set.indicator_of_notMem hy]
  -- Approximate φ by simple functions supported on E and bounded by R
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    simp [Metric.mem_closedBall, le_of_lt hR_pos]
  let sk : ℕ → SimpleFunc Y ℂ := fun k =>
    (SimpleFunc.approxOn φ hφ_meas (Metric.closedBall (0 : ℂ) R) 0 h0_mem k).restrict E
  have hsk_supp : ∀ k, ν (Function.support (sk k)) < ∞ := by
    intro k
    refine lt_of_le_of_lt (measure_mono ?_) hE_fin
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyE
    apply hy
    simp [sk, SimpleFunc.restrict_apply _ hE_meas, Set.indicator_of_notMem hyE]
  have hsk_norm : ∀ k y, ‖sk k y‖ ≤ R := by
    intro k y
    simp only [sk, SimpleFunc.restrict_apply _ hE_meas]
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy]
      have hmem := SimpleFunc.approxOn_mem hφ_meas h0_mem k y
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact le_of_lt hR_pos
  have hsk_tendsto : ∀ y, Filter.Tendsto (fun k => sk k y) Filter.atTop (nhds (φ y)) := by
    intro y
    by_cases hy : y ∈ E
    · have hEq : (fun k => sk k y) = fun k =>
          SimpleFunc.approxOn φ hφ_meas (Metric.closedBall (0 : ℂ) R) 0 h0_mem k y := by
        funext k; simp [sk, SimpleFunc.restrict_apply _ hE_meas, Set.indicator_of_mem hy]
      rw [hEq]
      refine SimpleFunc.tendsto_approxOn hφ_meas h0_mem ?_
      refine subset_closure ?_
      simpa [Metric.mem_closedBall, dist_zero_right] using hφ_le_R y
    · have hEq : (fun k => sk k y) = fun _ => (0 : ℂ) := by
        funext k; simp [sk, SimpleFunc.restrict_apply _ hE_meas, Set.indicator_of_notMem hy]
      rw [hEq]
      simp [φ, Set.indicator_of_notMem hy]
  have hInt_tendsto : Filter.Tendsto (fun k => ‖∫ y, h y * sk k y ∂ν‖) Filter.atTop (nhds I) := by
    have hlim : Filter.Tendsto (fun k => ∫ y, h y * sk k y ∂ν) Filter.atTop (nhds (∫ y, h y * φ y ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (E.indicator (fun _ => B * R))
        (fun k => (hh_meas.mul (sk k).measurable).aestronglyMeasurable)
        (integrable_const_indicator hE_meas hE_fin (B * R))
        (fun k => Filter.Eventually.of_forall fun y => ?_)
        (Filter.Eventually.of_forall fun y => (tendsto_const_nhds.mul (hsk_tendsto y)))
      by_cases hy : y ∈ E
      · rw [Set.indicator_of_mem hy, norm_mul]
        exact mul_le_mul (hB y hy) (hsk_norm k y) (norm_nonneg _) (le_of_lt hB_pos)
      · have h0 : sk k y = 0 := by
          simp [sk, SimpleFunc.restrict_apply _ hE_meas, Set.indicator_of_notMem hy]
        simp [Set.indicator_of_notMem hy, h0]
    have hval : ∫ y, h y * φ y ∂ν = ((I : ℝ) : ℂ) := by
      simp_rw [hprod_φ]
      exact integral_ofReal
    have hnorm_lim := hlim.norm
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hI_nn] at hnorm_lim
    exact hnorm_lim
  by_cases hq1 : q = 1
  · subst hq1
    have hR1 : R = 1 := by simp [R]
    have hle_M : ∀ k, ‖∫ y, h y * sk k y ∂ν‖ ≤ M := by
      intro k
      refine (hdual (sk k) (hsk_supp k)).trans ?_
      have heLp : eLpNorm (sk k) (conjExp 1) ν ≤ 1 := by
        rw [conjExp_one, eLpNorm_exponent_top (sk k).aestronglyMeasurable]
        refine (eLpNormEssSup_le_of_ae_bound (C := 1)
          (Filter.Eventually.of_forall fun y => by simpa [hR1] using hsk_norm k y)).trans_eq
          ENNReal.ofReal_one
      have htoReal_le : (eLpNorm (sk k) (conjExp 1) ν).toReal ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top heLp).trans_eq ENNReal.toReal_one
      calc M * (eLpNorm (sk k) (conjExp 1) ν).toReal ≤ M * 1 :=
            mul_le_mul_of_nonneg_left htoReal_le hM
        _ = M := mul_one M
    have hI_le : I ≤ M := le_of_tendsto hInt_tendsto (Filter.Eventually.of_forall hle_M)
    simpa [I] using hI_le
  · have hq_gt1 : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
    obtain ⟨hq'0, hq'_top, hconj⟩ := conjExp_holderConjugate hq_gt1 hq_top
    let q' := conjExp q
    have hq'_pos : 0 < q'.toReal := ENNReal.toReal_pos hq'0 hq'_top
    have hq_sub_mul : (q.toReal - 1) * q'.toReal = q.toReal := by
      have hinv := hconj.inv_add_inv_eq_one
      have hq_ne : q.toReal ≠ 0 := ne_of_gt hq_pos
      have hq'_ne : (conjExp q).toReal ≠ 0 := ne_of_gt hq'_pos
      dsimp only [q']
      field_simp [hq_ne, hq'_ne] at hinv ⊢
      linarith
    have hφ_rpow : ∀ y, ‖φ y‖ ^ q'.toReal = E.indicator (fun y => ‖h y‖ ^ q.toReal) y := by
      intro y
      by_cases hy : y ∈ E
      · simp only [φ, Set.indicator_of_mem hy]
        by_cases hy0 : h y = 0
        · simp [hy0, Real.zero_rpow (ne_of_gt hq'_pos), Real.zero_rpow (ne_of_gt hq_pos)]
        · simp only [hy0, ite_false, norm_mul, norm_div, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            Complex.norm_conj, abs_of_nonneg (norm_nonneg _),
            div_self (norm_pos_iff.mpr hy0).ne', mul_one,
            ← Real.rpow_mul (norm_nonneg _), hq_sub_mul]
      · simp [φ, Set.indicator_of_notMem hy, Real.zero_rpow (ne_of_gt hq'_pos)]
    have hsk_eLp_eq : ∀ k, (eLpNorm (sk k) q' ν).toReal =
        (∫ y, ‖sk k y‖ ^ q'.toReal ∂ν) ^ (1 / q'.toReal) := by
      intro k
      have hint_sk : Integrable (fun y => ‖sk k y‖ ^ q'.toReal) ν := by
        refine Integrable.mono' (integrable_const_indicator hE_meas hE_fin (R ^ q'.toReal))
          ((sk k).measurable.norm.pow_const _).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ E
        · rw [Set.indicator_of_mem hy, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hsk_norm k y) (le_of_lt hq'_pos)
        · have h0 : sk k y = 0 := by
            simp [sk, SimpleFunc.restrict_apply _ hE_meas, Set.indicator_of_notMem hy]
          simp [Set.indicator_of_notMem hy, h0, Real.zero_rpow (ne_of_gt hq'_pos)]
      have hlint_eq : ∫⁻ y, ‖sk k y‖ₑ ^ q'.toReal ∂ν =
          ENNReal.ofReal (∫ y, ‖sk k y‖ ^ q'.toReal ∂ν) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_sk
          (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _)]
        refine lintegral_congr fun y => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hq'_pos)]
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq'0 hq'_top (sk k).aestronglyMeasurable,
        hlint_eq, ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
    have hrhs_tendsto : Filter.Tendsto (fun k => M * (eLpNorm (sk k) q' ν).toReal) Filter.atTop
        (nhds (M * I ^ (1 / q'.toReal))) := by
      simp_rw [hsk_eLp_eq]
      have hlim_int : Filter.Tendsto (fun k => ∫ y, ‖sk k y‖ ^ q'.toReal ∂ν) Filter.atTop (nhds I) := by
        have hlim := tendsto_integral_of_dominated_convergence
          (E.indicator (fun _ => R ^ q'.toReal))
          (fun k => ((sk k).measurable.norm.pow_const _).aestronglyMeasurable)
          (integrable_const_indicator hE_meas hE_fin (R ^ q'.toReal))
          (fun k => Filter.Eventually.of_forall fun y => by
            by_cases hy : y ∈ E
            · rw [Set.indicator_of_mem hy, Real.norm_eq_abs,
                abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
              exact Real.rpow_le_rpow (norm_nonneg _) (hsk_norm k y) (le_of_lt hq'_pos)
            · have h0 : sk k y = 0 := by
                simp [sk, SimpleFunc.restrict_apply _ hE_meas, Set.indicator_of_notMem hy]
              simp [Set.indicator_of_notMem hy, h0, Real.zero_rpow (ne_of_gt hq'_pos)])
          (Filter.Eventually.of_forall fun y =>
            (hsk_tendsto y).norm.rpow_const (Or.inr (le_of_lt hq'_pos)))
        simpa only [hφ_rpow, I] using hlim
      exact tendsto_const_nhds.mul (hlim_int.rpow_const (Or.inr (by positivity)))
    have hI_le : I ≤ M * I ^ (1 / q'.toReal) :=
      le_of_tendsto_of_tendsto hInt_tendsto hrhs_tendsto
        (Filter.Eventually.of_forall fun k => hdual (sk k) (hsk_supp k))
    change I ≤ M ^ q.toReal
    by_cases hI0 : I = 0
    · rw [hI0]; exact Real.rpow_nonneg hM _
    · have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
      have hI_pow : I ^ (1 / q.toReal) ≤ M := by
        have h1 : I ^ (1 / q.toReal) * I ^ (1 / q'.toReal) = I := by
          rw [← Real.rpow_add hI_pos, one_div, one_div, hconj.inv_add_inv_eq_one, Real.rpow_one]
        nth_rw 1 [← h1] at hI_le
        exact le_of_mul_le_mul_right hI_le (Real.rpow_pos_of_pos hI_pos _)
      have hpow_le := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) hI_pow (le_of_lt hq_pos)
      rw [← Real.rpow_mul hI_nn, one_div_mul_cancel (ne_of_gt hq_pos), Real.rpow_one] at hpow_le
      exact hpow_le

private lemma riesz_thorin_q_lt_top {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {p₀ p₁ q₀ q₁ p q : ℝ≥0∞} {θ : ℝ} {M₀ M₁ : ℝ≥0}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hq_top : q ≠ ∞)
    (T : SimpleFunc X ℂ → Y → ℂ)
    (hT_meas : ∀ f : SimpleFunc X ℂ, μ (Function.support f) < ∞ → AEStronglyMeasurable (T f) ν)
    (hT_add : ∀ f g : SimpleFunc X ℂ, μ (Function.support f) < ∞ → μ (Function.support g) < ∞ →
      T (f + g) =ᵐ[ν] T f + T g)
    (hT_smul : ∀ (c : ℂ) (f : SimpleFunc X ℂ), μ (Function.support f) < ∞ →
      T (c • f) =ᵐ[ν] c • T f)
    (hT₀ : ∀ f : SimpleFunc X ℂ, μ (Function.support f) < ∞ →
      eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (hT₁ : ∀ f : SimpleFunc X ℂ, μ (Function.support f) < ∞ →
      eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ)
    (f : SimpleFunc X ℂ) (hf_supp : μ (Function.support f) < ∞) :
    eLpNorm (T f) q ν ≤ ENNReal.ofReal ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) * eLpNorm f p μ := by
  obtain ⟨hp_ge1, hp0, _, _⟩ := interp_ge_one hp₀ hp₁ hθ₀ hθ₁ hp
  obtain ⟨hq_ge1, hq0, _, hq_top_iff⟩ := interp_ge_one hq₀ hq₁ hθ₀ hθ₁ hq
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hM_nn : 0 ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ := by positivity
  by_cases hf0 : eLpNorm f p μ = 0
  · have hfae0 : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp0).mp hf0
    have hfp₀0 : eLpNorm f p₀ μ = 0 :=
      (eLpNorm_eq_zero_iff (ne_of_gt (lt_of_lt_of_le zero_lt_one hp₀))).mpr hfae0
    have hT0_zero : eLpNorm (T f) q₀ ν = 0 := by
      have hle := hT₀ f hf_supp
      rw [hfp₀0, mul_zero] at hle
      exact le_antisymm hle zero_le
    have hTae0 : T f =ᵐ[ν] 0 :=
      (eLpNorm_eq_zero_iff (ne_of_gt (lt_of_lt_of_le zero_lt_one hq₀))).mp hT0_zero
    rw [(eLpNorm_eq_zero_iff hq0).mpr hTae0]
    exact zero_le
  have hf_lt_top : eLpNorm f p μ < ∞ := (memLp_of_finSupport hp_ge1 hf_supp).eLpNorm_lt_top
  have hnorm_pos : 0 < (eLpNorm f p μ).toReal := ENNReal.toReal_pos hf0 hf_lt_top.ne
  let s : ℝ := (eLpNorm f p μ).toReal
  let f₁ : SimpleFunc X ℂ := ((s⁻¹ : ℝ) : ℂ) • f
  have hf₁_supp : μ (Function.support f₁) < ∞ := by
    refine lt_of_le_of_lt (measure_mono ?_) hf_supp
    intro x hx
    rw [Function.mem_support, SimpleFunc.coe_smul, Pi.smul_apply, smul_eq_mul] at hx
    exact right_ne_zero_of_mul hx
  have hf₁_norm : eLpNorm f₁ p μ = 1 := by
    change eLpNorm (((s⁻¹ : ℝ) : ℂ) • (f : X → ℂ)) p μ = 1
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      ← ENNReal.ofReal_toReal hf_lt_top.ne, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (ne_of_gt hnorm_pos), ENNReal.ofReal_one]
  suffices hunit : eLpNorm (T f₁) q ν ≤ ENNReal.ofReal ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) by
    have hscale : T f =ᵐ[ν] ((s : ℂ)) • T f₁ := by
      have hf_eq : f = ((s : ℂ)) • f₁ := by
        ext x
        simp only [f₁, SimpleFunc.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
          ← Complex.ofReal_mul]
        rw [mul_inv_cancel₀ (ne_of_gt hnorm_pos), Complex.ofReal_one, one_mul]
      conv_lhs => rw [hf_eq]
      exact hT_smul (s : ℂ) f₁ hf₁_supp
    rw [eLpNorm_congr_ae hscale, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (le_of_lt hnorm_pos), ENNReal.ofReal_toReal hf_lt_top.ne,
      mul_comm]
    gcongr
  -- Measurable representative h =ᵐ[ν] T f₁
  have hTf₁_sm : AEStronglyMeasurable (T f₁) ν := hT_meas f₁ hf₁_supp
  let h : Y → ℂ := hTf₁_sm.mk (T f₁)
  have hh_meas : Measurable h := hTf₁_sm.stronglyMeasurable_mk.measurable
  have hTf₁_ae : T f₁ =ᵐ[ν] h := hTf₁_sm.ae_eq_mk
  -- Obtain a finite exponent q_j < ∞ with eLpNorm h q_j ν < ∞ for finite-measure truncations
  have hex_fin_q : ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧ eLpNorm h r ν < ∞ := by
    by_cases hq₀_top : q₀ = ∞
    · have hq₁_top : q₁ ≠ ∞ := fun h1 => hq_top (hq_top_iff.mpr ⟨hq₀_top, h1⟩)
      refine ⟨q₁, ne_of_gt (lt_of_lt_of_le zero_lt_one hq₁), hq₁_top, ?_⟩
      rw [← eLpNorm_congr_ae hTf₁_ae]
      exact lt_of_le_of_lt (hT₁ f₁ hf₁_supp)
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (memLp_of_finSupport hp₁ hf₁_supp).eLpNorm_lt_top)
    · refine ⟨q₀, ne_of_gt (lt_of_lt_of_le zero_lt_one hq₀), hq₀_top, ?_⟩
      rw [← eLpNorm_congr_ae hTf₁_ae]
      exact lt_of_le_of_lt (hT₀ f₁ hf₁_supp)
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (memLp_of_finSupport hp₀ hf₁_supp).eLpNorm_lt_top)
  obtain ⟨r, hr0, hr_top, hh_r_fin⟩ := hex_fin_q
  -- Dual bound for all finite-measure-support simple functions g
  have hdual : ∀ g : SimpleFunc Y ℂ, ν (Function.support g) < ∞ →
      ‖∫ y, h y * g y ∂ν‖ ≤
        ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) * (eLpNorm g (conjExp q) ν).toReal := by
    intro g hg_supp
    have hcongr : ∫ y, h y * g y ∂ν = ∫ y, T f₁ y * g y ∂ν :=
      integral_congr_ae (hTf₁_ae.symm.mono fun y hy => by dsimp only; rw [hy])
    rw [hcongr]
    have hq'_ge1 : 1 ≤ conjExp q := conjExp_ge_one q
    have hq'0 : conjExp q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hq'_ge1)
    by_cases hg0 : eLpNorm g (conjExp q) ν = 0
    · have hgae0 : g =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff hq'0).mp hg0
      have hzero : ∫ y, T f₁ y * g y ∂ν = 0 := by
        have hae0 : (fun y => T f₁ y * g y) =ᵐ[ν] fun _ => (0 : ℂ) :=
          hgae0.mono fun y hy => by simp only [hy, Pi.zero_apply, mul_zero]
        rw [integral_congr_ae hae0, integral_zero]
      rw [hzero, norm_zero, hg0, ENNReal.toReal_zero, mul_zero]
    · have hg_lt_top : eLpNorm g (conjExp q) ν < ∞ :=
        (memLp_of_finSupport hq'_ge1 hg_supp).eLpNorm_lt_top
      have hgn_pos : 0 < (eLpNorm g (conjExp q) ν).toReal := ENNReal.toReal_pos hg0 hg_lt_top.ne
      let t : ℝ := (eLpNorm g (conjExp q) ν).toReal
      let g₁ : SimpleFunc Y ℂ := ((t⁻¹ : ℝ) : ℂ) • g
      have hg₁_supp : ν (Function.support g₁) < ∞ := by
        refine lt_of_le_of_lt (measure_mono ?_) hg_supp
        intro y hy
        rw [Function.mem_support, SimpleFunc.coe_smul, Pi.smul_apply, smul_eq_mul] at hy
        exact right_ne_zero_of_mul hy
      have hg₁_norm : eLpNorm g₁ (conjExp q) ν = 1 := by
        change eLpNorm (((t⁻¹ : ℝ) : ℂ) • (g : Y → ℂ)) (conjExp q) ν = 1
        rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          ← ENNReal.ofReal_toReal hg_lt_top.ne, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ (ne_of_gt hgn_pos), ENNReal.ofReal_one]
      have hunit_g := riesz_thorin_bilinear_unit hp₀ hp₁ hq₀ hq₁ hθ₀ hθ₁ hp hq
        T hT_add hT_smul hT₀ hT₁ f₁ hf₁_supp hf₁_norm g₁ hg₁_supp hg₁_norm
      have hg_scale : ∫ y, T f₁ y * g y ∂ν = (t : ℂ) * ∫ y, T f₁ y * g₁ y ∂ν := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [g₁, SimpleFunc.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [mul_left_comm (t : ℂ), ← mul_assoc (t : ℂ), ← Complex.ofReal_mul,
          mul_inv_cancel₀ (ne_of_gt hgn_pos), Complex.ofReal_one, one_mul]
      rw [hg_scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hgn_pos),
        mul_comm]
      exact mul_le_mul_of_nonneg_right hunit_g (le_of_lt hgn_pos)
  -- Truncation sets E n = {y | 1/(n+1) ≤ ‖h y‖ ∧ ‖h y‖ ≤ n+1}
  let E : ℕ → Set Y := fun n => {y | 1 / ((n : ℝ) + 1) ≤ ‖h y‖ ∧ ‖h y‖ ≤ (n : ℝ) + 1}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n =>
    (measurableSet_le measurable_const hh_meas.norm).inter
      (measurableSet_le hh_meas.norm measurable_const)
  have hE_fin : ∀ n, ν (E n) < ∞ := by
    intro n
    have hsub : E n ⊆ {y | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ‖h y‖ₑ} := by
      intro y hy
      simp only [Set.mem_ofPred_eq, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hy.1
    have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hcheb := meas_ge_le_mul_pow_eLpNorm_enorm ν hr0 hr_top (f := h)
      (ne_of_gt hc_pos) (fun htop => absurd htop ENNReal.ofReal_ne_top)
    exact lt_of_le_of_lt ((measure_mono hsub).trans hcheb)
      (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.mpr hc_pos.ne'))
        (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hh_r_fin.ne))
  have hE_bound : ∀ n, ∫⁻ y in E n, ‖h y‖ₑ ^ q.toReal ∂ν ≤
      ENNReal.ofReal ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) ^ q.toReal := fun n =>
    lintegral_set_rpow_le_of_dual hq_ge1 hq_top hM_nn hh_meas (hE_meas n) (hE_fin n)
      (by positivity : (0 : ℝ) < (n : ℝ) + 1) (fun _ hy => hy.2) hdual
  -- Monotone convergence over n
  have hE_mono : Monotone fun n => (E n).indicator (fun y => ‖h y‖ₑ ^ q.toReal) := by
    intro m n hmn y
    dsimp only
    by_cases hym : y ∈ E m
    · have hyn : y ∈ E n := by
        have hmnR : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        refine ⟨le_trans (one_div_le_one_div_of_le (by positivity) hmnR) hym.1,
          le_trans hym.2 hmnR⟩
      rw [Set.indicator_of_mem hym, Set.indicator_of_mem hyn]
    · rw [Set.indicator_of_notMem hym]; exact zero_le
  have hsup_eq : (fun y => ⨆ n, (E n).indicator (fun y => ‖h y‖ₑ ^ q.toReal) y) =
      fun y => ‖h y‖ₑ ^ q.toReal := by
    funext y
    by_cases hy0 : h y = 0
    · simp only [hy0, enorm_zero, ENNReal.zero_rpow_of_pos hq_pos]
      refine le_antisymm (iSup_le fun n => ?_) zero_le
      by_cases hmem : y ∈ E n
      · rw [Set.indicator_of_mem hmem, hy0, enorm_zero, ENNReal.zero_rpow_of_pos hq_pos]
      · rw [Set.indicator_of_notMem hmem]
    · refine le_antisymm (iSup_le fun n => ?_) ?_
      · by_cases hmem : y ∈ E n
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]; exact zero_le
      · obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hy0)
        obtain ⟨n₂, hn₂⟩ := exists_nat_ge ‖h y‖
        let n := max n₁ n₂
        have hmem : y ∈ E n := by
          refine ⟨le_trans (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (le_max_left n₁ n₂) 1)) (le_of_lt hn₁),
            le_trans hn₂ (by
              have : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right n₁ n₂
              linarith)⟩
        exact le_iSup_of_le n (by rw [Set.indicator_of_mem hmem])
  have htotal : ∫⁻ y, ‖h y‖ₑ ^ q.toReal ∂ν ≤
      ENNReal.ofReal ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) ^ q.toReal := by
    rw [← hsup_eq, lintegral_iSup
      (fun n => (hh_meas.enorm.pow_const _).indicator (hE_meas n)) hE_mono]
    refine iSup_le fun n => ?_
    rw [lintegral_indicator (hE_meas n)]
    exact hE_bound n
  rw [eLpNorm_congr_ae hTf₁_ae,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_top hh_meas.aestronglyMeasurable]
  have hrpow := ENNReal.rpow_le_rpow htotal (by positivity : 0 ≤ 1 / q.toReal)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel (ne_of_gt hq_pos), ENNReal.rpow_one] at hrpow
  exact hrpow

/-! ### Main Riesz–Thorin theorem and unique continuous linear extension -/

public theorem riesz_thorin_interpolation_proof :
    Claim.riesz_thorin_interpolation := by
  intro X Y _ _ μ ν p₀ p₁ q₀ q₁ p q θ M₀ M₁ hp₀ hp₁ hq₀ hq₁ hθ₀ hθ₁ hp hq
    T hT_meas hT_add hT_smul hT₀ hT₁
  obtain ⟨hp_ge1, hp0, _, _⟩ := interp_ge_one hp₀ hp₁ hθ₀ hθ₁ hp
  obtain ⟨hq_ge1, hq0, _, hq_top_iff⟩ := interp_ge_one hq₀ hq₁ hθ₀ hθ₁ hq
  -- Part 1: simple-function eLpNorm bound
  have hbound : ∀ f : SimpleFunc X ℂ, μ (Function.support f) < ∞ →
      eLpNorm (T f) q ν ≤ ENNReal.ofReal ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) * eLpNorm f p μ := by
    intro f hf_supp
    by_cases hq_top : q = ∞
    · obtain ⟨hq₀_top, hq₁_top⟩ := hq_top_iff.mp hq_top
      subst hq_top hq₀_top hq₁_top
      exact riesz_thorin_q_top hp₀ hp₁ hθ₀ hθ₁ hp T hT_meas hT_add hT_smul hT₀ hT₁ f hf_supp
    · exact riesz_thorin_q_lt_top hp₀ hp₁ hq₀ hq₁ hθ₀ hθ₁ hp hq hq_top
        T hT_meas hT_add hT_smul hT₀ hT₁ f hf_supp
  refine ⟨hbound, ?_⟩
  -- Part 2: unique bounded linear extension to Lp ℂ p μ →L[ℂ] Lp ℂ q ν for p ≠ ∞
  intro hp_top _ _
  let C : ℝ := (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ
  have hC_nn : 0 ≤ C := by positivity
  -- Helper: T preserves a.e. equality on finite-measure-support simple functions
  have hT_ae_congr : ∀ {f g : SimpleFunc X ℂ},
      μ (Function.support f) < ∞ → μ (Function.support g) < ∞ →
      (f : X → ℂ) =ᵐ[μ] (g : X → ℂ) → T f =ᵐ[ν] T g := by
    intro f g hf_supp hg_supp hfg
    have hng_supp : μ (Function.support ((-1 : ℂ) • g)) < ∞ := by
      refine lt_of_le_of_lt (measure_mono ?_) hg_supp
      intro x hx
      rw [Function.mem_support, SimpleFunc.coe_smul, Pi.smul_apply, smul_eq_mul] at hx
      exact right_ne_zero_of_mul hx
    have hsub_supp : μ (Function.support (f + (-1 : ℂ) • g)) < ∞ := by
      have hsub : Function.support ⇑(f + (-1 : ℂ) • g) ⊆
          Function.support f ∪ Function.support ((-1 : ℂ) • g) := by
        intro x hx
        rw [Function.mem_support, SimpleFunc.coe_add, Pi.add_apply] at hx
        by_contra hnot
        simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
        exact hx (by rw [hnot.1, hnot.2, add_zero])
      exact lt_of_le_of_lt ((measure_mono hsub).trans (measure_union_le _ _))
        (ENNReal.add_lt_top.mpr ⟨hf_supp, hng_supp⟩)
    have hdiff_zero : eLpNorm (f + (-1 : ℂ) • g) p μ = 0 := by
      rw [eLpNorm_eq_zero_iff hp0]
      filter_upwards [hfg] with x hx
      simp [SimpleFunc.coe_add, hx]
    have hTdiff_zero : eLpNorm (T (f + (-1 : ℂ) • g)) q ν = 0 := by
      have hle := hbound (f + (-1 : ℂ) • g) hsub_supp
      rw [hdiff_zero, mul_zero] at hle
      exact le_antisymm hle zero_le
    have hTdiff_ae : T (f + (-1 : ℂ) • g) =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff hq0).mp hTdiff_zero
    filter_upwards [hTdiff_ae, hT_add f ((-1 : ℂ) • g) hf_supp hng_supp,
      hT_smul (-1 : ℂ) g hg_supp] with y h0 hadd hsmul
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 hadd hsmul
    rw [hadd, hsmul] at h0
    linear_combination h0
  -- Helper: MemLp (T f) q ν for any simple function f ∈ L^p(μ)
  have hT_memLp : ∀ (f : SimpleFunc X ℂ), MemLp f p μ → MemLp (T f) q ν := by
    intro f hf
    have hsupp := SimpleFunc.measure_support_lt_top_of_memLp f hf hp0 hp_top
    rw [memLp_iff]
    exact lt_of_le_of_lt (hbound f hsupp) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  -- Define ℂ-linear map T₀ on Lp.simpleFunc ℂ p μ into Lp ℂ q ν
  let T₀_fun : Lp.simpleFunc ℂ p μ → Lp ℂ q ν := fun φ =>
    (hT_memLp (Lp.simpleFunc.toSimpleFunc φ) (Lp.simpleFunc.memLp φ)).toLp
      (T (Lp.simpleFunc.toSimpleFunc φ))
  have hT₀_toLp : ∀ (f : SimpleFunc X ℂ) (hf : MemLp f p μ),
      T₀_fun (SimpleFunc.toLp f hf) = (hT_memLp f hf).toLp (T f) := by
    intro f hf
    apply Lp.ext
    have hf_supp := SimpleFunc.measure_support_lt_top_of_memLp f hf hp0 hp_top
    have hg_supp := SimpleFunc.measure_support_lt_top_of_memLp
      (Lp.simpleFunc.toSimpleFunc (SimpleFunc.toLp f hf))
      (Lp.simpleFunc.memLp (SimpleFunc.toLp f hf)) hp0 hp_top
    have hae := hT_ae_congr hg_supp hf_supp (Lp.simpleFunc.toSimpleFunc_toLp f hf)
    exact (MemLp.coeFn_toLp _).trans (hae.trans (MemLp.coeFn_toLp _).symm)
  let T₀ : Lp.simpleFunc ℂ p μ →ₗ[ℂ] Lp ℂ q ν :=
    { toFun := T₀_fun
      map_add' := fun φ ψ => by
        let f := Lp.simpleFunc.toSimpleFunc φ
        let g := Lp.simpleFunc.toSimpleFunc ψ
        have hf : MemLp f p μ := Lp.simpleFunc.memLp φ
        have hg : MemLp g p μ := Lp.simpleFunc.memLp ψ
        have hφ : SimpleFunc.toLp f hf = φ := Lp.simpleFunc.toLp_toSimpleFunc φ
        have hψ : SimpleFunc.toLp g hg = ψ := Lp.simpleFunc.toLp_toSimpleFunc ψ
        have hfg_mem : MemLp (⇑(f + g)) p μ := hf.add hg
        have hadd_eq : SimpleFunc.toLp f hf + SimpleFunc.toLp g hg =
            SimpleFunc.toLp (f + g) hfg_mem := rfl
        rw [← hφ, ← hψ, hadd_eq, hT₀_toLp (f + g) hfg_mem, hT₀_toLp f hf, hT₀_toLp g hg]
        apply Lp.ext
        have hf_supp := SimpleFunc.measure_support_lt_top_of_memLp f hf hp0 hp_top
        have hg_supp := SimpleFunc.measure_support_lt_top_of_memLp g hg hp0 hp_top
        filter_upwards [MemLp.coeFn_toLp (hT_memLp (f + g) (hf.add hg)),
          Lp.coeFn_add ((hT_memLp f hf).toLp (T f)) ((hT_memLp g hg).toLp (T g)),
          MemLp.coeFn_toLp (hT_memLp f hf), MemLp.coeFn_toLp (hT_memLp g hg),
          hT_add f g hf_supp hg_supp] with y h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c φ => by
        let f := Lp.simpleFunc.toSimpleFunc φ
        have hf : MemLp f p μ := Lp.simpleFunc.memLp φ
        have hφ : SimpleFunc.toLp f hf = φ := Lp.simpleFunc.toLp_toSimpleFunc φ
        simp only [RingHom.id_apply]
        have hcf_mem : MemLp (⇑(c • f)) p μ := hf.const_smul c
        have hsmul_eq : c • SimpleFunc.toLp f hf = SimpleFunc.toLp (c • f) hcf_mem := rfl
        rw [← hφ, hsmul_eq, hT₀_toLp (c • f) hcf_mem, hT₀_toLp f hf]
        apply Lp.ext
        have hf_supp := SimpleFunc.measure_support_lt_top_of_memLp f hf hp0 hp_top
        filter_upwards [MemLp.coeFn_toLp (hT_memLp (c • f) (hf.const_smul c)),
          Lp.coeFn_smul c ((hT_memLp f hf).toLp (T f)),
          MemLp.coeFn_toLp (hT_memLp f hf),
          hT_smul c f hf_supp] with y h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
  let e : Lp.simpleFunc ℂ p μ →L[ℂ] Lp ℂ p μ := Lp.simpleFunc.coeToLp X ℂ ℂ
  have he_dense : DenseRange e := Lp.simpleFunc.denseRange hp_top
  have hT₀_norm : ∀ φ : Lp.simpleFunc ℂ p μ, ‖T₀ φ‖ ≤ C * ‖e φ‖ := by
    intro φ
    let f := Lp.simpleFunc.toSimpleFunc φ
    have hf : MemLp f p μ := Lp.simpleFunc.memLp φ
    have hf_supp := SimpleFunc.measure_support_lt_top_of_memLp f hf hp0 hp_top
    have hnorm_lhs : ‖T₀ φ‖ = (eLpNorm (T f) q ν).toReal := Lp.norm_toLp (T f) (hT_memLp f hf)
    have hnorm_rhs : ‖e φ‖ = (eLpNorm f p μ).toReal := by
      have he_eq : e φ = hf.toLp f := by
        change (φ : Lp ℂ p μ) = hf.toLp f
        rw [← Lp.simpleFunc.toLp_toSimpleFunc φ]
      rw [he_eq, Lp.norm_toLp f hf]
    rw [hnorm_lhs, hnorm_rhs]
    have hle := hbound f hf_supp
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn] at htoReal
  let T_ext : Lp ℂ p μ →L[ℂ] Lp ℂ q ν := T₀.extendOfNorm e
  have hT_ext_norm : ‖T_ext‖ ≤ C :=
    LinearMap.opNorm_extendOfNorm_le he_dense hC_nn hT₀_norm
  have hT_ext_agree : ∀ (f : SimpleFunc X ℂ) (hf : MemLp f p μ),
      (T_ext (hf.toLp f) : Y → ℂ) =ᵐ[ν] T f := by
    intro f hf
    have heq : hf.toLp f = e (SimpleFunc.toLp f hf) := rfl
    have hval : T_ext (e (SimpleFunc.toLp f hf)) = T₀ (SimpleFunc.toLp f hf) :=
      LinearMap.extendOfNorm_eq (e := (e : Lp.simpleFunc ℂ p μ →ₗ[ℂ] Lp ℂ p μ))
        he_dense ⟨C, hT₀_norm⟩ (SimpleFunc.toLp f hf)
    rw [heq, hval]
    change (T₀_fun (SimpleFunc.toLp f hf) : Y → ℂ) =ᵐ[ν] T f
    rw [hT₀_toLp f hf]
    exact MemLp.coeFn_toLp (hT_memLp f hf)
  refine ⟨T_ext, ⟨hT_ext_norm, hT_ext_agree⟩, ?_⟩
  intro S ⟨_, hS_agree⟩
  apply ContinuousLinearMap.ext
  intro x
  have hEq : (S : Lp ℂ p μ → Lp ℂ q ν) = (T_ext : Lp ℂ p μ → Lp ℂ q ν) := by
    refine he_dense.equalizer S.continuous T_ext.continuous ?_
    funext φ
    let f := Lp.simpleFunc.toSimpleFunc φ
    have hf : MemLp f p μ := Lp.simpleFunc.memLp φ
    have hφ : e φ = hf.toLp f := by
      change (φ : Lp ℂ p μ) = hf.toLp f
      rw [← Lp.simpleFunc.toLp_toSimpleFunc φ]
    change S (e φ) = T_ext (e φ)
    rw [hφ]
    apply Lp.ext
    exact (hS_agree f hf).trans (hT_ext_agree f hf).symm
  exact congrFun hEq x

end TruthMines.Analysis.OperatorInterpolation.Proof
