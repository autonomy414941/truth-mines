module

public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia

/-!
# Number-Field Weil Heights, Exact Finite-Place Valuations, `S`-Units, and Base Change

This module consolidates the shared number-field height, valuation, `S`-unit / `S`-integral, and
base-change infrastructure in `TruthMines.Core` for reuse across Diophantine geometry and
algebraic number theory packages:

1. **Degree-Normalized Absolute Logarithmic Weil Height (`absoluteLogHeight`)**:
   Defines `absoluteLogHeight x = Height.logHeight₁ x / [K : ℚ]` and proves all algebraic laws
   (`0`, `1`, negation, `⁻¹`, `^`, `*`, `/`, `+`, subtraction, `Finset.prod`, `Finset.sum`, `ℕ`, `ℤ`)
   and local-to-global height bounds (`sum_posLog_finitePlace_le_logHeight₁`,
   `exists_ringOfIntegers_of_forall_finitePlace_le_one`,
   `absoluteLogHeight_le_of_forall_finitePlace_le_one`).
2. **Exact Finite-Place Valuations & Prime-Unit Fractional Ideals**:
   Defines `ordPlace v γ`, `primeUnitIdeal v`, and proves `finitePlace_eq_absNorm_zpow_neg_ordPlace`,
   `ordPlace` arithmetic, uniformizer existence, `count_prod_primeUnitIdeal_zpow`,
   `absNorm_prod_primeUnitIdeal_zpow`, and the Product-Formula total log-variation identity
   `sum_abs_log_places_eq_two_mul_logHeight₁`.
3. **`S`-Integrality, `S`-Units, Siegel Conductor, and Base Change (`K ⊆ L`)**:
   Defines `IsSIntegral`, `IsSUnit`, `sUnitSupport`, `siegelLogConductor`, `restrictFinitePlace`,
   and `liftFinitePlaceSet`, proving two-sided height base-change (`absoluteLogHeight_le_baseChange`,
   `absoluteLogHeight_baseChange_le`), `IsSIntegral.baseChange`, `IsSUnit.baseChange`, and
   `siegelLogConductor_liftFinitePlaceSet_le`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory

open scoped Classical Finset BigOperators NumberField nonZeroDivisors WithZero
open NumberField

/-! ## Section 1: Degree-Normalized Absolute Logarithmic Weil Height -/

/-- Absolute logarithmic Weil height `h_K(x) = logHeight₁(x) / [K : ℚ]` of an element `x` of a
number field `K`, normalized by the field degree `[K : ℚ]`. -/
noncomputable def absoluteLogHeight {K : Type*} [Field K] [NumberField K] (x : K) : ℝ :=
  Height.logHeight₁ x / (Module.finrank ℚ K : ℝ)

lemma finrank_rat_pos (K : Type*) [Field K] [NumberField K] :
    0 < Module.finrank ℚ K := by
  have h := NumberField.totalWeight_pos K
  rwa [NumberField.totalWeight_eq_finrank] at h

lemma finrank_rat_cast_pos (K : Type*) [Field K] [NumberField K] :
    (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast finrank_rat_pos K

lemma absoluteLogHeight_nonneg {K : Type*} [Field K] [NumberField K] (x : K) :
    0 ≤ absoluteLogHeight x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (finrank_rat_cast_pos K).le

lemma logHeight₁_eq_finrank_mul_absoluteLogHeight {K : Type*} [Field K] [NumberField K] (x : K) :
    Height.logHeight₁ x = (Module.finrank ℚ K : ℝ) * absoluteLogHeight x := by
  unfold absoluteLogHeight
  exact (mul_div_cancel₀ _ (finrank_rat_cast_pos K).ne').symm

lemma absoluteLogHeight_zero {K : Type*} [Field K] [NumberField K] :
    absoluteLogHeight (0 : K) = 0 := by
  simp [absoluteLogHeight, Height.logHeight₁_zero]

lemma absoluteLogHeight_one {K : Type*} [Field K] [NumberField K] :
    absoluteLogHeight (1 : K) = 0 := by
  simp [absoluteLogHeight, Height.logHeight₁_one]

lemma absoluteLogHeight_neg {K : Type*} [Field K] [NumberField K] (x : K) :
    absoluteLogHeight (-x) = absoluteLogHeight x := by
  simp [absoluteLogHeight, Height.logHeight₁_neg]

lemma absoluteLogHeight_inv {K : Type*} [Field K] [NumberField K] (x : K) :
    absoluteLogHeight (x⁻¹) = absoluteLogHeight x := by
  simp [absoluteLogHeight, Height.logHeight₁_inv]

lemma absoluteLogHeight_pow {K : Type*} [Field K] [NumberField K] (x : K) (m : ℕ) :
    absoluteLogHeight (x ^ m) = (m : ℝ) * absoluteLogHeight x := by
  unfold absoluteLogHeight
  rw [Height.logHeight₁_pow, mul_div_assoc]

lemma absoluteLogHeight_mul_le {K : Type*} [Field K] [NumberField K] (x y : K) :
    absoluteLogHeight (x * y) ≤ absoluteLogHeight x + absoluteLogHeight y := by
  unfold absoluteLogHeight
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (finrank_rat_cast_pos K).le

lemma absoluteLogHeight_div_le {K : Type*} [Field K] [NumberField K] (x y : K) :
    absoluteLogHeight (x / y) ≤ absoluteLogHeight x + absoluteLogHeight y := by
  rw [div_eq_mul_inv, ← absoluteLogHeight_inv y]
  exact absoluteLogHeight_mul_le x (y⁻¹)

lemma absoluteLogHeight_add_le {K : Type*} [Field K] [NumberField K] (x y : K) :
    absoluteLogHeight (x + y) ≤ Real.log 2 + absoluteLogHeight x + absoluteLogHeight y := by
  unfold absoluteLogHeight
  have hn := finrank_rat_cast_pos K
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank K] at h
  have hdiv := div_le_div_of_nonneg_right h hn.le
  rw [add_div, add_div, mul_div_cancel_left₀ _ hn.ne'] at hdiv
  exact hdiv

lemma absoluteLogHeight_sub_le {K : Type*} [Field K] [NumberField K] (x y : K) :
    absoluteLogHeight (x - y) ≤ Real.log 2 + absoluteLogHeight x + absoluteLogHeight y := by
  rw [sub_eq_add_neg, ← absoluteLogHeight_neg y]
  exact absoluteLogHeight_add_le x (-y)

lemma absoluteLogHeight_finset_prod_le {K ι : Type*} [Field K] [NumberField K]
    (I : Finset ι) (f : ι → K) :
    absoluteLogHeight (∏ i ∈ I, f i) ≤ ∑ i ∈ I, absoluteLogHeight (f i) := by
  unfold absoluteLogHeight
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_prod_le I f) (finrank_rat_cast_pos K).le

lemma absoluteLogHeight_finset_sum_le {K ι : Type*} [Field K] [NumberField K]
    (I : Finset ι) (f : ι → K) :
    absoluteLogHeight (∑ i ∈ I, f i) ≤
      Real.log (I.card : ℝ) + ∑ i ∈ I, absoluteLogHeight (f i) := by
  unfold absoluteLogHeight
  have hn := finrank_rat_cast_pos K
  have h := Height.logHeight₁_sum_le I f
  rw [NumberField.totalWeight_eq_finrank K] at h
  have hdiv := div_le_div_of_nonneg_right h hn.le
  rw [add_div, mul_div_cancel_left₀ _ hn.ne', Finset.sum_div] at hdiv
  exact hdiv

lemma infinitePlace_natCast_le {K : Type*} [Field K] [NumberField K]
    (w : InfinitePlace K) (m : ℕ) : w (m : K) ≤ (m : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    push_cast
    have htri : w ((k : K) + 1) ≤ w (k : K) + w (1 : K) := w.val.add_le _ _
    rw [map_one] at htri
    linarith

lemma infinitePlace_neg_natCast_le {K : Type*} [Field K] [NumberField K]
    (w : InfinitePlace K) (m : ℕ) : w (-(m : K)) ≤ (m : ℝ) := by
  have hneg : w (-(m : K)) = w (m : K) := w.val.map_neg _
  rw [hneg]
  exact infinitePlace_natCast_le w m

lemma finitePlace_mk_maximalIdeal {K : Type*} [Field K] [NumberField K] (v : FinitePlace K) :
    FinitePlace.mk v.maximalIdeal = v := by
  change FinitePlace.equivHeightOneSpectrum.symm (FinitePlace.equivHeightOneSpectrum v) = v
  exact FinitePlace.equivHeightOneSpectrum.symm_apply_apply v

lemma heightOne_valuation_le_one_iff_finitePlace_le_one {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (x : K) :
    v.maximalIdeal.valuation K x ≤ 1 ↔ v x ≤ 1 := by
  have hnorm :
      v x =
        (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v.maximalIdeal)
          (v.maximalIdeal.valuation K x) : ℝ) := by
    conv_lhs => rw [← finitePlace_mk_maximalIdeal v]
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  rw [hnorm, ← (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal)).le_iff_le,
    map_one, ← NNReal.coe_le_coe, NNReal.coe_one]

lemma exists_ringOfIntegers_of_forall_finitePlace_le_one {K : Type*} [Field K] [NumberField K]
    {x : K} (h : ∀ v : FinitePlace K, v x ≤ 1) :
    ∃ r : 𝓞 K, (algebraMap (𝓞 K) K r) = x := by
  have hval : ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p.valuation K x ≤ 1 := by
    intro p
    have hv := h (FinitePlace.mk p)
    have hmk : (FinitePlace.mk p).maximalIdeal = p := by
      change FinitePlace.equivHeightOneSpectrum (FinitePlace.equivHeightOneSpectrum.symm p) = p
      exact FinitePlace.equivHeightOneSpectrum.apply_symm_apply p
    have hiff := heightOne_valuation_le_one_iff_finitePlace_le_one (FinitePlace.mk p) x
    rw [hmk] at hiff
    exact hiff.mpr hv
  exact IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x hval

lemma sum_posLog_finitePlace_le_logHeight₁ {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (y : K) :
    (∑ v ∈ S, Real.posLog (v y)) ≤ Height.logHeight₁ y := by
  by_cases hy : y = 0
  · subst hy
    have h0 : (∑ v ∈ S, Real.posLog (v (0 : K))) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [map_zero, Real.posLog_zero]
    rw [h0]
    exact Height.zero_le_logHeight₁ 0
  · have hsupp : (fun v : FinitePlace K => Real.posLog (v y)).HasFiniteSupport := by
      refine (FinitePlace.hasFiniteMulSupport hy).subset fun v hv => ?_
      rw [Function.mem_support] at hv
      rw [Function.mem_mulSupport]
      intro h1; apply hv; rw [h1, Real.posLog_one]
    let T := hsupp.toFinset
    have hsub :
        ∑ v ∈ S, Real.posLog (v y) ≤ ∑ v ∈ S ∪ T, Real.posLog (v y) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun _ _ _ => Real.posLog_nonneg
    have heq :
        (∑ᶠ v : FinitePlace K, Real.posLog (v y)) = ∑ v ∈ S ∪ T, Real.posLog (v y) := by
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      exact Finset.mem_coe.mpr (Finset.mem_union_right S (hsupp.mem_toFinset.mpr hv))
    have hinf_nn : 0 ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w y) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    rw [NumberField.logHeight₁_eq y, heq]
    linarith

lemma absoluteLogHeight_le_of_forall_finitePlace_le_one {K : Type*} [Field K] [NumberField K]
    {x : K} (hfin : ∀ v : FinitePlace K, v x ≤ 1)
    {B : ℝ} (hB_nn : 0 ≤ B) (hinf : ∀ w : InfinitePlace K, w x ≤ Real.exp B) :
    absoluteLogHeight x ≤ B := by
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
  unfold absoluteLogHeight
  rw [div_le_iff₀ hn_pos, NumberField.logHeight₁_eq x]
  have hfin0 : (∑ᶠ v : FinitePlace K, Real.posLog (v x)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v x)]
    exact hfin v
  rw [hfin0, add_zero]
  have hpt : ∀ w : InfinitePlace K, Real.posLog (w x) ≤ B := by
    intro w
    simp only [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]
    refine max_le hB_nn ?_
    by_cases hwx : w x = 0
    · rw [hwx, Real.log_zero]; exact hB_nn
    · have hpos : 0 < w x := lt_of_le_of_ne (apply_nonneg w x) (Ne.symm hwx)
      have h := Real.log_le_log hpos (hinf w)
      rwa [Real.log_exp] at h
  calc
    (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x))
      ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * B :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) (Nat.cast_nonneg _)
    _ = (∑ w : InfinitePlace K, (w.mult : ℝ)) * B := (Finset.sum_mul _ _ _).symm
    _ = B * (Module.finrank ℚ K : ℝ) := by
        have hmult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (Module.finrank ℚ K : ℝ) := by
          exact_mod_cast (InfinitePlace.sum_mult_eq (K := K))
        rw [hmult, mul_comm]

/-! ## Section 2: Exact Finite-Place Valuations (`ordPlace`) and Prime-Unit Fractional Ideals -/

/-- Exact integer prime-ideal order `ord_v(γ) ∈ ℤ` of `γ : K` at a finite place `v : FinitePlace K`. -/
noncomputable def ordPlace {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (γ : K) : ℤ :=
  FractionalIdeal.count K v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ γ)

lemma fractionalIdeal_count_coe_eq_multiplicity {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) =
      (multiplicity v.asIdeal I : ℤ) := by
  rw [FractionalIdeal.count_coe K v hI]
  congr 1
  rw [Ideal.count_associates_factors_eq hI v.isPrime v.ne_bot]
  have hem := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible hI
  rw [normalize_eq] at hem
  exact (multiplicity_eq_of_emultiplicity_eq_some hem).symm

/-- For every nonzero `z ∈ K` and finite place `v : FinitePlace K`,
`v z = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-FractionalIdeal.count K v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ z))`. -/
lemma finitePlace_eq_absNorm_zpow_neg_count {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {z : K} (hz : z ≠ 0) :
    v z =
      (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
        (-FractionalIdeal.count K v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ z)) := by
  obtain ⟨a, b, hb_mem, hz_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) z
  have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
  have hz_div : z = (a : K) / (b : K) := by
    simpa [RingOfIntegers.coe_eq_algebraMap] using hz_eq.symm
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hz
    rw [hz_div, ha0, RingOfIntegers.coe_eq_algebraMap, map_zero, zero_div]
  have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
  let m_a : ℕ := multiplicity v.maximalIdeal.asIdeal (Ideal.span {a})
  let m_b : ℕ := multiplicity v.maximalIdeal.asIdeal (Ideal.span {b})
  have hva : v (a : K) = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-(m_a : ℤ)) := by
    have hma := FinitePlace.apply_mul_absNorm_pow_eq_one v ha_ne
    rw [zpow_neg, zpow_natCast]
    apply mul_right_cancel₀ (pow_pos hN_pos m_a).ne'
    rw [inv_mul_cancel₀ (pow_pos hN_pos m_a).ne']
    exact hma
  have hvb : v (b : K) = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-(m_b : ℤ)) := by
    have hmb := FinitePlace.apply_mul_absNorm_pow_eq_one v hb_ne
    rw [zpow_neg, zpow_natCast]
    apply mul_right_cancel₀ (pow_pos hN_pos m_b).ne'
    rw [inv_mul_cancel₀ (pow_pos hN_pos m_b).ne']
    exact hmb
  have hspan_div :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ z =
        ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          (((Ideal.span {b} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
    rw [hz_div, map_div₀, div_eq_mul_inv]
    have hca : FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) =
        ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [RingOfIntegers.coe_eq_algebraMap, FractionalIdeal.coeIdeal_span_singleton]
    have hcb : FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K) =
        ((Ideal.span {b} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [RingOfIntegers.coe_eq_algebraMap, FractionalIdeal.coeIdeal_span_singleton]
    rw [hca, hcb]
  have hIa_ne : (Ideal.span {a} : Ideal (𝓞 K)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact ha_ne
  have hIb_ne : (Ideal.span {b} : Ideal (𝓞 K)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact hb_ne
  have hcount :
      FractionalIdeal.count K v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ z) =
        (m_a : ℤ) - (m_b : ℤ) := by
    rw [hspan_div,
      FractionalIdeal.count_mul K v.maximalIdeal
        (FractionalIdeal.coeIdeal_ne_zero.mpr hIa_ne)
        (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hIb_ne)),
      FractionalIdeal.count_inv,
      fractionalIdeal_count_coe_eq_multiplicity v.maximalIdeal hIa_ne,
      fractionalIdeal_count_coe_eq_multiplicity v.maximalIdeal hIb_ne,
      sub_eq_add_neg]
  rw [hcount, hz_div, map_div₀, hva, hvb, ← zpow_sub₀ hN_pos.ne']
  congr 1
  ring

lemma finitePlace_eq_absNorm_zpow_neg_ordPlace {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {γ : K} (hγ : γ ≠ 0) :
    v γ = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-ordPlace v γ) :=
  finitePlace_eq_absNorm_zpow_neg_count v hγ

lemma finitePlace_le_one_iff_ordPlace_nonneg {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {γ : K} (hγ : γ ≠ 0) :
    v γ ≤ 1 ↔ 0 ≤ ordPlace v γ := by
  rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hγ]
  have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have h1 : 1 < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-ordPlace v γ) :=
      one_lt_zpow₀ hgt (by omega)
    linarith
  · intro h
    exact zpow_le_one_of_nonpos₀ hgt.le (by omega)

/-- The real finite-place absolute value reverses the intrinsic integral valuation order. -/
lemma finitePlace_le_iff_ordPlace_ge {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    v x ≤ v y ↔ ordPlace v y ≤ ordPlace v x := by
  rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hx,
    finitePlace_eq_absNorm_zpow_neg_ordPlace v hy,
    zpow_le_zpow_iff_right₀ (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)]
  omega

/-- A nonzero element has unit absolute value exactly when its intrinsic valuation is zero. -/
lemma finitePlace_eq_one_iff_ordPlace_eq_zero {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    v x = 1 ↔ ordPlace v x = 0 := by
  rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hx]
  have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  rw [zpow_eq_one_iff_right₀ (zero_le_one.trans hgt.le) hgt.ne', neg_eq_zero]

lemma ordPlace_eq_zero_of_finitePlace_eq_one {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx : v x = 1) : ordPlace v x = 0 := by
  have hn : x ≠ 0 := by intro h; rw [h, map_zero] at hx; norm_num at hx
  exact (finitePlace_eq_one_iff_ordPlace_eq_zero v hn).mp hx

lemma ordPlace_mul {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordPlace v (x * y) = ordPlace v x + ordPlace v y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have h1 := finitePlace_eq_absNorm_zpow_neg_ordPlace v hxy
  rw [map_mul, finitePlace_eq_absNorm_zpow_neg_ordPlace v hx,
    finitePlace_eq_absNorm_zpow_neg_ordPlace v hy,
    ← zpow_add₀ (zero_lt_one.trans hgt).ne'] at h1
  have hinj := (zpow_right_inj₀ (zero_lt_one.trans hgt) hgt.ne').mp h1.symm
  omega

lemma ordPlace_div {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordPlace v (x / y) = ordPlace v x - ordPlace v y := by
  have h := ordPlace_mul v (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  omega

lemma ordPlace_pow {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    ordPlace v (x ^ n) = (n : ℤ) * ordPlace v x := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    have hv1 : v (1 : K) = 1 := map_one v
    rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v one_ne_zero] at hv1
    have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    exact neg_eq_zero.mp ((zpow_eq_one_iff_right₀ (zero_le_one.trans hgt.le) hgt.ne').mp hv1)
  | succ k ih =>
    rw [pow_succ, ordPlace_mul v (pow_ne_zero k hx) hx, ih]
    push_cast; ring

lemma ordPlace_intCast_nonneg {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {m : ℤ} (hm : m ≠ 0) :
    0 ≤ ordPlace v (m : K) := by
  have hmK : (m : K) ≠ 0 := Int.cast_ne_zero.mpr hm
  rw [← finitePlace_le_one_iff_ordPlace_nonneg v hmK]
  have hcoe : (m : K) = (((m : 𝓞 K) : K)) := by simp
  rw [hcoe, ← FinitePlace.norm_embedding_eq, NumberField.RingOfIntegers.coe_eq_algebraMap]
  exact FinitePlace.norm_le_one K v.maximalIdeal (m : 𝓞 K)

lemma exists_place_uniformizer {K : Type*} [Field K] [NumberField K] (v : FinitePlace K) :
    ∃ π : K, π ≠ 0 ∧ ordPlace v π = 1 := by
  let π : K := (v.maximalIdeal.valuation_exists_uniformizer K).choose
  have hπ : v.maximalIdeal.valuation K π = ↑(Multiplicative.ofAdd (-1 : ℤ)) :=
    (v.maximalIdeal.valuation_exists_uniformizer K).choose_spec
  have hπ_ne : π ≠ 0 := by
    intro h0; rw [h0, Valuation.map_zero] at hπ; exact WithZero.coe_ne_zero hπ.symm
  refine ⟨π, hπ_ne, ?_⟩
  have hnorm :
      v π =
        (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v.maximalIdeal)
          (v.maximalIdeal.valuation K π) : ℝ) := by
    conv_lhs => rw [← finitePlace_mk_maximalIdeal v]
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  rw [hπ] at hnorm
  have hto :
      (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v.maximalIdeal)
        (↑(Multiplicative.ofAdd (-1 : ℤ)) : ℤᵐ⁰) : ℝ) =
        ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (-1 : ℤ) := by
    have hnn : (↑(Multiplicative.ofAdd (-1 : ℤ)) : ℤᵐ⁰) ≠ 0 := WithZero.coe_ne_zero
    rw [WithZeroMulInt.toNNReal_neg_apply _ hnn]
    push_cast
    have hlog1 : WithZero.log (↑(Multiplicative.ofAdd (1 : ℤ)) : ℤᵐ⁰) = 1 := rfl
    simp [hlog1]
  rw [hto, finitePlace_eq_absNorm_zpow_neg_ordPlace v hπ_ne] at hnorm
  have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hinj := (zpow_right_inj₀ (zero_lt_one.trans hgt) hgt.ne').mp hnorm
  omega

lemma max_zero_neg_ordPlace_mul_log_eq_posLog {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {y : K} (hy : y ≠ 0) :
    ((max (0 : ℤ) (-ordPlace v y) : ℤ) : ℝ) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) =
      Real.posLog (v y) := by
  have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
  rw [Real.posLog_def, Pi.sup_apply, Pi.zero_apply,
    finitePlace_eq_absNorm_zpow_neg_ordPlace v hy, Real.log_zpow]
  rcases le_or_gt (0 : ℤ) (-ordPlace v y) with h | h
  · have hr : (0 : ℝ) ≤ ((-ordPlace v y : ℤ) : ℝ) := by exact_mod_cast h
    rw [max_eq_right h, max_eq_right (mul_nonneg hr hlog_nn)]
  · have hr : ((-ordPlace v y : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h.le
    rw [max_eq_left h.le, max_eq_left (mul_nonpos_of_nonpos_of_nonneg hr hlog_nn)]
    simp

/-- Unit in `(FractionalIdeal (𝓞 K)⁰ K)ˣ` attached to a finite place `v : FinitePlace K`. -/
noncomputable def primeUnitIdeal {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (v.maximalIdeal.asIdeal : FractionalIdeal (𝓞 K)⁰ K)
    (FractionalIdeal.coeIdeal_ne_zero.mpr v.maximalIdeal.ne_bot)

lemma primeUnitIdeal_coe {K : Type*} [Field K] [NumberField K] (v : FinitePlace K) :
    ((primeUnitIdeal v : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (v.maximalIdeal.asIdeal : FractionalIdeal (𝓞 K)⁰ K) :=
  rfl

lemma count_prod_primeUnitIdeal_zpow {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (e : FinitePlace K → ℤ) (v : FinitePlace K) :
    FractionalIdeal.count K v.maximalIdeal
      (((∏ u ∈ S, (primeUnitIdeal u) ^ (e u) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K)) =
      if v ∈ S then e v else 0 := by
  induction S using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, Units.val_one, FractionalIdeal.count_one (R := 𝓞 K)]
    simp
  | cons u T hu ih =>
    rw [Finset.prod_cons, Units.val_mul,
      FractionalIdeal.count_mul K v.maximalIdeal (Units.ne_zero _) (Units.ne_zero _),
      ih, Units.val_zpow_eq_zpow_val, primeUnitIdeal_coe, FractionalIdeal.count_zpow]
    by_cases hv : v = u
    · subst hv
      simp [hu, FractionalIdeal.count_self]
    · have hmax_ne : u.maximalIdeal ≠ v.maximalIdeal := fun h =>
        hv ((FinitePlace.mk_maximalIdeal v).symm.trans
          (h.symm ▸ FinitePlace.mk_maximalIdeal u))
      rw [FractionalIdeal.count_maximal_coprime K v.maximalIdeal hmax_ne, mul_zero, zero_add]
      simp [hv]

lemma absNorm_prod_primeUnitIdeal_zpow {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (e : FinitePlace K → ℤ) :
    ((FractionalIdeal.absNorm
      (((∏ u ∈ S, (primeUnitIdeal u) ^ (e u) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K)) : ℚ) : ℝ) =
      Real.exp (∑ u ∈ S, (e u : ℝ) * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) := by
  rw [Units.coe_prod, map_prod, Rat.cast_prod, Real.exp_sum]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [Units.val_zpow_eq_zpow_val, primeUnitIdeal_coe, map_zpow₀,
    FractionalIdeal.coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast]
  have hN_pos : (0 : ℝ) < (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm u.maximalIdeal))
  rw [mul_comm (e u : ℝ), Real.exp_mul, Real.exp_log hN_pos, Real.rpow_intCast]

/-- Product-Formula total log-variation identity for any nonzero `y ∈ K`:
`(∑ w : InfinitePlace K, w.mult * |log (w y)|) + (∑ v ∈ S, |log (v y)|) = 2 * logHeight₁ y`
whenever `S` contains all finite places with `v y ≠ 1`. -/
lemma sum_abs_log_places_eq_two_mul_logHeight₁ {K : Type*} [Field K] [NumberField K]
    {y : K} (hy : y ≠ 0) (S : Finset (FinitePlace K))
    (hS : ∀ v : FinitePlace K, v y ≠ 1 → v ∈ S) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)|) +
      (∑ v ∈ S, |Real.log (v y)|) = 2 * Height.logHeight₁ y := by
  have hpf_prod := NumberField.prod_abs_eq_one hy
  have hfin_supp : (fun v : FinitePlace K => v y).mulSupport ⊆ (S : Set (FinitePlace K)) :=
    fun v hv => hS v hv
  have hfinprod_eq : (∏ᶠ v : FinitePlace K, v y) = ∏ v ∈ S, v y :=
    finprod_eq_prod_of_mulSupport_subset _ hfin_supp
  rw [hfinprod_eq] at hpf_prod
  have hw_pos : ∀ w : InfinitePlace K, 0 < w y := fun w => InfinitePlace.pos_iff.mpr hy
  have hv_pos : ∀ v : FinitePlace K, 0 < v y := fun v => FinitePlace.pos_iff.mpr hy
  have hprod_inf_pos : 0 < ∏ w : InfinitePlace K, w y ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hw_pos w) _
  have hprod_fin_pos : 0 < ∏ v ∈ S, v y := Finset.prod_pos fun v _ => hv_pos v
  have hlog_pf :
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) +
        (∑ v ∈ S, Real.log (v y)) = 0 := by
    have h1 := congrArg Real.log hpf_prod
    rw [Real.log_one, Real.log_mul hprod_inf_pos.ne' hprod_fin_pos.ne',
      Real.log_prod (fun w _ => (pow_pos (hw_pos w) _).ne'),
      Real.log_prod (fun v _ => (hv_pos v).ne')] at h1
    simpa [Real.log_pow] using h1
  have hposLog_id : ∀ u : ℝ, 0 < u → |Real.log u| + Real.log u = 2 * Real.posLog u := by
    intro u hu
    rw [Real.posLog_eq_log_max_one hu.le]
    by_cases h1 : 1 ≤ u
    · rw [max_eq_right h1, abs_of_nonneg (Real.log_nonneg h1)]
      ring
    · push Not at h1
      rw [max_eq_left h1.le, Real.log_one, abs_of_nonpos (Real.log_nonpos hu.le h1.le)]
      ring
  have hLH : Height.logHeight₁ y =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w y)) +
        (∑ v ∈ S, Real.posLog (v y)) := by
    rw [NumberField.logHeight₁_eq y]
    congr 1
    refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
    rw [Function.mem_support] at hv
    refine Finset.mem_coe.mpr (hS v fun h1 => ?_)
    apply hv; rw [h1, Real.posLog_one]
  have hinf_two :
      (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)|) +
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) =
          2 * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w y) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h2 := congrArg (fun t : ℝ => (w.mult : ℝ) * t) (hposLog_id (w y) (hw_pos w))
    nlinarith [h2]
  have hfin_two :
      (∑ v ∈ S, |Real.log (v y)|) + (∑ v ∈ S, Real.log (v y)) =
        2 * ∑ v ∈ S, Real.posLog (v y) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => hposLog_id (v y) (hv_pos v)
  linarith [hlog_pf, hLH, hinf_two, hfin_two]

/-! ## Section 3: `S`-Integrality, `S`-Units, Siegel Conductor & Base Change (`K ⊆ L`) -/

/-- An element `x : K` is `S`-integral (`x ∈ 𝓞_{K, S}`) if `v x ≤ 1` at every finite place
`v ∉ S`. -/
def IsSIntegral {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (x : K) : Prop :=
  ∀ v : FinitePlace K, v ∉ S → v x ≤ 1

/-- An element `x : K` is an `S`-unit (`x ∈ 𝓞_{K, S}ˣ`) if `x ≠ 0` and `v x = 1` at every finite
place `v ∉ S`. -/
def IsSUnit {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (x : K) : Prop :=
  x ≠ 0 ∧ ∀ v : FinitePlace K, v ∉ S → v x = 1

/-- Normalized Siegel logarithmic conductor
`r_K(S) = (∑_{v ∈ S} log N(v)) / [K : ℚ]` of a finite set of finite places `S`. -/
noncomputable def siegelLogConductor {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) / (Module.finrank ℚ K : ℝ)

lemma siegelLogConductor_nonneg {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) : 0 ≤ siegelLogConductor S := by
  refine div_nonneg (Finset.sum_nonneg fun v _ => Real.log_nonneg ?_) (finrank_rat_cast_pos K).le
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le

lemma siegelLogConductor_union_le {K : Type*} [Field K] [NumberField K]
    (S₁ S₂ : Finset (FinitePlace K)) :
    siegelLogConductor (S₁ ∪ S₂) ≤ siegelLogConductor S₁ + siegelLogConductor S₂ := by
  unfold siegelLogConductor
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (finrank_rat_cast_pos K).le
  have hnn : 0 ≤ ∑ v ∈ S₁ ∩ S₂, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    refine Finset.sum_nonneg fun v _ => Real.log_nonneg ?_
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hu := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂)
    (f := fun v : FinitePlace K => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
  linarith

lemma IsSIntegral.mono {K : Type*} [Field K] [NumberField K]
    {S₁ S₂ : Finset (FinitePlace K)} (hsub : S₁ ⊆ S₂) {x : K} (hx : IsSIntegral S₁ x) :
    IsSIntegral S₂ x :=
  fun v hv => hx v fun h1 => hv (hsub h1)

lemma IsSIntegral.zero {K : Type*} [Field K] [NumberField K] (S : Finset (FinitePlace K)) :
    IsSIntegral S (0 : K) :=
  fun v _ => by rw [map_zero]; exact zero_le_one

lemma IsSIntegral.one {K : Type*} [Field K] [NumberField K] (S : Finset (FinitePlace K)) :
    IsSIntegral S (1 : K) :=
  fun v _ => by rw [map_one]

lemma IsSIntegral.neg {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSIntegral S x) :
    IsSIntegral S (-x) :=
  fun v hv => by rw [map_neg_eq_map]; exact hx v hv

lemma IsSIntegral.add {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x y : K} (hx : IsSIntegral S x) (hy : IsSIntegral S y) :
    IsSIntegral S (x + y) :=
  fun v hv => (FinitePlace.add_le v x y).trans (max_le (hx v hv) (hy v hv))

lemma IsSIntegral.sub {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x y : K} (hx : IsSIntegral S x) (hy : IsSIntegral S y) :
    IsSIntegral S (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma IsSIntegral.mul {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x y : K} (hx : IsSIntegral S x) (hy : IsSIntegral S y) :
    IsSIntegral S (x * y) :=
  fun v hv => by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (hy v hv) (apply_nonneg v x)).trans (by simpa using hx v hv)

lemma IsSIntegral.pow {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSIntegral S x) (n : ℕ) :
    IsSIntegral S (x ^ n) :=
  fun v hv => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg v x) (hx v hv)

lemma IsSIntegral.ringOfIntegers_coe {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (a : 𝓞 K) :
    IsSIntegral S (a : K) := by
  intro v _
  rw [← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
  exact FinitePlace.norm_le_one K v.maximalIdeal a

lemma IsSIntegral.natCast {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (n : ℕ) :
    IsSIntegral S (n : K) := by
  have h : (n : K) = ((n : 𝓞 K) : K) := by simp
  rw [h]; exact IsSIntegral.ringOfIntegers_coe S (n : 𝓞 K)

lemma IsSIntegral.intCast {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (z : ℤ) :
    IsSIntegral S (z : K) := by
  have h : (z : K) = ((z : 𝓞 K) : K) := by simp
  rw [h]; exact IsSIntegral.ringOfIntegers_coe S (z : 𝓞 K)

lemma IsSIntegral.finset_sum {K ι : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} (I : Finset ι) {f : ι → K}
    (hf : ∀ i ∈ I, IsSIntegral S (f i)) :
    IsSIntegral S (∑ i ∈ I, f i) := by
  induction I using Finset.cons_induction with
  | empty => simp [IsSIntegral.zero]
  | cons a T ha ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a T)).add
      (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

lemma IsSIntegral.finset_prod {K ι : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} (I : Finset ι) {f : ι → K}
    (hf : ∀ i ∈ I, IsSIntegral S (f i)) :
    IsSIntegral S (∏ i ∈ I, f i) := by
  induction I using Finset.cons_induction with
  | empty => simp [IsSIntegral.one]
  | cons a T ha ih =>
    rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self a T)).mul
      (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

lemma IsSUnit.mono {K : Type*} [Field K] [NumberField K]
    {S₁ S₂ : Finset (FinitePlace K)} (hsub : S₁ ⊆ S₂) {x : K} (hx : IsSUnit S₁ x) :
    IsSUnit S₂ x :=
  ⟨hx.1, fun v hv => hx.2 v fun h1 => hv (hsub h1)⟩

lemma IsSUnit.isSIntegral {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSUnit S x) :
    IsSIntegral S x :=
  fun v hv => (hx.2 v hv).le

lemma IsSUnit.one {K : Type*} [Field K] [NumberField K] (S : Finset (FinitePlace K)) :
    IsSUnit S (1 : K) :=
  ⟨one_ne_zero, fun v _ => map_one v⟩

lemma IsSUnit.neg {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSUnit S x) :
    IsSUnit S (-x) :=
  ⟨neg_ne_zero.mpr hx.1, fun v hv => by rw [map_neg_eq_map]; exact hx.2 v hv⟩

lemma IsSUnit.mul {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x y : K} (hx : IsSUnit S x) (hy : IsSUnit S y) :
    IsSUnit S (x * y) :=
  ⟨mul_ne_zero hx.1 hy.1, fun v hv => by rw [map_mul, hx.2 v hv, hy.2 v hv, mul_one]⟩

lemma IsSUnit.inv {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSUnit S x) :
    IsSUnit S (x⁻¹) :=
  ⟨inv_ne_zero hx.1, fun v hv => by rw [map_inv₀, hx.2 v hv, inv_one]⟩

lemma IsSUnit.div {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x y : K} (hx : IsSUnit S x) (hy : IsSUnit S y) :
    IsSUnit S (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv

lemma IsSUnit.pow {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSUnit S x) (n : ℕ) :
    IsSUnit S (x ^ n) :=
  ⟨pow_ne_zero n hx.1, fun v hv => by rw [map_pow, hx.2 v hv, one_pow]⟩

lemma IsSUnit.of_mul_isSUnit {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x y : K}
    (hx : IsSIntegral S x) (hy : IsSIntegral S y) (hxy : IsSUnit S (x * y)) :
    IsSUnit S x ∧ IsSUnit S y := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy.1
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy.1
  refine ⟨⟨hx0, fun v hv => ?_⟩, ⟨hy0, fun v hv => ?_⟩⟩
  · have hmul : v x * v y = 1 := by rw [← map_mul]; exact hxy.2 v hv
    have hx_le : v x ≤ 1 := hx v hv
    have hy_le : v y ≤ 1 := hy v hv
    have hy_pos : 0 < v y := FinitePlace.pos_iff.mpr hy0
    nlinarith
  · have hmul : v x * v y = 1 := by rw [← map_mul]; exact hxy.2 v hv
    have hx_le : v x ≤ 1 := hx v hv
    have hy_le : v y ≤ 1 := hy v hv
    have hx_pos : 0 < v x := FinitePlace.pos_iff.mpr hx0
    nlinarith

lemma IsSUnit.of_finset_prod_isSUnit {K ι : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {I : Finset ι} {f : ι → K}
    (hf : ∀ i ∈ I, IsSIntegral S (f i)) (hprod : IsSUnit S (∏ i ∈ I, f i)) :
    ∀ i ∈ I, IsSUnit S (f i) := by
  induction I using Finset.cons_induction with
  | empty =>
    intro i hi; exact False.elim (Finset.notMem_empty i hi)
  | cons a T ha ih =>
    rw [Finset.prod_cons] at hprod
    have hT_int : IsSIntegral S (∏ b ∈ T, f b) :=
      IsSIntegral.finset_prod T fun b hb => hf b (Finset.mem_cons_of_mem hb)
    obtain ⟨ha_u, hT_u⟩ :=
      IsSUnit.of_mul_isSUnit (hf a (Finset.mem_cons_self a T)) hT_int hprod
    intro i hi
    rcases Finset.mem_cons.mp hi with rfl | hiT
    · exact ha_u
    · exact ih (fun b hb => hf b (Finset.mem_cons_of_mem hb)) hT_u i hiT

/-- Finite set of finite places where a nonzero element `x : K` fails to be a unit (`v x ≠ 1`). -/
noncomputable def sUnitSupport {K : Type*} [Field K] [NumberField K]
    (x : K) (hx : x ≠ 0) : Finset (FinitePlace K) :=
  (FinitePlace.hasFiniteMulSupport hx).toFinset

lemma mem_sUnitSupport_iff {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) (v : FinitePlace K) :
    v ∈ sUnitSupport x hx ↔ v x ≠ 1 := by
  unfold sUnitSupport
  exact (FinitePlace.hasFiniteMulSupport hx).mem_toFinset

lemma isSUnit_sUnitSupport {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) :
    IsSUnit (sUnitSupport x hx) x :=
  ⟨hx, fun v hv => by_contra fun hne => hv ((mem_sUnitSupport_iff hx v).mpr hne)⟩

lemma ordPlace_eq_zero_of_notMem_sUnitSupport {K : Type*} [Field K] [NumberField K]
    {γ : K} (hγ : γ ≠ 0) {v : FinitePlace K} (hv : v ∉ sUnitSupport γ hγ) :
    ordPlace v γ = 0 := by
  have hv1 : v γ = 1 := by_contra fun hne => hv ((mem_sUnitSupport_iff hγ v).mpr hne)
  rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hγ] at hv1
  have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  exact neg_eq_zero.mp ((zpow_eq_one_iff_right₀ (zero_le_one.trans hgt.le) hgt.ne').mp hv1)

/-- Any nonzero `x : K` has `siegelLogConductor (sUnitSupport x hx) ≤ 2 * absoluteLogHeight x`. -/
lemma siegelLogConductor_sUnitSupport_le {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) :
    siegelLogConductor (sUnitSupport x hx) ≤ 2 * absoluteLogHeight x := by
  let S := sUnitSupport x hx
  have hpt :
      ∀ v ∈ S,
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
          Real.posLog (v x) + Real.posLog (v (x⁻¹)) := by
    intro v hv
    have hv_ne : v x ≠ 1 := (mem_sUnitSupport_iff hx v).mp hv
    have hv_eq := finitePlace_eq_absNorm_zpow_neg_count v hx
    set ord_v : ℤ :=
      FractionalIdeal.count K v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ x)
    change v x = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-ord_v) at hv_eq
    have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Real.log_nonneg hgt.le
    have hord_ne : ord_v ≠ 0 := by
      intro h0; apply hv_ne; rw [hv_eq, h0, neg_zero, zpow_zero]
    rcases lt_or_gt_of_ne hord_ne with hneg | hpos
    · have hk : (1 : ℝ) ≤ (-ord_v : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -ord_v by omega)
      have hvx_gt1 : 1 ≤ v x := by
        rw [hv_eq]; exact one_le_zpow₀ hgt.le (by omega)
      have hpos1 : Real.posLog (v x) =
          (-ord_v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        rw [Real.posLog_eq_log_max_one (apply_nonneg v x), max_eq_right hvx_gt1,
          hv_eq, Real.log_zpow, Int.cast_neg]
      have hpos2 : 0 ≤ Real.posLog (v (x⁻¹)) := Real.posLog_nonneg
      nlinarith
    · have hk : (1 : ℝ) ≤ (ord_v : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ ord_v by omega)
      have hvinv_eq : v (x⁻¹) = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ ord_v := by
        rw [map_inv₀, hv_eq, ← zpow_neg, neg_neg]
      have hvinv_gt1 : 1 ≤ v (x⁻¹) := by
        rw [hvinv_eq]; exact one_le_zpow₀ hgt.le (by omega)
      have hpos2 : Real.posLog (v (x⁻¹)) =
          (ord_v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        rw [Real.posLog_eq_log_max_one (apply_nonneg v _), max_eq_right hvinv_gt1,
          hvinv_eq, Real.log_zpow]
      have hpos1 : 0 ≤ Real.posLog (v x) := Real.posLog_nonneg
      nlinarith
  have hsum_le :
      (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        2 * Height.logHeight₁ x := by
    calc
      (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        ≤ ∑ v ∈ S, (Real.posLog (v x) + Real.posLog (v (x⁻¹))) := Finset.sum_le_sum hpt
      _ = (∑ v ∈ S, Real.posLog (v x)) + (∑ v ∈ S, Real.posLog (v (x⁻¹))) :=
          Finset.sum_add_distrib
      _ ≤ Height.logHeight₁ x + Height.logHeight₁ (x⁻¹) :=
          add_le_add (sum_posLog_finitePlace_le_logHeight₁ S x)
            (sum_posLog_finitePlace_le_logHeight₁ S (x⁻¹))
      _ = 2 * Height.logHeight₁ x := by rw [Height.logHeight₁_inv]; ring
  unfold siegelLogConductor absoluteLogHeight
  have hn_pos := finrank_rat_cast_pos K
  calc
    (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) / (Module.finrank ℚ K : ℝ)
      ≤ (2 * Height.logHeight₁ x) / (Module.finrank ℚ K : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hn_pos.le
    _ = 2 * (Height.logHeight₁ x / (Module.finrank ℚ K : ℝ)) := by ring

private lemma infinitePlace_max_one_le_mulHeight₁ {F : Type*} [Field F] [NumberField F]
    (w : InfinitePlace F) (y : F) :
    max (w y) 1 ≤ Height.mulHeight₁ y := by
  by_cases hy : y = 0
  · subst hy
    rw [map_zero, max_eq_right zero_le_one]
    exact Height.one_le_mulHeight₁ 0
  · rw [NumberField.mulHeight₁_eq y]
    have harch :
        max (w y) 1 ≤ ∏ u : InfinitePlace F, (max (u y) 1) ^ u.mult := by
      rw [← Finset.mul_prod_erase Finset.univ (fun u : InfinitePlace F => (max (u y) 1) ^ u.mult)
        (Finset.mem_univ w)]
      have h1 : max (w y) 1 ≤ (max (w y) 1) ^ w.mult := by
        simpa only [pow_one] using pow_le_pow_right₀ (le_max_right (w y) 1) InfinitePlace.mult_pos
      have h2 : (1 : ℝ) ≤ ∏ u ∈ Finset.univ.erase w, (max (u y) 1) ^ u.mult :=
        Finset.one_le_prod₀ fun u _ => one_le_pow₀ (le_max_right (u y) 1)
      exact h1.trans (le_mul_of_one_le_right
        (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _) h2)
    have hsupp : (fun v : FinitePlace F => max (v y) 1).HasFiniteMulSupport := by
      refine (FinitePlace.hasFiniteMulSupport hy).subset fun v hv => ?_
      rw [Function.mem_mulSupport] at hv ⊢
      intro h1; apply hv; rw [h1, max_self]
    have hfin : (1 : ℝ) ≤ ∏ᶠ v : FinitePlace F, max (v y) 1 := by
      rw [finprod_eq_prod_of_mulSupport_subset _
        (fun v hv => Finset.mem_coe.mpr (hsupp.mem_toFinset.mpr hv))]
      exact Finset.one_le_prod₀ fun v _ => le_max_right (v y) 1
    calc
      max (w y) 1 = max (w y) 1 * 1 := (mul_one _).symm
      _ ≤ (∏ u : InfinitePlace F, (max (u y) 1) ^ u.mult) *
            (∏ᶠ v : FinitePlace F, max (v y) 1) :=
          mul_le_mul harch hfin zero_le_one
            (Finset.prod_nonneg fun u _ => pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)

private lemma mulHeight₁_le_sq_of_nat_mul_integral {F : Type*} [Field F] [NumberField F]
    {x : F} (hx : x ≠ 0) {m : ℕ} (hm : m ≠ 0) {a : 𝓞 F} (ha : (m : F) * x = (a : F))
    {B : ℝ} (hB1 : 1 ≤ B) (hm_le : (m : ℝ) ≤ B)
    (hw_le : ∀ w : InfinitePlace F, max (w x) 1 ≤ B) :
    Height.mulHeight₁ x ≤ B ^ (2 * Module.finrank ℚ F) := by
  have hm_F : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have ha_ne : (a : F) ≠ 0 := by rw [← ha]; exact mul_ne_zero hm_F hx
  have hx_div : x = (a : F) / (m : F) := by
    rw [← ha, mul_div_cancel_left₀ _ hm_F]
  let t : Fin 2 → F := ![(a : F), (m : F)]
  have ht_ne : t ≠ 0 := Function.ne_iff.mpr ⟨1, by simp [t, hm_F]⟩
  have hmul_eq : Height.mulHeight₁ x = Height.mulHeight t := by
    rw [hx_div, Height.mulHeight₁_div_eq_mulHeight]
  rw [hmul_eq, NumberField.mulHeight_eq ht_ne]
  have hsupp_t : (fun v : FinitePlace F => ⨆ i : Fin 2, v (t i)).HasFiniteMulSupport := by
    refine Function.HasFiniteMulSupport.iSup fun i => ?_
    fin_cases i
    · exact FinitePlace.hasFiniteMulSupport ha_ne
    · exact FinitePlace.hasFiniteMulSupport hm_F
  have hfin_le1 : (∏ᶠ v : FinitePlace F, ⨆ i : Fin 2, v (t i)) ≤ 1 := by
    have hpt : ∀ v : FinitePlace F, (⨆ i : Fin 2, v (t i)) ≤ 1 := by
      intro v
      refine ciSup_le fun i => ?_
      fin_cases i
      · simp only [t, Fin.zero_eta, Matrix.cons_val_zero]
        exact IsSIntegral.ringOfIntegers_coe ∅ a v (Finset.notMem_empty v)
      · simp only [t, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact IsSIntegral.natCast ∅ m v (Finset.notMem_empty v)
    calc
      (∏ᶠ v : FinitePlace F, ⨆ i : Fin 2, v (t i))
        ≤ ∏ᶠ _v : FinitePlace F, (1 : ℝ) :=
          finprod_le_finprod₀ hsupp_t
            (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val t)
            (by simp [Function.HasFiniteMulSupport]) hpt
      _ = 1 := finprod_one
  have harch_pt : ∀ w : InfinitePlace F, (⨆ i : Fin 2, w (t i)) ≤ B ^ 2 := by
    intro w
    have hwm : w (m : F) = (m : ℝ) := InfinitePlace.map_natCast w m
    have hwa : w (a : F) = (m : ℝ) * w x := by
      rw [← ha, map_mul, hwm]
    have hsup : (⨆ i : Fin 2, w (t i)) ≤ (m : ℝ) * max (w x) 1 := by
      refine ciSup_le fun i => ?_
      fin_cases i
      · simp only [t, Fin.zero_eta, Matrix.cons_val_zero, hwa]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg m)
      · simp only [t, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hwm]
        calc
          (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
          _ ≤ (m : ℝ) * max (w x) 1 :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg m)
    calc
      (⨆ i : Fin 2, w (t i)) ≤ (m : ℝ) * max (w x) 1 := hsup
      _ ≤ B * B := mul_le_mul hm_le (hw_le w) (by positivity) (zero_le_one.trans hB1)
      _ = B ^ 2 := (sq B).symm
  have harch_prod :
      (∏ w : InfinitePlace F, (⨆ i : Fin 2, w (t i)) ^ w.mult) ≤
        B ^ (2 * Module.finrank ℚ F) := by
    calc
      (∏ w : InfinitePlace F, (⨆ i : Fin 2, w (t i)) ^ w.mult)
        ≤ ∏ w : InfinitePlace F, (B ^ 2) ^ w.mult := by
          refine Finset.prod_le_prod₀
            (fun w _ => pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass w.val t) _)
            fun w _ => pow_le_pow_left₀ (Real.iSup_nonneg_of_nonnegHomClass w.val t) (harch_pt w) _
      _ = (B ^ 2) ^ (Module.finrank ℚ F) := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
      _ = B ^ (2 * Module.finrank ℚ F) := (pow_mul B 2 _).symm
  calc
    (∏ w : InfinitePlace F, (⨆ i : Fin 2, w (t i)) ^ w.mult) *
        (∏ᶠ v : FinitePlace F, ⨆ i : Fin 2, v (t i))
      ≤ B ^ (2 * Module.finrank ℚ F) * 1 :=
        mul_le_mul harch_prod hfin_le1
          (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val t)
          (pow_nonneg (zero_le_one.trans hB1) _)
    _ = B ^ (2 * Module.finrank ℚ F) := mul_one _

/-- **Descent of Absolute Logarithmic Weil Height (`K ⊆ L`)**:
For any extension of algebraic number fields `K ⊆ L` (`[Algebra K L]`) and any `x : K`,
`absoluteLogHeight x ≤ 2 * (Module.finrank ℚ L : ℝ) * absoluteLogHeight (algebraMap K L x)`. -/
theorem absoluteLogHeight_le_baseChange {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (x : K) :
    absoluteLogHeight x ≤
      2 * (Module.finrank ℚ L : ℝ) * absoluteLogHeight (algebraMap K L x) := by
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, absoluteLogHeight_zero, absoluteLogHeight_zero, mul_zero]
  · have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    obtain ⟨m, hm, hm_le, hm_int_L⟩ := NumberField.exists_nat_le_mulHeight₁ (algebraMap K L x)
    have hm_int_K : IsIntegral ℤ ((m : K) * x) := by
      rcases hm_int_L with ⟨P, hP_monic, hP_eval⟩
      refine ⟨P, hP_monic, ?_⟩
      have hmap :
          Polynomial.eval₂ (algebraMap ℤ L) (algebraMap K L ((m : K) * x)) P =
            algebraMap K L (Polynomial.eval₂ (algebraMap ℤ K) ((m : K) * x) P) := by
        have hcomp : algebraMap ℤ L = (algebraMap K L).comp (algebraMap ℤ K) :=
          RingHom.ext_int _ _
        rw [hcomp, ← Polynomial.hom_eval₂]
      have hmul_map : (m : L) * algebraMap K L x = algebraMap K L ((m : K) * x) := by
        rw [map_mul, map_natCast]
      rw [hmul_map] at hP_eval
      exact (algebraMap K L).injective (by rw [← hmap, hP_eval, map_zero])
    let a : 𝓞 K := ⟨(m : K) * x, hm_int_K⟩
    have ha : (m : K) * x = (a : K) := rfl
    set B : ℝ := Height.mulHeight₁ (algebraMap K L x)
    have hB1 : 1 ≤ B := Height.one_le_mulHeight₁ _
    have hw_le : ∀ w : InfinitePlace K, max (w x) 1 ≤ B := by
      intro w
      obtain ⟨w_L, hw_L⟩ := InfinitePlace.comap_surjective (K := L) w
      have hwx : w x = w_L (algebraMap K L x) := by
        rw [← hw_L, InfinitePlace.comap_apply]
      rw [hwx]
      exact infinitePlace_max_one_le_mulHeight₁ w_L (algebraMap K L x)
    have hmul_le := mulHeight₁_le_sq_of_nat_mul_integral hx hm ha hB1 hm_le hw_le
    have hlog := Real.log_le_log (Height.mulHeight₁_pos x) hmul_le
    rw [← Height.logHeight₁_eq_log_mulHeight₁, Real.log_pow,
      ← Height.logHeight₁_eq_log_mulHeight₁] at hlog
    unfold absoluteLogHeight
    have hnK := finrank_rat_cast_pos K
    have hnL := finrank_rat_cast_pos L
    have hdiv := div_le_div_of_nonneg_right hlog hnK.le
    calc
      Height.logHeight₁ x / (Module.finrank ℚ K : ℝ)
        ≤ (((2 * Module.finrank ℚ K : ℕ) : ℝ) * Height.logHeight₁ (algebraMap K L x)) /
            (Module.finrank ℚ K : ℝ) := hdiv
      _ = 2 * Height.logHeight₁ (algebraMap K L x) := by
          push_cast; field_simp [hnK.ne']
      _ = 2 * (Module.finrank ℚ L : ℝ) *
            (Height.logHeight₁ (algebraMap K L x) / (Module.finrank ℚ L : ℝ)) := by
          field_simp [hnL.ne']

/-- **Ascent of Absolute Logarithmic Weil Height (`K ⊆ L`)**:
For any extension of algebraic number fields `K ⊆ L` (`[Algebra K L]`) and any `x : K`,
`absoluteLogHeight (algebraMap K L x) ≤ 2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight x`. -/
theorem absoluteLogHeight_baseChange_le {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (x : K) :
    absoluteLogHeight (algebraMap K L x) ≤
      2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight x := by
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, absoluteLogHeight_zero, absoluteLogHeight_zero, mul_zero]
  · have hxL : algebraMap K L x ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hx
    obtain ⟨m, hm, hm_le, hm_int_K⟩ := NumberField.exists_nat_le_mulHeight₁ x
    have hm_int_L : IsIntegral ℤ ((m : L) * algebraMap K L x) := by
      have hmap : (m : L) * algebraMap K L x = algebraMap K L ((m : K) * x) := by
        rw [map_mul, map_natCast]
      rw [hmap]
      rcases hm_int_K with ⟨P, hP_monic, hP_eval⟩
      refine ⟨P, hP_monic, ?_⟩
      have hcomp : algebraMap ℤ L = (algebraMap K L).comp (algebraMap ℤ K) :=
        RingHom.ext_int _ _
      rw [hcomp, ← Polynomial.hom_eval₂, hP_eval, map_zero]
    let aL : 𝓞 L := ⟨(m : L) * algebraMap K L x, hm_int_L⟩
    have haL : (m : L) * algebraMap K L x = (aL : L) := rfl
    set B : ℝ := Height.mulHeight₁ x
    have hB1 : 1 ≤ B := Height.one_le_mulHeight₁ x
    have hw_le : ∀ w_L : InfinitePlace L, max (w_L (algebraMap K L x)) 1 ≤ B := by
      intro w_L
      let w_K : InfinitePlace K := w_L.comap (algebraMap K L)
      have hwx : w_L (algebraMap K L x) = w_K x := rfl
      rw [hwx]
      exact infinitePlace_max_one_le_mulHeight₁ w_K x
    have hmul_le := mulHeight₁_le_sq_of_nat_mul_integral hxL hm haL hB1 hm_le hw_le
    have hlog := Real.log_le_log (Height.mulHeight₁_pos _) hmul_le
    rw [← Height.logHeight₁_eq_log_mulHeight₁, Real.log_pow,
      ← Height.logHeight₁_eq_log_mulHeight₁] at hlog
    unfold absoluteLogHeight
    have hnK := finrank_rat_cast_pos K
    have hnL := finrank_rat_cast_pos L
    have hdiv := div_le_div_of_nonneg_right hlog hnL.le
    calc
      Height.logHeight₁ (algebraMap K L x) / (Module.finrank ℚ L : ℝ)
        ≤ (((2 * Module.finrank ℚ L : ℕ) : ℝ) * Height.logHeight₁ x) /
            (Module.finrank ℚ L : ℝ) := hdiv
      _ = 2 * Height.logHeight₁ x := by
          push_cast; field_simp [hnL.ne']
      _ = 2 * (Module.finrank ℚ K : ℝ) *
            (Height.logHeight₁ x / (Module.finrank ℚ K : ℝ)) := by
          field_simp [hnK.ne']

/-- Restriction of a finite place `w : FinitePlace L` to `FinitePlace K` along `[Algebra K L]`. -/
noncomputable def restrictFinitePlace (K : Type*) {L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (w : FinitePlace L) : FinitePlace K :=
  FinitePlace.equivHeightOneSpectrum.symm
    ⟨w.maximalIdeal.asIdeal.under (𝓞 K),
      Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 L)) w.maximalIdeal.asIdeal,
      Ideal.under_ne_bot (𝓞 K) w.maximalIdeal.ne_bot⟩

lemma finitePlace_algebraMap_eq_pow_restrict {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (w : FinitePlace L) (x : K) :
    w (algebraMap K L x) =
      (restrictFinitePlace K w x) ^
        (w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
          w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)) := by
  let v_spec : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ⟨w.maximalIdeal.asIdeal.under (𝓞 K),
      Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 L)) w.maximalIdeal.asIdeal,
      Ideal.under_ne_bot (𝓞 K) w.maximalIdeal.ne_bot⟩
  have : w.maximalIdeal.asIdeal.LiesOver v_spec.asIdeal := ⟨rfl⟩
  have hw_eq : FinitePlace.equivHeightOneSpectrum.symm w.maximalIdeal = w :=
    FinitePlace.equivHeightOneSpectrum.symm_apply_apply w
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap v_spec w.maximalIdeal x
  rwa [hw_eq] at h

lemma restrictFinitePlace_ramification_mul_inertia_pos (K : Type*) {L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (w : FinitePlace L) :
    0 < w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
          w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K) := by
  let p : Ideal (𝓞 K) := w.maximalIdeal.asIdeal.under (𝓞 K)
  have : p.IsPrime := Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 L)) w.maximalIdeal.asIdeal
  have : w.maximalIdeal.asIdeal.LiesOver p := ⟨rfl⟩
  exact mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))

lemma finitePlace_algebraMap_le_one_iff {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (w : FinitePlace L) (x : K) :
    w (algebraMap K L x) ≤ 1 ↔ restrictFinitePlace K w x ≤ 1 := by
  rw [finitePlace_algebraMap_eq_pow_restrict]
  have hm_pos := restrictFinitePlace_ramification_mul_inertia_pos K w
  have hnn : 0 ≤ restrictFinitePlace K w x := apply_nonneg _ _
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    have hpow : 1 < (restrictFinitePlace K w x) ^
        (w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
          w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)) :=
      one_lt_pow₀ hgt hm_pos.ne'
    linarith
  · intro h
    exact pow_le_one₀ hnn h

lemma finitePlace_algebraMap_eq_one_iff {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (w : FinitePlace L) (x : K) :
    w (algebraMap K L x) = 1 ↔ restrictFinitePlace K w x = 1 := by
  rw [finitePlace_algebraMap_eq_pow_restrict]
  have hm_pos := restrictFinitePlace_ramification_mul_inertia_pos K w
  exact pow_eq_one_iff_of_nonneg (apply_nonneg _ _) hm_pos.ne'

lemma primeOver_int_ne_bot {L : Type*} [Field L] [NumberField L]
    {p_Z : Ideal ℤ} [p_Z.IsPrime] (hp_Z : p_Z ≠ ⊥) (Q : p_Z.primesOver (𝓞 L)) :
    Q.1 ≠ ⊥ := by
  intro hbot
  have hover : Q.1.under ℤ = p_Z := Q.2.2.over.symm
  rw [hbot] at hover
  apply hp_Z
  rw [← hover]
  exact Ideal.comap_bot_of_injective (algebraMap ℤ (𝓞 L))
    (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))

/-- All finite places of `L` lying above the rational prime ideal `v.maximalIdeal.asIdeal.under ℤ`. -/
noncomputable def rationalFiberFinitePlaces (L : Type*) {K : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] (v : FinitePlace K) :
    Finset (FinitePlace L) :=
  let p_Z : Ideal ℤ := v.maximalIdeal.asIdeal.under ℤ
  have : p_Z.IsPrime := Ideal.comap_isPrime (algebraMap ℤ (𝓞 K)) v.maximalIdeal.asIdeal
  have hp_Z : p_Z ≠ ⊥ := Ideal.under_ne_bot ℤ v.maximalIdeal.ne_bot
  (Finset.univ : Finset (p_Z.primesOver (𝓞 L))).image fun Q =>
    FinitePlace.equivHeightOneSpectrum.symm ⟨Q.1, Q.2.1, primeOver_int_ne_bot hp_Z Q⟩

/-- Lifted finite-place set `S_L = {w : FinitePlace L | restrictFinitePlace K w ∈ S}`. -/
noncomputable def liftFinitePlaceSet (L : Type*) {K : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (S : Finset (FinitePlace K)) : Finset (FinitePlace L) :=
  (S.biUnion (rationalFiberFinitePlaces L)).filter fun w => restrictFinitePlace K w ∈ S

lemma mem_liftFinitePlaceSet_iff {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    (S : Finset (FinitePlace K)) (w : FinitePlace L) :
    w ∈ liftFinitePlaceSet L S ↔ restrictFinitePlace K w ∈ S := by
  simp only [liftFinitePlaceSet, Finset.mem_filter, and_iff_right_iff_imp]
  intro hvS
  refine Finset.mem_biUnion.mpr ⟨restrictFinitePlace K w, hvS, ?_⟩
  let v := restrictFinitePlace K w
  have hv_max :
      v.maximalIdeal.asIdeal = w.maximalIdeal.asIdeal.under (𝓞 K) := by
    dsimp only [v, restrictFinitePlace]
    have h := FinitePlace.equivHeightOneSpectrum.apply_symm_apply
      ⟨w.maximalIdeal.asIdeal.under (𝓞 K),
        Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 L)) w.maximalIdeal.asIdeal,
        Ideal.under_ne_bot (𝓞 K) w.maximalIdeal.ne_bot⟩
    exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h
  let p_Z : Ideal ℤ := v.maximalIdeal.asIdeal.under ℤ
  have : p_Z.IsPrime := Ideal.comap_isPrime (algebraMap ℤ (𝓞 K)) v.maximalIdeal.asIdeal
  have hp_Z : p_Z ≠ ⊥ := Ideal.under_ne_bot ℤ v.maximalIdeal.ne_bot
  have hQ_under : w.maximalIdeal.asIdeal.under ℤ = p_Z := by
    dsimp only [p_Z]
    rw [hv_max]
    have hcomp : algebraMap ℤ (𝓞 L) =
        (algebraMap (𝓞 K) (𝓞 L)).comp (algebraMap ℤ (𝓞 K)) := RingHom.ext_int _ _
    ext z
    simp only [Ideal.under_def, Ideal.mem_comap, hcomp, RingHom.comp_apply]
  let Q : p_Z.primesOver (𝓞 L) :=
    ⟨w.maximalIdeal.asIdeal, ⟨w.maximalIdeal.isPrime, ⟨hQ_under.symm⟩⟩⟩
  refine Finset.mem_image.mpr ⟨Q, Finset.mem_univ Q, ?_⟩
  have hspec :
      (⟨Q.1, Q.2.1, primeOver_int_ne_bot hp_Z Q⟩ : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) =
        w.maximalIdeal := by
    ext1; rfl
  rw [hspec]
  exact FinitePlace.equivHeightOneSpectrum.symm_apply_apply w

lemma IsSIntegral.baseChange (L : Type*) {K : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSIntegral S x) :
    IsSIntegral (liftFinitePlaceSet L S) (algebraMap K L x) := by
  intro w hw
  rw [mem_liftFinitePlaceSet_iff] at hw
  exact (finitePlace_algebraMap_le_one_iff w x).mpr (hx (restrictFinitePlace K w) hw)

lemma IsSUnit.baseChange (L : Type*) {K : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSUnit S x) :
    IsSUnit (liftFinitePlaceSet L S) (algebraMap K L x) := by
  refine ⟨(map_ne_zero (algebraMap K L)).mpr hx.1, fun w hw => ?_⟩
  rw [mem_liftFinitePlaceSet_iff] at hw
  exact (finitePlace_algebraMap_eq_one_iff w x).mpr (hx.2 (restrictFinitePlace K w) hw)

/-- **Siegel Logarithmic Conductor Base-Change Bound (`K ⊆ L`)**:
For any extension of number fields `K ⊆ L` (`[Algebra K L]`) and any finite set
`S : Finset (FinitePlace K)`,
`siegelLogConductor (liftFinitePlaceSet L S) ≤ (Module.finrank ℚ K : ℝ) * siegelLogConductor S`. -/
theorem siegelLogConductor_liftFinitePlaceSet_le (L : Type*) {K : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (S : Finset (FinitePlace K)) :
    siegelLogConductor (liftFinitePlaceSet L S) ≤
      (Module.finrank ℚ K : ℝ) * siegelLogConductor S := by
  have hnK := finrank_rat_cast_pos K
  have hnL := finrank_rat_cast_pos L
  have hlog_nn : ∀ w : FinitePlace L, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    intro w
    refine Real.log_nonneg ?_
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  have hfiber_le :
      ∀ v : FinitePlace K,
        (∑ w ∈ rationalFiberFinitePlaces L v,
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ≤
          (Module.finrank ℚ L : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    intro v
    let p_Z : Ideal ℤ := v.maximalIdeal.asIdeal.under ℤ
    have : p_Z.IsPrime := Ideal.comap_isPrime (algebraMap ℤ (𝓞 K)) v.maximalIdeal.asIdeal
    have hp_Z : p_Z ≠ ⊥ := Ideal.under_ne_bot ℤ v.maximalIdeal.ne_bot
    have : v.maximalIdeal.asIdeal.LiesOver p_Z := ⟨rfl⟩
    have hv_pow := Ideal.absNorm_pow_inertiaDeg p_Z v.maximalIdeal.asIdeal
    have hfv_pos : 0 < v.maximalIdeal.asIdeal.inertiaDeg ℤ :=
      v.maximalIdeal.asIdeal.inertiaDeg_pos ℤ
    have hpZ_le_v : (p_Z.absNorm : ℝ) ≤ (v.maximalIdeal.asIdeal.absNorm : ℝ) := by
      have hnat : p_Z.absNorm ≤ v.maximalIdeal.asIdeal.absNorm := by
        rw [← hv_pow]
        exact Nat.le_self_pow hfv_pos.ne' p_Z.absNorm
      exact_mod_cast hnat
    have hv_gt1 : 1 < v.maximalIdeal.asIdeal.absNorm :=
      NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hpZ_ge2 : 2 ≤ p_Z.absNorm := by
      by_contra hlt
      interval_cases h : p_Z.absNorm
      · rw [zero_pow hfv_pos.ne'] at hv_pow; omega
      · rw [one_pow] at hv_pow; omega
    have hpZ_pos : (0 : ℝ) < (p_Z.absNorm : ℝ) := by exact_mod_cast (show 0 < p_Z.absNorm by omega)
    let φ : p_Z.primesOver (𝓞 L) → FinitePlace L :=
      fun Q => FinitePlace.equivHeightOneSpectrum.symm ⟨Q.1, Q.2.1, primeOver_int_ne_bot hp_Z Q⟩
    have hsum_im :
        (∑ w ∈ rationalFiberFinitePlaces L v,
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ≤
          ∑ Q : p_Z.primesOver (𝓞 L),
            Real.log (Ideal.absNorm (φ Q).maximalIdeal.asIdeal : ℝ) := by
      have him : ∀ A : Finset (p_Z.primesOver (𝓞 L)),
          (∑ w ∈ A.image φ, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ≤
            ∑ Q ∈ A, Real.log (Ideal.absNorm (φ Q).maximalIdeal.asIdeal : ℝ) := by
        intro A
        induction A using Finset.cons_induction with
        | empty => simp
        | cons a B ha ih =>
          rw [Finset.cons_eq_insert, Finset.image_insert, Finset.sum_insert ha]
          by_cases hmem : φ a ∈ B.image φ
          · rw [Finset.insert_eq_of_mem hmem]
            linarith [ih, hlog_nn (φ a)]
          · rw [Finset.sum_insert hmem]
            linarith [ih]
      exact him Finset.univ
    have hφ_norm :
        ∀ Q : p_Z.primesOver (𝓞 L),
          Real.log (Ideal.absNorm (φ Q).maximalIdeal.asIdeal : ℝ) =
            (Q.1.inertiaDeg ℤ : ℝ) * Real.log (p_Z.absNorm : ℝ) := by
      intro Q
      have : Q.1.IsPrime := Q.2.1
      have : Q.1.LiesOver p_Z := Q.2.2
      have hmax : (φ Q).maximalIdeal.asIdeal = Q.1 := by
        dsimp only [φ]
        have h := FinitePlace.equivHeightOneSpectrum.apply_symm_apply
          ⟨Q.1, Q.2.1, primeOver_int_ne_bot hp_Z Q⟩
        exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h
      rw [hmax, ← Ideal.absNorm_pow_inertiaDeg p_Z Q.1, Nat.cast_pow, Real.log_pow]
    have hsum_f :
        (∑ Q : p_Z.primesOver (𝓞 L), Q.1.inertiaDeg ℤ) ≤ Module.finrank ℚ L := by
      have hri := Ideal.sum_ramification_inertia_eq_finrank p_Z (𝓞 L)
      rw [NumberField.RingOfIntegers.rank L] at hri
      rw [← hri]
      refine Finset.sum_le_sum fun Q _ => ?_
      have : Q.1.IsPrime := Q.2.1
      have : Q.1.LiesOver p_Z := Q.2.2
      exact Nat.le_mul_of_pos_left _ (Q.1.ramificationIdx_pos ℤ)
    calc
      (∑ w ∈ rationalFiberFinitePlaces L v,
          Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))
        ≤ ∑ Q : p_Z.primesOver (𝓞 L),
            Real.log (Ideal.absNorm (φ Q).maximalIdeal.asIdeal : ℝ) := hsum_im
      _ = (∑ Q : p_Z.primesOver (𝓞 L), (Q.1.inertiaDeg ℤ : ℝ)) *
            Real.log (p_Z.absNorm : ℝ) := by
          simp_rw [hφ_norm]
          rw [← Finset.sum_mul]
      _ ≤ (Module.finrank ℚ L : ℝ) * Real.log (p_Z.absNorm : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hsum_f)
            (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p_Z.absNorm by omega)))
      _ ≤ (Module.finrank ℚ L : ℝ) * Real.log (v.maximalIdeal.asIdeal.absNorm : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hpZ_pos hpZ_le_v) hnL.le
  have htot_sum :
      (∑ w ∈ liftFinitePlaceSet L S,
          Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ≤
        (Module.finrank ℚ L : ℝ) *
          (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
    calc
      (∑ w ∈ liftFinitePlaceSet L S,
          Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))
        ≤ ∑ w ∈ S.biUnion (rationalFiberFinitePlaces L),
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun w _ _ => hlog_nn w
      _ ≤ ∑ v ∈ S, ∑ w ∈ rationalFiberFinitePlaces L v,
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          have hbi : ∀ A : Finset (FinitePlace K),
              (∑ w ∈ A.biUnion (rationalFiberFinitePlaces L),
                  Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ≤
                ∑ v ∈ A, ∑ w ∈ rationalFiberFinitePlaces L v,
                  Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
            intro A
            induction A using Finset.cons_induction with
            | empty => simp
            | cons a B ha ih =>
              rw [Finset.cons_eq_insert, Finset.biUnion_insert, Finset.sum_insert ha]
              have hnn_inter :
                  0 ≤ ∑ w ∈ rationalFiberFinitePlaces L a ∩
                      B.biUnion (rationalFiberFinitePlaces L),
                    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
                Finset.sum_nonneg fun w _ => hlog_nn w
              have hu := Finset.sum_union_inter (s₁ := rationalFiberFinitePlaces L a)
                (s₂ := B.biUnion (rationalFiberFinitePlaces L))
                (f := fun w : FinitePlace L => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))
              linarith [ih, hnn_inter, hu]
          exact hbi S
      _ ≤ ∑ v ∈ S, (Module.finrank ℚ L : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
          Finset.sum_le_sum fun v _ => hfiber_le v
      _ = (Module.finrank ℚ L : ℝ) *
            (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
          rw [← Finset.mul_sum]
  unfold siegelLogConductor
  calc
    (∑ w ∈ liftFinitePlaceSet L S,
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) / (Module.finrank ℚ L : ℝ)
      ≤ ((Module.finrank ℚ L : ℝ) *
          (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) /
          (Module.finrank ℚ L : ℝ) :=
        div_le_div_of_nonneg_right htot_sum hnL.le
    _ = ∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        mul_div_cancel_left₀ _ hnL.ne'
    _ = (Module.finrank ℚ K : ℝ) *
          ((∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) /
            (Module.finrank ℚ K : ℝ)) := by
        field_simp [hnK.ne']


end TruthMines.Core.NumberTheory
