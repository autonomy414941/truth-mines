import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.SplittingField.Construction
import TruthMines.Core.DedekindIdealAndDiscriminantBounds
import TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.BaseChangeAndThueMahlerDiscriminant
import TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.HyperellipticAndSuperellipticSiegelSubexponential

/-!
# Weierstrass Minimal Discriminants, Class-Number-Free Integral Short Models & `2`-Torsion Extensions

This module develops the intrinsic arithmetic invariants and model/splitting-field theorems for
Mathlib's native `WeierstrassCurve K` (`[W.IsElliptic]`) over an algebraic number field `K`:

1. **Local DVR Minimal Models, Bad-Reduction Conductor & Normalized Minimal Discriminant**:
   Equips each finite place `v : FinitePlace K` with its canonical discrete valuation subring
   `localRingAtPlace v := (v.maximalIdeal.valuation K).valuationSubring`, characterizes
   `W.IsIntegral (localRingAtPlace v)`, `W.minimal (localRingAtPlace v)`, and
   `(W.minimal (localRingAtPlace v)).HasGoodReduction (localRingAtPlace v)` in terms of `ordPlace v`,
   and defines the `VariableChange K`-invariant bad-reduction set `ellipticBadPlaces W`,
   normalized log radical conductor `ellipticLogRadConductor W`, and normalized log minimal
   discriminant `ellipticLogMinDiscr W`.
2. **Universal Minimal Discriminant Bound & Class-Number-Free Minkowski `𝓞 K`-Integral Short Model**:
   Proves `ellipticLogMinDiscr W ≤ 2 * absoluteLogHeight W.j + 12 * ellipticLogRadConductor W + 36`
   for every elliptic curve `W / K`, and constructs via Minkowski's convex-body theorem an explicit
   isomorphic `𝓞 K`-integral short Weierstrass model `W' = C • W` (`W'.IsShortNF`,
   `W'.IsIntegral (𝓞 K)`) satisfying
   `max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆) ≤ 3 * log |discr K| / [K : ℚ] + ellipticLogMinDiscr W + absoluteLogHeight W.j + 18`,
   with **zero** dependence on class number `h_K` or unit regulator `R_K`.
3. **`2`-Torsion Splitting Extensions, Legendre `j`-Identity & Unramifiedness**:
   Establishes the Legendre cross-ratio identity `j = 256 * (λ² - λ + 1)³ / (λ² * (1 - λ)²)` and
   constructs for every elliptic curve `W / K` its `2`-torsion splitting field `L / K`
   (`1 ≤ [L : K] ≤ 6`), proving
   `logarithmicRadical λ ≤ [K : ℚ] * (ellipticLogRadConductor W + 2 * log 2)`,
   unramifiedness of `L / K` outside `ellipticBadPlaces W` at all primes of characteristic `> [L : K]`,
   and Serre's Dedekind–Hensel discriminant bound
   `|discr L| ≤ 6^{216 [K : ℚ]²} * |discr K|⁶ * exp (5 * [K : ℚ] * ellipticLogRadConductor W)`.
-/

noncomputable section

open scoped Classical Finset BigOperators NumberField nonZeroDivisors Polynomial ENNReal NNReal
  WithZero
open NumberField Polynomial MeasureTheory
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

namespace TruthMines.SzpiroAndEffectiveShafarevich

/-! ## Section 1: Local Valuation DVR `localRingAtPlace v` & `VariableChange`-Invariant Conductors -/

/-- Canonical discrete valuation subring of `K` at a finite place `v : FinitePlace K`, defined as
the valuation subring of `v.maximalIdeal.valuation K`. -/
abbrev localRingAtPlace {K : Type*} [Field K] [NumberField K] (v : FinitePlace K) : Type _ :=
  (v.maximalIdeal.valuation K).valuationSubring

instance instNontrivialValueGroupAtPlace {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) :
    Nontrivial (MonoidWithZeroHom.valueGroup (v.maximalIdeal.valuation K).toMonoidWithZeroHom) := by
  let p := v.maximalIdeal
  let π := (p.valuation_exists_uniformizer K).choose
  have hπ : p.valuation K π = ↑(Multiplicative.ofAdd (-1 : ℤ)) :=
    (p.valuation_exists_uniformizer K).choose_spec
  rw [Subgroup.nontrivial_iff_exists_ne_one]
  refine ⟨Units.mk0 (p.valuation K π) (by simp [hπ]), ?_, ?_⟩
  · exact MonoidWithZeroHom.mem_valueGroup _ ⟨π, rfl⟩
  · simpa [hπ] using not_eq_of_beq_eq_false rfl

instance instIsDiscreteValuationRingLocalRingAtPlace {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) :
    IsDiscreteValuationRing (localRingAtPlace v) :=
  Valuation.valuationSubring_isDiscreteValuationRing (v.maximalIdeal.valuation K)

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

lemma dvr_maximalIdeal_valuation_le_one_iff {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (x : K) :
    (IsDiscreteValuationRing.maximalIdeal (localRingAtPlace v)).valuation K x ≤ 1 ↔ v x ≤ 1 := by
  have hsub :=
    IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring
      (A := localRingAtPlace v) (K := K)
  have hmem :
      x ∈ ((IsDiscreteValuationRing.maximalIdeal (localRingAtPlace v)).valuation K).valuationSubring ↔
        x ∈ (v.maximalIdeal.valuation K).valuationSubring := by
    change x ∈ ((IsDiscreteValuationRing.maximalIdeal (localRingAtPlace v)).valuation K).valuationSubring.toSubring ↔
      x ∈ (v.maximalIdeal.valuation K).valuationSubring.toSubring
    rw [← hsub]
    constructor
    · rintro ⟨r, _, rfl⟩; exact r.2
    · intro hx; exact ⟨⟨x, hx⟩, Subring.mem_top _, rfl⟩
  rw [Valuation.mem_valuationSubring_iff, Valuation.mem_valuationSubring_iff] at hmem
  exact hmem.trans (heightOne_valuation_le_one_iff_finitePlace_le_one v x)

lemma dvr_maximalIdeal_valuation_le_iff {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x y : K} (hy : y ≠ 0) :
    (IsDiscreteValuationRing.maximalIdeal (localRingAtPlace v)).valuation K x ≤
      (IsDiscreteValuationRing.maximalIdeal (localRingAtPlace v)).valuation K y ↔
        v x ≤ v y := by
  let val := (IsDiscreteValuationRing.maximalIdeal (localRingAtPlace v)).valuation K
  have hvy_ne : val y ≠ 0 := (Valuation.ne_zero_iff val).mpr hy
  have hvy_pos : 0 < v y := FinitePlace.pos_iff.mpr hy
  have h1 : val x ≤ val y ↔ val (x / y) ≤ 1 := by
    rw [map_div₀]
    obtain ⟨gy, hgy⟩ := WithZero.ne_zero_iff_exists.mp hvy_ne
    by_cases hx : x = 0
    · subst hx; simp
    · have hvx_ne : val x ≠ 0 := (Valuation.ne_zero_iff val).mpr hx
      obtain ⟨gx, hgx⟩ := WithZero.ne_zero_iff_exists.mp hvx_ne
      rw [← hgx, ← hgy, ← WithZero.coe_div, ← WithZero.coe_one,
        WithZero.coe_le_coe, WithZero.coe_le_coe, div_le_one']
  rw [h1, dvr_maximalIdeal_valuation_le_one_iff, map_div₀, div_le_one hvy_pos]

lemma dvr_maximalIdeal_valuation_eq_one_iff {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (x : K) :
    (IsDiscreteValuationRing.maximalIdeal (localRingAtPlace v)).valuation K x = 1 ↔ v x = 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hle := dvr_maximalIdeal_valuation_le_one_iff v x
    have hge :
        (1 : ℤᵐ⁰) ≤ (IsDiscreteValuationRing.maximalIdeal (localRingAtPlace v)).valuation K x ↔
          1 ≤ v x := by
      have h := dvr_maximalIdeal_valuation_le_iff v (x := 1) hx
      simpa using h
    exact ⟨fun h => le_antisymm (hle.mp h.le) (hge.mp h.ge),
      fun h => le_antisymm (hle.mpr h.le) (hge.mpr h.ge)⟩

lemma exists_lift_localRingAtPlace_iff {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (x : K) :
    (∃ r : localRingAtPlace v, algebraMap (localRingAtPlace v) K r = x) ↔ v x ≤ 1 := by
  constructor
  · rintro ⟨r, rfl⟩
    exact (heightOne_valuation_le_one_iff_finitePlace_le_one v r.1).mp r.2
  · intro hv
    exact ⟨⟨x, (heightOne_valuation_le_one_iff_finitePlace_le_one v x).mpr hv⟩, rfl⟩

lemma isIntegral_localRingAtPlace_iff {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (W : WeierstrassCurve K) :
    W.IsIntegral (localRingAtPlace v) ↔
      v W.a₁ ≤ 1 ∧ v W.a₂ ≤ 1 ∧ v W.a₃ ≤ 1 ∧ v W.a₄ ≤ 1 ∧ v W.a₆ ≤ 1 := by
  constructor
  · intro hW
    exact ⟨(exists_lift_localRingAtPlace_iff v W.a₁).mp ⟨_, W.integralModel_a₁_eq _⟩,
      (exists_lift_localRingAtPlace_iff v W.a₂).mp ⟨_, W.integralModel_a₂_eq _⟩,
      (exists_lift_localRingAtPlace_iff v W.a₃).mp ⟨_, W.integralModel_a₃_eq _⟩,
      (exists_lift_localRingAtPlace_iff v W.a₄).mp ⟨_, W.integralModel_a₄_eq _⟩,
      (exists_lift_localRingAtPlace_iff v W.a₆).mp ⟨_, W.integralModel_a₆_eq _⟩⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₆⟩
    exact WeierstrassCurve.isIntegral_of_exists_lift (localRingAtPlace v)
      ((exists_lift_localRingAtPlace_iff v W.a₁).mpr h₁)
      ((exists_lift_localRingAtPlace_iff v W.a₂).mpr h₂)
      ((exists_lift_localRingAtPlace_iff v W.a₃).mpr h₃)
      ((exists_lift_localRingAtPlace_iff v W.a₄).mpr h₄)
      ((exists_lift_localRingAtPlace_iff v W.a₆).mpr h₆)

lemma finitePlace_le_one_iff_ordPlace_nonneg {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    v x ≤ 1 ↔ 0 ≤ ordPlace v x := by
  rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hx]
  have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  rw [zpow_le_one_iff_right₀ hgt]
  omega

lemma finitePlace_le_iff_ordPlace_ge {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    v x ≤ v y ↔ ordPlace v y ≤ ordPlace v x := by
  rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hx,
    finitePlace_eq_absNorm_zpow_neg_ordPlace v hy,
    zpow_le_zpow_iff_right₀ (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)]
  omega

lemma finitePlace_eq_one_iff_ordPlace_eq_zero {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    v x = 1 ↔ ordPlace v x = 0 := by
  rw [le_antisymm_iff, finitePlace_le_one_iff_ordPlace_nonneg v hx]
  have h1 : 1 ≤ v x ↔ ordPlace v x ≤ 0 := by
    have h := finitePlace_le_iff_ordPlace_ge v one_ne_zero hx
    have h0 : ordPlace v (1 : K) = 0 :=
      ordPlace_eq_zero_of_notMem_sUnitSupport one_ne_zero (by simp [mem_sUnitSupport_iff])
    simpa [h0] using h
  rw [h1]
  omega

lemma minimal_isElliptic {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.minimal (localRingAtPlace v)).IsElliptic := by
  unfold WeierstrassCurve.minimal
  infer_instance

lemma minimal_Δ_ne_zero {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.minimal (localRingAtPlace v)).Δ ≠ 0 := by
  have := minimal_isElliptic v W
  exact (W.minimal (localRingAtPlace v)).isUnit_Δ.ne_zero

lemma ordPlace_minimal_Δ_nonneg {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (W : WeierstrassCurve K) [W.IsElliptic] :
    0 ≤ ordPlace v (W.minimal (localRingAtPlace v)).Δ := by
  rw [← finitePlace_le_one_iff_ordPlace_nonneg v (minimal_Δ_ne_zero v W)]
  exact (exists_lift_localRingAtPlace_iff v _).mp
    ⟨_, (W.minimal (localRingAtPlace v)).integralModel_Δ_eq (localRingAtPlace v)⟩

lemma ordPlace_minimal_Δ_le_of_isIntegral {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (W : WeierstrassCurve K) [W.IsElliptic]
    (C : WeierstrassCurve.VariableChange K)
    (hInt : (C • W).IsIntegral (localRingAtPlace v)) :
    ordPlace v (W.minimal (localRingAtPlace v)).Δ ≤ ordPlace v (C • W).Δ := by
  let R_v := localRingAtPlace v
  let C_min : WeierstrassCurve.VariableChange K := (W.exists_isMinimal R_v).choose
  have hW_min_eq : W.minimal R_v = C_min • W := rfl
  have hMin : (W.minimal R_v).IsMinimal R_v := inferInstance
  have hrel : C • W = (C * C_min⁻¹) • (W.minimal R_v) := by
    rw [hW_min_eq, mul_smul, inv_smul_smul]
  have hInt' : ((C * C_min⁻¹) • (W.minimal R_v)).IsIntegral R_v := hrel ▸ hInt
  have hmax := @hMin.val_Δ_maximal.2 (C * C_min⁻¹) hInt'
  have hnot_lt :
      ¬ (WeierstrassCurve.valuation_Δ_aux R_v
            ((1 : WeierstrassCurve.VariableChange K) • W.minimal R_v) <
          WeierstrassCurve.valuation_Δ_aux R_v ((C * C_min⁻¹) • W.minimal R_v)) := by
    intro hlt
    exact not_le_of_gt hlt (hmax hlt.le)
  rw [one_smul, ← hrel] at hnot_lt
  have hge :
      (WeierstrassCurve.valuation_Δ_aux R_v (C • W)).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R_v (W.minimal R_v)).1 :=
    Subtype.coe_le_coe.mpr (le_of_not_gt hnot_lt)
  rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (hW := hInt),
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral] at hge
  have hv_le : v (C • W).Δ ≤ v (W.minimal R_v).Δ :=
    (dvr_maximalIdeal_valuation_le_iff v (minimal_Δ_ne_zero v W)).mp hge
  have hCΔ : (C • W).Δ ≠ 0 := (C • W).isUnit_Δ.ne_zero
  exact (finitePlace_le_iff_ordPlace_ge v hCΔ (minimal_Δ_ne_zero v W)).mp hv_le

lemma ordPlace_minimal_Δ_smul {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (W : WeierstrassCurve K) [W.IsElliptic]
    (C : WeierstrassCurve.VariableChange K) :
    ordPlace v ((C • W).minimal (localRingAtPlace v)).Δ =
      ordPlace v (W.minimal (localRingAtPlace v)).Δ := by
  let R_v := localRingAtPlace v
  let C₁ := ((C • W).exists_isMinimal R_v).choose
  let C₂ := (W.exists_isMinimal R_v).choose
  have h1 : ordPlace v (W.minimal R_v).Δ ≤ ordPlace v ((C • W).minimal R_v).Δ := by
    have heq : (C • W).minimal R_v = (C₁ * C) • W := by
      change C₁ • (C • W) = (C₁ * C) • W
      rw [mul_smul]
    have hInt : ((C₁ * C) • W).IsIntegral R_v := by
      rw [← heq]; infer_instance
    simpa [heq] using ordPlace_minimal_Δ_le_of_isIntegral v W (C₁ * C) hInt
  have h2 : ordPlace v ((C • W).minimal R_v).Δ ≤ ordPlace v (W.minimal R_v).Δ := by
    have heq : W.minimal R_v = (C₂ * C⁻¹) • (C • W) := by
      change C₂ • W = (C₂ * C⁻¹) • (C • W)
      rw [mul_smul, inv_smul_smul]
    have hInt : ((C₂ * C⁻¹) • (C • W)).IsIntegral R_v := by
      rw [← heq]; infer_instance
    simpa [heq] using ordPlace_minimal_Δ_le_of_isIntegral v (C • W) (C₂ * C⁻¹) hInt
  exact le_antisymm h2 h1

lemma hasGoodReduction_minimal_iff {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.minimal (localRingAtPlace v)).HasGoodReduction (localRingAtPlace v) ↔
      ordPlace v (W.minimal (localRingAtPlace v)).Δ = 0 := by
  rw [WeierstrassCurve.hasGoodReduction_iff]
  have hmin : (W.minimal (localRingAtPlace v)).IsMinimal (localRingAtPlace v) := inferInstance
  simp only [hmin, true_and, dvr_maximalIdeal_valuation_eq_one_iff,
    finitePlace_eq_one_iff_ordPlace_eq_zero v (minimal_Δ_ne_zero v W)]

lemma hasGoodReduction_minimal_smul_iff {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (W : WeierstrassCurve K) [W.IsElliptic]
    (C : WeierstrassCurve.VariableChange K) :
    ((C • W).minimal (localRingAtPlace v)).HasGoodReduction (localRingAtPlace v) ↔
      (W.minimal (localRingAtPlace v)).HasGoodReduction (localRingAtPlace v) := by
  rw [hasGoodReduction_minimal_iff, hasGoodReduction_minimal_iff, ordPlace_minimal_Δ_smul]

/-- Every Weierstrass curve over `K` admits a global `𝓞 K`-integral scaling `C • W`. -/
lemma exists_global_integral_scaling {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) :
    ∃ C : WeierstrassCurve.VariableChange K,
      ∀ v : FinitePlace K, (C • W).IsIntegral (localRingAtPlace v) := by
  obtain ⟨n₁, d₁, hd₁, h₁⟩ := IsFractionRing.div_surjective (A := 𝓞 K) W.a₁
  obtain ⟨n₂, d₂, hd₂, h₂⟩ := IsFractionRing.div_surjective (A := 𝓞 K) W.a₂
  obtain ⟨n₃, d₃, hd₃, h₃⟩ := IsFractionRing.div_surjective (A := 𝓞 K) W.a₃
  obtain ⟨n₄, d₄, hd₄, h₄⟩ := IsFractionRing.div_surjective (A := 𝓞 K) W.a₄
  obtain ⟨n₆, d₆, hd₆, h₆⟩ := IsFractionRing.div_surjective (A := 𝓞 K) W.a₆
  let d : 𝓞 K := d₁ * d₂ * d₃ * d₄ * d₆
  have hd_mem : d ∈ (𝓞 K)⁰ :=
    mul_mem (mul_mem (mul_mem (mul_mem hd₁ hd₂) hd₃) hd₄) hd₆
  have hd_ne : ((d : 𝓞 K) : K) ≠ 0 :=
    NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hd_mem)
  let C : WeierstrassCurve.VariableChange K := ⟨Units.mk0 (((d : 𝓞 K) : K)⁻¹) (inv_ne_zero hd_ne), 0, 0, 0⟩
  refine ⟨C, fun v => ?_⟩
  rw [isIntegral_localRingAtPlace_iff]
  have hint : ∀ x : 𝓞 K, v ((x : 𝓞 K) : K) ≤ 1 := by
    intro x
    rw [← FinitePlace.norm_embedding_eq, NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact FinitePlace.norm_le_one K v.maximalIdeal x
  have hd₁_ne : ((d₁ : 𝓞 K) : K) ≠ 0 :=
    NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hd₁)
  have hd₂_ne : ((d₂ : 𝓞 K) : K) ≠ 0 :=
    NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hd₂)
  have hd₃_ne : ((d₃ : 𝓞 K) : K) ≠ 0 :=
    NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hd₃)
  have hd₄_ne : ((d₄ : 𝓞 K) : K) ≠ 0 :=
    NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hd₄)
  have hd₆_ne : ((d₆ : 𝓞 K) : K) ≠ 0 :=
    NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hd₆)
  have ha₁ : (C • W).a₁ = (((d₂ * d₃ * d₄ * d₆ * n₁ : 𝓞 K) : K)) := by
    simp only [WeierstrassCurve.variableChange_a₁, C, Units.val_inv_eq_inv_val, Units.val_mk0,
      inv_inv, mul_zero, add_zero, ← h₁, NumberField.RingOfIntegers.coe_eq_algebraMap, d]
    push_cast
    field_simp [hd₁_ne]
  have ha₂' : (C • W).a₂ = (((d₁ * d₃ * d₄ * d₆ * d * n₂ : 𝓞 K) : K)) := by
    simp only [WeierstrassCurve.variableChange_a₂, C, Units.val_inv_eq_inv_val, Units.val_mk0,
      inv_inv, mul_zero, zero_mul, sub_zero, add_zero, zero_pow two_ne_zero, ← h₂,
      NumberField.RingOfIntegers.coe_eq_algebraMap, d]
    push_cast
    field_simp [hd₂_ne]
  have ha₃ : (C • W).a₃ = (((d₁ * d₂ * d₄ * d₆ * d ^ 2 * n₃ : 𝓞 K) : K)) := by
    simp only [WeierstrassCurve.variableChange_a₃, C, Units.val_inv_eq_inv_val, Units.val_mk0,
      inv_inv, mul_zero, zero_mul, add_zero, ← h₃, NumberField.RingOfIntegers.coe_eq_algebraMap, d]
    push_cast
    field_simp [hd₃_ne]
  have ha₄ : (C • W).a₄ = (((d₁ * d₂ * d₃ * d₆ * d ^ 3 * n₄ : 𝓞 K) : K)) := by
    simp only [WeierstrassCurve.variableChange_a₄, C, Units.val_inv_eq_inv_val, Units.val_mk0,
      inv_inv, mul_zero, zero_mul, add_zero, sub_zero, zero_pow two_ne_zero, ← h₄,
      NumberField.RingOfIntegers.coe_eq_algebraMap, d]
    push_cast
    field_simp [hd₄_ne]
  have ha₆ : (C • W).a₆ = (((d₁ * d₂ * d₃ * d₄ * d ^ 5 * n₆ : 𝓞 K) : K)) := by
    simp only [WeierstrassCurve.variableChange_a₆, C, Units.val_inv_eq_inv_val, Units.val_mk0,
      inv_inv, mul_zero, zero_mul, add_zero, sub_zero, zero_pow two_ne_zero,
      zero_pow three_ne_zero, ← h₆, NumberField.RingOfIntegers.coe_eq_algebraMap, d]
    push_cast
    field_simp [hd₆_ne]
  rw [ha₁, ha₂', ha₃, ha₄, ha₆]
  exact ⟨hint _, hint _, hint _, hint _, hint _⟩

/-- The finite set of finite places of `K` at which `W` has bad reduction (i.e., its local minimal
model `W.minimal (localRingAtPlace v)` does not satisfy `HasGoodReduction`). -/
noncomputable def ellipticBadPlaces {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] : Finset (FinitePlace K) :=
  let C := (exists_global_integral_scaling W).choose
  (sUnitSupport (C • W).Δ (C • W).isUnit_Δ.ne_zero).filter fun v =>
    ¬ (W.minimal (localRingAtPlace v)).HasGoodReduction (localRingAtPlace v)

lemma mem_ellipticBadPlaces_iff {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (v : FinitePlace K) :
    v ∈ ellipticBadPlaces W ↔
      ¬ (W.minimal (localRingAtPlace v)).HasGoodReduction (localRingAtPlace v) := by
  unfold ellipticBadPlaces
  set C := (exists_global_integral_scaling W).choose
  have hC : ∀ u : FinitePlace K, (C • W).IsIntegral (localRingAtPlace u) :=
    (exists_global_integral_scaling W).choose_spec
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun hbad => ⟨?_, hbad⟩⟩
  by_contra hnot
  have hord0 : ordPlace v (C • W).Δ = 0 :=
    ordPlace_eq_zero_of_notMem_sUnitSupport (C • W).isUnit_Δ.ne_zero hnot
  have hle := ordPlace_minimal_Δ_le_of_isIntegral v W C (hC v)
  have hnn := ordPlace_minimal_Δ_nonneg v W
  have hmin0 : ordPlace v (W.minimal (localRingAtPlace v)).Δ = 0 := by omega
  exact hbad ((hasGoodReduction_minimal_iff v W).mpr hmin0)

@[simp]
lemma ellipticBadPlaces_smul {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : WeierstrassCurve.VariableChange K) :
    ellipticBadPlaces (C • W) = ellipticBadPlaces W := by
  ext v
  simp only [mem_ellipticBadPlaces_iff, hasGoodReduction_minimal_smul_iff]

/-- Degree-normalized logarithmic radical of the elliptic bad-reduction conductor:
`ellipticLogRadConductor W = (1 / [K : ℚ]) * ∑_{v ∈ ellipticBadPlaces W} log N(v)`. -/
noncomputable def ellipticLogRadConductor {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] : ℝ :=
  siegelLogConductor (ellipticBadPlaces W)

/-- Degree-normalized logarithmic minimal discriminant of `W / K`:
`ellipticLogMinDiscr W = (1 / [K : ℚ]) * ∑_{v ∈ ellipticBadPlaces W} ord_v(Δ_{min,v}(W)) * log N(v)`. -/
noncomputable def ellipticLogMinDiscr {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] : ℝ :=
  (∑ v ∈ ellipticBadPlaces W,
    (ordPlace v (W.minimal (localRingAtPlace v)).Δ : ℝ) *
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) /
    (Module.finrank ℚ K : ℝ)

@[simp]
lemma ellipticLogRadConductor_smul {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : WeierstrassCurve.VariableChange K) :
    ellipticLogRadConductor (C • W) = ellipticLogRadConductor W := by
  simp [ellipticLogRadConductor]

@[simp]
lemma ellipticLogMinDiscr_smul {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : WeierstrassCurve.VariableChange K) :
    ellipticLogMinDiscr (C • W) = ellipticLogMinDiscr W := by
  unfold ellipticLogMinDiscr
  rw [ellipticBadPlaces_smul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ordPlace_minimal_Δ_smul]

lemma ellipticLogRadConductor_nonneg {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    0 ≤ ellipticLogRadConductor W :=
  siegelLogConductor_nonneg (ellipticBadPlaces W)

lemma ellipticLogMinDiscr_nonneg {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    0 ≤ ellipticLogMinDiscr W := by
  unfold ellipticLogMinDiscr
  refine div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg ?_ ?_) (finrank_rat_cast_pos K).le
  · exact_mod_cast ordPlace_minimal_Δ_nonneg v W
  · exact Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)

/-! ## Section 2: Short Weierstrass Scaling, Minimal Discriminant Bound & Minkowski `𝓞 K`-Model -/

/-- Scaled short Weierstrass curve `Y² = X³ + (-27 u⁴ c₄) X + (-54 u⁶ c₆)` over a field `F` of
characteristic zero, associated to `W : WeierstrassCurve F` and scaling factor `u : F`. -/
def shortModelOfScale {F : Type*} [Field F] (W : WeierstrassCurve F) (u : F) :
    WeierstrassCurve F :=
  ⟨0, 0, 0, -27 * u ^ 4 * W.c₄, -54 * u ^ 6 * W.c₆⟩

instance shortModelOfScale_isShortNF {F : Type*} [Field F] (W : WeierstrassCurve F) (u : F) :
    (shortModelOfScale W u).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- Explicit `VariableChange F` sending `W` to `shortModelOfScale W u` for `u ≠ 0`. -/
noncomputable def varChangeToShortScale {F : Type*} [Field F] [CharZero F]
    (W : WeierstrassCurve F) {u : F} (hu : u ≠ 0) : WeierstrassCurve.VariableChange F :=
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let : Invertible (3 : F) := invertibleOfNonzero three_ne_zero
  have h6u : (6 : F) * u ≠ 0 := mul_ne_zero (by norm_num) hu
  (⟨Units.mk0 ((6 * u)⁻¹) (inv_ne_zero h6u), 0, 0, 0⟩ : WeierstrassCurve.VariableChange F) *
    W.toShortNF

lemma varChangeToShortScale_smul {F : Type*} [Field F] [CharZero F]
    (W : WeierstrassCurve F) {u : F} (hu : u ≠ 0) :
    (varChangeToShortScale W hu) • W = shortModelOfScale W u := by
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let : Invertible (3 : F) := invertibleOfNonzero three_ne_zero
  let Ws := W.toShortNF • W
  have hWs_short : Ws.IsShortNF := W.toShortNF_spec
  have hu_toShort : W.toShortNF.u = 1 := by
    simp [WeierstrassCurve.toShortNF, WeierstrassCurve.toCharNeTwoNF,
      WeierstrassCurve.VariableChange.mul_def]
  have hc4_Ws : Ws.c₄ = W.c₄ := by
    dsimp only [Ws]
    rw [WeierstrassCurve.variableChange_c₄, hu_toShort, inv_one, Units.val_one, one_pow, one_mul]
  have hc6_Ws : Ws.c₆ = W.c₆ := by
    dsimp only [Ws]
    rw [WeierstrassCurve.variableChange_c₆, hu_toShort, inv_one, Units.val_one, one_pow, one_mul]
  have ha4_Ws : Ws.a₄ = -(1 / 48 : F) * W.c₄ := by
    have h := Ws.c₄_of_isShortNF
    rw [hc4_Ws] at h
    have h48 : (-48 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h48
    linear_combination -h
  have ha6_Ws : Ws.a₆ = -(1 / 864 : F) * W.c₆ := by
    have h := Ws.c₆_of_isShortNF
    rw [hc6_Ws] at h
    have h864 : (-864 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h864
    linear_combination -h
  have h6u : (6 : F) * u ≠ 0 := mul_ne_zero (by norm_num) hu
  have hdef :
      (varChangeToShortScale W hu) • W =
        (⟨Units.mk0 ((6 * u)⁻¹) (inv_ne_zero h6u), 0, 0, 0⟩ :
          WeierstrassCurve.VariableChange F) • Ws := by
    unfold varChangeToShortScale Ws
    rw [mul_smul]
  rw [hdef]
  unfold shortModelOfScale
  ext <;> simp only [WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val, Units.val_mk0,
    inv_inv, Ws.a₁_of_isShortNF, Ws.a₂_of_isShortNF, Ws.a₃_of_isShortNF, ha4_Ws, ha6_Ws] <;> ring

lemma shortModelOfScale_c₄ {F : Type*} [Field F] [CharZero F]
    (W : WeierstrassCurve F) {u : F} (hu : u ≠ 0) :
    (shortModelOfScale W u).c₄ = (6 * u) ^ 4 * W.c₄ := by
  rw [← varChangeToShortScale_smul W hu, WeierstrassCurve.variableChange_c₄]
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let : Invertible (3 : F) := invertibleOfNonzero three_ne_zero
  simp [varChangeToShortScale, WeierstrassCurve.VariableChange.mul_def,
    WeierstrassCurve.toShortNF, WeierstrassCurve.toCharNeTwoNF]

lemma shortModelOfScale_c₆ {F : Type*} [Field F] [CharZero F]
    (W : WeierstrassCurve F) {u : F} (hu : u ≠ 0) :
    (shortModelOfScale W u).c₆ = (6 * u) ^ 6 * W.c₆ := by
  rw [← varChangeToShortScale_smul W hu, WeierstrassCurve.variableChange_c₆]
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let : Invertible (3 : F) := invertibleOfNonzero three_ne_zero
  simp [varChangeToShortScale, WeierstrassCurve.VariableChange.mul_def,
    WeierstrassCurve.toShortNF, WeierstrassCurve.toCharNeTwoNF]

lemma shortModelOfScale_Δ {F : Type*} [Field F] [CharZero F]
    (W : WeierstrassCurve F) {u : F} (hu : u ≠ 0) :
    (shortModelOfScale W u).Δ = (6 * u) ^ 12 * W.Δ := by
  rw [← varChangeToShortScale_smul W hu, WeierstrassCurve.variableChange_Δ]
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let : Invertible (3 : F) := invertibleOfNonzero three_ne_zero
  simp [varChangeToShortScale, WeierstrassCurve.VariableChange.mul_def,
    WeierstrassCurve.toShortNF, WeierstrassCurve.toCharNeTwoNF]

lemma shortModelOfScale_isElliptic {F : Type*} [Field F] [CharZero F]
    (W : WeierstrassCurve F) [W.IsElliptic] {u : F} (hu : u ≠ 0) :
    (shortModelOfScale W u).IsElliptic := by
  rw [← varChangeToShortScale_smul W hu]
  infer_instance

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

lemma ordPlace_intCast_nonneg {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {m : ℤ} (hm : m ≠ 0) :
    0 ≤ ordPlace v (m : K) := by
  have hmK : (m : K) ≠ 0 := Int.cast_ne_zero.mpr hm
  rw [← finitePlace_le_one_iff_ordPlace_nonneg v hmK]
  have hcoe : (m : K) = (((m : 𝓞 K) : K)) := by simp
  rw [hcoe, ← FinitePlace.norm_embedding_eq, NumberField.RingOfIntegers.coe_eq_algebraMap]
  exact FinitePlace.norm_le_one K v.maximalIdeal (m : 𝓞 K)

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

/-- Local minimal discriminant exponent bound at every finite place `v`:
`ord_v(Δ_{min,v}(W)) ≤ 12 * ord_v(6) + 12 + (posLog v(W.j) + posLog v(W.j - 1728)) / log N(v)`. -/
lemma local_minimal_discriminant_ordPlace_le {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (W : WeierstrassCurve K) [W.IsElliptic] :
    (ordPlace v (W.minimal (localRingAtPlace v)).Δ : ℝ) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
      12 * Real.posLog (v ((6 : K)⁻¹)) +
        12 * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
        Real.posLog (v W.j) + Real.posLog (v (W.j - 1728)) := by
  let R_v := localRingAtPlace v
  let W_v := W.minimal R_v
  have : W_v.IsElliptic := minimal_isElliptic v W
  have : W_v.IsMinimal R_v := inferInstance
  have : W_v.IsIntegral R_v := inferInstance
  have hj_eq : W_v.j = W.j := by
    change ((W.exists_isMinimal R_v).choose • W).j = W.j
    exact WeierstrassCurve.variableChange_j W _
  have hΔ_ne : W_v.Δ ≠ 0 := minimal_Δ_ne_zero v W
  have hc4_int : v W_v.c₄ ≤ 1 :=
    (exists_lift_localRingAtPlace_iff v W_v.c₄).mp ⟨_, W_v.integralModel_c₄_eq R_v⟩
  have hc6_int : v W_v.c₆ ≤ 1 :=
    (exists_lift_localRingAtPlace_iff v W_v.c₆).mp ⟨_, W_v.integralModel_c₆_eq R_v⟩
  obtain ⟨π, hπ_ne, hord_π⟩ := exists_place_uniformizer v
  have hk_bound :
      ∀ k : ℕ,
        (W_v.c₄ = 0 ∨ (4 * k : ℤ) ≤ ordPlace v W_v.c₄) →
        (W_v.c₆ = 0 ∨ (6 * k : ℤ) ≤ ordPlace v W_v.c₆) →
        (k : ℤ) ≤ ordPlace v (6 : K) := by
    intro k hk4 hk6
    let u : K := (π ^ k)⁻¹
    have hu_ne : u ≠ 0 := inv_ne_zero (pow_ne_zero k hπ_ne)
    have hord_u : ordPlace v u = -(k : ℤ) := by
      have h1 : u = 1 / π ^ k := (one_div (π ^ k)).symm
      rw [h1, ordPlace_div v one_ne_zero (pow_ne_zero k hπ_ne),
        ordPlace_eq_zero_of_notMem_sUnitSupport one_ne_zero (by simp [mem_sUnitSupport_iff]),
        ordPlace_pow v hπ_ne k, hord_π, mul_one, zero_sub]
    let W_k := shortModelOfScale W_v u
    have hWk_int : W_k.IsIntegral R_v := by
      rw [isIntegral_localRingAtPlace_iff]
      refine ⟨by simp [W_k, shortModelOfScale], by simp [W_k, shortModelOfScale],
        by simp [W_k, shortModelOfScale], ?_, ?_⟩
      · dsimp only [W_k, shortModelOfScale]
        rcases eq_or_ne W_v.c₄ 0 with hc4 | hc4
        · simp [hc4]
        · have hk4' : (4 * k : ℤ) ≤ ordPlace v W_v.c₄ := hk4.resolve_left hc4
          have ha4_ne : -27 * u ^ 4 * W_v.c₄ ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hu_ne)) hc4
          rw [finitePlace_le_one_iff_ordPlace_nonneg v ha4_ne]
          have h1 := ordPlace_mul v (mul_ne_zero (by norm_num : (-27 : K) ≠ 0) (pow_ne_zero 4 hu_ne)) hc4
          have h2 := ordPlace_mul v (by norm_num : (-27 : K) ≠ 0) (pow_ne_zero 4 hu_ne)
          have h3 := ordPlace_pow v hu_ne 4
          have h27 : 0 ≤ ordPlace v ((-27 : ℤ) : K) := ordPlace_intCast_nonneg v (by decide)
          push_cast at h27
          rw [h1, h2, h3, hord_u]
          omega
      · dsimp only [W_k, shortModelOfScale]
        rcases eq_or_ne W_v.c₆ 0 with hc6 | hc6
        · simp [hc6]
        · have hk6' : (6 * k : ℤ) ≤ ordPlace v W_v.c₆ := hk6.resolve_left hc6
          have ha6_ne : -54 * u ^ 6 * W_v.c₆ ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hu_ne)) hc6
          rw [finitePlace_le_one_iff_ordPlace_nonneg v ha6_ne]
          have h1 := ordPlace_mul v (mul_ne_zero (by norm_num : (-54 : K) ≠ 0) (pow_ne_zero 6 hu_ne)) hc6
          have h2 := ordPlace_mul v (by norm_num : (-54 : K) ≠ 0) (pow_ne_zero 6 hu_ne)
          have h3 := ordPlace_pow v hu_ne 6
          have h54 : 0 ≤ ordPlace v ((-54 : ℤ) : K) := ordPlace_intCast_nonneg v (by decide)
          push_cast at h54
          rw [h1, h2, h3, hord_u]
          omega
    let C_min := (W.exists_isMinimal R_v).choose
    let C_k := varChangeToShortScale W_v hu_ne
    have hWk_smul : (C_k * C_min) • W = W_k := by
      rw [mul_smul]
      exact varChangeToShortScale_smul W_v hu_ne
    have hInt_smul : ((C_k * C_min) • W).IsIntegral R_v := by
      rwa [hWk_smul]
    have hmin_le := ordPlace_minimal_Δ_le_of_isIntegral v W (C_k * C_min) hInt_smul
    rw [hWk_smul] at hmin_le
    change ordPlace v W_v.Δ ≤ ordPlace v W_k.Δ at hmin_le
    have hΔ_k : W_k.Δ = (6 * u) ^ 12 * W_v.Δ := shortModelOfScale_Δ W_v hu_ne
    have h6u_ne : (6 : K) * u ≠ 0 := mul_ne_zero (by norm_num) hu_ne
    rw [hΔ_k, ordPlace_mul v (pow_ne_zero 12 h6u_ne) hΔ_ne,
      ordPlace_pow v h6u_ne 12, ordPlace_mul v (by norm_num) hu_ne, hord_u] at hmin_le
    omega
  have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
  have hord6_posLog :
      (ordPlace v (6 : K) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) =
        Real.posLog (v ((6 : K)⁻¹)) := by
    have h6_inv : ((6 : K)⁻¹) ≠ 0 := inv_ne_zero (by norm_num)
    have hord_inv : ordPlace v ((6 : K)⁻¹) = -ordPlace v (6 : K) := by
      have h := ordPlace_mul v (by norm_num : (6 : K) ≠ 0) h6_inv
      rw [mul_inv_cancel₀ (by norm_num : (6 : K) ≠ 0),
        ordPlace_eq_zero_of_notMem_sUnitSupport one_ne_zero (by simp [mem_sUnitSupport_iff])] at h
      omega
    have h6_nn : 0 ≤ ordPlace v ((6 : ℤ) : K) := ordPlace_intCast_nonneg v (by decide)
    push_cast at h6_nn
    have hmax := max_zero_neg_ordPlace_mul_log_eq_posLog v h6_inv
    rw [hord_inv, neg_neg, max_eq_right h6_nn] at hmax
    simpa using hmax
  have hcrel : (1728 : K) * W_v.Δ = W_v.c₄ ^ 3 - W_v.c₆ ^ 2 := W_v.c_relation
  have h1728_nn : 0 ≤ ordPlace v (1728 : K) := by
    simpa using ordPlace_intCast_nonneg v (m := 1728) (by decide)
  by_cases hc4 : W_v.c₄ = 0
  · have hc6 : W_v.c₆ ≠ 0 := by
      intro hc6
      rw [hc4, hc6] at hcrel
      norm_num at hcrel
      exact hΔ_ne hcrel
    have hc6_nn : 0 ≤ ordPlace v W_v.c₆ :=
      (finitePlace_le_one_iff_ordPlace_nonneg v hc6).mp hc6_int
    let k : ℕ := (ordPlace v W_v.c₆).toNat / 6
    have hk_le := hk_bound k (Or.inl hc4) (Or.inr (by omega))
    have hc6_le : ordPlace v W_v.c₆ ≤ 6 * ordPlace v (6 : K) + 5 := by omega
    have hrel' : (-1728 : K) * W_v.Δ = W_v.c₆ ^ 2 := by
      rw [hc4] at hcrel; linear_combination -hcrel
    have hord_rel : ordPlace v (-1728 : K) + ordPlace v W_v.Δ = 2 * ordPlace v W_v.c₆ := by
      have hp := ordPlace_pow v hc6 2
      push_cast at hp
      rw [← ordPlace_mul v (by norm_num) hΔ_ne, hrel', hp]
    have hneg1728 : 0 ≤ ordPlace v (-1728 : K) := by
      simpa using ordPlace_intCast_nonneg v (m := -1728) (by decide)
    have hΔ_le : ordPlace v W_v.Δ ≤ 12 * ordPlace v (6 : K) + 12 := by omega
    have hmul := mul_le_mul_of_nonneg_right (show (ordPlace v W_v.Δ : ℝ) ≤
      12 * (ordPlace v (6 : K) : ℝ) + 12 by exact_mod_cast hΔ_le) hlog_nn
    have hp1 : 0 ≤ Real.posLog (v W.j) := Real.posLog_nonneg
    have hp2 : 0 ≤ Real.posLog (v (W.j - 1728)) := Real.posLog_nonneg
    linarith
  · by_cases hc6 : W_v.c₆ = 0
    · have hc4_nn : 0 ≤ ordPlace v W_v.c₄ :=
        (finitePlace_le_one_iff_ordPlace_nonneg v hc4).mp hc4_int
      let k : ℕ := (ordPlace v W_v.c₄).toNat / 4
      have hk_le := hk_bound k (Or.inr (by omega)) (Or.inl hc6)
      have hc4_le : ordPlace v W_v.c₄ ≤ 4 * ordPlace v (6 : K) + 3 := by omega
      have hrel' : (1728 : K) * W_v.Δ = W_v.c₄ ^ 3 := by
        rw [hc6] at hcrel; linear_combination hcrel
      have hord_rel : ordPlace v (1728 : K) + ordPlace v W_v.Δ = 3 * ordPlace v W_v.c₄ := by
        have hp := ordPlace_pow v hc4 3
        push_cast at hp
        rw [← ordPlace_mul v (by norm_num) hΔ_ne, hrel', hp]
      have hΔ_le : ordPlace v W_v.Δ ≤ 12 * ordPlace v (6 : K) + 12 := by omega
      have hmul := mul_le_mul_of_nonneg_right (show (ordPlace v W_v.Δ : ℝ) ≤
        12 * (ordPlace v (6 : K) : ℝ) + 12 by exact_mod_cast hΔ_le) hlog_nn
      have hp1 : 0 ≤ Real.posLog (v W.j) := Real.posLog_nonneg
      have hp2 : 0 ≤ Real.posLog (v (W.j - 1728)) := Real.posLog_nonneg
      linarith
    · have hc4_nn : 0 ≤ ordPlace v W_v.c₄ :=
        (finitePlace_le_one_iff_ordPlace_nonneg v hc4).mp hc4_int
      have hc6_nn : 0 ≤ ordPlace v W_v.c₆ :=
        (finitePlace_le_one_iff_ordPlace_nonneg v hc6).mp hc6_int
      let k : ℕ := min ((ordPlace v W_v.c₄).toNat / 4) ((ordPlace v W_v.c₆).toNat / 6)
      have hk4 : (4 * k : ℤ) ≤ ordPlace v W_v.c₄ := by
        have h : k ≤ (ordPlace v W_v.c₄).toNat / 4 := Nat.min_le_left _ _
        omega
      have hk6 : (6 * k : ℤ) ≤ ordPlace v W_v.c₆ := by
        have h : k ≤ (ordPlace v W_v.c₆).toNat / 6 := Nat.min_le_right _ _
        omega
      have hk_le := hk_bound k (Or.inr hk4) (Or.inr hk6)
      have hj_ne : W.j ≠ 0 := by
        rw [← hj_eq, WeierstrassCurve.j_eq]
        exact mul_ne_zero (inv_ne_zero hΔ_ne) (pow_ne_zero 3 hc4)
      have hj1728_eq : W.j - 1728 = W_v.Δ⁻¹ * W_v.c₆ ^ 2 := by
        have hj_id : W.j * W_v.Δ = W_v.c₄ ^ 3 := by
          rw [← hj_eq, WeierstrassCurve.j_eq]; field_simp [hΔ_ne]
        apply mul_right_cancel₀ hΔ_ne
        have hrhs : W_v.Δ⁻¹ * W_v.c₆ ^ 2 * W_v.Δ = W_v.c₆ ^ 2 := by field_simp [hΔ_ne]
        rw [hrhs]
        linear_combination hj_id - hcrel
      have hj1728_ne : W.j - 1728 ≠ 0 := by
        rw [hj1728_eq]
        exact mul_ne_zero (inv_ne_zero hΔ_ne) (pow_ne_zero 2 hc6)
      rcases le_total ((ordPlace v W_v.c₄).toNat / 4) ((ordPlace v W_v.c₆).toNat / 6) with
        hle_min | hle_min
      · have hmin : k = (ordPlace v W_v.c₄).toNat / 4 := Nat.min_eq_left hle_min
        have hk' : ((ordPlace v W_v.c₄).toNat / 4 : ℤ) ≤ ordPlace v (6 : K) := by
          rwa [hmin] at hk_le
        have hc4_le : ordPlace v W_v.c₄ ≤ 4 * ordPlace v (6 : K) + 3 := by omega
        have hj_ord : ordPlace v W.j = 3 * ordPlace v W_v.c₄ - ordPlace v W_v.Δ := by
          have hj_div : W.j = W_v.c₄ ^ 3 / W_v.Δ := by
            rw [← hj_eq, WeierstrassCurve.j_eq, div_eq_mul_inv, mul_comm]
          rw [hj_div, ordPlace_div v (pow_ne_zero 3 hc4) hΔ_ne, ordPlace_pow v hc4 3]
          push_cast; rfl
        have hΔ_le :
            ordPlace v W_v.Δ ≤ 12 * ordPlace v (6 : K) + 12 + max 0 (-ordPlace v W.j) := by
          omega
        have hmul := mul_le_mul_of_nonneg_right (show (ordPlace v W_v.Δ : ℝ) ≤
          12 * (ordPlace v (6 : K) : ℝ) + 12 + ((max (0 : ℤ) (-ordPlace v W.j) : ℤ) : ℝ) by
            exact_mod_cast hΔ_le) hlog_nn
        rw [add_mul, add_mul, max_zero_neg_ordPlace_mul_log_eq_posLog v hj_ne] at hmul
        have hp2 : 0 ≤ Real.posLog (v (W.j - 1728)) := Real.posLog_nonneg
        linarith
      · have hmin : k = (ordPlace v W_v.c₆).toNat / 6 := Nat.min_eq_right hle_min
        have hk' : ((ordPlace v W_v.c₆).toNat / 6 : ℤ) ≤ ordPlace v (6 : K) := by
          rwa [hmin] at hk_le
        have hc6_le : ordPlace v W_v.c₆ ≤ 6 * ordPlace v (6 : K) + 5 := by omega
        have hj1728_ord : ordPlace v (W.j - 1728) = 2 * ordPlace v W_v.c₆ - ordPlace v W_v.Δ := by
          have hj_div : W.j - 1728 = W_v.c₆ ^ 2 / W_v.Δ := by
            rw [hj1728_eq, div_eq_mul_inv, mul_comm]
          rw [hj_div, ordPlace_div v (pow_ne_zero 2 hc6) hΔ_ne, ordPlace_pow v hc6 2]
          push_cast; rfl
        have hΔ_le :
            ordPlace v W_v.Δ ≤
              12 * ordPlace v (6 : K) + 12 + max 0 (-ordPlace v (W.j - 1728)) := by
          omega
        have hmul := mul_le_mul_of_nonneg_right (show (ordPlace v W_v.Δ : ℝ) ≤
          12 * (ordPlace v (6 : K) : ℝ) + 12 +
            ((max (0 : ℤ) (-ordPlace v (W.j - 1728)) : ℤ) : ℝ) by
            exact_mod_cast hΔ_le) hlog_nn
        rw [add_mul, add_mul, max_zero_neg_ordPlace_mul_log_eq_posLog v hj1728_ne] at hmul
        have hp1 : 0 ≤ Real.posLog (v W.j) := Real.posLog_nonneg
        linarith

/-- **Universal Elliptic Minimal Discriminant vs. `j`-Height & Conductor Inequality**:
For every elliptic curve `W / K` over any algebraic number field `K`,
`ellipticLogMinDiscr W ≤ 2 * absoluteLogHeight W.j + 12 * ellipticLogRadConductor W + 36`. -/
theorem ellipticLogMinDiscr_le_j_add_conductor {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ellipticLogMinDiscr W ≤
      2 * absoluteLogHeight W.j + 12 * ellipticLogRadConductor W + 36 := by
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ ellipticBadPlaces W) =>
    local_minimal_discriminant_ordPlace_le v W
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have h1 :
      (∑ v ∈ ellipticBadPlaces W, Real.posLog (v ((6 : K)⁻¹))) ≤
        (Module.finrank ℚ K : ℝ) * Real.log 6 := by
    calc
      (∑ v ∈ ellipticBadPlaces W, Real.posLog (v ((6 : K)⁻¹)))
        ≤ Height.logHeight₁ ((6 : K)⁻¹) := sum_posLog_finitePlace_le_logHeight₁ _ _
      _ = Height.logHeight₁ (6 : K) := Height.logHeight₁_inv _
      _ = (Module.finrank ℚ K : ℝ) * absoluteLogHeight ((6 : ℕ) : K) := by
          simpa using logHeight₁_eq_finrank_mul_absoluteLogHeight ((6 : ℕ) : K)
      _ ≤ (Module.finrank ℚ K : ℝ) * Real.log (6 : ℝ) :=
          mul_le_mul_of_nonneg_left (absoluteLogHeight_natCast_le 6) hn_pos.le
  have h2 :
      (∑ v ∈ ellipticBadPlaces W, Real.posLog (v W.j)) ≤
        (Module.finrank ℚ K : ℝ) * absoluteLogHeight W.j := by
    exact (sum_posLog_finitePlace_le_logHeight₁ _ _).trans
      (le_of_eq (logHeight₁_eq_finrank_mul_absoluteLogHeight W.j))
  have h3 :
      (∑ v ∈ ellipticBadPlaces W, Real.posLog (v (W.j - 1728))) ≤
        (Module.finrank ℚ K : ℝ) * (absoluteLogHeight W.j + Real.log 1728 + Real.log 2) := by
    have ha := (sum_posLog_finitePlace_le_logHeight₁ (ellipticBadPlaces W) (W.j - 1728)).trans
      (le_of_eq (logHeight₁_eq_finrank_mul_absoluteLogHeight (W.j - 1728)))
    have hb := absoluteLogHeight_sub_le W.j ((1728 : ℕ) : K)
    have hc : absoluteLogHeight ((1728 : ℕ) : K) ≤ Real.log (1728 : ℝ) :=
      absoluteLogHeight_natCast_le 1728
    have hd : absoluteLogHeight (W.j - 1728) ≤
        absoluteLogHeight W.j + Real.log 1728 + Real.log 2 := by
      have hb' : absoluteLogHeight (W.j - 1728) ≤
          Real.log 2 + absoluteLogHeight W.j + absoluteLogHeight ((1728 : ℕ) : K) := by
        simpa using hb
      linarith
    exact ha.trans (mul_le_mul_of_nonneg_left hd hn_pos.le)
  have hlog6 : Real.log (6 : ℝ) ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h65 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
    have hpow10 : (6 / 5 : ℝ) ^ 10 ≤ (Real.exp (1 / 5)) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) h65 10
    rw [← Real.exp_nat_mul] at hpow10
    have hexp_eq : ((10 : ℕ) : ℝ) * (1 / 5 : ℝ) = 2 := by norm_num
    rw [hexp_eq] at hpow10
    have hnum : (6 : ℝ) ≤ (6 / 5 : ℝ) ^ 10 := by norm_num
    exact hnum.trans hpow10
  have hlog1728 : Real.log (1728 : ℝ) + Real.log (2 : ℝ) ≤ 12 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_le_iff_le_exp (by norm_num)]
    have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow12 : (2 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 :=
      pow_le_pow_left₀ (by norm_num) h2_le_exp1 12
    rw [← Real.exp_nat_mul] at hpow12
    have hexp_eq : ((12 : ℕ) : ℝ) * 1 = 12 := by norm_num
    rw [hexp_eq] at hpow12
    have hnum : (1728 * 2 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
    exact hnum.trans hpow12
  unfold ellipticLogMinDiscr ellipticLogRadConductor siegelLogConductor
  rw [div_le_iff₀ hn_pos]
  have hcond_eq :
      ((∑ v ∈ ellipticBadPlaces W, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) /
          (Module.finrank ℚ K : ℝ)) * (Module.finrank ℚ K : ℝ) =
        ∑ v ∈ ellipticBadPlaces W, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    div_mul_cancel₀ _ hn_pos.ne'
  nlinarith [hsum, h1, h2, h3, hlog6, hlog1728, hcond_eq]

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

/-- **Class-Number-Free Minkowski `𝓞 K`-Integral Short Weierstrass Model Theorem**:
Every elliptic curve `W / K` over an algebraic number field `K` is `K`-isomorphic via an explicit
`C : WeierstrassCurve.VariableChange K` to a short normal form curve `W' = C • W` with global
`𝓞 K`-integral coefficients (`W'.IsShortNF` and `W'.IsIntegral (𝓞 K)`) such that
`max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆) ≤ 3 * log |discr K| / [K : ℚ] + ellipticLogMinDiscr W + absoluteLogHeight W.j + 18`,
with **zero** dependence on the class number `h_K` or unit regulator `R_K`. -/
theorem exists_integral_shortNF_model_height_le {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ (C : WeierstrassCurve.VariableChange K) (W' : WeierstrassCurve K),
      C • W = W' ∧
        W'.IsShortNF ∧
        W'.IsIntegral (𝓞 K) ∧
        max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆) ≤
          3 * Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) +
            ellipticLogMinDiscr W + absoluteLogHeight W.j + 18 := by
  let n : ℕ := Module.finrank ℚ K
  have hn_pos : 0 < n := finrank_rat_pos K
  have hn_rpos : (0 : ℝ) < (n : ℝ) := finrank_rat_cast_pos K
  have hΔ_ne : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hcrel : (1728 : K) * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hdiscr_pos : 0 < |(NumberField.discr K : ℝ)| := zero_lt_one.trans_le hdiscr_ge1
  -- 1. Finite support set `S_W` and local fractional-ideal exponents `m_exp`
  let S_c4 : Finset (FinitePlace K) :=
    if hc4 : W.c₄ ≠ 0 then sUnitSupport W.c₄ hc4 else ∅
  let S_c6 : Finset (FinitePlace K) :=
    if hc6 : W.c₆ ≠ 0 then sUnitSupport W.c₆ hc6 else ∅
  let S_W : Finset (FinitePlace K) :=
    ellipticBadPlaces W ∪ sUnitSupport W.Δ hΔ_ne ∪ S_c4 ∪ S_c6
  let m_exp : FinitePlace K → ℤ := fun v =>
    if W.c₄ ≠ 0 ∧ W.c₆ ≠ 0 then
      min ⌊(ordPlace v W.c₄ : ℝ) / 4⌋ ⌊(ordPlace v W.c₆ : ℝ) / 6⌋
    else if W.c₄ ≠ 0 then
      ⌊(ordPlace v W.c₄ : ℝ) / 4⌋
    else
      ⌊(ordPlace v W.c₆ : ℝ) / 6⌋
  have hm_c4 : ∀ v : FinitePlace K, W.c₄ ≠ 0 → 4 * m_exp v ≤ ordPlace v W.c₄ := by
    intro v hc4
    have hf : 4 * (⌊(ordPlace v W.c₄ : ℝ) / 4⌋ : ℝ) ≤ (ordPlace v W.c₄ : ℝ) := by
      have h := Int.floor_le ((ordPlace v W.c₄ : ℝ) / 4); linarith
    have hf_int : 4 * ⌊(ordPlace v W.c₄ : ℝ) / 4⌋ ≤ ordPlace v W.c₄ := by exact_mod_cast hf
    dsimp only [m_exp]
    split_ifs with h1
    · have hmin : min ⌊(ordPlace v W.c₄ : ℝ) / 4⌋ ⌊(ordPlace v W.c₆ : ℝ) / 6⌋ ≤
          ⌊(ordPlace v W.c₄ : ℝ) / 4⌋ := min_le_left _ _
      omega
    · exact hf_int
  have hm_c6 : ∀ v : FinitePlace K, W.c₆ ≠ 0 → 6 * m_exp v ≤ ordPlace v W.c₆ := by
    intro v hc6
    have hf : 6 * (⌊(ordPlace v W.c₆ : ℝ) / 6⌋ : ℝ) ≤ (ordPlace v W.c₆ : ℝ) := by
      have h := Int.floor_le ((ordPlace v W.c₆ : ℝ) / 6); linarith
    have hf_int : 6 * ⌊(ordPlace v W.c₆ : ℝ) / 6⌋ ≤ ordPlace v W.c₆ := by exact_mod_cast hf
    dsimp only [m_exp]
    split_ifs with h1 h2
    · have hmin : min ⌊(ordPlace v W.c₄ : ℝ) / 4⌋ ⌊(ordPlace v W.c₆ : ℝ) / 6⌋ ≤
          ⌊(ordPlace v W.c₆ : ℝ) / 6⌋ := min_le_right _ _
      omega
    · exact (h1 ⟨h2, hc6⟩).elim
    · exact hf_int
  have hm_zero_outside : ∀ v : FinitePlace K, v ∉ S_W → m_exp v = 0 := by
    intro v hv
    have hnot_c4 : v ∉ S_c4 := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hnot_c6 : v ∉ S_c6 := fun h => hv (Finset.mem_union_right _ h)
    have hfl4 : W.c₄ ≠ 0 → ⌊(ordPlace v W.c₄ : ℝ) / 4⌋ = 0 := by
      intro hc4
      have hnot : v ∉ sUnitSupport W.c₄ hc4 := by simpa [S_c4, hc4] using hnot_c4
      rw [ordPlace_eq_zero_of_notMem_sUnitSupport hc4 hnot]
      norm_num
    have hfl6 : W.c₆ ≠ 0 → ⌊(ordPlace v W.c₆ : ℝ) / 6⌋ = 0 := by
      intro hc6
      have hnot : v ∉ sUnitSupport W.c₆ hc6 := by simpa [S_c6, hc6] using hnot_c6
      rw [ordPlace_eq_zero_of_notMem_sUnitSupport hc6 hnot]
      norm_num
    have hc4_or_c6 : W.c₄ ≠ 0 ∨ W.c₆ ≠ 0 := by
      by_contra hboth; push Not at hboth
      rw [hboth.1, hboth.2] at hcrel; norm_num at hcrel; exact hΔ_ne hcrel
    dsimp only [m_exp]
    split_ifs with h1 h2
    · rw [hfl4 h1.1, hfl6 h1.2, min_self]
    · exact hfl4 h2
    · exact hfl6 (hc4_or_c6.resolve_left h2)
  -- Compare `12 * m_exp v` against `ordPlace v W.Δ - ordPlace v (W.minimal ...).Δ`
  have hm_vs_min :
      ∀ v : FinitePlace K,
        -12 * m_exp v ≤ ordPlace v (W.minimal (localRingAtPlace v)).Δ - ordPlace v W.Δ := by
    intro v
    let R_v := localRingAtPlace v
    let C_v := (W.exists_isMinimal R_v).choose
    let W_v := W.minimal R_v
    have hWv_eq : W_v = C_v • W := rfl
    have : W_v.IsMinimal R_v := inferInstance
    have : W_v.IsIntegral R_v := inferInstance
    let t_v : ℤ := ordPlace v (C_v.u : K)
    have hu_ne : (C_v.u : K) ≠ 0 := C_v.u.ne_zero
    have hu_inv_ord : ordPlace v ((C_v.u⁻¹ : Kˣ) : K) = -t_v := by
      have h1 := ordPlace_mul v hu_ne C_v.u⁻¹.ne_zero
      have hmul : (C_v.u : K) * ((C_v.u⁻¹ : Kˣ) : K) = 1 := C_v.u.mul_inv
      rw [hmul, ordPlace_eq_zero_of_notMem_sUnitSupport one_ne_zero (by simp [mem_sUnitSupport_iff])] at h1
      dsimp only [t_v]; omega
    have hΔ_rel : ordPlace v W_v.Δ = -12 * t_v + ordPlace v W.Δ := by
      have h1 : W_v.Δ = ((C_v.u⁻¹ : Kˣ) : K) ^ 12 * W.Δ := by
        rw [hWv_eq, WeierstrassCurve.variableChange_Δ]
      rw [h1, ordPlace_mul v (pow_ne_zero 12 C_v.u⁻¹.ne_zero) hΔ_ne,
        ordPlace_pow v C_v.u⁻¹.ne_zero 12, hu_inv_ord]
      ring
    have ht_c4 : W.c₄ ≠ 0 → t_v ≤ ⌊(ordPlace v W.c₄ : ℝ) / 4⌋ := by
      intro hc4
      have hWv_c4_ne : W_v.c₄ ≠ 0 := by
        rw [hWv_eq, WeierstrassCurve.variableChange_c₄]
        exact mul_ne_zero (pow_ne_zero 4 C_v.u⁻¹.ne_zero) hc4
      have hint4 : v W_v.c₄ ≤ 1 :=
        (exists_lift_localRingAtPlace_iff v W_v.c₄).mp ⟨_, W_v.integralModel_c₄_eq R_v⟩
      have hnn4 : 0 ≤ ordPlace v W_v.c₄ :=
        (finitePlace_le_one_iff_ordPlace_nonneg v hWv_c4_ne).mp hint4
      have hord4 : ordPlace v W_v.c₄ = -4 * t_v + ordPlace v W.c₄ := by
        have h1 : W_v.c₄ = ((C_v.u⁻¹ : Kˣ) : K) ^ 4 * W.c₄ := by
          rw [hWv_eq, WeierstrassCurve.variableChange_c₄]
        rw [h1, ordPlace_mul v (pow_ne_zero 4 C_v.u⁻¹.ne_zero) hc4,
          ordPlace_pow v C_v.u⁻¹.ne_zero 4, hu_inv_ord]
        ring
      have h4t : 4 * t_v ≤ ordPlace v W.c₄ := by omega
      refine Int.le_floor.mpr ?_
      have hr : (4 : ℝ) * (t_v : ℝ) ≤ (ordPlace v W.c₄ : ℝ) := by exact_mod_cast h4t
      linarith
    have ht_c6 : W.c₆ ≠ 0 → t_v ≤ ⌊(ordPlace v W.c₆ : ℝ) / 6⌋ := by
      intro hc6
      have hWv_c6_ne : W_v.c₆ ≠ 0 := by
        rw [hWv_eq, WeierstrassCurve.variableChange_c₆]
        exact mul_ne_zero (pow_ne_zero 6 C_v.u⁻¹.ne_zero) hc6
      have hint6 : v W_v.c₆ ≤ 1 :=
        (exists_lift_localRingAtPlace_iff v W_v.c₆).mp ⟨_, W_v.integralModel_c₆_eq R_v⟩
      have hnn6 : 0 ≤ ordPlace v W_v.c₆ :=
        (finitePlace_le_one_iff_ordPlace_nonneg v hWv_c6_ne).mp hint6
      have hord6 : ordPlace v W_v.c₆ = -6 * t_v + ordPlace v W.c₆ := by
        have h1 : W_v.c₆ = ((C_v.u⁻¹ : Kˣ) : K) ^ 6 * W.c₆ := by
          rw [hWv_eq, WeierstrassCurve.variableChange_c₆]
        rw [h1, ordPlace_mul v (pow_ne_zero 6 C_v.u⁻¹.ne_zero) hc6,
          ordPlace_pow v C_v.u⁻¹.ne_zero 6, hu_inv_ord]
        ring
      have h6t : 6 * t_v ≤ ordPlace v W.c₆ := by omega
      refine Int.le_floor.mpr ?_
      have hr : (6 : ℝ) * (t_v : ℝ) ≤ (ordPlace v W.c₆ : ℝ) := by exact_mod_cast h6t
      linarith
    have hc4_or_c6 : W.c₄ ≠ 0 ∨ W.c₆ ≠ 0 := by
      by_contra hboth; push Not at hboth
      rw [hboth.1, hboth.2] at hcrel; norm_num at hcrel; exact hΔ_ne hcrel
    have ht_le_m : t_v ≤ m_exp v := by
      dsimp only [m_exp]
      split_ifs with h1 h2
      · exact le_min (ht_c4 h1.1) (ht_c6 h1.2)
      · exact ht_c4 h2
      · exact ht_c6 (hc4_or_c6.resolve_left h2)
    dsimp only [W_v, R_v] at hΔ_rel
    omega
  -- 2. Fractional ideal `𝔘` and its log norm bound via the Product Formula on `W.Δ`
  let 𝔘 : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    ∏ v ∈ S_W, (primeUnitIdeal v) ^ (-m_exp v)
  have hlog_norm_𝔘_le :
      (∑ v ∈ S_W, ((-m_exp v : ℤ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        ((n : ℝ) * ellipticLogMinDiscr W -
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w W.Δ)) / 12 := by
    have h12 :
        12 * (∑ v ∈ S_W, ((-m_exp v : ℤ) : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          (∑ v ∈ S_W, (ordPlace v (W.minimal (localRingAtPlace v)).Δ : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) -
          (∑ v ∈ S_W, (ordPlace v W.Δ : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
      have hv_le : ((-12 * m_exp v : ℤ) : ℝ) ≤
          (ordPlace v (W.minimal (localRingAtPlace v)).Δ - ordPlace v W.Δ : ℝ) := by
        exact_mod_cast hm_vs_min v
      have hm := mul_le_mul_of_nonneg_right hv_le hlog_nn
      push_cast at hm ⊢
      linarith
    have hmin_sum :
        (∑ v ∈ S_W, (ordPlace v (W.minimal (localRingAtPlace v)).Δ : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          (n : ℝ) * ellipticLogMinDiscr W := by
      have hsub_bad : ellipticBadPlaces W ⊆ S_W :=
        Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      have hsum_eq :
          (∑ v ∈ S_W, (ordPlace v (W.minimal (localRingAtPlace v)).Δ : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
            ∑ v ∈ ellipticBadPlaces W, (ordPlace v (W.minimal (localRingAtPlace v)).Δ : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        refine (Finset.sum_subset hsub_bad ?_).symm
        intro v _ hv_not_bad
        rw [mem_ellipticBadPlaces_iff, not_not, hasGoodReduction_minimal_iff] at hv_not_bad
        simp [hv_not_bad]
      rw [hsum_eq]
      unfold ellipticLogMinDiscr
      exact (mul_div_cancel₀ _ hn_rpos.ne').symm
    have hpf_Δ :
        (∑ v ∈ S_W, (ordPlace v W.Δ : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w W.Δ) := by
      have hpf_prod := NumberField.prod_abs_eq_one hΔ_ne
      have hsub_Δ : sUnitSupport W.Δ hΔ_ne ⊆ S_W :=
        Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      have hsupp : (fun v : FinitePlace K => v W.Δ).mulSupport ⊆ (S_W : Set (FinitePlace K)) := by
        intro v hv
        exact Finset.mem_coe.mpr (hsub_Δ ((mem_sUnitSupport_iff hΔ_ne v).mpr hv))
      rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hpf_prod
      have hw_pos : ∀ w : InfinitePlace K, 0 < w W.Δ := fun w => InfinitePlace.pos_iff.mpr hΔ_ne
      have hv_pos : ∀ v : FinitePlace K, 0 < v W.Δ := fun v => FinitePlace.pos_iff.mpr hΔ_ne
      have hlog := congrArg Real.log hpf_prod
      rw [Real.log_one,
        Real.log_mul (Finset.prod_pos fun w _ => pow_pos (hw_pos w) _).ne'
          (Finset.prod_pos fun v _ => hv_pos v).ne',
        Real.log_prod (fun w _ => (pow_pos (hw_pos w) _).ne'),
        Real.log_prod (fun v _ => (hv_pos v).ne')] at hlog
      have hfin_rw :
          (∑ v ∈ S_W, Real.log (v W.Δ)) =
            -∑ v ∈ S_W, (ordPlace v W.Δ : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hΔ_ne, Real.log_zpow]
        push_cast; ring
      have hinf_rw :
          (∑ w : InfinitePlace K, Real.log (w W.Δ ^ w.mult)) =
            ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w W.Δ) := by
        refine Finset.sum_congr rfl fun w _ => Real.log_pow _ _
      rw [hinf_rw, hfin_rw] at hlog
      linarith
    rw [hmin_sum, hpf_Δ] at h12
    linarith
  -- 3. Archimedean invariant scale `M w = max (w W.c₄ ^ (1/4)) (w W.c₆ ^ (1/6)) > 0`
  let M_arch : InfinitePlace K → ℝ :=
    fun w => max ((w W.c₄) ^ (1 / 4 : ℝ)) ((w W.c₆) ^ (1 / 6 : ℝ))
  have hM_pos : ∀ w : InfinitePlace K, 0 < M_arch w := by
    intro w
    dsimp only [M_arch]
    by_cases hc4 : W.c₄ ≠ 0
    · exact lt_of_lt_of_le (Real.rpow_pos_of_pos (InfinitePlace.pos_iff.mpr hc4) _)
        (le_max_left _ _)
    · push Not at hc4
      have hc6 : W.c₆ ≠ 0 := by
        intro hc6; rw [hc4, hc6] at hcrel; norm_num at hcrel; exact hΔ_ne hcrel
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos (InfinitePlace.pos_iff.mpr hc6) _)
        (le_max_right _ _)
  have hM_c4 : ∀ w : InfinitePlace K, w W.c₄ ≤ (M_arch w) ^ (4 : ℕ) := by
    intro w
    have h1 : (w W.c₄) ^ (1 / 4 : ℝ) ≤ M_arch w := le_max_left _ _
    have h2 : (((w W.c₄) ^ (1 / 4 : ℝ)) ^ (4 : ℕ)) ≤ (M_arch w) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_nonneg (apply_nonneg w _) _) h1 4
    have h3 : (((w W.c₄) ^ (1 / 4 : ℝ)) ^ (4 : ℕ)) = w W.c₄ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (apply_nonneg w _)]
      norm_num
    rwa [h3] at h2
  have hM_c6 : ∀ w : InfinitePlace K, w W.c₆ ≤ (M_arch w) ^ (6 : ℕ) := by
    intro w
    have h1 : (w W.c₆) ^ (1 / 6 : ℝ) ≤ M_arch w := le_max_right _ _
    have h2 : (((w W.c₆) ^ (1 / 6 : ℝ)) ^ (6 : ℕ)) ≤ (M_arch w) ^ (6 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_nonneg (apply_nonneg w _) _) h1 6
    have h3 : (((w W.c₆) ^ (1 / 6 : ℝ)) ^ (6 : ℕ)) = w W.c₆ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (apply_nonneg w _)]
      norm_num
    rwa [h3] at h2
  have hM12_le :
      ∀ w : InfinitePlace K,
        12 * Real.log (M_arch w) ≤
          Real.log 1729 + Real.log (w W.Δ) + Real.posLog (w W.j) := by
    intro w
    have hwΔ_pos : 0 < w W.Δ := InfinitePlace.pos_iff.mpr hΔ_ne
    have hM12_val : (M_arch w) ^ (12 : ℕ) ≤ 1729 * w W.Δ * max 1 (w W.j) := by
      have hj_id : W.c₄ ^ 3 = W.j * W.Δ := by
        rw [WeierstrassCurve.j_eq]
        field_simp [hΔ_ne]
      have hc4_3 : (w W.c₄) ^ (3 : ℕ) ≤ 1729 * w W.Δ * max 1 (w W.j) := by
        have hw_id : (w W.c₄) ^ (3 : ℕ) = w W.j * w W.Δ := by
          rw [← map_pow, hj_id, map_mul]
        rw [hw_id]
        have hle1 : w W.j ≤ max 1 (w W.j) := le_max_right _ _
        have hmax_pos : 0 < max 1 (w W.j) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        nlinarith [hwΔ_pos, hle1, hmax_pos]
      have hc6_2 : (w W.c₆) ^ (2 : ℕ) ≤ 1729 * w W.Δ * max 1 (w W.j) := by
        have hc6_id : W.c₆ ^ 2 = W.j * W.Δ + (-1728 : K) * W.Δ := by
          linear_combination hcrel + hj_id
        have htri : (w W.c₆) ^ (2 : ℕ) ≤ w (W.j * W.Δ) + w ((-1728 : K) * W.Δ) := by
          rw [← map_pow, hc6_id]
          exact w.val.add_le _ _
        have hw1728 : w (-1728 : K) ≤ 1728 := by
          simpa using infinitePlace_neg_natCast_le w 1728
        rw [map_mul, map_mul] at htri
        have hle1 : 1 ≤ max 1 (w W.j) := le_max_left _ _
        have hlej : w W.j ≤ max 1 (w W.j) := le_max_right _ _
        nlinarith [htri, hw1728, hwΔ_pos, hle1, hlej]
      dsimp only [M_arch]
      rcases max_cases ((w W.c₄) ^ (1 / 4 : ℝ)) ((w W.c₆) ^ (1 / 6 : ℝ)) with
        ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq, ← Real.rpow_natCast, ← Real.rpow_mul (apply_nonneg w _)]
        have hrw : (1 / 4 : ℝ) * (12 : ℕ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [hrw, Real.rpow_natCast]
        exact hc4_3
      · rw [heq, ← Real.rpow_natCast, ← Real.rpow_mul (apply_nonneg w _)]
        have hrw : (1 / 6 : ℝ) * (12 : ℕ) = ((2 : ℕ) : ℝ) := by norm_num
        rw [hrw, Real.rpow_natCast]
        exact hc6_2
    have hmax_pos : 0 < max (1 : ℝ) (w W.j) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlog := Real.log_le_log (pow_pos (hM_pos w) 12) hM12_val
    rw [Real.log_pow, Real.log_mul (mul_pos (by norm_num) hwΔ_pos).ne' hmax_pos.ne',
      Real.log_mul (by norm_num) hwΔ_pos.ne',
      ← Real.posLog_eq_log_max_one (apply_nonneg w W.j)] at hlog
    push_cast at hlog
    linarith
  -- 4. Minkowski convex-body extraction on `𝔘`
  let L_norm : ℝ :=
    ∑ v ∈ S_W, ((-m_exp v : ℤ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  let S_M : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (M_arch w)
  let B_scale : ℝ :=
    Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
      (L_norm + S_M) / (n : ℝ)
  let rad_real : InfinitePlace K → ℝ := fun w => Real.exp (B_scale - Real.log (M_arch w))
  let rad_nn : InfinitePlace K → ℝ≥0 := fun w => ⟨rad_real w, (Real.exp_pos _).le⟩
  have hrad_prod :
      (∏ w : InfinitePlace K, (rad_real w) ^ w.mult) =
        (3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
          ((FractionalIdeal.absNorm (𝔘.1) : ℚ) : ℝ) := by
    have hprod_exp :
        (∏ w : InfinitePlace K, (rad_real w) ^ w.mult) =
          Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * (B_scale - Real.log (M_arch w))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      dsimp only [rad_real]
      rw [← Real.exp_nat_mul]
    rw [hprod_exp]
    have hsum_mult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (n : ℝ) := by
      exact_mod_cast (InfinitePlace.sum_mult_eq (K := K))
    have hsum_lin :
        (∑ w : InfinitePlace K, (w.mult : ℝ) * (B_scale - Real.log (M_arch w))) =
          (n : ℝ) * Real.log 3 + (1 / 2) * Real.log |(NumberField.discr K : ℝ)| + L_norm := by
      have hexp : ∀ w : InfinitePlace K,
          (w.mult : ℝ) * (B_scale - Real.log (M_arch w)) =
            (w.mult : ℝ) * B_scale - (w.mult : ℝ) * Real.log (M_arch w) := fun _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_mult]
      change (n : ℝ) * B_scale - S_M = _
      dsimp only [B_scale]
      field_simp [hn_rpos.ne']
      ring
    rw [hsum_lin, Real.exp_add, Real.exp_add]
    have h3 : Real.exp ((n : ℝ) * Real.log 3) = (3 : ℝ) ^ n := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hD : Real.exp ((1 / 2) * Real.log |(NumberField.discr K : ℝ)|) =
        Real.sqrt |(NumberField.discr K : ℝ)| := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiscr_pos]; ring_nf
    rw [h3, hD, absNorm_prod_primeUnitIdeal_zpow]
  have hmink_lt :
      mixedEmbedding.minkowskiBound K 𝔘 < volume (mixedEmbedding.convexBodyLT K rad_nn) := by
    have hId_pos : 0 < ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) := by
      rw [absNorm_prod_primeUnitIdeal_zpow]; exact Real.exp_pos _
    have hlhs_le :
        mixedEmbedding.minkowskiBound K 𝔘 ≤
          ENNReal.ofReal
            ((2 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
              ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := by
      dsimp only [mixedEmbedding.minkowskiBound]
      rw [mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
        mixedEmbedding.volume_fundamentalDomain_latticeBasis]
      have hfin_dim : Module.finrank ℝ (mixedEmbedding.mixedSpace K) = n :=
        mixedEmbedding.finrank K
      have hinv_le : ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K) ≤ 1 :=
        pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
      have hsq :
          (↑(NNReal.sqrt ‖NumberField.discr K‖₊) : ℝ≥0∞) =
            ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
      have hpow2 : ((2 : ℝ≥0∞) ^ Module.finrank ℝ (mixedEmbedding.mixedSpace K)) =
          ENNReal.ofReal ((2 : ℝ) ^ n) := by
        rw [hfin_dim, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      calc
        ENNReal.ofReal ↑(FractionalIdeal.absNorm 𝔘.1) *
            ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K * ↑(NNReal.sqrt ‖NumberField.discr K‖₊)) *
            (2 : ℝ≥0∞) ^ Module.finrank ℝ (mixedEmbedding.mixedSpace K)
          ≤ ENNReal.ofReal ↑(FractionalIdeal.absNorm 𝔘.1) *
              (1 * ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|)) *
              ENNReal.ofReal ((2 : ℝ) ^ n) := by
            rw [hsq, hpow2]; gcongr
        _ = ENNReal.ofReal
              ((2 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := by
            rw [one_mul, ← ENNReal.ofReal_mul hId_pos.le,
              ← ENNReal.ofReal_mul (mul_nonneg hId_pos.le (Real.sqrt_nonneg _))]
            congr 1; ring
    have hrhs_ge :
        ENNReal.ofReal
          ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) ≤
          volume (mixedEmbedding.convexBodyLT K rad_nn) := by
      rw [mixedEmbedding.convexBodyLT_volume]
      have hfac : (1 : ℝ≥0∞) ≤ ↑(mixedEmbedding.convexBodyLTFactor K) := by
        exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor K
      have hprod_nn :
          ((∏ w : InfinitePlace K, (rad_nn w) ^ w.mult : ℝ≥0) : ℝ≥0∞) =
            ENNReal.ofReal
              ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast; exact hrad_prod
      rw [hprod_nn]
      calc
        ENNReal.ofReal
            ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
              ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ))
          = 1 * ENNReal.ofReal
              ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := (one_mul _).symm
        _ ≤ ↑(mixedEmbedding.convexBodyLTFactor K) *
              ENNReal.ofReal
                ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
                  ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := by gcongr
    have h2lt3 : (2 : ℝ) ^ n < (3 : ℝ) ^ n :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) hn_pos.ne'
    have hstrict :
        (2 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) <
          (3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) := by
      have hpos : 0 < Real.sqrt |(NumberField.discr K : ℝ)| *
          ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) :=
        mul_pos (Real.sqrt_pos.mpr hdiscr_pos) hId_pos
      nlinarith
    exact (hlhs_le.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict)).trans_le hrhs_ge
  obtain ⟨u, hu_mem, hu_ne, hu_arch⟩ :=
    mixedEmbedding.exists_ne_zero_mem_ideal_lt K 𝔘 hmink_lt
  -- 5. Verify `W' = shortModelOfScale W u` is `𝓞 K`-integral and bound `h_K(W'.a₄), h_K(W'.a₆)`
  let W' : WeierstrassCurve K := shortModelOfScale W u
  let C : WeierstrassCurve.VariableChange K := varChangeToShortScale W hu_ne
  have hord_u : ∀ v : FinitePlace K, -m_exp v ≤ ordPlace v u := by
    intro v
    have hle_sp : FractionalIdeal.spanSingleton (𝓞 K)⁰ u ≤ 𝔘.1 :=
      FractionalIdeal.spanSingleton_le_iff_mem.mpr hu_mem
    have hcnt := FractionalIdeal.count_mono K v.maximalIdeal
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hu_ne) hle_sp
    rw [count_prod_primeUnitIdeal_zpow] at hcnt
    change (if v ∈ S_W then -m_exp v else 0) ≤ ordPlace v u at hcnt
    by_cases hv : v ∈ S_W
    · simpa [hv] using hcnt
    · simp only [hv, ↓reduceIte] at hcnt
      rw [hm_zero_outside v hv, neg_zero]
      exact hcnt
  have ha4_fin : ∀ v : FinitePlace K, v W'.a₄ ≤ 1 := by
    intro v
    dsimp only [W', shortModelOfScale]
    by_cases hc4 : W.c₄ = 0
    · simp [hc4]
    · have ha4_ne : -27 * u ^ 4 * W.c₄ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hu_ne)) hc4
      rw [finitePlace_le_one_iff_ordPlace_nonneg v ha4_ne]
      have h1 := ordPlace_mul v (mul_ne_zero (by norm_num : (-27 : K) ≠ 0) (pow_ne_zero 4 hu_ne)) hc4
      have h2 := ordPlace_mul v (by norm_num : (-27 : K) ≠ 0) (pow_ne_zero 4 hu_ne)
      have h3 := ordPlace_pow v hu_ne 4
      have h27 : 0 ≤ ordPlace v ((-27 : ℤ) : K) := ordPlace_intCast_nonneg v (by decide)
      push_cast at h27
      have hu4 := hord_u v
      have hm4 := hm_c4 v hc4
      rw [h1, h2, h3]
      omega
  have ha6_fin : ∀ v : FinitePlace K, v W'.a₆ ≤ 1 := by
    intro v
    dsimp only [W', shortModelOfScale]
    by_cases hc6 : W.c₆ = 0
    · simp [hc6]
    · have ha6_ne : -54 * u ^ 6 * W.c₆ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hu_ne)) hc6
      rw [finitePlace_le_one_iff_ordPlace_nonneg v ha6_ne]
      have h1 := ordPlace_mul v (mul_ne_zero (by norm_num : (-54 : K) ≠ 0) (pow_ne_zero 6 hu_ne)) hc6
      have h2 := ordPlace_mul v (by norm_num : (-54 : K) ≠ 0) (pow_ne_zero 6 hu_ne)
      have h3 := ordPlace_pow v hu_ne 6
      have h54 : 0 ≤ ordPlace v ((-54 : ℤ) : K) := ordPlace_intCast_nonneg v (by decide)
      push_cast at h54
      have hu6 := hord_u v
      have hm6 := hm_c6 v hc6
      rw [h1, h2, h3]
      omega
  have hW'_int : W'.IsIntegral (𝓞 K) := by
    refine WeierstrassCurve.isIntegral_of_exists_lift (𝓞 K)
      ⟨0, by simp [W', shortModelOfScale]⟩
      ⟨0, by simp [W', shortModelOfScale]⟩
      ⟨0, by simp [W', shortModelOfScale]⟩
      (exists_ringOfIntegers_of_forall_finitePlace_le_one ha4_fin)
      (exists_ringOfIntegers_of_forall_finitePlace_le_one ha6_fin)
  -- Bound `B_scale`: `12 * B_scale ≤ 12 * log 3 + 6 * log |discr K| / n + ellipticLogMinDiscr W + h_K(W.j) + log 1729`
  have hB_scale_le :
      B_scale ≤
        Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
          (ellipticLogMinDiscr W + absoluteLogHeight W.j) / 12 + 2 := by
    have hSM_le :
        12 * S_M ≤
          (n : ℝ) * Real.log 1729 +
            (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w W.Δ)) +
            (n : ℝ) * absoluteLogHeight W.j := by
      have hsum12 :
          12 * S_M = ∑ w : InfinitePlace K, (w.mult : ℝ) * (12 * Real.log (M_arch w)) := by
        dsimp only [S_M]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      have h1 :
          (∑ w : InfinitePlace K, (w.mult : ℝ) * (12 * Real.log (M_arch w))) ≤
            ∑ w : InfinitePlace K,
              (w.mult : ℝ) * (Real.log 1729 + Real.log (w W.Δ) + Real.posLog (w W.j)) :=
        Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hM12_le w) (Nat.cast_nonneg _)
      have hexpand :
          (∑ w : InfinitePlace K,
              (w.mult : ℝ) * (Real.log 1729 + Real.log (w W.Δ) + Real.posLog (w W.j))) =
            (∑ w : InfinitePlace K, (w.mult : ℝ)) * Real.log 1729 +
              (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w W.Δ)) +
              (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w W.j)) := by
        have hpt : ∀ w : InfinitePlace K,
            (w.mult : ℝ) * (Real.log 1729 + Real.log (w W.Δ) + Real.posLog (w W.j)) =
              (w.mult : ℝ) * Real.log 1729 + (w.mult : ℝ) * Real.log (w W.Δ) +
                (w.mult : ℝ) * Real.posLog (w W.j) := fun _ => by ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_mul]
      have hsum_mult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (n : ℝ) := by
        exact_mod_cast (InfinitePlace.sum_mult_eq (K := K))
      rw [hsum_mult] at hexpand
      have hj_inf :
          (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w W.j)) ≤
            (n : ℝ) * absoluteLogHeight W.j := by
        have hLH := NumberField.logHeight₁_eq W.j
        have hfin_nn : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v W.j) :=
          finsum_nonneg fun _ => Real.posLog_nonneg
        have hle : (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w W.j)) ≤
            Height.logHeight₁ W.j := by linarith
        exact hle.trans (le_of_eq (logHeight₁_eq_finrank_mul_absoluteLogHeight W.j))
      rw [hsum12]
      linarith [h1, hexpand, hj_inf]
    have hL_SM :
        (L_norm + S_M) / (n : ℝ) ≤
          (ellipticLogMinDiscr W + absoluteLogHeight W.j + Real.log 1729) / 12 := by
      rw [div_le_iff₀ hn_rpos]
      have h12_L : 12 * L_norm ≤
          (n : ℝ) * ellipticLogMinDiscr W -
            ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w W.Δ) := by
        dsimp only [L_norm]; linarith [hlog_norm_𝔘_le]
      linarith [h12_L, hSM_le]
    have hlog3_1729 : Real.log 3 + Real.log 1729 / 12 ≤ 2 := by
      have h3 : Real.log 3 ≤ 4 / 3 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h9 : (13 / 9 : ℝ) ≤ Real.exp (4 / 9) := by linarith [Real.add_one_le_exp (4 / 9 : ℝ)]
        have h9_3 : (13 / 9 : ℝ) ^ 3 ≤ (Real.exp (4 / 9)) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) h9 3
        rw [← Real.exp_nat_mul] at h9_3
        have hnum : (3 : ℝ) ≤ (13 / 9 : ℝ) ^ 3 := by norm_num
        have hexp_eq : ((3 : ℕ) : ℝ) * (4 / 9 : ℝ) = (4 / 3 : ℝ) := by norm_num
        rw [hexp_eq] at h9_3
        exact hnum.trans h9_3
      have h1729 : Real.log 1729 ≤ 8 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h98 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8) := by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
        have h64 : (9 / 8 : ℝ) ^ 64 ≤ (Real.exp (1 / 8)) ^ 64 :=
          pow_le_pow_left₀ (by norm_num) h98 64
        rw [← Real.exp_nat_mul] at h64
        have hexp_eq : ((64 : ℕ) : ℝ) * (1 / 8 : ℝ) = 8 := by norm_num
        rw [hexp_eq] at h64
        have hnum : (1729 : ℝ) ≤ (9 / 8 : ℝ) ^ 64 := by norm_num
        exact hnum.trans h64
      linarith
    dsimp only [B_scale]
    linarith [hL_SM, hlog3_1729]
  let B_top : ℝ :=
    3 * Real.log |(NumberField.discr K : ℝ)| / (n : ℝ) +
      ellipticLogMinDiscr W + absoluteLogHeight W.j + 18
  have hlogD_nn : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := Real.log_nonneg hdiscr_ge1
  have hmin_nn := ellipticLogMinDiscr_nonneg W
  have hj_nn := absoluteLogHeight_nonneg W.j
  have hB_top_nn : 0 ≤ B_top := by
    have h1 : 0 ≤ 3 * Real.log |(NumberField.discr K : ℝ)| / (n : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) hlogD_nn) hn_rpos.le
    dsimp only [B_top]
    linarith
  have hrm_prod : ∀ w : InfinitePlace K, rad_real w * M_arch w = Real.exp B_scale := by
    intro w
    dsimp only [rad_real]
    rw [Real.exp_sub, Real.exp_log (hM_pos w), div_mul_cancel₀ _ (hM_pos w).ne']
  have h27_le : (27 : ℝ) ≤ Real.exp 4 := by
    have h9 : (13 / 9 : ℝ) ≤ Real.exp (4 / 9) := by linarith [Real.add_one_le_exp (4 / 9 : ℝ)]
    have h9_9 : (13 / 9 : ℝ) ^ 9 ≤ (Real.exp (4 / 9)) ^ 9 :=
      pow_le_pow_left₀ (by norm_num) h9 9
    rw [← Real.exp_nat_mul] at h9_9
    have hexp_eq : ((9 : ℕ) : ℝ) * (4 / 9 : ℝ) = 4 := by norm_num
    rw [hexp_eq] at h9_9
    have hnum : (27 : ℝ) ≤ (13 / 9 : ℝ) ^ 9 := by norm_num
    exact hnum.trans h9_9
  have h54_le : (54 : ℝ) ≤ Real.exp 5 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hmul := mul_le_mul h27_le h2 (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    norm_num at hmul ⊢
    exact hmul
  have ha4_inf : ∀ w : InfinitePlace K, w W'.a₄ ≤ Real.exp B_top := by
    intro w
    dsimp only [W', shortModelOfScale]
    rw [map_mul, map_mul, map_pow]
    have hw27 : w (-27 : K) ≤ 27 := by simpa using infinitePlace_neg_natCast_le w 27
    have hwu4 : (w u) ^ 4 ≤ (rad_real w) ^ 4 :=
      pow_le_pow_left₀ (apply_nonneg w u) (hu_arch w).le 4
    have h1 : w (-27 : K) * w u ^ 4 * w W.c₄ ≤ 27 * ((rad_real w) ^ 4 * (M_arch w) ^ 4) := by
      have ha := mul_le_mul hwu4 (hM_c4 w) (apply_nonneg w W.c₄) (pow_nonneg (Real.exp_pos _).le 4)
      have hb := mul_le_mul hw27 ha (mul_nonneg (pow_nonneg (apply_nonneg w u) 4) (apply_nonneg w W.c₄)) (by norm_num)
      linarith
    have h2 : 27 * ((rad_real w) ^ 4 * (M_arch w) ^ 4) = 27 * Real.exp (4 * B_scale) := by
      rw [← mul_pow, hrm_prod w, ← Real.exp_nat_mul]
      push_cast; rfl
    have h3 : 27 * Real.exp (4 * B_scale) ≤ Real.exp (4 + 4 * B_scale) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right h27_le (Real.exp_pos _).le
    have h4 : 4 + 4 * B_scale ≤ B_top := by
      have hdiv_nn : 0 ≤ Real.log |(NumberField.discr K : ℝ)| / (n : ℝ) :=
        div_nonneg hlogD_nn hn_rpos.le
      have hdiv_eq :
          4 * (Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ))) =
            2 * (Real.log |(NumberField.discr K : ℝ)| / (n : ℝ)) := by ring
      have hdiv3 :
          3 * Real.log |(NumberField.discr K : ℝ)| / (n : ℝ) =
            3 * (Real.log |(NumberField.discr K : ℝ)| / (n : ℝ)) := by ring
      dsimp only [B_top]
      linarith [hB_scale_le, hdiv_nn, hdiv_eq, hdiv3, hmin_nn, hj_nn]
    exact (h1.trans_eq h2).trans (h3.trans (Real.exp_le_exp.mpr h4))
  have ha6_inf : ∀ w : InfinitePlace K, w W'.a₆ ≤ Real.exp B_top := by
    intro w
    dsimp only [W', shortModelOfScale]
    rw [map_mul, map_mul, map_pow]
    have hw54 : w (-54 : K) ≤ 54 := by simpa using infinitePlace_neg_natCast_le w 54
    have hwu6 : (w u) ^ 6 ≤ (rad_real w) ^ 6 :=
      pow_le_pow_left₀ (apply_nonneg w u) (hu_arch w).le 6
    have h1 : w (-54 : K) * w u ^ 6 * w W.c₆ ≤ 54 * ((rad_real w) ^ 6 * (M_arch w) ^ 6) := by
      have ha := mul_le_mul hwu6 (hM_c6 w) (apply_nonneg w W.c₆) (pow_nonneg (Real.exp_pos _).le 6)
      have hb := mul_le_mul hw54 ha (mul_nonneg (pow_nonneg (apply_nonneg w u) 6) (apply_nonneg w W.c₆)) (by norm_num)
      linarith
    have h2 : 54 * ((rad_real w) ^ 6 * (M_arch w) ^ 6) = 54 * Real.exp (6 * B_scale) := by
      rw [← mul_pow, hrm_prod w, ← Real.exp_nat_mul]
      push_cast; rfl
    have h3 : 54 * Real.exp (6 * B_scale) ≤ Real.exp (5 + 6 * B_scale) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right h54_le (Real.exp_pos _).le
    have h4 : 5 + 6 * B_scale ≤ B_top := by
      have hdiv_eq :
          6 * (Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ))) =
            3 * Real.log |(NumberField.discr K : ℝ)| / (n : ℝ) := by ring
      dsimp only [B_top]
      linarith [hB_scale_le, hdiv_eq, hmin_nn, hj_nn]
    exact (h1.trans_eq h2).trans (h3.trans (Real.exp_le_exp.mpr h4))
  refine ⟨C, W', varChangeToShortScale_smul W hu_ne, inferInstance, hW'_int, ?_⟩
  exact max_le
    (absoluteLogHeight_le_of_forall_finitePlace_le_one ha4_fin hB_top_nn ha4_inf)
    (absoluteLogHeight_le_of_forall_finitePlace_le_one ha6_fin hB_top_nn ha6_inf)

/-! ## Section 3: `2`-Torsion Splitting Extensions, Legendre Cross-Ratio & Unramifiedness -/

/-- **Legendre Cross-Ratio `j`-Invariant & Discriminant Identity**:
Whenever `W.twoTorsionPolynomial` splits over a characteristic-zero field extension `φ : K →+* L`
with roots `{e₁, e₂, e₃}`, the three roots are pairwise distinct, the cross-ratio
`λ = (e₃ - e₁) / (e₂ - e₁)` lies in `L \ {0, 1}`,
`φ W.Δ = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2`, and
`φ W.j = 256 * (λ ^ 2 - λ + 1) ^ 3 / (λ ^ 2 * (1 - λ) ^ 2)`. -/
theorem j_eq_legendre_of_twoTorsion_roots
    {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (φ : K →+* L) (W : WeierstrassCurve K) [W.IsElliptic]
    {e₁ e₂ e₃ : L} (hroots : (W.twoTorsionPolynomial.map φ).roots = {e₁, e₂, e₃}) :
    let lam : L := (e₃ - e₁) / (e₂ - e₁)
    (e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃) ∧
      lam ≠ 0 ∧ lam ≠ 1 ∧
      1 - lam = (e₂ - e₃) / (e₂ - e₁) ∧
      φ W.Δ = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 ∧
      φ W.j = 256 * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (1 - lam) ^ 2) := by
  intro lam
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by
    change (4 : K) ≠ 0; norm_num
  have hΔ_ne : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hdiscr_ne : W.twoTorsionPolynomial.discr ≠ 0 := by
    rw [W.twoTorsionPolynomial_discr]
    exact mul_ne_zero (by norm_num) hΔ_ne
  obtain ⟨he₁₂, he₁₃, he₂₃⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha hroots).mp hdiscr_ne
  have hd₂₁ : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr he₁₂.symm
  have hd₃₁ : e₃ - e₁ ≠ 0 := sub_ne_zero.mpr he₁₃.symm
  have hd₂₃ : e₂ - e₃ ≠ 0 := sub_ne_zero.mpr he₂₃
  have hlam0 : lam ≠ 0 := div_ne_zero hd₃₁ hd₂₁
  have h1lam_eq : 1 - lam = (e₂ - e₃) / (e₂ - e₁) := by
    dsimp only [lam]; field_simp [hd₂₁]; ring
  have h1lam0 : 1 - lam ≠ 0 := by
    rw [h1lam_eq]; exact div_ne_zero hd₂₃ hd₂₁
  have hlam1 : lam ≠ 1 := fun h => h1lam0 (by rw [h, sub_self])
  have hb := Cubic.b_eq_three_roots ha hroots
  have hc := Cubic.c_eq_three_roots ha hroots
  have hd := Cubic.discr_eq_prod_three_roots ha hroots
  change φ W.b₂ = φ 4 * -(e₁ + e₂ + e₃) at hb
  change φ (2 * W.b₄) = φ 4 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) at hc
  change φ W.twoTorsionPolynomial.discr =
    (φ 4 * φ 4 * (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 at hd
  rw [map_ofNat] at hb
  rw [map_mul, map_ofNat, map_ofNat] at hc
  rw [W.twoTorsionPolynomial_discr, map_mul, map_ofNat, map_ofNat] at hd
  have hb4 : φ W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) := by
    apply mul_left_cancel₀ (two_ne_zero (α := L))
    linear_combination hc
  have hΔ_eq : φ W.Δ = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
    apply mul_left_cancel₀ (by norm_num : (16 : L) ≠ 0)
    linear_combination hd
  have hc4_eq : φ W.c₄ = 16 * (e₂ - e₁) ^ 2 * (lam ^ 2 - lam + 1) := by
    have he₃ : e₃ = e₁ + lam * (e₂ - e₁) := by
      dsimp only [lam]; field_simp [hd₂₁]; ring
    have hc4_def : φ W.c₄ = (φ W.b₂) ^ 2 - 24 * φ W.b₄ := by
      rw [WeierstrassCurve.c₄, map_sub, map_pow, map_mul, map_ofNat]
    rw [hc4_def, hb, hb4, he₃]
    ring
  have hΔ_lam : φ W.Δ = 16 * (e₂ - e₁) ^ 6 * lam ^ 2 * (1 - lam) ^ 2 := by
    have he₃ : e₃ = e₁ + lam * (e₂ - e₁) := by
      dsimp only [lam]; field_simp [hd₂₁]; ring
    rw [hΔ_eq, he₃]
    ring
  have hj_map : φ W.j = (φ W.Δ)⁻¹ * (φ W.c₄) ^ 3 := by
    rw [WeierstrassCurve.j_eq, map_mul, map_inv₀, map_pow]
  have hj_lam : φ W.j = 256 * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (1 - lam) ^ 2) := by
    rw [hj_map, hc4_eq, hΔ_lam]
    field_simp [hd₂₁, hlam0, h1lam0]
    ring
  exact ⟨⟨he₁₂, he₁₃, he₂₃⟩, hlam0, hlam1, h1lam_eq, hΔ_eq, hj_lam⟩

lemma j_height_le_of_legendre_eq {L : Type*} [Field L] [NumberField L]
    {j_val lam : L}
    (hj : j_val = 256 * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (1 - lam) ^ 2)) :
    absoluteLogHeight j_val ≤ 13 * absoluteLogHeight lam + 16 := by
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog256 : Real.log (256 : ℝ) ≤ 8 := by
    have h1 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [h1, Real.log_pow]; push_cast; linarith
  have h_sq : absoluteLogHeight (lam ^ 2) = 2 * absoluteLogHeight lam := by
    simpa using absoluteLogHeight_pow lam 2
  have h_quad1 : absoluteLogHeight (lam ^ 2 - lam) ≤ 3 * absoluteLogHeight lam + Real.log 2 := by
    have h := absoluteLogHeight_sub_le (lam ^ 2) lam
    linarith [h_sq]
  have h_quad :
      absoluteLogHeight (lam ^ 2 - lam + 1) ≤ 3 * absoluteLogHeight lam + 2 * Real.log 2 := by
    have h := absoluteLogHeight_add_le (lam ^ 2 - lam) 1
    rw [absoluteLogHeight_one] at h
    linarith [h_quad1]
  have h_cube :
      absoluteLogHeight ((lam ^ 2 - lam + 1) ^ 3) ≤
        9 * absoluteLogHeight lam + 6 * Real.log 2 := by
    have h : absoluteLogHeight ((lam ^ 2 - lam + 1) ^ 3) =
        3 * absoluteLogHeight (lam ^ 2 - lam + 1) := by
      simpa using absoluteLogHeight_pow (lam ^ 2 - lam + 1) 3
    linarith [h_quad]
  have h_num :
      absoluteLogHeight (((256 : ℕ) : L) * (lam ^ 2 - lam + 1) ^ 3) ≤
        9 * absoluteLogHeight lam + 6 * Real.log 2 + Real.log 256 := by
    have h1 := absoluteLogHeight_mul_le ((256 : ℕ) : L) ((lam ^ 2 - lam + 1) ^ 3)
    have h2 : absoluteLogHeight ((256 : ℕ) : L) ≤ Real.log (256 : ℝ) := by
      simpa using absoluteLogHeight_natCast_le (K := L) 256
    linarith [h_cube]
  have h_1sub : absoluteLogHeight (1 - lam) ≤ absoluteLogHeight lam + Real.log 2 := by
    have h := absoluteLogHeight_sub_le (1 : L) lam
    rw [absoluteLogHeight_one] at h
    linarith
  have h_1sub_sq :
      absoluteLogHeight ((1 - lam) ^ 2) ≤ 2 * absoluteLogHeight lam + 2 * Real.log 2 := by
    have h : absoluteLogHeight ((1 - lam) ^ 2) = 2 * absoluteLogHeight (1 - lam) := by
      simpa using absoluteLogHeight_pow (1 - lam) 2
    linarith [h_1sub]
  have h_den :
      absoluteLogHeight (lam ^ 2 * (1 - lam) ^ 2) ≤
        4 * absoluteLogHeight lam + 2 * Real.log 2 := by
    have h := absoluteLogHeight_mul_le (lam ^ 2) ((1 - lam) ^ 2)
    linarith [h_sq, h_1sub_sq]
  have h_div :
      absoluteLogHeight j_val ≤
        absoluteLogHeight (((256 : ℕ) : L) * (lam ^ 2 - lam + 1) ^ 3) +
          absoluteLogHeight (lam ^ 2 * (1 - lam) ^ 2) := by
    have hj' : j_val = (((256 : ℕ) : L) * (lam ^ 2 - lam + 1) ^ 3) /
        (lam ^ 2 * (1 - lam) ^ 2) := by simpa using hj
    rw [hj']
    exact absoluteLogHeight_div_le _ _
  linarith [h_div, h_num, h_den, hlog2, hlog256]

set_option maxHeartbeats 600000 in
/-- At every good-reduction finite place `v ∉ ellipticBadPlaces W` with `v (2 : K) = 1`, clearing
`v`-denominators on the local minimal model `W.minimal (localRingAtPlace v)` transforms any
`2`-torsion root triple `{e₁, e₂, e₃}` in an extension `L / K` into an `𝓞 K`-integral monic cubic
root triple `(t₁, t₂, t₃)` whose squared difference product `((t₁ - t₂)(t₁ - t₃)(t₂ - t₃))²` lies
in `𝓞 K \ v.maximalIdeal.asIdeal` and whose cross-ratio equals `(e₃ - e₁) / (e₂ - e₁)`. -/
lemma exists_local_integral_twoTorsion_cubic
    {K L : Type*} [Field K] [NumberField K] [Field L] [CharZero L] [Algebra K L]
    (W : WeierstrassCurve K) [W.IsElliptic]
    {e₁ e₂ e₃ : L} (hroots : (W.twoTorsionPolynomial.map (algebraMap K L)).roots = {e₁, e₂, e₃})
    {v : FinitePlace K} (hv_good : v ∉ ellipticBadPlaces W) (hv2 : v (2 : K) = 1) :
    ∃ (B₂ B₄ B₆ D_int : 𝓞 K) (a_scale b_shift : K),
      a_scale ≠ 0 ∧
      D_int ∉ v.maximalIdeal.asIdeal ∧
      v ((D_int : 𝓞 K) : K) = 1 ∧
      let φ := algebraMap K L
      let t₁ : L := φ a_scale * e₁ + φ b_shift
      let t₂ : L := φ a_scale * e₂ + φ b_shift
      let t₃ : L := φ a_scale * e₃ + φ b_shift
      (∀ t ∈ ({t₁, t₂, t₃} : Finset L),
        t ^ 3 + φ ((B₂ : 𝓞 K) : K) * t ^ 2 + φ ((B₄ : 𝓞 K) : K) * t + φ ((B₆ : 𝓞 K) : K) = 0) ∧
      t₁ + t₂ + t₃ = -φ ((B₂ : 𝓞 K) : K) ∧
      t₁ * t₂ + t₁ * t₃ + t₂ * t₃ = φ ((B₄ : 𝓞 K) : K) ∧
      ((t₁ - t₂) * (t₁ - t₃) * (t₂ - t₃)) ^ 2 = φ ((D_int : 𝓞 K) : K) ∧
      (e₃ - e₁) / (e₂ - e₁) = (t₃ - t₁) / (t₂ - t₁) ∧
      (e₂ - e₃) / (e₂ - e₁) = (t₂ - t₃) / (t₂ - t₁) := by
  let R_v := localRingAtPlace v
  let C_v := (W.exists_isMinimal R_v).choose
  let W_v := W.minimal R_v
  have hWv_eq : W_v = C_v • W := rfl
  have : W_v.IsElliptic := minimal_isElliptic v W
  have : W_v.IsMinimal R_v := inferInstance
  have : W_v.IsIntegral R_v := inferInstance
  have hgood : W_v.HasGoodReduction R_v := by
    by_contra hnot
    exact hv_good ((mem_ellipticBadPlaces_iff W v).mpr hnot)
  have hv_Δ : v W_v.Δ = 1 := by
    rw [← dvr_maximalIdeal_valuation_eq_one_iff]
    exact hgood.goodReduction
  have hval_le : ∀ x : K, (∃ r : R_v, algebraMap R_v K r = x) → v.maximalIdeal.valuation K x ≤ 1 :=
    fun x hx => (heightOne_valuation_le_one_iff_finitePlace_le_one v x).mpr
      ((exists_lift_localRingAtPlace_iff v x).mp hx)
  obtain ⟨n₂, d₂, hd₂⟩ :=
    v.maximalIdeal.exists_primeCompl_mul_eq_of_integer W_v.b₂
      (hval_le _ ⟨_, W_v.integralModel_b₂_eq R_v⟩)
  obtain ⟨n₄, d₄, hd₄⟩ :=
    v.maximalIdeal.exists_primeCompl_mul_eq_of_integer W_v.b₄
      (hval_le _ ⟨_, W_v.integralModel_b₄_eq R_v⟩)
  obtain ⟨n₆, d₆, hd₆⟩ :=
    v.maximalIdeal.exists_primeCompl_mul_eq_of_integer W_v.b₆
      (hval_le _ ⟨_, W_v.integralModel_b₆_eq R_v⟩)
  obtain ⟨nΔ, dΔ, hdΔ⟩ :=
    v.maximalIdeal.exists_primeCompl_mul_eq_of_integer W_v.Δ
      (hval_le _ ⟨_, W_v.integralModel_Δ_eq R_v⟩)
  let s : 𝓞 K := d₂.1 * d₄.1 * d₆.1 * dΔ.1
  have hs_notMem : s ∉ v.maximalIdeal.asIdeal := (d₂ * d₄ * d₆ * dΔ).2
  have hs_v1 : v ((s : 𝓞 K) : K) = 1 := by
    rw [← FinitePlace.norm_embedding_eq, NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact (FinitePlace.norm_eq_one_iff_notMem K v.maximalIdeal s).mpr hs_notMem
  have hs_ne : ((s : 𝓞 K) : K) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hs_v1; norm_num at hs_v1
  let B₂ : 𝓞 K := n₂ * (d₄.1 * d₆.1 * dΔ.1)
  let B₄ : 𝓞 K := 8 * s * (n₄ * (d₂.1 * d₆.1 * dΔ.1))
  let B₆ : 𝓞 K := 16 * s ^ 2 * (n₆ * (d₂.1 * d₄.1 * dΔ.1))
  let D_int : 𝓞 K := 256 * s ^ 5 * (nΔ * (d₂.1 * d₄.1 * d₆.1))
  have hB₂_eq : ((B₂ : 𝓞 K) : K) = ((s : 𝓞 K) : K) * W_v.b₂ := by
    dsimp only [B₂, s]
    simp only [map_mul]
    rw [← hd₂]; ring
  have hB₄_eq : ((B₄ : 𝓞 K) : K) = 8 * ((s : 𝓞 K) : K) ^ 2 * W_v.b₄ := by
    dsimp only [B₄, s]
    simp only [map_mul, map_ofNat]
    rw [← hd₄]; ring
  have hB₆_eq : ((B₆ : 𝓞 K) : K) = 16 * ((s : 𝓞 K) : K) ^ 3 * W_v.b₆ := by
    dsimp only [B₆, s]
    simp only [map_mul, map_pow, map_ofNat]
    rw [← hd₆]; ring
  have hD_eq : ((D_int : 𝓞 K) : K) = 256 * ((s : 𝓞 K) : K) ^ 6 * W_v.Δ := by
    dsimp only [D_int, s]
    simp only [map_mul, map_pow, map_ofNat]
    rw [← hdΔ]; ring
  have hv_D : v ((D_int : 𝓞 K) : K) = 1 := by
    have h256 : (256 : K) = (2 : K) ^ 8 := by norm_num
    rw [hD_eq, h256, map_mul, map_mul, map_pow, map_pow, hv2, hs_v1, hv_Δ]
    norm_num
  have hD_notMem : D_int ∉ v.maximalIdeal.asIdeal := by
    rw [← FinitePlace.norm_eq_one_iff_notMem K v.maximalIdeal D_int,
      FinitePlace.norm_embedding_eq, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact hv_D
  let u_v : K := ((C_v.u⁻¹ : Kˣ) : K)
  let r_v : K := C_v.r
  have hu_ne : u_v ≠ 0 := C_v.u⁻¹.ne_zero
  let a_scale : K := 4 * ((s : 𝓞 K) : K) * u_v ^ 2
  let b_shift : K := -4 * ((s : 𝓞 K) : K) * u_v ^ 2 * r_v
  have ha_scale_ne : a_scale ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hs_ne) (pow_ne_zero 2 hu_ne)
  let φ := algebraMap K L
  have hφa_ne : φ a_scale ≠ 0 := (map_ne_zero φ).mpr ha_scale_ne
  obtain ⟨⟨he₁₂, _, _⟩, _, _, _, hΔ_L, _⟩ :=
    j_eq_legendre_of_twoTorsion_roots φ W hroots
  have ha_cub : W.twoTorsionPolynomial.a ≠ 0 := by change (4 : K) ≠ 0; norm_num
  have hb := Cubic.b_eq_three_roots ha_cub hroots
  have hc := Cubic.c_eq_three_roots ha_cub hroots
  change φ W.b₂ = φ 4 * -(e₁ + e₂ + e₃) at hb
  change φ (2 * W.b₄) = φ 4 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) at hc
  rw [map_ofNat] at hb
  rw [map_mul, map_ofNat, map_ofNat] at hc
  have hb4 : φ W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) := by
    apply mul_left_cancel₀ (two_ne_zero (α := L))
    linear_combination hc
  have hWvb₂ : W_v.b₂ = u_v ^ 2 * (W.b₂ + 12 * r_v) := by
    rw [hWv_eq, WeierstrassCurve.variableChange_b₂]
  have hWvb₄ : W_v.b₄ = u_v ^ 4 * (W.b₄ + r_v * W.b₂ + 6 * r_v ^ 2) := by
    rw [hWv_eq, WeierstrassCurve.variableChange_b₄]
  have hWvb₆ : W_v.b₆ = u_v ^ 6 * (W.b₆ + 2 * r_v * W.b₄ + r_v ^ 2 * W.b₂ + 4 * r_v ^ 3) := by
    rw [hWv_eq, WeierstrassCurve.variableChange_b₆]
  have hWvΔ : W_v.Δ = u_v ^ 12 * W.Δ := by
    rw [hWv_eq, WeierstrassCurve.variableChange_Δ]
  have hP_ne : (W.twoTorsionPolynomial.map φ).toPoly ≠ 0 :=
    Cubic.ne_zero_of_a_ne_zero ((map_ne_zero φ).mpr ha_cub)
  have hroot_eq : ∀ e : L, e ∈ (W.twoTorsionPolynomial.map φ).roots →
      4 * e ^ 3 + φ W.b₂ * e ^ 2 + 2 * φ W.b₄ * e + φ W.b₆ = 0 := by
    intro e he
    have hm := (Cubic.mem_roots_iff hP_ne e).mp he
    simpa [WeierstrassCurve.twoTorsionPolynomial, Cubic.map, map_ofNat] using hm
  have he₁_eq : 4 * e₁ ^ 3 + φ W.b₂ * e₁ ^ 2 + 2 * φ W.b₄ * e₁ + φ W.b₆ = 0 :=
    hroot_eq e₁ (by rw [hroots]; simp)
  have he₂_eq : 4 * e₂ ^ 3 + φ W.b₂ * e₂ ^ 2 + 2 * φ W.b₄ * e₂ + φ W.b₆ = 0 :=
    hroot_eq e₂ (by rw [hroots]; simp)
  have he₃_eq : 4 * e₃ ^ 3 + φ W.b₂ * e₃ ^ 2 + 2 * φ W.b₄ * e₃ + φ W.b₆ = 0 :=
    hroot_eq e₃ (by rw [hroots]; simp)
  refine ⟨B₂, B₄, B₆, D_int, a_scale, b_shift, ha_scale_ne, hD_notMem, hv_D, ?_⟩
  dsimp only
  let t₁ : L := φ a_scale * e₁ + φ b_shift
  let t₂ : L := φ a_scale * e₂ + φ b_shift
  let t₃ : L := φ a_scale * e₃ + φ b_shift
  have hcub_eval :
      ∀ e : L, 4 * e ^ 3 + φ W.b₂ * e ^ 2 + 2 * φ W.b₄ * e + φ W.b₆ = 0 →
        (φ a_scale * e + φ b_shift) ^ 3 +
          φ ((B₂ : 𝓞 K) : K) * (φ a_scale * e + φ b_shift) ^ 2 +
          φ ((B₄ : 𝓞 K) : K) * (φ a_scale * e + φ b_shift) +
          φ ((B₆ : 𝓞 K) : K) = 0 := by
    intro e he
    rw [hB₂_eq, hB₄_eq, hB₆_eq, hWvb₂, hWvb₄, hWvb₆]
    dsimp only [a_scale, b_shift]
    simp only [map_mul, map_add, map_neg, map_pow, map_ofNat]
    linear_combination 16 * φ ((s : 𝓞 K) : K) ^ 3 * φ u_v ^ 6 * he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hcub_eval e₁ he₁_eq
    · exact hcub_eval e₂ he₂_eq
    · exact hcub_eval e₃ he₃_eq
  · rw [hB₂_eq, hWvb₂]
    dsimp only [a_scale, b_shift]
    dsimp only [φ] at hb
    simp only [map_mul, map_add, map_neg, map_pow, map_ofNat]
    rw [hb]; ring
  · rw [hB₄_eq, hWvb₄]
    dsimp only [a_scale, b_shift]
    dsimp only [φ] at hb hb4
    simp only [map_mul, map_add, map_neg, map_pow, map_ofNat]
    rw [hb4, hb]; ring
  · rw [hD_eq, hWvΔ]
    dsimp only [a_scale, b_shift]
    dsimp only [φ] at hΔ_L
    simp only [map_mul, map_neg, map_pow, map_ofNat]
    rw [hΔ_L]; ring
  · have hdiff₁ : φ a_scale * e₃ + φ b_shift - (φ a_scale * e₁ + φ b_shift) =
        φ a_scale * (e₃ - e₁) := by ring
    have hdiff₂ : φ a_scale * e₂ + φ b_shift - (φ a_scale * e₁ + φ b_shift) =
        φ a_scale * (e₂ - e₁) := by ring
    rw [hdiff₁, hdiff₂, mul_div_mul_left _ _ hφa_ne]
  · have hdiff₁ : φ a_scale * e₂ + φ b_shift - (φ a_scale * e₃ + φ b_shift) =
        φ a_scale * (e₂ - e₃) := by ring
    have hdiff₂ : φ a_scale * e₂ + φ b_shift - (φ a_scale * e₁ + φ b_shift) =
        φ a_scale * (e₂ - e₁) := by ring
    rw [hdiff₁, hdiff₂, mul_div_mul_left _ _ hφa_ne]

lemma crossRatio_unit_outside_bad_and_two
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (W : WeierstrassCurve K) [W.IsElliptic]
    {e₁ e₂ e₃ : L} (hroots : (W.twoTorsionPolynomial.map (algebraMap K L)).roots = {e₁, e₂, e₃})
    (𝔓 : FinitePlace L)
    (hv_good : restrictFinitePlace K 𝔓 ∉ ellipticBadPlaces W)
    (hv2 : (restrictFinitePlace K 𝔓) (2 : K) = 1) :
    let lam : L := (e₃ - e₁) / (e₂ - e₁)
    𝔓 lam = 1 ∧ 𝔓 (1 - lam) = 1 := by
  intro lam
  let v := restrictFinitePlace K 𝔓
  obtain ⟨_, hlam0, hlam1, h1lam_eq, _, _⟩ :=
    j_eq_legendre_of_twoTorsion_roots (algebraMap K L) W hroots
  obtain ⟨B₂, B₄, B₆, D_int, a_scale, b_shift, _, _, hv_D,
      ht_cub, _, _, hD_prod, hlam_t, h1lam_t⟩ :=
    exists_local_integral_twoTorsion_cubic W hroots hv_good hv2
  let φ := algebraMap K L
  let t₁ : L := φ a_scale * e₁ + φ b_shift
  let t₂ : L := φ a_scale * e₂ + φ b_shift
  let t₃ : L := φ a_scale * e₃ + φ b_shift
  have ht_int_place : ∀ t ∈ ({t₁, t₂, t₃} : Finset L), 𝔓 t ≤ 1 := by
    intro t ht
    let P_Z : (𝓞 K)[X] := X ^ 3 + C B₂ * X ^ 2 + C B₄ * X + C B₆
    have hmon : P_Z.Monic := by
      dsimp only [P_Z]
      monicity!
    have h_int_OK : IsIntegral (𝓞 K) t := by
      refine ⟨P_Z, hmon, ?_⟩
      have hev := ht_cub t ht
      have hcomp : algebraMap (𝓞 K) L = φ.comp (algebraMap (𝓞 K) K) := by
        ext x; rfl
      simpa [P_Z, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, hcomp, NumberField.RingOfIntegers.coe_eq_algebraMap]
        using hev
    have h_int_Z : IsIntegral ℤ t := isIntegral_trans _ h_int_OK
    let τ : 𝓞 L := ⟨t, h_int_Z⟩
    have hcoe : t = ((τ : 𝓞 L) : L) := rfl
    rw [hcoe, ← FinitePlace.norm_embedding_eq, NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact FinitePlace.norm_le_one L 𝔓.maximalIdeal τ
  have ht₁_le : 𝔓 t₁ ≤ 1 := ht_int_place t₁ (by simp)
  have ht₂_le : 𝔓 t₂ ≤ 1 := ht_int_place t₂ (by simp)
  have ht₃_le : 𝔓 t₃ ≤ 1 := ht_int_place t₃ (by simp)
  have hdiff_le : ∀ x y : L, 𝔓 x ≤ 1 → 𝔓 y ≤ 1 → 𝔓 (x - y) ≤ 1 := by
    intro x y hx hy
    rw [sub_eq_add_neg]
    refine (FinitePlace.add_le 𝔓 x (-y)).trans (max_le hx ?_)
    rwa [map_neg_eq_map]
  have hd₁₂_le : 𝔓 (t₁ - t₂) ≤ 1 := hdiff_le t₁ t₂ ht₁_le ht₂_le
  have hd₁₃_le : 𝔓 (t₁ - t₃) ≤ 1 := hdiff_le t₁ t₃ ht₁_le ht₃_le
  have hd₂₃_le : 𝔓 (t₂ - t₃) ≤ 1 := hdiff_le t₂ t₃ ht₂_le ht₃_le
  have h𝔓_D : 𝔓 (φ ((D_int : 𝓞 K) : K)) = 1 :=
    (finitePlace_algebraMap_eq_one_iff 𝔓 ((D_int : 𝓞 K) : K)).mpr hv_D
  have hprod_eq1 : (𝔓 (t₁ - t₂) * 𝔓 (t₁ - t₃) * 𝔓 (t₂ - t₃)) ^ 2 = 1 := by
    rw [← map_mul, ← map_mul, ← map_pow, hD_prod]
    exact h𝔓_D
  have ha_nn : 0 ≤ 𝔓 (t₁ - t₂) := apply_nonneg 𝔓 _
  have hb_nn : 0 ≤ 𝔓 (t₁ - t₃) := apply_nonneg 𝔓 _
  have hc_nn : 0 ≤ 𝔓 (t₂ - t₃) := apply_nonneg 𝔓 _
  have hprod1 : 𝔓 (t₁ - t₂) * 𝔓 (t₁ - t₃) * 𝔓 (t₂ - t₃) = 1 := by
    have hnn : 0 ≤ 𝔓 (t₁ - t₂) * 𝔓 (t₁ - t₃) * 𝔓 (t₂ - t₃) :=
      mul_nonneg (mul_nonneg ha_nn hb_nn) hc_nn
    nlinarith [hprod_eq1, hnn]
  have hd₁₂_eq1 : 𝔓 (t₁ - t₂) = 1 := by
    have hbc : 𝔓 (t₁ - t₃) * 𝔓 (t₂ - t₃) ≤ 1 := by nlinarith [hb_nn, hc_nn, hd₁₃_le, hd₂₃_le]
    nlinarith [hprod1, ha_nn, hd₁₂_le, hbc]
  have hd₁₃_eq1 : 𝔓 (t₁ - t₃) = 1 := by
    rw [hd₁₂_eq1, one_mul] at hprod1
    nlinarith [hprod1, hb_nn, hc_nn, hd₁₃_le, hd₂₃_le]
  have hd₂₃_eq1 : 𝔓 (t₂ - t₃) = 1 := by
    rw [hd₁₂_eq1, one_mul, hd₁₃_eq1, one_mul] at hprod1
    exact hprod1
  have hd₂₁_eq1 : 𝔓 (t₂ - t₁) = 1 := by
    have h : t₂ - t₁ = -(t₁ - t₂) := by ring
    rw [h, map_neg_eq_map, hd₁₂_eq1]
  have hd₃₁_eq1 : 𝔓 (t₃ - t₁) = 1 := by
    have h : t₃ - t₁ = -(t₁ - t₃) := by ring
    rw [h, map_neg_eq_map, hd₁₃_eq1]
  refine ⟨?_, ?_⟩
  · dsimp only [lam]
    rw [hlam_t, map_div₀, hd₃₁_eq1, hd₂₁_eq1, div_one]
  · rw [h1lam_eq, h1lam_t, map_div₀, hd₂₃_eq1, hd₂₁_eq1, div_one]

/-- For any number-field extension `K ⊆ E`, any primitive integral element `τ ∈ 𝓞 E` with
`Algebra.adjoin K {algebraMap (𝓞 E) E τ} = ⊤`, and any monic polynomial `P ∈ (𝓞 K)[X]` vanishing
at `τ`, the derivative evaluation `aeval τ (derivative P)` belongs to `differentIdeal (𝓞 K) (𝓞 E)`. -/
private lemma aeval_derivative_mem_differentIdeal_of_monic_root
    (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    (τ : 𝓞 E) (hadj : Algebra.adjoin K ({algebraMap (𝓞 E) E τ} : Set E) = ⊤)
    (P : (𝓞 K)[X]) (hP_monic : P.Monic) (hP_eval : Polynomial.aeval τ P = 0) :
    Polynomial.aeval τ (Polynomial.derivative P) ∈ differentIdeal (𝓞 K) (𝓞 E) := by
  let _ : Algebra (𝓞 K) E := ((algebraMap K E).comp (algebraMap (𝓞 K) K)).toAlgebra
  have _ : IsScalarTower (𝓞 K) K E := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower (𝓞 K) (𝓞 E) E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : Algebra.IsSeparable K E := Algebra.IsSeparable.of_integral K E
  have hτ_int : IsIntegral (𝓞 K) τ := ⟨P, hP_monic, by simpa [Polynomial.aeval_def] using hP_eval⟩
  obtain ⟨G, hPG⟩ := minpoly.isIntegrallyClosed_dvd hτ_int hP_eval
  have hderiv :
      Polynomial.derivative P =
        Polynomial.derivative (minpoly (𝓞 K) τ) * G +
          minpoly (𝓞 K) τ * Polynomial.derivative G := by
    rw [hPG, Polynomial.derivative_mul]
  have heval_d :
      Polynomial.aeval τ (Polynomial.derivative P) =
        Polynomial.aeval τ (Polynomial.derivative (minpoly (𝓞 K) τ)) *
          Polynomial.aeval τ G := by
    rw [hderiv, map_add, map_mul, map_mul, minpoly.aeval (𝓞 K) τ, zero_mul, add_zero]
  rw [heval_d]
  exact Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 K) K E τ hadj)

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra in
private lemma differentIdeal_tower_eq
    (K E L : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [IsScalarTower (𝓞 K) (𝓞 E) (𝓞 L)] :
    differentIdeal (𝓞 K) (𝓞 L) =
      differentIdeal (𝓞 E) (𝓞 L) *
        (differentIdeal (𝓞 K) (𝓞 E)).map (algebraMap (𝓞 E) (𝓞 L)) :=
  differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 K) (𝓞 E) (𝓞 L)

universe u

set_option maxHeartbeats 800000 in
private lemma exists_twoTorsion_splitting_extension_of_isSplittingField
    {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (L : Type u) [Field L] [Algebra K L]
    [Polynomial.IsSplittingField K L W.twoTorsionPolynomial.toPoly] :
    ∃ (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      1 ≤ Module.finrank K L ∧
      Module.finrank K L ≤ 6 ∧
      Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K L ∧
      ∃ lam : L,
        lam ≠ 0 ∧ lam ≠ 1 ∧
        algebraMap K L W.j = 256 * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (1 - lam) ^ 2) ∧
        absoluteLogHeight (algebraMap K L W.j) ≤ 13 * absoluteLogHeight lam + 16 ∧
        logarithmicRadical lam ≤
          (Module.finrank ℚ K : ℝ) * (ellipticLogRadConductor W + 2 * Real.log 2) ∧
        |(NumberField.discr L : ℝ)| ≤
          (6 : ℝ) ^ (216 * (Module.finrank ℚ K) ^ 2) *
            |(NumberField.discr K : ℝ)| ^ (6 : ℕ) *
            Real.exp (5 * (Module.finrank ℚ K : ℝ) * ellipticLogRadConductor W) := by
  let P₀ : K[X] := W.twoTorsionPolynomial.toPoly
  have ha_cub : W.twoTorsionPolynomial.a ≠ 0 := by change (4 : K) ≠ 0; norm_num
  have hdeg_P₀ : P₀.natDegree = 3 := Cubic.natDegree_of_a_ne_zero ha_cub
  have hP₀_ne : P₀ ≠ 0 := Cubic.ne_zero_of_a_ne_zero ha_cub
  have _ : FiniteDimensional K L := Polynomial.IsSplittingField.finiteDimensional L P₀
  let hnf_L : NumberField L := NumberField.of_module_finite K L
  have _ : IsScalarTower ℚ K L :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hmul_deg : Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K L :=
    (Module.finrank_mul_finrank ℚ K L).symm
  have hm_ge1 : 1 ≤ Module.finrank K L := Module.finrank_pos
  -- Extract the three distinct `2`-torsion roots `e₁, e₂, e₃` in `L`
  have hsplits : (P₀.map (algebraMap K L)).Splits :=
    Polynomial.IsSplittingField.splits L P₀
  obtain ⟨e₁, e₂, e₃, hroots⟩ :=
    (Cubic.splits_iff_roots_eq_three (P := W.twoTorsionPolynomial)
      (φ := algebraMap K L) ha_cub).mp hsplits
  obtain ⟨⟨he₁₂, he₁₃, he₂₃⟩, hlam0, hlam1, _, _, hj_L⟩ :=
    j_eq_legendre_of_twoTorsion_roots (algebraMap K L) W hroots
  let lam : L := (e₃ - e₁) / (e₂ - e₁)
  let φ := algebraMap K L
  have hb := Cubic.b_eq_three_roots ha_cub hroots
  have hc := Cubic.c_eq_three_roots ha_cub hroots
  change φ W.b₂ = φ 4 * -(e₁ + e₂ + e₃) at hb
  change φ (2 * W.b₄) = φ 4 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) at hc
  rw [map_ofNat] at hb
  rw [map_mul, map_ofNat, map_ofNat] at hc
  have hb4 : φ W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) := by
    apply mul_left_cancel₀ (two_ne_zero (α := L))
    linear_combination hc
  have he₃_lin : e₃ = -(1 / 4 : L) * φ W.b₂ - e₁ - e₂ := by
    apply mul_left_cancel₀ (by norm_num : (4 : L) ≠ 0)
    linear_combination hb
  -- Intermediate field tower `K ⊆ E₁ = K(e₁) ⊆ L = E₁(e₂)`
  let E₁ : IntermediateField K L := IntermediateField.adjoin K ({e₁} : Set L)
  have hP₀_aeval_e₁ : Polynomial.aeval e₁ P₀ = 0 := by
    have hmem : e₁ ∈ (P₀.map φ).roots := by
      dsimp only [P₀]
      rw [← Cubic.map_toPoly]
      change e₁ ∈ (W.twoTorsionPolynomial.map φ).roots
      rw [hroots]; simp
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact (Polynomial.mem_roots (Polynomial.map_ne_zero hP₀_ne)).mp hmem
  have hdeg_E₁ : Module.finrank K E₁ ≤ 3 := by
    have hint_e₁ : IsIntegral K e₁ := Algebra.IsIntegral.isIntegral e₁
    rw [IntermediateField.adjoin.finrank hint_e₁]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K e₁ hP₀_aeval_e₁) hP₀_ne).trans
      hdeg_P₀.le
  -- Show `IntermediateField.adjoin E₁ {e₂} = ⊤`
  let E₂ : IntermediateField E₁ L := IntermediateField.adjoin E₁ ({e₂} : Set L)
  have hadj_top_KL : Algebra.adjoin K ({e₁, e₂} : Set L) = ⊤ := by
    have hrootSet : Algebra.adjoin K (P₀.rootSet L : Set L) = ⊤ :=
      Polynomial.IsSplittingField.adjoin_rootSet L P₀
    rw [eq_top_iff, ← hrootSet, Algebra.adjoin_le_iff]
    intro x hx
    have hx_eval : Polynomial.eval x (P₀.map φ) = 0 := by
      have haev := (Polynomial.mem_rootSet.mp hx).2
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map] at haev
    have hx_mem : x ∈ (W.twoTorsionPolynomial.map φ).roots := by
      have hm : x ∈ (P₀.map φ).roots :=
        (Polynomial.mem_roots (Polynomial.map_ne_zero hP₀_ne)).mpr hx_eval
      dsimp only [P₀] at hm
      rwa [← Cubic.map_toPoly] at hm
    rw [hroots] at hx_mem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx_mem
    rcases hx_mem with hxeq | hxeq | hxeq
    · rw [hxeq]; exact Algebra.subset_adjoin (by simp)
    · rw [hxeq]; exact Algebra.subset_adjoin (by simp)
    · rw [hxeq, he₃_lin]
      have h1 : -(1 / 4 : L) * φ W.b₂ = algebraMap K L (-(1 / 4 : K) * W.b₂) := by
        simp [φ, map_ofNat]
      rw [h1]
      exact Subalgebra.sub_mem _
        (Subalgebra.sub_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin (by simp)))
        (Algebra.subset_adjoin (by simp))
  have hE₂_top : E₂ = ⊤ := by
    let E₂_K : Subalgebra K L :=
      { carrier := (E₂ : Set L)
        mul_mem' := E₂.mul_mem
        one_mem' := E₂.one_mem
        add_mem' := E₂.add_mem
        zero_mem' := E₂.zero_mem
        algebraMap_mem' := fun c => by
          rw [IsScalarTower.algebraMap_apply K E₁ L c]
          exact E₂.algebraMap_mem (algebraMap K E₁ c) }
    have hsub_le : (⊤ : Subalgebra K L) ≤ E₂_K := by
      rw [← hadj_top_KL, Algebra.adjoin_le_iff]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxeq | hxeq
      · rw [hxeq]
        have he₁_E₁ : e₁ ∈ E₁ := IntermediateField.mem_adjoin_simple_self K e₁
        change algebraMap E₁ L ⟨e₁, he₁_E₁⟩ ∈ E₂
        exact E₂.algebraMap_mem ⟨e₁, he₁_E₁⟩
      · rw [hxeq]
        exact IntermediateField.mem_adjoin_simple_self E₁ e₂
    rw [eq_top_iff]
    intro z _
    exact hsub_le Algebra.mem_top
  -- Bound `Module.finrank E₁ L ≤ 2`, hence `Module.finrank K L ≤ 6`
  have hdeg_L_E₁ : Module.finrank E₁ L ≤ 2 := by
    let e₁_E : E₁ := ⟨e₁, IntermediateField.mem_adjoin_simple_self K e₁⟩
    let c₁ : E₁ := algebraMap K E₁ ((1 / 4 : K) * W.b₂) + e₁_E
    let c₀ : E₁ := e₁_E ^ 2 + algebraMap K E₁ ((1 / 4 : K) * W.b₂) * e₁_E +
      algebraMap K E₁ ((1 / 2 : K) * W.b₄)
    let Q_E : E₁[X] := X ^ 2 + C c₁ * X + C c₀
    have hQ_monic : Q_E.Monic := by dsimp only [Q_E]; monicity!
    have hQ_ne : Q_E ≠ 0 := hQ_monic.ne_zero
    have hQ_deg : Q_E.natDegree ≤ 2 := by
      dsimp only [Q_E]
      compute_degree!
    have hQ_aeval : Polynomial.aeval e₂ Q_E = 0 := by
      have hc₁_L : algebraMap E₁ L c₁ = (1 / 4 : L) * φ W.b₂ + e₁ := by
        dsimp only [c₁, φ]
        rw [map_add, ← IsScalarTower.algebraMap_apply K E₁ L]
        simp [e₁_E, map_ofNat]
      have hc₀_L : algebraMap E₁ L c₀ =
          e₁ ^ 2 + (1 / 4 : L) * φ W.b₂ * e₁ + (1 / 2 : L) * φ W.b₄ := by
        dsimp only [c₀, φ]
        rw [map_add, map_add, map_pow, map_mul,
          ← IsScalarTower.algebraMap_apply K E₁ L,
          ← IsScalarTower.algebraMap_apply K E₁ L]
        simp [e₁_E, map_ofNat]
      dsimp only [Q_E]
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hc₁_L, hc₀_L]
      linear_combination (1 / 4 : L) * (e₁ + e₂) * hb + (1 / 2 : L) * hb4
    have hint_e₂ : IsIntegral E₁ e₂ := Algebra.IsIntegral.isIntegral e₂
    have hfin_eq : Module.finrank E₁ L = Module.finrank E₁ E₂ := by
      have htop : Module.finrank E₁ (⊤ : IntermediateField E₁ L) = Module.finrank E₁ L :=
        LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
      rw [← htop, ← hE₂_top]
    rw [hfin_eq, IntermediateField.adjoin.finrank hint_e₂]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd E₁ e₂ hQ_aeval) hQ_ne).trans hQ_deg
  have hm_le6 : Module.finrank K L ≤ 6 := by
    rw [← Module.finrank_mul_finrank K E₁ L]
    exact Nat.mul_le_mul hdeg_E₁ hdeg_L_E₁
  -- Bound `logarithmicRadical lam`
  have hrad_lam :
      logarithmicRadical lam ≤
        (Module.finrank ℚ K : ℝ) * (ellipticLogRadConductor W + 2 * Real.log 2) := by
    let S_2 : Finset (FinitePlace K) := ellipticBadPlaces W ∪ sUnitSupport (2 : K) two_ne_zero
    have hsub : abcFinSupport lam hlam0 hlam1 ⊆ liftFinitePlaceSet L S_2 := by
      intro 𝔓 h𝔓
      rw [mem_liftFinitePlaceSet_iff]
      by_contra hnot
      have hv_good : restrictFinitePlace K 𝔓 ∉ ellipticBadPlaces W :=
        fun h => hnot (Finset.mem_union_left _ h)
      have hv_not2 : restrictFinitePlace K 𝔓 ∉ sUnitSupport (2 : K) two_ne_zero :=
        fun h => hnot (Finset.mem_union_right _ h)
      have hv2 : (restrictFinitePlace K 𝔓) (2 : K) = 1 :=
        by_contra fun hne => hv_not2 ((mem_sUnitSupport_iff two_ne_zero _).mpr hne)
      have hunit := crossRatio_unit_outside_bad_and_two W hroots 𝔓 hv_good hv2
      rcases (mem_abcFinSupport_iff hlam0 hlam1 𝔓).mp h𝔓 with h1 | h2
      · exact h1 hunit.1
      · exact h2 hunit.2
    have hnL_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := finrank_rat_cast_pos L
    have hrad_sum := finrank_mul_logarithmicRadical_eq hlam0 hlam1
    have hle_sum :
        (∑ 𝔓 ∈ abcFinSupport lam hlam0 hlam1,
            Real.log (Ideal.absNorm 𝔓.maximalIdeal.asIdeal : ℝ)) ≤
          ∑ 𝔓 ∈ liftFinitePlaceSet L S_2,
            Real.log (Ideal.absNorm 𝔓.maximalIdeal.asIdeal : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun 𝔓 _ _ =>
        Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔓.maximalIdeal).le)
    have hrad_le_lift : logarithmicRadical lam ≤ siegelLogConductor (liftFinitePlaceSet L S_2) := by
      unfold siegelLogConductor
      rw [le_div_iff₀ hnL_pos, mul_comm, hrad_sum]
      exact hle_sum
    have hlift_le := siegelLogConductor_liftFinitePlaceSet_le L S_2
    have hcond_union := siegelLogConductor_union_le (ellipticBadPlaces W)
      (sUnitSupport (2 : K) two_ne_zero)
    have hcond2 :
        siegelLogConductor (sUnitSupport (2 : K) two_ne_zero) ≤ 2 * Real.log 2 := by
      have h1 := siegelLogConductor_sUnitSupport_le (x := (2 : K)) two_ne_zero
      have h2 : absoluteLogHeight (2 : K) ≤ Real.log (2 : ℝ) := by
        simpa using absoluteLogHeight_natCast_le (K := K) 2
      linarith
    have hnK_nn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := (finrank_rat_cast_pos K).le
    calc
      logarithmicRadical lam
        ≤ (Module.finrank ℚ K : ℝ) * siegelLogConductor S_2 := hrad_le_lift.trans hlift_le
      _ ≤ (Module.finrank ℚ K : ℝ) * (ellipticLogRadConductor W + 2 * Real.log 2) := by
          unfold ellipticLogRadConductor
          exact mul_le_mul_of_nonneg_left (hcond_union.trans (by linarith)) hnK_nn
  -- Unramifiedness of `L / K` outside `ellipticBadPlaces W` for `char(𝔓) > [L : K]`
  let S_bad_spec : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
    (ellipticBadPlaces W).image FinitePlace.equivHeightOneSpectrum
  have hunram :
      ∀ 𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
        𝔓.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L) →
        Module.finrank K L < TruthMines.Core.heightOneCharPrime 𝔓 →
        ∃ v_sp ∈ S_bad_spec,
          v_sp.asIdeal = Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) 𝔓.asIdeal := by
    intro 𝔓 hdvd hlt_p
    -- Case 1: `[L : K] = 1` implies `1 ∈ differentIdeal (𝓞 K) (𝓞 L)`, impossible
    by_cases hm1 : Module.finrank K L = 1
    · exfalso
      have hadj1 : Algebra.adjoin K ({algebraMap (𝓞 L) L (1 : 𝓞 L)} : Set L) = ⊤ := by
        apply Subalgebra.toSubmodule_injective
        apply Submodule.eq_top_of_finrank_eq
        rw [hm1]
        have hbot : Algebra.adjoin K ({algebraMap (𝓞 L) L (1 : 𝓞 L)} : Set L) = ⊥ := by
          rw [eq_bot_iff, Algebra.adjoin_le_iff]
          intro x hx
          rw [Set.mem_singleton_iff.mp hx, map_one]
          exact Subalgebra.one_mem ⊥
        rw [hbot]
        exact (LinearEquiv.finrank_eq (Algebra.botEquiv K L).toLinearEquiv).trans
          (Module.finrank_self K)
      let P1 : (𝓞 K)[X] := X - 1
      have hP1_monic : P1.Monic := Polynomial.monic_X_sub_C 1
      have hP1_eval : Polynomial.aeval (1 : 𝓞 L) P1 = 0 := by simp [P1]
      have h1_mem := aeval_derivative_mem_differentIdeal_of_monic_root K L (1 : 𝓞 L)
        hadj1 P1 hP1_monic hP1_eval
      have hderiv1 : Polynomial.derivative P1 = 1 := by simp [P1]
      rw [hderiv1, map_one] at h1_mem
      have h1_in_𝔓 : (1 : 𝓞 L) ∈ 𝔓.asIdeal := (Ideal.dvd_iff_le.mp hdvd) h1_mem
      exact 𝔓.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1_in_𝔓)
    -- Case 2: `[L : K] ≥ 2`, so `char(𝔓) > 2`, hence `2 ∉ v`
    · have hm_ge2 : 2 ≤ Module.finrank K L := by omega
      have hp_gt2 : 2 < TruthMines.Core.heightOneCharPrime 𝔓 := lt_of_le_of_lt hm_ge2 hlt_p
      obtain ⟨hp_prime, hp_mem_𝔓, _⟩ := TruthMines.Core.heightOneCharPrime_spec 𝔓
      let v_sp : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
        ⟨Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) 𝔓.asIdeal,
          Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 L)) 𝔓.asIdeal,
          Ideal.under_ne_bot (𝓞 K) 𝔓.ne_bot⟩
      let v : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v_sp
      have hv_sp_eq : FinitePlace.equivHeightOneSpectrum v = v_sp :=
        FinitePlace.equivHeightOneSpectrum.apply_symm_apply v_sp
      refine ⟨v_sp, ?_, rfl⟩
      rw [← hv_sp_eq]
      refine Finset.mem_image_of_mem _ ?_
      by_contra hv_good
      -- Prove `v (2 : K) = 1` from `p = heightOneCharPrime 𝔓 > 2`
      have h2_notMem : (2 : 𝓞 K) ∉ v_sp.asIdeal := by
        intro h2_in
        have hp_in : ((TruthMines.Core.heightOneCharPrime 𝔓 : ℕ) : 𝓞 K) ∈ v_sp.asIdeal := by
          change algebraMap (𝓞 K) (𝓞 L) _ ∈ 𝔓.asIdeal
          simpa using hp_mem_𝔓
        have hq2 := TruthMines.Core.heightOneCharPrime_eq_of_mem v_sp Nat.prime_two h2_in
        have hqp := TruthMines.Core.heightOneCharPrime_eq_of_mem v_sp hp_prime hp_in
        omega
      have hv2 : v (2 : K) = 1 := by
        have hcoe : (2 : K) = (((2 : 𝓞 K) : K)) := by norm_cast
        rw [hcoe, ← FinitePlace.norm_embedding_eq, NumberField.RingOfIntegers.coe_eq_algebraMap]
        have hvm : v.maximalIdeal = v_sp := hv_sp_eq
        rw [hvm]
        exact (FinitePlace.norm_eq_one_iff_notMem K v_sp (2 : 𝓞 K)).mpr h2_notMem
      -- Apply local `𝓞 K`-integral 2-torsion cubic & 2-step `differentIdeal` tower
      obtain ⟨B₂, B₄, B₆, D_int, a_scale, b_shift, ha_sc_ne, hD_notMem_v, _,
          ht_cub, ht_sum, ht_sym2, hD_prod, _, _⟩ :=
        exists_local_integral_twoTorsion_cubic W hroots hv_good hv2
      have hD_notMem : D_int ∉ v_sp.asIdeal := by
        have hvm : v.maximalIdeal = v_sp := hv_sp_eq
        rwa [← hvm]
      let e₁_E : E₁ := ⟨e₁, IntermediateField.mem_adjoin_simple_self K e₁⟩
      let t₁_E : E₁ := algebraMap K E₁ a_scale * e₁_E + algebraMap K E₁ b_shift
      let t₁ : L := φ a_scale * e₁ + φ b_shift
      let t₂ : L := φ a_scale * e₂ + φ b_shift
      let t₃ : L := φ a_scale * e₃ + φ b_shift
      have ht₁_map : algebraMap E₁ L t₁_E = t₁ := by
        dsimp only [t₁_E, t₁, φ]
        rw [map_add, map_mul, ← IsScalarTower.algebraMap_apply K E₁ L,
          ← IsScalarTower.algebraMap_apply K E₁ L]
        rfl
      let P_Z : (𝓞 K)[X] := X ^ 3 + C B₂ * X ^ 2 + C B₄ * X + C B₆
      have hPZ_monic : P_Z.Monic := by dsimp only [P_Z]; monicity!
      have ht₁_E_cub :
          t₁_E ^ 3 + algebraMap (𝓞 K) E₁ B₂ * t₁_E ^ 2 +
            algebraMap (𝓞 K) E₁ B₄ * t₁_E + algebraMap (𝓞 K) E₁ B₆ = 0 := by
        apply (algebraMap E₁ L).injective
        have hcomp : ∀ x : 𝓞 K,
            algebraMap E₁ L (algebraMap (𝓞 K) E₁ x) = φ ((x : 𝓞 K) : K) := by
          intro x
          change algebraMap E₁ L (algebraMap K E₁ ((x : 𝓞 K) : K)) = algebraMap K L ((x : 𝓞 K) : K)
          exact IsScalarTower.algebraMap_apply K E₁ L _
        simp only [map_add, map_mul, map_pow, map_zero, ht₁_map, hcomp]
        exact ht_cub t₁ (Finset.mem_insert_self _ _)
      have ht₁_E_int_Z : IsIntegral ℤ t₁_E := by
        have _ : IsScalarTower ℤ (𝓞 K) E₁ :=
          IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
        have h_int_OK : IsIntegral (𝓞 K) t₁_E :=
          ⟨P_Z, hPZ_monic, by
            simpa [P_Z, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
              Polynomial.eval₂_X, Polynomial.eval₂_C] using ht₁_E_cub⟩
        exact isIntegral_trans _ h_int_OK
      let τ₁_E : 𝓞 E₁ := ⟨t₁_E, ht₁_E_int_Z⟩
      have hτ₁_E_eval : Polynomial.aeval τ₁_E P_Z = 0 := by
        apply IsFractionRing.injective (𝓞 E₁) E₁
        have hsc : ∀ x : 𝓞 K,
            algebraMap (𝓞 E₁) E₁ (algebraMap (𝓞 K) (𝓞 E₁) x) = algebraMap (𝓞 K) E₁ x :=
          fun _ => rfl
        have hτ₁_E_alg : algebraMap (𝓞 E₁) E₁ τ₁_E = t₁_E := rfl
        simp only [P_Z, map_add, map_mul, map_pow, map_zero, Polynomial.aeval_X,
          Polynomial.aeval_C, hsc, hτ₁_E_alg]
        exact ht₁_E_cub
      have hadj_τ₁ : Algebra.adjoin K ({algebraMap (𝓞 E₁) E₁ τ₁_E} : Set E₁) = ⊤ := by
        change Algebra.adjoin K ({t₁_E} : Set E₁) = ⊤
        have hadj_e₁ : Algebra.adjoin K ({e₁_E} : Set E₁) = ⊤ := by
          have hsub_E₁ :
              Algebra.adjoin K ({e₁} : Set L) ≤
                (Algebra.adjoin K ({e₁_E} : Set E₁)).map E₁.val := by
            rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
            exact ⟨e₁_E, Algebra.subset_adjoin (Set.mem_singleton e₁_E), rfl⟩
          have hE₁_alg : E₁.toSubalgebra = Algebra.adjoin K ({e₁} : Set L) :=
            IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
              (Algebra.IsAlgebraic.isAlgebraic e₁)
          rw [eq_top_iff]
          intro x _
          have hx_map : (x : L) ∈ (Algebra.adjoin K ({e₁_E} : Set E₁)).map E₁.val := by
            apply hsub_E₁
            rw [← hE₁_alg]
            exact x.2
          rcases hx_map with ⟨y, hy, hyx⟩
          have hy_eq : y = x := Subtype.ext hyx
          rwa [← hy_eq]
        rw [eq_top_iff, ← hadj_e₁, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        have he₁_expr :
            e₁_E = algebraMap K E₁ (a_scale⁻¹) *
              (t₁_E - algebraMap K E₁ b_shift) := by
          dsimp only [t₁_E]
          have hne : algebraMap K E₁ a_scale ≠ 0 :=
            (map_ne_zero (algebraMap K E₁)).mpr ha_sc_ne
          rw [map_inv₀]
          field_simp [hne]; ring
        rw [he₁_expr]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton t₁_E))
            (Subalgebra.algebraMap_mem _ _))
      have hdiff₁_mem :=
        aeval_derivative_mem_differentIdeal_of_monic_root K E₁ τ₁_E hadj_τ₁ P_Z hPZ_monic hτ₁_E_eval
      -- Lift `t₂, t₃` to `𝓞 L`
      have ht_int_Z : ∀ t ∈ ({t₁, t₂, t₃} : Finset L), IsIntegral ℤ t := by
        intro t ht
        have hev := ht_cub t ht
        have hcomp : algebraMap (𝓞 K) L = φ.comp (algebraMap (𝓞 K) K) := by ext x; rfl
        have h_int_OK : IsIntegral (𝓞 K) t :=
          ⟨P_Z, hPZ_monic, by
            simpa [P_Z, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
              Polynomial.eval₂_X, Polynomial.eval₂_C, hcomp,
              NumberField.RingOfIntegers.coe_eq_algebraMap] using hev⟩
        exact isIntegral_trans _ h_int_OK
      let τ₁ : 𝓞 L := algebraMap (𝓞 E₁) (𝓞 L) τ₁_E
      let τ₂ : 𝓞 L := ⟨t₂, ht_int_Z t₂ (by simp)⟩
      let τ₃ : 𝓞 L := ⟨t₃, ht_int_Z t₃ (by simp)⟩
      have hτ₁_alg : algebraMap (𝓞 L) L τ₁ = t₁ := ht₁_map
      have hτ₂_alg : algebraMap (𝓞 L) L τ₂ = t₂ := rfl
      have hτ₃_alg : algebraMap (𝓞 L) L τ₃ = t₃ := rfl
      have hOK_OL : ∀ x : 𝓞 K,
          algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) x) = φ ((x : 𝓞 K) : K) :=
        fun _ => rfl
      have hst_OK : IsScalarTower (𝓞 K) (𝓞 E₁) (𝓞 L) :=
        IsScalarTower.of_algebraMap_eq fun x => by
          apply IsFractionRing.injective (𝓞 L) L
          exact IsScalarTower.algebraMap_apply K E₁ L ((x : 𝓞 K) : K)
      have hτ_sum : τ₁ + τ₂ + τ₃ = -algebraMap (𝓞 K) (𝓞 L) B₂ := by
        apply IsFractionRing.injective (𝓞 L) L
        simp only [map_add, map_neg, hτ₁_alg, hτ₂_alg, hτ₃_alg, hOK_OL]
        exact ht_sum
      have hτ_sym2 : τ₁ * τ₂ + τ₁ * τ₃ + τ₂ * τ₃ = algebraMap (𝓞 K) (𝓞 L) B₄ := by
        apply IsFractionRing.injective (𝓞 L) L
        simp only [map_add, map_mul, hτ₁_alg, hτ₂_alg, hτ₃_alg, hOK_OL]
        exact ht_sym2
      have hD_τ : ((τ₁ - τ₂) * (τ₁ - τ₃) * (τ₂ - τ₃)) ^ 2 = algebraMap (𝓞 K) (𝓞 L) D_int := by
        apply IsFractionRing.injective (𝓞 L) L
        simp only [map_pow, map_mul, map_sub, hτ₁_alg, hτ₂_alg, hτ₃_alg, hOK_OL]
        exact hD_prod
      -- Evaluate `algebraMap (𝓞 E₁) (𝓞 L) (aeval τ₁_E (derivative P_Z)) = (τ₁ - τ₂) * (τ₁ - τ₃)`
      have hfactor₁_mem :
          (τ₁ - τ₂) * (τ₁ - τ₃) ∈
            (differentIdeal (𝓞 K) (𝓞 E₁)).map (algebraMap (𝓞 E₁) (𝓞 L)) := by
        have himg :
            algebraMap (𝓞 E₁) (𝓞 L) (Polynomial.aeval τ₁_E (Polynomial.derivative P_Z)) ∈
              (differentIdeal (𝓞 K) (𝓞 E₁)).map (algebraMap (𝓞 E₁) (𝓞 L)) :=
          Ideal.mem_map_of_mem _ hdiff₁_mem
        have heq :
            algebraMap (𝓞 E₁) (𝓞 L) (Polynomial.aeval τ₁_E (Polynomial.derivative P_Z)) =
              (τ₁ - τ₂) * (τ₁ - τ₃) := by
          have hderiv_PZ :
              Polynomial.derivative P_Z = C 3 * X ^ 2 + C 2 * C B₂ * X + C B₄ := by
            dsimp only [P_Z]
            simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow,
              Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
              zero_mul, zero_add, mul_one]
            ring
          rw [hderiv_PZ]
          simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C]
          have hsc2 : algebraMap (𝓞 E₁) (𝓞 L) (algebraMap (𝓞 K) (𝓞 E₁) B₂) =
              algebraMap (𝓞 K) (𝓞 L) B₂ :=
            (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E₁) (𝓞 L) B₂).symm
          have hsc4 : algebraMap (𝓞 E₁) (𝓞 L) (algebraMap (𝓞 K) (𝓞 E₁) B₄) =
              algebraMap (𝓞 K) (𝓞 L) B₄ :=
            (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E₁) (𝓞 L) B₄).symm
          rw [hsc2, hsc4]
          change 3 * τ₁ ^ 2 + 2 * algebraMap (𝓞 K) (𝓞 L) B₂ * τ₁ +
              algebraMap (𝓞 K) (𝓞 L) B₄ = (τ₁ - τ₂) * (τ₁ - τ₃)
          linear_combination 2 * τ₁ * hτ_sum - hτ_sym2
        rwa [heq] at himg
      -- Second step `E₁ ⊆ L` on `τ₂`
      let Q_Z : (𝓞 E₁)[X] :=
        X ^ 2 + C (algebraMap (𝓞 K) (𝓞 E₁) B₂ + τ₁_E) * X +
          C (τ₁_E ^ 2 + algebraMap (𝓞 K) (𝓞 E₁) B₂ * τ₁_E + algebraMap (𝓞 K) (𝓞 E₁) B₄)
      have hQZ_monic : Q_Z.Monic := by dsimp only [Q_Z]; monicity!
      have hτ₂_eval : Polynomial.aeval τ₂ Q_Z = 0 := by
        dsimp only [Q_Z]
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        have hsc2 : algebraMap (𝓞 E₁) (𝓞 L) (algebraMap (𝓞 K) (𝓞 E₁) B₂) =
            algebraMap (𝓞 K) (𝓞 L) B₂ :=
          (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E₁) (𝓞 L) B₂).symm
        have hsc4 : algebraMap (𝓞 E₁) (𝓞 L) (algebraMap (𝓞 K) (𝓞 E₁) B₄) =
            algebraMap (𝓞 K) (𝓞 L) B₄ :=
          (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E₁) (𝓞 L) B₄).symm
        rw [hsc2, hsc4]
        change τ₂ ^ 2 + (algebraMap (𝓞 K) (𝓞 L) B₂ + τ₁) * τ₂ +
          (τ₁ ^ 2 + algebraMap (𝓞 K) (𝓞 L) B₂ * τ₁ + algebraMap (𝓞 K) (𝓞 L) B₄) = 0
        linear_combination (τ₁ + τ₂) * hτ_sum - hτ_sym2
      have hadj_τ₂ : Algebra.adjoin E₁ ({algebraMap (𝓞 L) L τ₂} : Set L) = ⊤ := by
        change Algebra.adjoin E₁ ({t₂} : Set L) = ⊤
        have hadj_e₂ : Algebra.adjoin E₁ ({e₂} : Set L) = ⊤ := by
          have hint_e₂ : IsAlgebraic E₁ e₂ := Algebra.IsAlgebraic.isAlgebraic e₂
          have hsub_eq := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint_e₂
          have hE₂_top' : IntermediateField.adjoin E₁ ({e₂} : Set L) = ⊤ := hE₂_top
          rw [← hsub_eq, hE₂_top']
          rfl
        rw [eq_top_iff, ← hadj_e₂, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        have he₂_expr :
            e₂ = algebraMap E₁ L (algebraMap K E₁ (a_scale⁻¹)) *
              (t₂ - algebraMap E₁ L (algebraMap K E₁ b_shift)) := by
          rw [← IsScalarTower.algebraMap_apply K E₁ L,
            ← IsScalarTower.algebraMap_apply K E₁ L]
          dsimp only [t₂, φ]
          have hne : algebraMap K L a_scale ≠ 0 := (map_ne_zero (algebraMap K L)).mpr ha_sc_ne
          rw [map_inv₀]
          field_simp [hne]; ring
        rw [he₂_expr]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton t₂))
            (Subalgebra.algebraMap_mem _ _))
      have hdiff₂_mem :=
        aeval_derivative_mem_differentIdeal_of_monic_root E₁ L τ₂ hadj_τ₂ Q_Z hQZ_monic hτ₂_eval
      have hfactor₂_mem : τ₂ - τ₃ ∈ differentIdeal (𝓞 E₁) (𝓞 L) := by
        have heq : Polynomial.aeval τ₂ (Polynomial.derivative Q_Z) = τ₂ - τ₃ := by
          have hderiv_QZ :
              Polynomial.derivative Q_Z =
                C 2 * X + C (algebraMap (𝓞 K) (𝓞 E₁) B₂ + τ₁_E) := by
            dsimp only [Q_Z]
            simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow,
              Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
              zero_mul, zero_add, mul_one]
            ring
          rw [hderiv_QZ]
          simp only [map_add, map_mul, map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C]
          have hsc2 : algebraMap (𝓞 E₁) (𝓞 L) (algebraMap (𝓞 K) (𝓞 E₁) B₂) =
              algebraMap (𝓞 K) (𝓞 L) B₂ :=
            (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E₁) (𝓞 L) B₂).symm
          rw [hsc2]
          change 2 * τ₂ + (algebraMap (𝓞 K) (𝓞 L) B₂ + τ₁) = τ₂ - τ₃
          linear_combination hτ_sum
        rwa [heq] at hdiff₂_mem
      -- Combine via `differentIdeal_tower_eq`
      have hprod_in_diff :
          (τ₁ - τ₂) * (τ₁ - τ₃) * (τ₂ - τ₃) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
        rw [differentIdeal_tower_eq K E₁ L, mul_comm ((τ₁ - τ₂) * (τ₁ - τ₃))]
        exact Ideal.mul_mem_mul hfactor₂_mem hfactor₁_mem
      have hD_in_diff : algebraMap (𝓞 K) (𝓞 L) D_int ∈ differentIdeal (𝓞 K) (𝓞 L) := by
        rw [← hD_τ, sq]
        exact Ideal.mul_mem_right _ _ hprod_in_diff
      have hD_in_𝔓 : algebraMap (𝓞 K) (𝓞 L) D_int ∈ 𝔓.asIdeal :=
        (Ideal.dvd_iff_le.mp hdvd) hD_in_diff
      exact hD_notMem hD_in_𝔓
  -- Apply `TruthMines.Core.natAbs_discr_le_of_unramified_outside`
  have hdiscr_L := TruthMines.Core.natAbs_discr_le_of_unramified_outside S_bad_spec hunram
  dsimp only at hdiscr_L
  have habs_eq : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [habs_eq (NumberField.discr L), habs_eq (NumberField.discr K)] at hdiscr_L
  have hpref_le :
      ((Module.finrank K L : ℝ)) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) ≤
        (6 : ℝ) ^ (216 * (Module.finrank ℚ K) ^ 2) := by
    have hbase : ((Module.finrank K L : ℝ)) ≤ 6 := by exact_mod_cast hm_le6
    have hexp :
        Module.finrank K L * (Module.finrank ℚ L) ^ 2 ≤ 216 * (Module.finrank ℚ K) ^ 2 := by
      rw [hmul_deg, mul_pow]
      have hm3 : Module.finrank K L * (Module.finrank K L) ^ 2 ≤ 216 := by
        have hsq : (Module.finrank K L) ^ 2 ≤ 36 := Nat.pow_le_pow_left hm_le6 2
        nlinarith [hm_le6, hsq]
      nlinarith [hm3]
    calc
      ((Module.finrank K L : ℝ)) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2)
        ≤ (6 : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
      _ ≤ (6 : ℝ) ^ (216 * (Module.finrank ℚ K) ^ 2) :=
          pow_le_pow_right₀ (by norm_num) hexp
  have hdiscrK_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hdiscrK_pow :
      |(NumberField.discr K : ℝ)| ^ (Module.finrank K L) ≤ |(NumberField.discr K : ℝ)| ^ 6 :=
    pow_le_pow_right₀ hdiscrK_ge1 hm_le6
  have hprod_S :
      (∏ v_sp ∈ S_bad_spec, (Ideal.absNorm v_sp.asIdeal : ℝ)) =
        Real.exp ((Module.finrank ℚ K : ℝ) * ellipticLogRadConductor W) := by
    dsimp only [S_bad_spec]
    rw [Finset.prod_image (fun _ _ _ _ h => FinitePlace.equivHeightOneSpectrum.injective h)]
    unfold ellipticLogRadConductor siegelLogConductor
    rw [mul_div_cancel₀ _ (finrank_rat_cast_pos K).ne', Real.exp_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
    rw [Real.exp_log hN_pos]
    rfl
  have hprod_ge1 : (1 : ℝ) ≤ ∏ v_sp ∈ S_bad_spec, (Ideal.absNorm v_sp.asIdeal : ℝ) := by
    rw [hprod_S]
    exact Real.one_le_exp (mul_nonneg (finrank_rat_cast_pos K).le
      (ellipticLogRadConductor_nonneg W))
  have hm_sub_le : Module.finrank K L - 1 ≤ 5 := by omega
  have hprod_pow :
      (∏ v_sp ∈ S_bad_spec, (Ideal.absNorm v_sp.asIdeal : ℝ)) ^ (Module.finrank K L - 1) ≤
        Real.exp (5 * (Module.finrank ℚ K : ℝ) * ellipticLogRadConductor W) := by
    calc
      (∏ v_sp ∈ S_bad_spec, (Ideal.absNorm v_sp.asIdeal : ℝ)) ^ (Module.finrank K L - 1)
        ≤ (∏ v_sp ∈ S_bad_spec, (Ideal.absNorm v_sp.asIdeal : ℝ)) ^ 5 :=
          pow_le_pow_right₀ hprod_ge1 hm_sub_le
      _ = Real.exp (5 * (Module.finrank ℚ K : ℝ) * ellipticLogRadConductor W) := by
          rw [hprod_S, ← Real.exp_nat_mul]
          congr 1; push_cast; ring
  have hdiscr_final :
      |(NumberField.discr L : ℝ)| ≤
        (6 : ℝ) ^ (216 * (Module.finrank ℚ K) ^ 2) *
          |(NumberField.discr K : ℝ)| ^ (6 : ℕ) *
          Real.exp (5 * (Module.finrank ℚ K : ℝ) * ellipticLogRadConductor W) := by
    refine hdiscr_L.trans ?_
    exact mul_le_mul
      (mul_le_mul hpref_le hdiscrK_pow (pow_nonneg (abs_nonneg _) _) (by positivity))
      hprod_pow (pow_nonneg (zero_le_one.trans hprod_ge1) _) (by positivity)
  exact ⟨inferInstance, hnf_L, inferInstance, hm_ge1, hm_le6, hmul_deg,
    lam, hlam0, hlam1, hj_L, j_height_le_of_legendre_eq hj_L, hrad_lam, hdiscr_final⟩

/-- **`2`-Torsion Splitting Extension, Cross-Ratio Radical & Unramified Discriminant Theorem**:
For every elliptic curve `W / K` over an algebraic number field `K`, there exists a finite
extension `L / K` (realized as `W.twoTorsionPolynomial.toPoly.SplittingField`) with:
1. `1 ≤ [L : K] ≤ 6` and `[L : ℚ] = [K : ℚ] * [L : K]`;
2. an explicit Legendre cross-ratio `λ ∈ L \ {0, 1}` satisfying
   `algebraMap K L W.j = 256 * (λ² - λ + 1)³ / (λ² * (1 - λ)²)` and
   `absoluteLogHeight (algebraMap K L W.j) ≤ 13 * absoluteLogHeight λ + 16`;
3. `logarithmicRadical λ ≤ [K : ℚ] * (ellipticLogRadConductor W + 2 * log 2)`;
4. Serre's Dedekind–Hensel discriminant bound
   `|(discr L : ℝ)| ≤ 6 ^ (216 * [K : ℚ] ^ 2) * |(discr K : ℝ)| ^ 6 * exp (5 * [K : ℚ] * ellipticLogRadConductor W)`. -/
theorem exists_twoTorsion_splitting_extension
    {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      1 ≤ Module.finrank K L ∧
      Module.finrank K L ≤ 6 ∧
      Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K L ∧
      ∃ lam : L,
        lam ≠ 0 ∧ lam ≠ 1 ∧
        algebraMap K L W.j = 256 * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (1 - lam) ^ 2) ∧
        absoluteLogHeight (algebraMap K L W.j) ≤ 13 * absoluteLogHeight lam + 16 ∧
        logarithmicRadical lam ≤
          (Module.finrank ℚ K : ℝ) * (ellipticLogRadConductor W + 2 * Real.log 2) ∧
        |(NumberField.discr L : ℝ)| ≤
          (6 : ℝ) ^ (216 * (Module.finrank ℚ K) ^ 2) *
            |(NumberField.discr K : ℝ)| ^ (6 : ℕ) *
            Real.exp (5 * (Module.finrank ℚ K : ℝ) * ellipticLogRadConductor W) :=
  ⟨W.twoTorsionPolynomial.toPoly.SplittingField,
    exists_twoTorsion_splitting_extension_of_isSplittingField W
      W.twoTorsionPolynomial.toPoly.SplittingField⟩

end TruthMines.SzpiroAndEffectiveShafarevich
