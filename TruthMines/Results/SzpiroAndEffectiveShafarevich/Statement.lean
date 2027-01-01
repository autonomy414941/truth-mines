module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits

set_option autoImplicit false

/-!
# Statements: Class-Number-Free Polynomial Szpiro and Effective Shafarevich Bounds

Public definitions and claim statements for `TruthMines.Results.SzpiroAndEffectiveShafarevich`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.SzpiroAndEffectiveShafarevich

open scoped Classical Finset BigOperators NumberField nonZeroDivisors Polynomial WithZero
open NumberField Polynomial
open TruthMines.Core
open TruthMines.Core.NumberTheory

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

export TruthMines.Core.NumberTheory (finitePlace_mk_maximalIdeal
  heightOne_valuation_le_one_iff_finitePlace_le_one finitePlace_le_one_iff_ordPlace_nonneg
  exists_place_uniformizer ordPlace_intCast_nonneg sum_posLog_finitePlace_le_logHeight₁
  max_zero_neg_ordPlace_mul_log_eq_posLog exists_ringOfIntegers_of_forall_finitePlace_le_one
  infinitePlace_natCast_le infinitePlace_neg_natCast_le
  absoluteLogHeight_le_of_forall_finitePlace_le_one)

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

end TruthMines.SzpiroAndEffectiveShafarevich

namespace TruthMines.Results.SzpiroAndEffectiveShafarevich.Claim

open scoped NumberField
open NumberField
open TruthMines.Core
open TruthMines.Core.NumberTheory
open TruthMines.SzpiroAndEffectiveShafarevich

/-- **Unconditional Class-Number-Free Polynomial Szpiro & Effective Shafarevich Theorem for
General Elliptic Curves Over Bounded-Degree Number Fields**:
For every `d_max : ℕ` and `ε > 0`, there exists `C > 0` (depending only on `d_max` and `ε`,
independent of class number `h_K`, regulator `R_K`, and `|S|`) such that for every number field
`K : Type` (`[Field K] [NumberField K]`, `[K : ℚ] ≤ d_max`), every elliptic curve
`W : WeierstrassCurve K` (`[W.IsElliptic]`), and every finite set `S : Finset (FinitePlace K)` with
`ellipticBadPlaces W ⊆ S`, there exists an explicit isomorphic `𝓞 K`-integral short Weierstrass
model `W' = chg • W` (`W'.IsShortNF`, `W'.IsIntegral (𝓞 K)`) satisfying
`max (max (h_K(W.j)) (ellipticLogMinDiscr W)) (max (h_K(W'.a₄)) (h_K(W'.a₆))) ≤ C * |discr K|^{6 + ε} * (∏ v ∈ S, N(v))^{5 + ε}`. -/
def generalEllipticPolynomialSzpiroAndEffectiveShafarevich : Prop :=
  ∀ (d_max : ℕ) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (W : WeierstrassCurve K) [W.IsElliptic]
          (S : Finset (FinitePlace K)),
          ellipticBadPlaces W ⊆ S →
          ∃ (chg : WeierstrassCurve.VariableChange K) (W' : WeierstrassCurve K),
            chg • W = W' ∧
            W'.IsShortNF ∧
            W'.IsIntegral (𝓞 K) ∧
            max (max (absoluteLogHeight W.j) (ellipticLogMinDiscr W))
              (max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆)) ≤
                C * |(NumberField.discr K : ℝ)| ^ (6 + ε) *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (5 + ε)

end TruthMines.Results.SzpiroAndEffectiveShafarevich.Claim
