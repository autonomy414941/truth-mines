module

public import TruthMines.CyclicCubicTwoPartBsd.NumberFieldTamagawaAndTorsion
public import TruthMines.CyclicCubicTwoPartBsd.X024QuaternionHeckeAndEuler
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TruthMines.Core.NumberTheory.Arith.Place.QBot

/-!
# Characteristic-Free Hasse Bound, `{3 / 2 < s.re}` Twisted `LSeries` Analyticity, Adic-Completion Euler Factors, and the `X₀(24)^{(q)}` Quadratic-Twist `L`-Function Identity

Establishes (`0 sorry`):
1. `hasse_bound_finiteField` over arbitrary finite fields `𝔽_q` (`((q + 1 - #W₀(𝔽_q))² ≤ 4 q)`),
   `abs_LFunction_le_card_divisors_mul_sqrt`, and `{3 / 2 < s.re}` absolute convergence and complex
   analyticity of `LSeries (fun n ↦ c n * (W.LFunction n : ℂ))` for every bounded twist `‖c n‖ ≤ 1`;
2. equivalence of `IsGlobalMinimalModel` (`ℤ`-integral and `ℤ_[p]`-minimal) with `ℤ`-integral
   Dedekind-spectrum adic-completion minimality (`isGlobalMinimalModel_iff_forall_adicCompletion`),
   the forward implication `IsGlobalMinimalModel W → IsNumberFieldGlobalMinimalModel W` over `ℚ`
   (`isNumberFieldGlobalMinimalModel_of_isGlobalMinimalModel_rat`), and complete
   `WeierstrassCurve.LFunction` evaluation across good, additive, and multiplicative primes;
3. `x024AlgCurve_LFunction_characterization`, `x024AlgCurve_eight_dvd_and_hasseCoeff`, and the
   exact quadratic-twist `L`-function identity
   `(x024Twist q).LFunction n = legendreSym q (n : ℤ) * x024Curve.LFunction n` across all `n : ℕ`
   for every prime `q` with `q % 24 = 5`.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial Matrix NumberField
open WeierstrassCurve WeierstrassCurve.Affine
open IsDiscreteValuationRing IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WithZero Multiplicative
open scoped Classical BigOperators

namespace TruthMines.CyclicCubicTwoPartBsd

/-! ## Section 0: Rational `ℤ_[p]` Global Minimal Model Helper Predicates and Aliases -/

/-- A rational Weierstrass curve `W_min : WeierstrassCurve ℚ` is a global minimal model over `ℤ`
if it is `ℤ`-integral and its base change to `ℚ_[p]` is `ℤ_[p]`-minimal at every rational prime `p`. -/
def IsGlobalMinimalModel (W_min : WeierstrassCurve ℚ) : Prop :=
  WeierstrassCurve.IsIntegral ℤ W_min ∧
    ∀ (p : ℕ) [Fact p.Prime], WeierstrassCurve.IsMinimal ℤ_[p] (W_min.baseChange ℚ_[p])

abbrev x024AlgCurve : WeierstrassCurve ℚ := x024Curve
abbrev x024AlgTwist (q : ℕ) : WeierstrassCurve ℚ := x024Twist q

theorem x024AlgTwist_Δ (q : ℕ) : (x024AlgTwist q).Δ = 2304 * (q : ℚ) ^ 6 :=
  x024Twist_Δ q

theorem x024AlgTwist_c₄ (q : ℕ) : (x024AlgTwist q).c₄ = 208 * (q : ℚ) ^ 2 := by
  simp only [x024AlgTwist, x024Twist, cubicTwoTorsionCurve, WeierstrassCurve.c₄,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem padic_exists_int_lift_iff_norm_le_one (p : ℕ) [Fact p.Prime] (z : ℚ_[p]) :
    (∃ z₀ : ℤ_[p], (z₀ : ℚ_[p]) = z) ↔ ‖z‖ ≤ 1 :=
  ⟨fun ⟨z₀, hz₀⟩ ↦ hz₀ ▸ z₀.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩

export TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
  (hasse_bound_finiteField)
export TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
  (card_adicCompletionIntegers_rat_eq_prime instNorthcottCardResidueAdicRat
   dvr_constantCoeff_localPowerSeries ratLFunction_isMultiplicative
   ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff)
alias constantCoeff_localPowerSeries :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler.dvr_constantCoeff_localPowerSeries
export TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
  (northcott_card_residueField_adicCompletionIntegers
   constantCoeff_localPolynomial abs_localPowerSeries_coeff_le
   abs_LFunction_le_card_divisors_mul_sqrt abscissaOfAbsConv_LFunction_le
   analyticOnNhd_LSeries)

/-- Over `ℚ`, every `v : HeightOneSpectrum (𝓞 ℚ)` has prime absolute ideal norm. -/
theorem prime_absNorm_heightOneSpectrum_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.absNorm.Prime := by
  rw [TruthMines.Core.NumberTheory.Arith.FinPlace.absNorm_of_rank_one v (Module.finrank_self ℚ)]
  exact (TruthMines.Core.NumberTheory.Arith.FinPlace.resPrime (K := ℚ) v).property

/-- Over `ℚ`, `v ↦ v.asIdeal.absNorm` on `HeightOneSpectrum (𝓞 ℚ)` is injective. -/
theorem absNorm_heightOneSpectrum_rat_injective :
    Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ v.asIdeal.absNorm) := by
  intro v₁ v₂ hEq
  apply TruthMines.Core.NumberTheory.Arith.FinPlace.resPrime_injective (K := ℚ) (Module.finrank_self ℚ)
  apply Subtype.ext
  simpa [TruthMines.Core.NumberTheory.Arith.FinPlace.absNorm_of_rank_one _ (Module.finrank_self ℚ)] using hEq

section PadicMinimalHelper

/-- Bridge between DVR multiplicative valuation on `ℚ_[p]` and `p`-adic norm `‖·‖`. -/
theorem padic_dvrValuation_le_iff_norm_le (p : ℕ) [Fact p.Prime] (z₁ z₂ : ℚ_[p]) :
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) z₁ ≤
      IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) z₂ ↔
      ‖z₁‖ ≤ ‖z₂‖ := by
  let v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
  have hle1 : ∀ z : ℚ_[p], v z ≤ 1 ↔ ‖z‖ ≤ 1 := by
    intro z
    rw [← padic_exists_int_lift_iff_norm_le_one p z]
    exact ⟨IsDiscreteValuationRing.exists_lift_of_le_one,
      fun ⟨z₀, hz₀⟩ ↦ hz₀ ▸ IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ z₀⟩
  by_cases hz₂ : z₂ = 0
  · subst hz₂
    simp only [Valuation.map_zero, nonpos_iff_eq_zero, Valuation.zero_iff, norm_zero,
      norm_le_zero_iff]
  · have hv₂ : v z₂ ≠ 0 := (Valuation.ne_zero_iff v).mpr hz₂
    have hn₂ : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
    rw [show (v z₁ ≤ v z₂ ↔ v (z₁ / z₂) ≤ 1) by
          rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr hv₂)],
      show (‖z₁‖ ≤ ‖z₂‖ ↔ ‖z₁ / z₂‖ ≤ 1) by rw [norm_div, div_le_one₀ hn₂]]
    exact hle1 (z₁ / z₂)

/-- **Local `p`-Adic Minimality Criterion (`v_p(Δ) < 12`)**:
Every `ℤ_[p]`-integral elliptic curve `W_loc : WeierstrassCurve ℚ_[p]` with
`Padic.valuation W_loc.Δ < 12` is minimal over `ℤ_[p]` (`WeierstrassCurve.IsMinimal ℤ_[p] W_loc`). -/
theorem isMinimal_padic_of_valuation_Δ_lt_twelve {p : ℕ} [Fact p.Prime]
    (W_loc : WeierstrassCurve ℚ_[p]) [W_loc.IsElliptic]
    [hint : WeierstrassCurve.IsIntegral ℤ_[p] W_loc]
    (hval : W_loc.Δ.valuation < 12) :
    WeierstrassCurve.IsMinimal ℤ_[p] W_loc := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  refine WeierstrassCurve.IsMinimal.mk ⟨by simpa only [one_smul] using hint, ?_⟩
  intro C hintC hle
  let _ : WeierstrassCurve.IsIntegral ℤ_[p] (C • W_loc) := hintC
  let _ : WeierstrassCurve.IsIntegral ℤ_[p] ((1 : VariableChange ℚ_[p]) • W_loc) := by
    simpa only [one_smul] using hint
  have hle_val :
      (WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • W_loc)).1 ≤
        (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C • W_loc)).1 := hle
  rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p],
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p],
    one_smul, padic_dvrValuation_le_iff_norm_le] at hle_val
  have hΔ_ne : W_loc.Δ ≠ 0 := W_loc.Δ'.ne_zero
  have hCΔ_eq : (C • W_loc).Δ = ((C.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ^ 12 * W_loc.Δ := by
    simp [WeierstrassCurve.variableChange_Δ]
  have hu_ne : (C.u : ℚ_[p]) ≠ 0 := Units.ne_zero C.u
  have hu_inv_ne : ((C.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ≠ 0 := Units.ne_zero C.u⁻¹
  have hCΔ_ne : (C • W_loc).Δ ≠ 0 := by
    rw [hCΔ_eq]
    exact mul_ne_zero (pow_ne_zero 12 hu_inv_ne) hΔ_ne
  have hWΔ_rel : W_loc.Δ = (C.u : ℚ_[p]) ^ 12 * (C • W_loc).Δ := by
    rw [hCΔ_eq, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hCΔ_norm_le1 : ‖(C • W_loc).Δ‖ ≤ 1 := by
    rw [← padic_exists_int_lift_iff_norm_le_one p]
    exact ⟨(WeierstrassCurve.integralModel ℤ_[p] (C • W_loc)).Δ, by
      have hmap :
          ((WeierstrassCurve.integralModel ℤ_[p] (C • W_loc)).map (algebraMap ℤ_[p] ℚ_[p])).Δ =
            (C • W_loc).Δ := by
        congr 1
        ext <;> simp [WeierstrassCurve.integralModel_a₁_eq,
          WeierstrassCurve.integralModel_a₂_eq, WeierstrassCurve.integralModel_a₃_eq,
          WeierstrassCurve.integralModel_a₄_eq, WeierstrassCurve.integralModel_a₆_eq]
      rw [WeierstrassCurve.map_Δ] at hmap
      exact hmap⟩
  have hvC_nonneg : 0 ≤ (C • W_loc).Δ.valuation := by
    rw [Padic.norm_eq_zpow_neg_valuation hCΔ_ne] at hCΔ_norm_le1
    have hle0 : -(C • W_loc).Δ.valuation ≤ 0 := by
      have h1 : (p : ℝ) ^ (-(C • W_loc).Δ.valuation) ≤ (p : ℝ) ^ (0 : ℤ) := by
        simpa using hCΔ_norm_le1
      exact (zpow_le_zpow_iff_right₀ hp1).mp h1
    omega
  have hvC_le_vW : (C • W_loc).Δ.valuation ≤ W_loc.Δ.valuation := by
    rw [Padic.norm_eq_zpow_neg_valuation hΔ_ne,
      Padic.norm_eq_zpow_neg_valuation hCΔ_ne] at hle_val
    have h1 := (zpow_le_zpow_iff_right₀ hp1).mp hle_val
    omega
  have hv_rel : W_loc.Δ.valuation = 12 * (C.u : ℚ_[p]).valuation + (C • W_loc).Δ.valuation := by
    have hpow_val : ∀ m : ℕ, ((C.u : ℚ_[p]) ^ m).valuation = (m : ℤ) * (C.u : ℚ_[p]).valuation := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Padic.valuation_mul (pow_ne_zero n hu_ne) hu_ne, ih]
        push_cast
        ring
    rw [hWΔ_rel, Padic.valuation_mul (pow_ne_zero 12 hu_ne) hCΔ_ne, hpow_val 12]
    norm_num
  have hv_eq : (C • W_loc).Δ.valuation = W_loc.Δ.valuation := by omega
  have hnorm_eq : ‖(C • W_loc).Δ‖ ≤ ‖W_loc.Δ‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hCΔ_ne, Padic.norm_eq_zpow_neg_valuation hΔ_ne, hv_eq]
  change (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C • W_loc)).1 ≤
    (WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • W_loc)).1
  rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p],
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p],
    one_smul, padic_dvrValuation_le_iff_norm_le]
  exact hnorm_eq

/-- **Global Minimal Model Criterion Over `ℚ` (`∀ p, v_p(Δ) < 12`)**:
Any `ℤ`-integral elliptic curve `W : WeierstrassCurve ℚ` whose integer discriminant `Δ₀ : ℤ`
satisfies `∀ p, p.Prime → padicValNat p Δ₀.natAbs < 12` is a global minimal model over `ℤ`. -/
theorem isGlobalMinimalModel_of_forall_padicValNat_Δ_lt_twelve (W : WeierstrassCurve ℚ)
    [W.IsElliptic] (hint : WeierstrassCurve.IsIntegral ℤ W)
    {Δ₀ : ℤ} (hΔ₀ : (Δ₀ : ℚ) = W.Δ)
    (hval : ∀ p : ℕ, p.Prime → padicValNat p Δ₀.natAbs < 12) :
    IsGlobalMinimalModel W := by
  refine ⟨hint, fun p _ ↦ ?_⟩
  have hp : p.Prime := Fact.out
  obtain ⟨W_Z, hW_Z⟩ := hint.integral
  have hint_p : WeierstrassCurve.IsIntegral ℤ_[p] (W.baseChange ℚ_[p]) := by
    refine ⟨W_Z.map (algebraMap ℤ ℤ_[p]), ?_⟩
    rw [hW_Z]
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hbc_ell : (W.baseChange ℚ_[p]).IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    change (W.map (algebraMap ℚ ℚ_[p])).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact fun h0 ↦ W.Δ'.ne_zero ((algebraMap ℚ ℚ_[p]).injective (h0.trans (map_zero _).symm))
  have hΔ_p : (W.baseChange ℚ_[p]).Δ = ((Δ₀ : ℚ) : ℚ_[p]) := by
    change (W.map (algebraMap ℚ ℚ_[p])).Δ = ((Δ₀ : ℚ) : ℚ_[p])
    rw [WeierstrassCurve.map_Δ, ← hΔ₀]
    rfl
  have hv_lt : (W.baseChange ℚ_[p]).Δ.valuation < 12 := by
    rw [hΔ_p, Padic.valuation_ratCast, padicValRat.of_int]
    unfold padicValInt
    exact_mod_cast hval p hp
  exact isMinimal_padic_of_valuation_Δ_lt_twelve (W.baseChange ℚ_[p]) hv_lt


end PadicMinimalHelper

section SplitConductorHalvingObstruction

/-- Split-cubic Weierstrass model `y² = (x - a₁)(x - a₂)(x - a₃)` over an arbitrary commutative ring
`R`, matching `cubicTwoTorsionCurve` over `ℚ` and specializing directly to `ZMod q` via
`WeierstrassCurve.baseChange`. -/
def cubicCurveOver {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := -(a₁ + a₂ + a₃)
  a₃ := 0
  a₄ := a₁ * a₂ + a₂ * a₃ + a₃ * a₁
  a₆ := -(a₁ * a₂ * a₃)

/-- `cubicCurveOver` over `ℚ` agrees judgmentally with `cubicTwoTorsionCurve`. -/
theorem cubicCurveOver_rat_eq (e₁ e₂ e₃ : ℚ) :
    cubicCurveOver e₁ e₂ e₃ = cubicTwoTorsionCurve e₁ e₂ e₃ := by
  ext <;> (simp [cubicCurveOver, cubicTwoTorsionCurve]; try ring)

/-- Base-changing `cubicCurveOver e₁ e₂ e₃` along `algebraMap R S` maps the roots by
`algebraMap R S`. -/
theorem cubicCurveOver_baseChange {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (e₁ e₂ e₃ : R) :
    (cubicCurveOver e₁ e₂ e₃).baseChange S =
      cubicCurveOver (algebraMap R S e₁) (algebraMap R S e₂) (algebraMap R S e₃) := by
  ext <;> simp [cubicCurveOver, WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- Permuting the three roots `(a₁, a₂, a₃)` leaves `cubicCurveOver` unchanged. -/
theorem cubicCurveOver_perm_12 {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) :
    cubicCurveOver a₂ a₁ a₃ = cubicCurveOver a₁ a₂ a₃ := by
  ext <;> (simp [cubicCurveOver]; try ring)

theorem cubicCurveOver_perm_13 {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) :
    cubicCurveOver a₃ a₁ a₂ = cubicCurveOver a₁ a₂ a₃ := by
  ext <;> (simp [cubicCurveOver]; try ring)

/-- Affine equation of `cubicCurveOver a₁ a₂ a₃` in factored form. -/
theorem cubicCurveOver_equation_iff {F : Type*} [Field F] (a₁ a₂ a₃ x y : F) :
    (cubicCurveOver a₁ a₂ a₃).toAffine.Equation x y ↔
      y ^ 2 = (x - a₁) * (x - a₂) * (x - a₃) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [cubicCurveOver]
  constructor <;> intro h <;> linear_combination h

/-- Over any field `F` with `(2 : F) ≠ 0` and pairwise distinct roots `a₁, a₂, a₃`, if both
`a₁ - a₂` and `a₁ - a₃` are squares in `F`, then `(a₁, 0)` halves in `(cubicCurveOver a₁ a₂ a₃)(F)`,
generating an explicit subgroup isomorphic to `ZMod 4 × ZMod 2` and forcing
`8 ∣ Nat.card (cubicCurveOver a₁ a₂ a₃).toAffine.Point`. -/
theorem eight_dvd_card_cubicCurveOver_of_isSquare_sub {F : Type*} [Field F] [DecidableEq F]
    {a₁ a₂ a₃ : F} (h2F : (2 : F) ≠ 0)
    (h₁₂ : a₁ ≠ a₂) (h₂₃ : a₂ ≠ a₃) (h₃₁ : a₃ ≠ a₁)
    (hsq₂ : IsSquare (a₁ - a₂)) (hsq₃ : IsSquare (a₁ - a₃))
    [Finite (cubicCurveOver a₁ a₂ a₃).toAffine.Point] :
    8 ∣ Nat.card (cubicCurveOver a₁ a₂ a₃).toAffine.Point := by
  let W := cubicCurveOver a₁ a₂ a₃
  obtain ⟨u, hu_r⟩ := hsq₂
  obtain ⟨v₀, hv₀_r⟩ := hsq₃
  have hu : u ^ 2 = a₁ - a₂ := by rw [sq, ← hu_r]
  have hv₀ : v₀ ^ 2 = a₁ - a₃ := by rw [sq, ← hv₀_r]
  have hu_ne : u ≠ 0 := by
    intro h0; apply h₁₂; apply sub_eq_zero.mp; rw [← hu, h0]; ring
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; apply h₃₁.symm; apply sub_eq_zero.mp; rw [← hv₀, h0]; ring
  have hex_v : ∃ v : F, v ^ 2 = a₁ - a₃ ∧ v ≠ 0 ∧ u + v ≠ 0 := by
    by_cases huv : u + v₀ ≠ 0
    · exact ⟨v₀, hv₀, hv₀_ne, huv⟩
    · push Not at huv
      refine ⟨-v₀, by rw [neg_sq, hv₀], neg_ne_zero.mpr hv₀_ne, ?_⟩
      have hv_eq : v₀ = -u := eq_neg_of_add_eq_zero_right huv
      rw [hv_eq, neg_neg, ← two_mul]
      exact mul_ne_zero h2F hu_ne
  obtain ⟨v, hv, hv_ne, huv_ne⟩ := hex_v
  have ha₂ : a₂ = a₁ - u ^ 2 := by linear_combination hu
  have ha₃ : a₃ = a₁ - v ^ 2 := by linear_combination hv
  let xH : F := a₁ + u * v
  let yH : F := u * v * (u + v)
  have hyH_ne : yH ≠ 0 := mul_ne_zero (mul_ne_zero hu_ne hv_ne) huv_ne
  have hnegY : ∀ x y : F, W.toAffine.negY x y = -y := by
    intro x y; unfold WeierstrassCurve.Affine.negY; simp [W, cubicCurveOver]
  have hyH_ne_negY : yH ≠ W.toAffine.negY xH yH := by
    rw [hnegY]
    intro heq
    have h20 : (2 : F) * yH = 0 := by linear_combination heq
    exact mul_ne_zero h2F hyH_ne h20
  have hH_ns : W.toAffine.Nonsingular xH yH := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, cubicCurveOver_equation_iff]
    refine ⟨?_, Or.inr hyH_ne_negY⟩
    dsimp [xH, yH]; rw [ha₂, ha₃]; ring
  have hT₁_ns : W.toAffine.Nonsingular a₁ 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, cubicCurveOver_equation_iff]
    refine ⟨by ring, Or.inl ?_⟩
    simp only [W, cubicCurveOver, mul_zero]
    have hpoly : 3 * a₁ ^ 2 + 2 * -(a₁ + a₂ + a₃) * a₁ + (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) =
        (a₁ - a₂) * (a₁ - a₃) := by ring
    rw [hpoly]
    exact (mul_ne_zero (sub_ne_zero.mpr h₁₂) (sub_ne_zero.mpr h₃₁.symm)).symm
  have hT₂_ns : W.toAffine.Nonsingular a₂ 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, cubicCurveOver_equation_iff]
    refine ⟨by ring, Or.inl ?_⟩
    simp only [W, cubicCurveOver, mul_zero]
    have hpoly : 3 * a₂ ^ 2 + 2 * -(a₁ + a₂ + a₃) * a₂ + (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) =
        (a₂ - a₁) * (a₂ - a₃) := by ring
    rw [hpoly]
    exact (mul_ne_zero (sub_ne_zero.mpr h₁₂.symm) (sub_ne_zero.mpr h₂₃)).symm
  let H_pt : W.toAffine.Point := Point.some xH yH hH_ns
  let T₁ : W.toAffine.Point := Point.some a₁ 0 hT₁_ns
  let T₂ : W.toAffine.Point := Point.some a₂ 0 hT₂_ns
  have h2H : (2 : ℕ) • H_pt = T₁ := by
    dsimp [H_pt, T₁]
    rw [two_nsmul, Point.add_of_Y_ne (hy := hyH_ne_negY)]
    have hL : W.toAffine.slope xH xH yH yH = u + v := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyH_ne_negY, hnegY]
      simp only [W, cubicCurveOver]
      dsimp [xH, yH]
      have hden : u * v * (u + v) - -(u * v * (u + v)) = 2 * (u * v * (u + v)) := by ring
      rw [hden]
      have hden_ne : (2 : F) * (u * v * (u + v)) ≠ 0 := mul_ne_zero h2F hyH_ne
      rw [div_eq_iff hden_ne]
      rw [ha₂, ha₃]
      ring
    have hx2 : W.toAffine.addX xH xH (W.toAffine.slope xH xH yH yH) = a₁ := by
      rw [hL]
      unfold WeierstrassCurve.Affine.addX
      simp only [W, cubicCurveOver]
      dsimp [xH]
      rw [ha₂, ha₃]
      ring
    have hy2 : W.toAffine.addY xH xH yH (W.toAffine.slope xH xH yH yH) = 0 := by
      unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negAddY
      rw [hx2, hL]
      simp only [W, cubicCurveOver]
      dsimp [xH, yH]
      ring
    exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hx2, hy2⟩
  have h2T₁ : (2 : ℕ) • T₁ = 0 := by
    dsimp [T₁]
    rw [two_nsmul, Point.add_self_of_Y_eq (by rw [hnegY, neg_zero])]
  have h2T₂ : (2 : ℕ) • T₂ = 0 := by
    dsimp [T₂]
    rw [two_nsmul, Point.add_self_of_Y_eq (by rw [hnegY, neg_zero])]
  have h4H : (4 : ℕ) • H_pt = 0 := by
    have : (4 : ℕ) = 2 * 2 := rfl
    rw [this, mul_nsmul', h2H, h2T₁]
  have hmod4 : ∀ n : ℕ, (n % 4) • H_pt = n • H_pt := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n 4]
    rw [add_nsmul, mul_comm, mul_nsmul', h4H, nsmul_zero, zero_add]
  have hmod2 : ∀ n : ℕ, (n % 2) • T₂ = n • T₂ := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n 2]
    rw [add_nsmul, mul_comm, mul_nsmul', h2T₂, nsmul_zero, zero_add]
  let ψ : ZMod 4 × ZMod 2 →+ W.toAffine.Point :=
    { toFun := fun c ↦ c.1.val • H_pt + c.2.val • T₂
      map_zero' := by simp
      map_add' := fun c₁ c₂ ↦ by
        dsimp
        rw [ZMod.val_add, ZMod.val_add, hmod4, hmod2, add_nsmul, add_nsmul]
        abel }
  have hT₁_ne0 : T₁ ≠ 0 := by dsimp [T₁]; intro h; cases h
  have hT₂_ne0 : T₂ ≠ 0 := by dsimp [T₂]; intro h; cases h
  have hnegT₂ : -T₂ = T₂ := by
    apply add_left_cancel (a := T₂)
    rw [add_neg_cancel, ← two_nsmul, h2T₂]
  have hT₁_ne_T₂ : T₁ ≠ T₂ := by
    intro heq
    dsimp [T₁, T₂] at heq
    injection heq with hx_eq _
    exact h₁₂ hx_eq
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨i, j⟩ h0
    dsimp [ψ] at h0
    have h20 : (2 : ℕ) • (i.val • H_pt + j.val • T₂) = 0 := by rw [h0, nsmul_zero]
    rw [nsmul_add, ← mul_nsmul', mul_comm 2 i.val, mul_nsmul', h2H,
      ← mul_nsmul', mul_comm 2 j.val, mul_nsmul', h2T₂, nsmul_zero, add_zero] at h20
    fin_cases i <;> fin_cases j
    · rfl
    · change (0 : ℕ) • H_pt + (1 : ℕ) • T₂ = 0 at h0
      rw [zero_nsmul, zero_add, one_nsmul] at h0
      exact (hT₂_ne0 h0).elim
    · change (1 : ℕ) • T₁ = 0 at h20
      rw [one_nsmul] at h20
      exact (hT₁_ne0 h20).elim
    · change (1 : ℕ) • T₁ = 0 at h20
      rw [one_nsmul] at h20
      exact (hT₁_ne0 h20).elim
    · change (2 : ℕ) • H_pt + (0 : ℕ) • T₂ = 0 at h0
      rw [h2H, zero_nsmul, add_zero] at h0
      exact (hT₁_ne0 h0).elim
    · change (2 : ℕ) • H_pt + (1 : ℕ) • T₂ = 0 at h0
      rw [h2H, one_nsmul] at h0
      have h1 : T₁ = -T₂ := eq_neg_of_add_eq_zero_left h0
      rw [hnegT₂] at h1
      exact (hT₁_ne_T₂ h1).elim
    · change (3 : ℕ) • T₁ = 0 at h20
      have h31 : (3 : ℕ) • T₁ = T₁ := by
        have : (3 : ℕ) = 2 + 1 := rfl
        rw [this, add_nsmul, h2T₁, zero_add, one_nsmul]
      rw [h31] at h20
      exact (hT₁_ne0 h20).elim
    · change (3 : ℕ) • T₁ = 0 at h20
      have h31 : (3 : ℕ) • T₁ = T₁ := by
        have : (3 : ℕ) = 2 + 1 := rfl
        rw [this, add_nsmul, h2T₁, zero_add, one_nsmul]
      rw [h31] at h20
      exact (hT₁_ne0 h20).elim
  let e_range : (ZMod 4 × ZMod 2) ≃ ψ.range :=
    Equiv.ofBijective (fun c ↦ ⟨ψ c, ⟨c, rfl⟩⟩)
      ⟨fun c₁ c₂ h ↦ hψ_inj (congrArg Subtype.val h), fun ⟨_, c, rfl⟩ ↦ ⟨c, rfl⟩⟩
  have hcard_range : Nat.card ψ.range = 8 := by
    rw [← Nat.card_congr e_range, Nat.card_eq_fintype_card]
    decide
  have hlag := AddSubgroup.index_mul_card ψ.range
  rw [hcard_range] at hlag
  exact ⟨ψ.range.index, by linarith⟩

end SplitConductorHalvingObstruction

section X024TwistGlobalMinimality

/-- Explicit `ℤ`-integral model witness for `x024AlgTwist q`. -/
theorem x024Twist_isIntegral (q : ℕ) : WeierstrassCurve.IsIntegral ℤ (x024AlgTwist q) := by
  refine ⟨⟨0, -(q : ℤ), 0, -4 * (q : ℤ) ^ 2, 4 * (q : ℤ) ^ 3⟩, ?_⟩
  ext <;> (simp [x024AlgTwist, x024Twist, cubicTwoTorsionCurve, WeierstrassCurve.baseChange,
    WeierstrassCurve.map]; try ring)

/-- **Global Minimality of `x024AlgTwist q`**:
For every prime `q` with `q ≠ 2` and `q ≠ 3` (`Δ = 2^8 · 3^2 · q^6`), `x024AlgTwist q` is already a
global minimal Weierstrass model over `ℤ` (`IsGlobalMinimalModel (x024AlgTwist q)`). -/
theorem x024Twist_isGlobalMinimalModel (q : ℕ) [hq : Fact q.Prime]
    (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    IsGlobalMinimalModel (x024AlgTwist q) := by
  have _ : NeZero q := ⟨hq.1.ne_zero⟩
  refine isGlobalMinimalModel_of_forall_padicValNat_Δ_lt_twelve (x024AlgTwist q)
    (x024Twist_isIntegral q) (Δ₀ := 2304 * (q : ℤ) ^ 6)
    (by rw [x024AlgTwist_Δ]; push_cast; rfl) ?_
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hnatAbs : ((2304 * (q : ℤ) ^ 6 : ℤ)).natAbs = 2304 * q ^ 6 := by
    have hnonneg : (0 : ℤ) ≤ 2304 * (q : ℤ) ^ 6 := by positivity
    have hcast : (((2304 * (q : ℤ) ^ 6 : ℤ).natAbs : ℕ) : ℤ) = ((2304 * q ^ 6 : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg hnonneg]
      push_cast
      ring
    exact Nat.cast_injective hcast
  rw [hnatAbs, padicValNat.mul (by norm_num) (pow_ne_zero 6 hq.1.ne_zero), padicValNat.pow]
  by_cases hpq : p = q
  · subst hpq
    have hnd2304 : ¬ (p ∣ 2304) := by
      intro hd
      have hfactor : 2304 = 2 ^ 8 * 3 ^ 2 := by norm_num
      rw [hfactor] at hd
      rcases hp.dvd_mul.mp hd with hd2 | hd3
      · exact hq2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p
          (hp.dvd_of_dvd_pow hd2)).resolve_left hp.ne_one)
      · exact hq3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p
          (hp.dvd_of_dvd_pow hd3)).resolve_left hp.ne_one)
    rw [padicValNat.eq_zero_of_not_dvd hnd2304, padicValNat.self hp.one_lt]
    omega
  · have hndq : ¬ (p ∣ q) := fun hd ↦
      hpq ((hq.1.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
    rw [padicValNat.eq_zero_of_not_dvd hndq, mul_zero, add_zero]
    by_contra hge
    have hdvd : p ^ 12 ∣ 2304 :=
      (padicValNat_dvd_iff_le (by norm_num)).mpr (Nat.le_of_not_lt hge)
    have hle : p ^ 12 ≤ 2304 := Nat.le_of_dvd (by norm_num) hdvd
    have h2 : 2 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp.two_le 12
    omega

end X024TwistGlobalMinimality


/-! ## Section 1: DVR Isomorphism Transport, Minimal `localPolynomial` Unfolding, and `ℤ_[p]` ↔ `adicCompletion` Bridge -/

section DvrEquivAndPadicEulerFactorBridge

/-- Over any field `F`, a quadratic polynomial `C a * X ^ 2 + C b * X - C d` with `a ≠ 0` splits in
`F[X]` if and only if there exists `x : F` such that `a * x ^ 2 + b * x - d = 0`. -/
theorem quadratic_splits_iff_exists_root {F : Type*} [Field F] {a b d : F} (ha : a ≠ 0) :
    Splits (C a * X ^ 2 + C b * X - C d) ↔ ∃ x : F, a * x ^ 2 + b * x - d = 0 := by
  let P : F[X] := C a * X ^ 2 + C b * X - C d
  have hdeg : P.degree = 2 := by
    dsimp [P]
    rw [sub_eq_add_neg, add_assoc]
    have hd1 : (C a * X ^ 2 : F[X]).degree = 2 :=
      Polynomial.degree_C_mul_X_pow 2 ha
    have hd2 : (C b * X + -C d : F[X]).degree < (C a * X ^ 2 : F[X]).degree := by
      rw [hd1]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.degree_C_mul_X_le b).trans_lt (by decide)
      · rw [Polynomial.degree_neg]
        exact Polynomial.degree_C_le.trans_lt (by decide)
    rw [Polynomial.degree_add_eq_left_of_degree_lt hd2, hd1]
  constructor
  · intro hsp
    have hne : P.degree ≠ 0 := by rw [hdeg]; decide
    obtain ⟨x, hx⟩ := hsp.exists_eval_eq_zero hne
    refine ⟨x, ?_⟩
    simpa [P] using hx
  · rintro ⟨x₀, hx₀⟩
    have hfac : P = C a * ((X - C x₀) * (X - C (-(x₀ + a⁻¹ * b)))) := by
      have hd_eq : C d = C (a * x₀ ^ 2 + b * x₀) := by
        congr 1; linear_combination -hx₀
      have ha_inv : C a * C a⁻¹ = (1 : F[X]) := by
        rw [← map_mul, mul_inv_cancel₀ ha, map_one]
      dsimp [P]
      rw [hd_eq]
      simp only [map_add, map_mul, map_pow, map_neg]
      calc C a * X ^ 2 + C b * X - (C a * C x₀ ^ 2 + C b * C x₀)
          = C a * (X ^ 2 - C x₀ ^ 2) + (C a * C a⁻¹) * C b * (X - C x₀) := by
              rw [ha_inv, one_mul]; ring
        _ = C a * ((X - C x₀) * (X - -(C x₀ + C a⁻¹ * C b))) := by ring
    change P.Splits
    rw [hfac]
    exact Splits.mul (Splits.C a) (Splits.mul (Splits.X_sub_C x₀) (Splits.X_sub_C _))

section MinimalLocalPolynomial

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- If `W₁, W₂ : WeierstrassCurve K` are both `R`-minimal and `W₂ = C • W₁` with `W₁.Δ ≠ 0`, then
`C` lifts to an `R`-integral variable change `CR : VariableChange R` (`CR.baseChange K = C`). -/
theorem dvr_exists_integral_variableChange_of_isMinimal
    {W₁ W₂ : WeierstrassCurve K} [hmin₁ : WeierstrassCurve.IsMinimal R W₁]
    [hmin₂ : WeierstrassCurve.IsMinimal R W₂] (hΔ : W₁.Δ ≠ 0)
    {C : VariableChange K} (hC : C • W₁ = W₂) :
    ∃ CR : VariableChange R, CR.baseChange K = C := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hle₁ : WeierstrassCurve.valuation_Δ_aux R W₂ ≤ WeierstrassCurve.valuation_Δ_aux R W₁ := by
    have hmax₁ := hmin₁.val_Δ_maximal
    have hIntC : WeierstrassCurve.IsIntegral R (C • W₁) := hC ▸ inferInstance
    by_contra hnot
    push Not at hnot
    have h1 := hmax₁.2 hIntC (by
      dsimp only
      simpa only [one_smul, hC] using hnot.le)
    dsimp only at h1
    rw [one_smul, hC] at h1
    exact hnot.not_ge h1
  have hle₂ : WeierstrassCurve.valuation_Δ_aux R W₁ ≤ WeierstrassCurve.valuation_Δ_aux R W₂ := by
    have hmax₂ := hmin₂.val_Δ_maximal
    have hCinv : C⁻¹ • W₂ = W₁ := by rw [← hC, inv_smul_smul]
    have hIntC : WeierstrassCurve.IsIntegral R (C⁻¹ • W₂) := hCinv ▸ inferInstance
    by_contra hnot
    push Not at hnot
    have h2 := hmax₂.2 hIntC (by
      dsimp only
      simpa only [one_smul, hCinv] using hnot.le)
    dsimp only at h2
    rw [one_smul, hCinv] at h2
    exact hnot.not_ge h2
  have hv_aux := le_antisymm hle₁ hle₂
  have hv_eq : v W₂.Δ = v W₁.Δ := by
    have hval := congrArg Subtype.val hv_aux
    rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W₂,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W₁] at hval
  rw [← hC, WeierstrassCurve.variableChange_Δ, Units.val_inv_eq_inv_val,
    Valuation.map_mul, map_pow, map_inv₀] at hv_eq
  have hvΔ_ne : v W₁.Δ ≠ 0 := (Valuation.ne_zero_iff v).mpr hΔ
  have hu12 : (v (C.u : K))⁻¹ ^ 12 = 1 := by
    have hmul : (v (C.u : K))⁻¹ ^ 12 * v W₁.Δ = 1 * v W₁.Δ := by rw [one_mul, hv_eq]
    exact mul_right_cancel₀ hvΔ_ne hmul
  have hu_pos : 0 < v (C.u : K) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr C.u.ne_zero)
  have hu_eq1 : v (C.u : K) = 1 := by
    have hpow12 : v (C.u : K) ^ 12 = 1 := by
      rw [inv_pow] at hu12
      exact inv_eq_one.mp hu12
    rcases lt_trichotomy (v (C.u : K)) 1 with hlt | heq | hgt
    · have hlt12 : v (C.u : K) ^ 12 < 1 := pow_lt_one₀ hu_pos.le hlt (by decide)
      exact absurd hpow12 hlt12.ne
    · exact heq
    · have hgt12 : 1 < v (C.u : K) ^ 12 := one_lt_pow₀ hgt (by decide)
      exact absurd hpow12 hgt12.ne'
  have hmem : (C.u : K) ∈ MonoidHom.mker v := hu_eq1
  rw [IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid] at hmem
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := hmem
  have hu₀_unit : IsUnit u₀ := hu₀_mem
  exact WeierstrassCurve.variableChange_integral_of_u_integral hC
    (u := hu₀_unit.unit) (by rw [IsUnit.unit_spec]; exact hu₀_eq)

/-- An `R`-integral variable change `CR : VariableChange R` commutes with `integralModel R` and
`reduction R`, preserving residue point counts and all reduction-type classes. -/
theorem dvr_reduction_and_classes_of_integral_variableChange
    {W₁ W₂ : WeierstrassCurve K} [WeierstrassCurve.IsMinimal R W₁]
    [WeierstrassCurve.IsMinimal R W₂] (CR : VariableChange R)
    (hCR : CR.baseChange K • W₁ = W₂) :
    Nat.card (W₂.reduction R).toAffine.Point = Nat.card (W₁.reduction R).toAffine.Point ∧
    (W₂.HasGoodReduction R ↔ W₁.HasGoodReduction R) ∧
    (W₂.HasMultiplicativeReduction R ↔ W₁.HasMultiplicativeReduction R) ∧
    (W₂.HasSplitMultiplicativeReduction R ↔ W₁.HasSplitMultiplicativeReduction R) := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hu_unit : v ((CR.baseChange K).u : K) = 1 := by
    have hmap : ((CR.baseChange K).u : K) = algebraMap R K (CR.u : R) := rfl
    rw [hmap]
    have hmem : algebraMap R K (CR.u : R) ∈ (IsUnit.submonoid R).map (algebraMap R K) :=
      ⟨(CR.u : R), CR.u.isUnit, rfl⟩
    rw [← IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid] at hmem
    exact hmem
  have hvΔ : v W₂.Δ = v W₁.Δ := by
    rw [← hCR, WeierstrassCurve.variableChange_Δ, Units.val_inv_eq_inv_val,
      Valuation.map_mul, map_pow, map_inv₀, hu_unit, inv_one, one_pow, one_mul]
  have hvc₄ : v W₂.c₄ = v W₁.c₄ := by
    rw [← hCR, WeierstrassCurve.variableChange_c₄, Units.val_inv_eq_inv_val,
      Valuation.map_mul, map_pow, map_inv₀, hu_unit, inv_one, one_pow, one_mul]
  have hIM : W₂.integralModel R = CR • (W₁.integralModel R) := by
    have hinj := IsFractionRing.injective R K
    have hbc : ((CR • W₁.integralModel R).baseChange K) = W₂ := by
      rw [← hCR]
      have hW₁_eq : (W₁.integralModel R).baseChange K = W₁ := by
        ext <;> simp [WeierstrassCurve.baseChange,
          WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq,
          WeierstrassCurve.integralModel_a₃_eq, WeierstrassCurve.integralModel_a₄_eq,
          WeierstrassCurve.integralModel_a₆_eq]
      conv_rhs => rw [← hW₁_eq]
      ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_def,
        VariableChange.baseChange, map_ofNat]
    ext <;> apply hinj
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.integralModel_a₁_eq] using
        (congrArg WeierstrassCurve.a₁ hbc).symm
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.integralModel_a₂_eq] using
        (congrArg WeierstrassCurve.a₂ hbc).symm
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.integralModel_a₃_eq] using
        (congrArg WeierstrassCurve.a₃ hbc).symm
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.integralModel_a₄_eq] using
        (congrArg WeierstrassCurve.a₄ hbc).symm
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.integralModel_a₆_eq] using
        (congrArg WeierstrassCurve.a₆ hbc).symm
  have hred : W₂.reduction R = (CR.map (IsLocalRing.residue R)) • (W₁.reduction R) := by
    unfold WeierstrassCurve.reduction
    rw [hIM]
    ext <;> simp [WeierstrassCurve.variableChange_def, VariableChange.map, map_ofNat]
  have hcard : Nat.card (W₂.reduction R).toAffine.Point =
      Nat.card (W₁.reduction R).toAffine.Point := by
    rw [hred]
    exact Nat.card_congr
      (variableChangePointEquiv (CR.map (IsLocalRing.residue R)) (W₁.reduction R)).toEquiv
  have hgood : W₂.HasGoodReduction R ↔ W₁.HasGoodReduction R := by
    rw [WeierstrassCurve.hasGoodReduction_iff, WeierstrassCurve.hasGoodReduction_iff, hvΔ]
    exact ⟨fun h ↦ ⟨‹_›, h.2⟩, fun h ↦ ⟨‹_›, h.2⟩⟩
  have hmult : W₂.HasMultiplicativeReduction R ↔ W₁.HasMultiplicativeReduction R := by
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff,
      WeierstrassCurve.hasMultiplicativeReduction_iff, hvΔ, hvc₄]
    exact ⟨fun h ↦ ⟨‹_›, h.2.1, h.2.2⟩, fun h ↦ ⟨‹_›, h.2.1, h.2.2⟩⟩
  refine ⟨hcard, hgood, hmult, ?_⟩
  rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff,
    WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
  let I₁ := W₁.integralModel R
  let I₂ := W₂.integralModel R
  let res := IsLocalRing.residue R
  have hc₄_ne : ∀ {I : WeierstrassCurve R},
      v (algebraMap R K I.c₄) = 1 → res I.c₄ ≠ 0 := by
    intro I hv1 h0
    rw [IsLocalRing.residue_eq_zero_iff] at h0
    have hlt : v (algebraMap R K I.c₄) < 1 :=
      (valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) I.c₄).mpr h0
    exact hlt.ne hv1
  let u_bar : IsLocalRing.ResidueField R := res (CR.u : R)
  let s_bar : IsLocalRing.ResidueField R := res CR.s
  have hu_inv_mul : u_bar * res (↑(CR.u⁻¹) : R) = 1 := by
    change res (CR.u : R) * res (↑(CR.u⁻¹) : R) = 1
    rw [← map_mul, Units.mul_inv, map_one]
  have hu_bar_ne : u_bar ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hu_inv_mul
    exact zero_ne_one hu_inv_mul
  have hu_inv_eq : res (↑(CR.u⁻¹) : R) = u_bar⁻¹ :=
    eq_inv_of_mul_eq_one_right hu_inv_mul
  have hc₄_def : res I₁.c₄ = res I₁.b₂ ^ 2 - 24 * res I₁.b₄ := by
    simp [WeierstrassCurve.c₄, map_ofNat]
  have hquad_rel : ∀ x : IsLocalRing.ResidueField R,
      u_bar ^ 6 *
        (res I₂.c₄ * x ^ 2 + res (I₂.a₁ * I₂.c₄) * x -
          res (54 * I₂.b₆ - 3 * I₂.b₂ * I₂.b₄ + I₂.a₂ * I₂.c₄)) =
      res I₁.c₄ * (u_bar * x + s_bar) ^ 2 +
        res (I₁.a₁ * I₁.c₄) * (u_bar * x + s_bar) -
        res (54 * I₁.b₆ - 3 * I₁.b₂ * I₁.b₄ + I₁.a₂ * I₁.c₄) := by
    intro x
    have hI₂_eq : I₂ = CR • I₁ := hIM
    dsimp [I₂] at hI₂_eq ⊢
    rw [hI₂_eq]
    simp only [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_b₂,
      WeierstrassCurve.variableChange_b₄, WeierstrassCurve.variableChange_b₆,
      map_mul, map_add, map_sub, map_pow, map_ofNat, hu_inv_eq, hc₄_def]
    dsimp [s_bar]
    field_simp [hu_bar_ne]
    ring
  have hmap_poly : ∀ (I : WeierstrassCurve R),
      Polynomial.map (algebraMap R (IsLocalRing.ResidueField R))
        (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
          C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) =
      C (res I.c₄) * X ^ 2 + C (res (I.a₁ * I.c₄)) * X -
        C (res (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) := by
    intro I
    change Polynomial.map res _ = _
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
  constructor
  · rintro ⟨hm₂, hsp₂⟩
    have hm₁ := hmult.mp hm₂
    refine ⟨hm₁, ?_⟩
    have hc₁ : res I₁.c₄ ≠ 0 :=
      hc₄_ne (by simpa [I₁, WeierstrassCurve.integralModel_c₄_eq] using hm₁.multiplicativeReduction)
    have hc₂ : res I₂.c₄ ≠ 0 :=
      hc₄_ne (by simpa [I₂, WeierstrassCurve.integralModel_c₄_eq] using hm₂.multiplicativeReduction)
    rw [hmap_poly I₂, quadratic_splits_iff_exists_root hc₂] at hsp₂
    rw [hmap_poly I₁, quadratic_splits_iff_exists_root hc₁]
    obtain ⟨x₂, hx₂⟩ := hsp₂
    refine ⟨u_bar * x₂ + s_bar, ?_⟩
    rw [← hquad_rel x₂, hx₂, mul_zero]
  · rintro ⟨hm₁, hsp₁⟩
    have hm₂ := hmult.mpr hm₁
    refine ⟨hm₂, ?_⟩
    have hc₁ : res I₁.c₄ ≠ 0 :=
      hc₄_ne (by simpa [I₁, WeierstrassCurve.integralModel_c₄_eq] using hm₁.multiplicativeReduction)
    have hc₂ : res I₂.c₄ ≠ 0 :=
      hc₄_ne (by simpa [I₂, WeierstrassCurve.integralModel_c₄_eq] using hm₂.multiplicativeReduction)
    rw [hmap_poly I₁, quadratic_splits_iff_exists_root hc₁] at hsp₁
    rw [hmap_poly I₂, quadratic_splits_iff_exists_root hc₂]
    obtain ⟨x₁, hx₁⟩ := hsp₁
    let x₂ : IsLocalRing.ResidueField R := u_bar⁻¹ * (x₁ - s_bar)
    refine ⟨x₂, ?_⟩
    have hx_sub : u_bar * x₂ + s_bar = x₁ := by
      dsimp [x₂]
      rw [← mul_assoc, mul_inv_cancel₀ hu_bar_ne, one_mul, sub_add_cancel]
    have hmul0 : u_bar ^ 6 *
        (res I₂.c₄ * x₂ ^ 2 + res (I₂.a₁ * I₂.c₄) * x₂ -
          res (54 * I₂.b₆ - 3 * I₂.b₂ * I₂.b₄ + I₂.a₂ * I₂.c₄)) = 0 := by
      rw [hquad_rel x₂, hx_sub, hx₁]
    exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 6 hu_bar_ne)

private theorem localPolyBranch_congr {g₁ g₂ s₁ s₂ m₁ m₂ : Prop} {q a₁ a₂ : ℤ}
    (ha : a₁ = a₂) (hg : g₁ ↔ g₂) (hs : s₁ ↔ s₂) (hm : m₁ ↔ m₂) :
    (if g₁ then (1 - C a₁ * X + C q * X ^ 2 : ℤ[X])
     else if s₁ then 1 - X
     else if m₁ then 1 + X
     else 1) =
    (if g₂ then 1 - C a₂ * X + C q * X ^ 2
     else if s₂ then 1 - X
     else if m₂ then 1 + X
     else 1) := by
  by_cases h₂ : g₂
  · rw [ite_eq_left (hg.mpr h₂), ite_eq_left h₂, ha]
  · rw [ite_eq_right (fun h₁ ↦ h₂ (hg.mp h₁)), ite_eq_right h₂]
    by_cases hs₂ : s₂
    · rw [ite_eq_left (hs.mpr hs₂), ite_eq_left hs₂]
    · rw [ite_eq_right (fun hs₁ ↦ hs₂ (hs.mp hs₁)), ite_eq_right hs₂]
      by_cases hm₂ : m₂
      · rw [ite_eq_left (hm.mpr hm₂), ite_eq_left hm₂]
      · rw [ite_eq_right (fun hm₁ ↦ hm₂ (hm.mp hm₁)), ite_eq_right hm₂]

/-- **Direct Unfolding of `WeierstrassCurve.localPolynomial` on Any `R`-Minimal Curve**:
Eliminates the nonconstructive `W.minimal R` choice whenever `[WeierstrassCurve.IsMinimal R W]`
and `W.Δ ≠ 0`. -/
theorem dvr_localPolynomial_eq_of_isMinimal (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W] (hΔ : W.Δ ≠ 0) :
    W.localPolynomial R =
      let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
      let a : ℤ := q + 1 - Nat.card (W.reduction R).toAffine.Point
      if W.HasGoodReduction R then 1 - C a * X + C q * X ^ 2
      else if W.HasSplitMultiplicativeReduction R then 1 - X
      else if W.HasMultiplicativeReduction R then 1 + X
      else 1 := by
  let C₀ := (W.exists_isMinimal R).choose
  have hmin_def : C₀ • W = W.minimal R := rfl
  obtain ⟨CR, hCR⟩ := dvr_exists_integral_variableChange_of_isMinimal R hΔ hmin_def
  have hCR_smul : CR.baseChange K • W = W.minimal R := by rw [hCR]; exact hmin_def
  obtain ⟨hcard, hgood, hmult, hsplit⟩ :=
    dvr_reduction_and_classes_of_integral_variableChange R CR hCR_smul
  unfold WeierstrassCurve.localPolynomial
  exact localPolyBranch_congr (by rw [hcard]) hgood hsplit hmult

/-- Invariance of `WeierstrassCurve.localPolynomial R` under any `C : VariableChange K` when
`W.Δ ≠ 0`. -/
theorem dvr_localPolynomial_variableChange (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (C : VariableChange K) :
    (C • W).localPolynomial R = W.localPolynomial R := by
  let W₁ := W.minimal R
  let W₂ := (C • W).minimal R
  have hW₁_eq : W₁ = (W.exists_isMinimal R).choose • W := rfl
  have hW₂_eq : W₂ = ((C • W).exists_isMinimal R).choose • (C • W) := rfl
  have hΔ₁ : W₁.Δ ≠ 0 := by
    rw [hW₁_eq, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ
  have hrel : (((C • W).exists_isMinimal R).choose * C * (W.exists_isMinimal R).choose⁻¹) • W₁ = W₂ := by
    rw [hW₂_eq, hW₁_eq, smul_smul, smul_smul]
    simp [mul_assoc]
  obtain ⟨CR, hCR⟩ := dvr_exists_integral_variableChange_of_isMinimal R hΔ₁ hrel
  have hCR_smul : CR.baseChange K • W₁ = W₂ := by rw [hCR]; exact hrel
  obtain ⟨hcard, hgood, hmult, hsplit⟩ :=
    dvr_reduction_and_classes_of_integral_variableChange R CR hCR_smul
  unfold WeierstrassCurve.localPolynomial
  exact localPolyBranch_congr (by change _ - (Nat.card (W₂.reduction R).toAffine.Point : ℤ) =
    _ - (Nat.card (W₁.reduction R).toAffine.Point : ℤ); rw [hcard]) hgood hsplit hmult

end MinimalLocalPolynomial

section DvrTransport

variable {R₁ R₂ K₁ K₂ : Type*}
  [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁]
  [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
  [Field K₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
  [Field K₂] [Algebra R₂ K₂] [IsFractionRing R₂ K₂]

/-- A ring isomorphism `eR : R₁ ≃+* R₂` between local rings preserves membership in the maximal ideal. -/
theorem dvrEquiv_mem_maximalIdeal_iff (eR : R₁ ≃+* R₂) (r : R₁) :
    eR r ∈ IsLocalRing.maximalIdeal R₂ ↔ r ∈ IsLocalRing.maximalIdeal R₁ := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_congr ⟨fun hu ↦ by simpa using hu.map eR.symm.toRingHom,
    fun hu ↦ hu.map eR.toRingHom⟩

/-- Canonical residue-field ring isomorphism `ResidueField R₁ ≃+* ResidueField R₂` induced by a
ring isomorphism `eR : R₁ ≃+* R₂`. -/
def dvrResidueRingEquiv (eR : R₁ ≃+* R₂) :
    IsLocalRing.ResidueField R₁ ≃+* IsLocalRing.ResidueField R₂ :=
  let φ : R₁ →+* IsLocalRing.ResidueField R₂ := (IsLocalRing.residue R₂).comp eR.toRingHom
  have hker : RingHom.ker φ = IsLocalRing.maximalIdeal R₁ := by
    ext r
    rw [RingHom.mem_ker]
    change IsLocalRing.residue R₂ (eR r) = 0 ↔ r ∈ IsLocalRing.maximalIdeal R₁
    rw [IsLocalRing.residue_eq_zero_iff, dvrEquiv_mem_maximalIdeal_iff]
  have hsurj : Function.Surjective φ :=
    (Ideal.Quotient.mk_surjective).comp eR.surjective
  (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

@[simp]
theorem dvrResidueRingEquiv_residue (eR : R₁ ≃+* R₂) (r : R₁) :
    dvrResidueRingEquiv eR (IsLocalRing.residue R₁ r) = IsLocalRing.residue R₂ (eR r) :=
  rfl

/-- Compatible DVR and fraction-field ring isomorphisms `(eR, eK)` preserve the discrete valuation
`(IsDiscreteValuationRing.maximalIdeal R).valuation K` identically. -/
theorem dvrValuation_map_eq (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r)) :
    ∀ x : K₁,
      ((IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂) (eK x) =
        ((IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁) x := by
  obtain ⟨ϖ₁, hϖ₁⟩ := exists_irreducible R₁
  have hϖ₂ : Irreducible (eR ϖ₁) :=
    (MulEquiv.irreducible_iff eR.toMulEquiv).mpr hϖ₁
  have hint : ∀ r : R₁,
      (IsDiscreteValuationRing.maximalIdeal R₂).intValuation (eR r) =
        (IsDiscreteValuationRing.maximalIdeal R₁).intValuation r := by
    intro r
    by_cases hr : r = 0
    · subst hr; simp
    · obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hr hϖ₁
      have hu₁ : (IsDiscreteValuationRing.maximalIdeal R₁).intValuation (u : R₁) = 1 :=
        intValuation_eq_one_iff.mpr (by
          change (u : R₁) ∉ IsLocalRing.maximalIdeal R₁
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
          exact u.isUnit)
      have hu₂ : (IsDiscreteValuationRing.maximalIdeal R₂).intValuation (eR (u : R₁)) = 1 :=
        intValuation_eq_one_iff.mpr (by
          change eR (u : R₁) ∉ IsLocalRing.maximalIdeal R₂
          rw [dvrEquiv_mem_maximalIdeal_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
          exact u.isUnit)
      have hp₁ : (IsDiscreteValuationRing.maximalIdeal R₁).intValuation ϖ₁ = WithZero.exp (-1 : ℤ) :=
        (IsDiscreteValuationRing.maximalIdeal R₁).intValuation_singleton hϖ₁.ne_zero
          hϖ₁.maximalIdeal_eq
      have hp₂ : (IsDiscreteValuationRing.maximalIdeal R₂).intValuation (eR ϖ₁) = WithZero.exp (-1 : ℤ) :=
        (IsDiscreteValuationRing.maximalIdeal R₂).intValuation_singleton hϖ₂.ne_zero
          hϖ₂.maximalIdeal_eq
      rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_mul, map_pow, map_pow,
        hu₁, hu₂, hp₁, hp₂]
  intro x
  obtain ⟨a, b, hb, hfrac⟩ := IsFractionRing.div_surjective R₁ x
  rw [← hfrac, map_div₀, ← hcomm a, ← hcomm b, Valuation.map_div, Valuation.map_div,
    valuation_of_algebraMap, valuation_of_algebraMap,
    valuation_of_algebraMap, valuation_of_algebraMap, hint a, hint b]

omit [IsDomain R₁] [IsDiscreteValuationRing R₁] [IsDomain R₂] [IsDiscreteValuationRing R₂]
  [IsFractionRing R₁ K₁] [IsFractionRing R₂ K₂] in
/-- Transport of `WeierstrassCurve.IsIntegral` across compatible DVR/field ring isomorphisms. -/
theorem dvrWeierstrass_isIntegral_map_iff (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) :
    WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) ↔ WeierstrassCurve.IsIntegral R₁ W := by
  constructor
  · rintro ⟨W₂, hW₂⟩
    refine ⟨W₂.map eR.symm.toRingHom, ?_⟩
    have hcomm' : ∀ r₂ : R₂, algebraMap R₁ K₁ (eR.symm r₂) = eK.symm (algebraMap R₂ K₂ r₂) := by
      intro r₂
      apply eK.injective
      rw [← hcomm, eR.apply_symm_apply, eK.apply_symm_apply]
    have h1 := congrArg (fun W' ↦ W'.map eK.symm.toRingHom) hW₂
    ext
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm'] using
        congrArg WeierstrassCurve.a₁ h1
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm'] using
        congrArg WeierstrassCurve.a₂ h1
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm'] using
        congrArg WeierstrassCurve.a₃ h1
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm'] using
        congrArg WeierstrassCurve.a₄ h1
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm'] using
        congrArg WeierstrassCurve.a₆ h1
  · rintro ⟨W₁, rfl⟩
    refine ⟨W₁.map eR.toRingHom, ?_⟩
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm]

/-- Transport of `WeierstrassCurve.valuation_Δ_aux` across compatible DVR/field ring isomorphisms. -/
theorem dvrWeierstrass_valuation_Δ_aux_map_eq (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) :
    WeierstrassCurve.valuation_Δ_aux R₂ (W.map eK.toRingHom) =
      WeierstrassCurve.valuation_Δ_aux R₁ W := by
  by_cases hInt : WeierstrassCurve.IsIntegral R₁ W
  · have hInt₂ : WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) :=
      (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mpr hInt
    apply Subtype.ext
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R₂ (W.map eK.toRingHom),
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R₁ W,
      WeierstrassCurve.map_Δ]
    exact dvrValuation_map_eq eR eK hcomm W.Δ
  · have hInt₂ : ¬ WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) :=
      fun h ↦ hInt ((dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mp h)
    unfold WeierstrassCurve.valuation_Δ_aux
    rw [dite_eq_right_of_eq_false (eq_false hInt), dite_eq_right_of_eq_false (eq_false hInt₂)]

/-- Transport of `VariableChange` smul under a ring homomorphism. -/
theorem weierstrass_map_variableChange_smul {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (C : VariableChange A) (W : WeierstrassCurve A) :
    (C.map f) • (W.map f) = (C • W).map f := by
  ext <;> simp [WeierstrassCurve.variableChange_def, VariableChange.map, map_ofNat]

/-- Transport of `WeierstrassCurve.IsMinimal` across compatible DVR/field ring isomorphisms. -/
theorem dvrWeierstrass_isMinimal_map_iff (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) :
    WeierstrassCurve.IsMinimal R₂ (W.map eK.toRingHom) ↔ WeierstrassCurve.IsMinimal R₁ W := by
  have hsmul : ∀ (C : VariableChange K₁),
      (C.map eK.toRingHom) • (W.map eK.toRingHom) = (C • W).map eK.toRingHom :=
    fun C ↦ weierstrass_map_variableChange_smul eK.toRingHom C W
  have hsmul_symm : ∀ (C₂ : VariableChange K₂),
      C₂ • (W.map eK.toRingHom) = ((C₂.map eK.symm.toRingHom) • W).map eK.toRingHom := by
    intro C₂
    have hC : (C₂.map eK.symm.toRingHom).map eK.toRingHom = C₂ := by
      ext <;> simp [VariableChange.map]
    rw [← hsmul, hC]
  rw [WeierstrassCurve.isMinimal_iff, WeierstrassCurve.isMinimal_iff]
  constructor
  · intro hmax₂
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [one_smul]
      have h1 := hmax₂.1
      dsimp only at h1
      rw [one_smul] at h1
      exact (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mp h1
    · intro C hIntC hle
      dsimp only at hIntC hle ⊢
      have hIntC₂ : WeierstrassCurve.IsIntegral R₂ ((C.map eK.toRingHom) • (W.map eK.toRingHom)) := by
        rw [hsmul]
        exact (dvrWeierstrass_isIntegral_map_iff eR eK hcomm (C • W)).mpr hIntC
      have hle₂ : WeierstrassCurve.valuation_Δ_aux R₂ ((1 : VariableChange K₂) • W.map eK.toRingHom) ≤
          WeierstrassCurve.valuation_Δ_aux R₂ ((C.map eK.toRingHom) • W.map eK.toRingHom) := by
        rw [one_smul, hsmul, dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm W,
          dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm (C • W)]
        simpa only [one_smul] using hle
      have hres := hmax₂.2 hIntC₂ hle₂
      dsimp only at hres
      rw [one_smul, hsmul, dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm W,
        dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm (C • W)] at hres
      simpa only [one_smul] using hres
  · intro hmax₁
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [one_smul]
      have h1 := hmax₁.1
      dsimp only at h1
      rw [one_smul] at h1
      exact (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mpr h1
    · intro C₂ hIntC₂ hle₂
      dsimp only at hIntC₂ hle₂ ⊢
      let C₁ := C₂.map eK.symm.toRingHom
      have hIntC₁ : WeierstrassCurve.IsIntegral R₁ (C₁ • W) := by
        rw [hsmul_symm C₂] at hIntC₂
        exact (dvrWeierstrass_isIntegral_map_iff eR eK hcomm (C₁ • W)).mp hIntC₂
      have hle₁ : WeierstrassCurve.valuation_Δ_aux R₁ ((1 : VariableChange K₁) • W) ≤
          WeierstrassCurve.valuation_Δ_aux R₁ (C₁ • W) := by
        rw [one_smul, hsmul_symm C₂, dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm W,
          dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm (C₁ • W)] at hle₂
        simpa only [one_smul] using hle₂
      have hres := hmax₁.2 hIntC₁ hle₁
      dsimp only at hres
      rw [one_smul, hsmul_symm C₂, dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm W,
        dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm (C₁ • W)]
      simpa only [one_smul] using hres

omit [IsDomain R₁] [IsDiscreteValuationRing R₁] [IsDomain R₂] [IsDiscreteValuationRing R₂]
  [IsFractionRing R₁ K₁] in
/-- Transport of `integralModel` across compatible DVR/field ring isomorphisms. -/
theorem dvrWeierstrass_integralModel_map (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) [WeierstrassCurve.IsIntegral R₁ W] :
    letI : WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) :=
      (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mpr ‹_›
    (W.map eK.toRingHom).integralModel R₂ = (W.integralModel R₁).map eR.toRingHom := by
  let _ : WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) :=
    (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mpr ‹_›
  have hinj := IsFractionRing.injective R₂ K₂
  ext <;> apply hinj <;>
  · simp [WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq,
      WeierstrassCurve.integralModel_a₃_eq, WeierstrassCurve.integralModel_a₄_eq,
      WeierstrassCurve.integralModel_a₆_eq, hcomm]

/-- Transport of `WeierstrassCurve.reduction` across compatible DVR/field ring isomorphisms. -/
theorem dvrWeierstrass_reduction_map (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) [WeierstrassCurve.IsMinimal R₁ W] :
    letI : WeierstrassCurve.IsMinimal R₂ (W.map eK.toRingHom) :=
      (dvrWeierstrass_isMinimal_map_iff eR eK hcomm W).mpr ‹_›
    (W.map eK.toRingHom).reduction R₂ =
      (W.reduction R₁).map (dvrResidueRingEquiv eR).toRingHom := by
  let _ : WeierstrassCurve.IsMinimal R₂ (W.map eK.toRingHom) :=
    (dvrWeierstrass_isMinimal_map_iff eR eK hcomm W).mpr ‹_›
  unfold WeierstrassCurve.reduction
  rw [dvrWeierstrass_integralModel_map eR eK hcomm W, WeierstrassCurve.map_map,
    WeierstrassCurve.map_map]
  rfl

/-- Explicit point bijection `W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point` induced by any
field isomorphism `e : F₁ ≃+* F₂`. -/
def weierstrassPointEquivOfRingEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (W : WeierstrassCurve F₁) :
    W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point where
  toFun
    | 0 => 0
    | Point.some x y h =>
        Point.some (e x) (e y) (by
          rw [WeierstrassCurve.Affine.nonsingular_iff] at h ⊢
          rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
          rcases h with ⟨heq, hdx⟩
          refine ⟨?_, ?_⟩
          · have hm := congrArg e heq
            simpa [WeierstrassCurve.map, map_ofNat] using hm
          · rcases hdx with hx | hy
            · left
              intro h0
              apply hx
              apply e.injective
              simpa [WeierstrassCurve.map, map_ofNat] using h0
            · right
              intro h0
              apply hy
              apply e.injective
              simpa [WeierstrassCurve.map, map_ofNat] using h0)
  invFun
    | 0 => 0
    | Point.some x y h =>
        Point.some (e.symm x) (e.symm y) (by
          rw [WeierstrassCurve.Affine.nonsingular_iff] at h ⊢
          rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
          rcases h with ⟨heq, hdx⟩
          refine ⟨?_, ?_⟩
          · have hm := congrArg e.symm heq
            simpa [WeierstrassCurve.map, map_ofNat] using hm
          · rcases hdx with hx | hy
            · left
              intro h0
              apply hx
              have hm := congrArg e h0
              simpa [WeierstrassCurve.map, map_ofNat] using hm
            · right
              intro h0
              apply hy
              have hm := congrArg e h0
              simpa [WeierstrassCurve.map, map_ofNat] using hm)
  left_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp
  right_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp

/-- Transport of `HasGoodReduction`, `HasMultiplicativeReduction`, and
`HasSplitMultiplicativeReduction` across compatible DVR/field ring isomorphisms. -/
theorem dvrWeierstrass_reductionTypes_map_iff (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) :
    (WeierstrassCurve.HasGoodReduction R₂ (W.map eK.toRingHom) ↔
      WeierstrassCurve.HasGoodReduction R₁ W) ∧
    (WeierstrassCurve.HasMultiplicativeReduction R₂ (W.map eK.toRingHom) ↔
      WeierstrassCurve.HasMultiplicativeReduction R₁ W) ∧
    (WeierstrassCurve.HasSplitMultiplicativeReduction R₂ (W.map eK.toRingHom) ↔
      WeierstrassCurve.HasSplitMultiplicativeReduction R₁ W) := by
  have hmin := dvrWeierstrass_isMinimal_map_iff eR eK hcomm W
  have hvΔ : ((IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂) (W.map eK.toRingHom).Δ =
      ((IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁) W.Δ := by
    rw [WeierstrassCurve.map_Δ]
    exact dvrValuation_map_eq eR eK hcomm W.Δ
  have hvc₄ : ((IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂) (W.map eK.toRingHom).c₄ =
      ((IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁) W.c₄ := by
    rw [WeierstrassCurve.map_c₄]
    exact dvrValuation_map_eq eR eK hcomm W.c₄
  have hgood :
      WeierstrassCurve.HasGoodReduction R₂ (W.map eK.toRingHom) ↔
        WeierstrassCurve.HasGoodReduction R₁ W := by
    rw [WeierstrassCurve.hasGoodReduction_iff, WeierstrassCurve.hasGoodReduction_iff, hmin, hvΔ]
  have hmult :
      WeierstrassCurve.HasMultiplicativeReduction R₂ (W.map eK.toRingHom) ↔
        WeierstrassCurve.HasMultiplicativeReduction R₁ W := by
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff,
      WeierstrassCurve.hasMultiplicativeReduction_iff, hmin, hvΔ, hvc₄]
  refine ⟨hgood, hmult, ?_⟩
  rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff,
    WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
  have hmap_poly₁ : ∀ (I : WeierstrassCurve R₁),
      Polynomial.map (algebraMap R₁ (IsLocalRing.ResidueField R₁))
        (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
          C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) =
      C (IsLocalRing.residue R₁ I.c₄) * X ^ 2 +
        C (IsLocalRing.residue R₁ (I.a₁ * I.c₄)) * X -
        C (IsLocalRing.residue R₁ (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) := by
    intro I
    change Polynomial.map (IsLocalRing.residue R₁) _ = _
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
  have hmap_poly₂ : ∀ (I : WeierstrassCurve R₂),
      Polynomial.map (algebraMap R₂ (IsLocalRing.ResidueField R₂))
        (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
          C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) =
      C (IsLocalRing.residue R₂ I.c₄) * X ^ 2 +
        C (IsLocalRing.residue R₂ (I.a₁ * I.c₄)) * X -
        C (IsLocalRing.residue R₂ (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) := by
    intro I
    change Polynomial.map (IsLocalRing.residue R₂) _ = _
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
  constructor
  · rintro ⟨hm₂, hsp₂⟩
    have hm₁ := hmult.mp hm₂
    let _ := hm₁.toIsMinimal
    let _ := hm₂.toIsMinimal
    refine ⟨hm₁, ?_⟩
    have hIM : (W.map eK.toRingHom).integralModel R₂ = (W.integralModel R₁).map eR.toRingHom :=
      dvrWeierstrass_integralModel_map eR eK hcomm W
    have hc₁ : IsLocalRing.residue R₁ (W.integralModel R₁).c₄ ≠ 0 := by
      intro h0
      rw [IsLocalRing.residue_eq_zero_iff] at h0
      have hlt : ((IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁)
          (algebraMap R₁ K₁ (W.integralModel R₁).c₄) < 1 :=
        (valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R₁) _).mpr h0
      rw [WeierstrassCurve.integralModel_c₄_eq] at hlt
      exact hlt.ne hm₁.multiplicativeReduction
    have hc₂ : IsLocalRing.residue R₂ ((W.map eK.toRingHom).integralModel R₂).c₄ ≠ 0 := by
      rw [hIM, WeierstrassCurve.map_c₄]
      change IsLocalRing.residue R₂ (eR (W.integralModel R₁).c₄) ≠ 0
      rw [← dvrResidueRingEquiv_residue]
      exact (map_ne_zero (dvrResidueRingEquiv eR)).mpr hc₁
    rw [hmap_poly₂ ((W.map eK.toRingHom).integralModel R₂),
      quadratic_splits_iff_exists_root hc₂] at hsp₂
    rw [hmap_poly₁ (W.integralModel R₁), quadratic_splits_iff_exists_root hc₁]
    obtain ⟨y, hy⟩ := hsp₂
    refine ⟨(dvrResidueRingEquiv eR).symm y, ?_⟩
    apply (dvrResidueRingEquiv eR).injective
    rw [map_zero, map_sub, map_add, map_mul, map_pow, map_mul,
      (dvrResidueRingEquiv eR).apply_symm_apply]
    rw [hIM] at hy
    simpa [WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, map_ofNat] using hy
  · rintro ⟨hm₁, hsp₁⟩
    have hm₂ := hmult.mpr hm₁
    let _ := hm₁.toIsMinimal
    let _ := hm₂.toIsMinimal
    refine ⟨hm₂, ?_⟩
    have hIM : (W.map eK.toRingHom).integralModel R₂ = (W.integralModel R₁).map eR.toRingHom :=
      dvrWeierstrass_integralModel_map eR eK hcomm W
    have hc₁ : IsLocalRing.residue R₁ (W.integralModel R₁).c₄ ≠ 0 := by
      intro h0
      rw [IsLocalRing.residue_eq_zero_iff] at h0
      have hlt : ((IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁)
          (algebraMap R₁ K₁ (W.integralModel R₁).c₄) < 1 :=
        (valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R₁) _).mpr h0
      rw [WeierstrassCurve.integralModel_c₄_eq] at hlt
      exact hlt.ne hm₁.multiplicativeReduction
    have hc₂ : IsLocalRing.residue R₂ ((W.map eK.toRingHom).integralModel R₂).c₄ ≠ 0 := by
      rw [hIM, WeierstrassCurve.map_c₄]
      change IsLocalRing.residue R₂ (eR (W.integralModel R₁).c₄) ≠ 0
      rw [← dvrResidueRingEquiv_residue]
      exact (map_ne_zero (dvrResidueRingEquiv eR)).mpr hc₁
    rw [hmap_poly₁ (W.integralModel R₁), quadratic_splits_iff_exists_root hc₁] at hsp₁
    rw [hmap_poly₂ ((W.map eK.toRingHom).integralModel R₂),
      quadratic_splits_iff_exists_root hc₂]
    obtain ⟨x, hx⟩ := hsp₁
    refine ⟨dvrResidueRingEquiv eR x, ?_⟩
    rw [hIM]
    have hm := congrArg (dvrResidueRingEquiv eR) hx
    simpa [WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, map_ofNat] using hm

/-- **Exact Transport of `localPolynomial`, `localPowerSeries`, and `localEulerFactor` Across
Compatible DVR Isomorphisms**:
For any `W : WeierstrassCurve K₁` with `W.Δ ≠ 0`, mapping `W` via `(eR, eK)` leaves
`localPolynomial`, `localPowerSeries`, and `localEulerFactor` identically unchanged. -/
theorem dvrWeierstrass_localEulerFactor_map_eq (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) (hΔ : W.Δ ≠ 0) :
    (W.map eK.toRingHom).localPolynomial R₂ = W.localPolynomial R₁ ∧
    (W.map eK.toRingHom).localPowerSeries R₂ = W.localPowerSeries R₁ ∧
    (W.map eK.toRingHom).localEulerFactor R₂ = W.localEulerFactor R₁ := by
  let C₁ := (W.exists_isMinimal R₁).choose
  let W₁ := W.minimal R₁
  have hW₁_eq : W₁ = C₁ • W := rfl
  have hΔ₁ : W₁.Δ ≠ 0 := by
    rw [hW₁_eq, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ
  have _ : WeierstrassCurve.IsMinimal R₂ (W₁.map eK.toRingHom) :=
    (dvrWeierstrass_isMinimal_map_iff eR eK hcomm W₁).mpr inferInstance
  have hΔ₂ : (W.map eK.toRingHom).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero eK).mpr hΔ
  have hΔ₁_map : (W₁.map eK.toRingHom).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero eK).mpr hΔ₁
  have hsmul_map : (C₁.map eK.toRingHom) • (W.map eK.toRingHom) = W₁.map eK.toRingHom := by
    rw [weierstrass_map_variableChange_smul, hW₁_eq]
  have hpoly : (W.map eK.toRingHom).localPolynomial R₂ = W.localPolynomial R₁ := by
    rw [← dvr_localPolynomial_variableChange R₂ (W.map eK.toRingHom) hΔ₂ (C₁.map eK.toRingHom),
      hsmul_map, ← dvr_localPolynomial_variableChange R₁ W hΔ C₁]
    change (W₁.map eK.toRingHom).localPolynomial R₂ = W₁.localPolynomial R₁
    rw [dvr_localPolynomial_eq_of_isMinimal R₂ (W₁.map eK.toRingHom) hΔ₁_map,
      dvr_localPolynomial_eq_of_isMinimal R₁ W₁ hΔ₁]
    have hq_card : Nat.card (IsLocalRing.ResidueField R₂) =
        Nat.card (IsLocalRing.ResidueField R₁) :=
      Nat.card_congr (dvrResidueRingEquiv eR).symm.toEquiv
    have hpt_card : Nat.card ((W₁.map eK.toRingHom).reduction R₂).toAffine.Point =
        Nat.card (W₁.reduction R₁).toAffine.Point := by
      rw [dvrWeierstrass_reduction_map eR eK hcomm W₁]
      exact Nat.card_congr
        (weierstrassPointEquivOfRingEquiv (dvrResidueRingEquiv eR) (W₁.reduction R₁)).symm
    obtain ⟨hgood, hmult, hsplit⟩ := dvrWeierstrass_reductionTypes_map_iff eR eK hcomm W₁
    dsimp only
    rw [hq_card]
    exact localPolyBranch_congr (by rw [hpt_card]) hgood hsplit hmult
  have hps : (W.map eK.toRingHom).localPowerSeries R₂ = W.localPowerSeries R₁ := by
    unfold WeierstrassCurve.localPowerSeries
    rw [hpoly]
  have hef : (W.map eK.toRingHom).localEulerFactor R₂ = W.localEulerFactor R₁ := by
    unfold WeierstrassCurve.localEulerFactor
    rw [hps, Nat.card_congr (dvrResidueRingEquiv eR).symm.toEquiv]
  exact ⟨hpoly, hps, hef⟩

end DvrTransport

section AdicPadicEquivalence

/-- Compatibility of `Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v` and
`Rat.HeightOneSpectrum.adicCompletion.padicEquiv v` on `v : HeightOneSpectrum (𝓞 ℚ)`. -/
theorem adicPadicEquiv_comm (v : HeightOneSpectrum (𝓞 ℚ)) :
    let p := Rat.HeightOneSpectrum.primesEquiv v
    let _ : Fact p.1.Prime := ⟨p.2⟩
    ∀ r : v.adicCompletionIntegers ℚ,
      algebraMap ℤ_[p.1] ℚ_[p.1]
        ((Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv r) =
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
        (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) r) := by
  intro p _ r
  exact Rat.HeightOneSpectrum.adicCompletionIntegers.coe_padicIntEquiv_apply v r

/-- Mapping `W.baseChange (v.adicCompletion ℚ)` by `adicCompletion.padicEquiv v` recovers
`W.baseChange ℚ_[primesEquiv v]` identically. -/
theorem baseChange_adicCompletion_map_padicEquiv (W : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    let p := Rat.HeightOneSpectrum.primesEquiv v
    let _ : Fact p.1.Prime := ⟨p.2⟩
    (W.baseChange (v.adicCompletion ℚ)).map
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv.toRingHom =
      W.baseChange ℚ_[p.1] := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let _ : Fact p.1.Prime := ⟨p.2⟩
  have hcomp : ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv.toRingHom).comp
      (algebraMap ℚ (v.adicCompletion ℚ)) = algebraMap ℚ ℚ_[p.1] := by
    ext q
    exact (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).commutes q
  unfold WeierstrassCurve.baseChange
  rw [WeierstrassCurve.map_map, hcomp]

/-- **Exact Equivalence of `IsGlobalMinimalModel W` (`ℤ_[p]`) and Dedekind-Spectrum
Adic-Completion Minimality (`v.adicCompletionIntegers ℚ`)**:
For every rational Weierstrass curve `W : WeierstrassCurve ℚ`, `IsGlobalMinimalModel W` holds if
and only if `W` is `ℤ`-integral and `(W.baseChange (v.adicCompletion ℚ))` is
`(v.adicCompletionIntegers ℚ)`-minimal at every height-one prime `v : HeightOneSpectrum (𝓞 ℚ)`. -/
theorem isGlobalMinimalModel_iff_forall_adicCompletion (W : WeierstrassCurve ℚ) :
    IsGlobalMinimalModel W ↔
      WeierstrassCurve.IsIntegral ℤ W ∧
      ∀ v : HeightOneSpectrum (𝓞 ℚ),
        WeierstrassCurve.IsMinimal (v.adicCompletionIntegers ℚ)
          (W.baseChange (v.adicCompletion ℚ)) := by
  unfold IsGlobalMinimalModel
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hpadic v
    let p := Rat.HeightOneSpectrum.primesEquiv v
    let _ : Fact p.1.Prime := ⟨p.2⟩
    have hmin_p : WeierstrassCurve.IsMinimal ℤ_[p.1] (W.baseChange ℚ_[p.1]) := hpadic p.1
    rw [← baseChange_adicCompletion_map_padicEquiv W v] at hmin_p
    exact (dvrWeierstrass_isMinimal_map_iff
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
      (adicPadicEquiv_comm v) (W.baseChange (v.adicCompletion ℚ))).mp hmin_p
  · intro hadic p hp
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.1⟩
    have hp_eq : Rat.HeightOneSpectrum.primesEquiv v = ⟨p, hp.1⟩ :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp.1⟩
    have hmin_v := hadic v
    have haux : ∀ (q_pr : Nat.Primes), Rat.HeightOneSpectrum.primesEquiv v = q_pr →
        letI : Fact q_pr.1.Prime := ⟨q_pr.2⟩
        WeierstrassCurve.IsMinimal ℤ_[q_pr.1] (W.baseChange ℚ_[q_pr.1]) := by
      intro q_pr hvq
      subst hvq
      let _ : Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
        ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
      rw [← baseChange_adicCompletion_map_padicEquiv W v]
      exact (dvrWeierstrass_isMinimal_map_iff
        (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
        (adicPadicEquiv_comm v) (W.baseChange (v.adicCompletion ℚ))).mpr hmin_v
    exact haux ⟨p, hp.1⟩ hp_eq

/-- **Exact Identity of Dedekind-Spectrum Adic-Completion and `p`-Adic Local Euler Factors**:
For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) and every
`v : HeightOneSpectrum (𝓞 ℚ)` with `p := Rat.HeightOneSpectrum.primesEquiv v`,
`(W.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) =
  (W.baseChange ℚ_[p.1]).localEulerFactor ℤ_[p.1]` (along with `localPolynomial` and
`localPowerSeries`). -/
theorem localEulerFactor_adicCompletion_eq_padic (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    let p := Rat.HeightOneSpectrum.primesEquiv v
    let _ : Fact p.1.Prime := ⟨p.2⟩
    (W.baseChange ℚ_[p.1]).localPolynomial ℤ_[p.1] =
      (W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) ∧
    (W.baseChange ℚ_[p.1]).localPowerSeries ℤ_[p.1] =
      (W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ) ∧
    (W.baseChange ℚ_[p.1]).localEulerFactor ℤ_[p.1] =
      (W.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let _ : Fact p.1.Prime := ⟨p.2⟩
  have hΔ_ne : (W.baseChange (v.adicCompletion ℚ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap ℚ (v.adicCompletion ℚ))).mpr W.Δ'.ne_zero
  have htr := dvrWeierstrass_localEulerFactor_map_eq
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
    (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
    (adicPadicEquiv_comm v) (W.baseChange (v.adicCompletion ℚ)) hΔ_ne
  rwa [baseChange_adicCompletion_map_padicEquiv W v] at htr

end AdicPadicEquivalence

end DvrEquivAndPadicEulerFactorBridge

/-! ## Section 2: Explicit Euler-Product & Prime-Power Recurrence Engine for Globally Minimal `ℤ`-Models -/

section GlobalMinimalEulerProductAndRecurrence

alias card_padicInt_residueField :=
  TruthMines.Core.NumberTheory.Arith.Local.natCard_residueField_padicInt

alias dvr_constantCoeff_localPolynomial :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.constantCoeff_localPolynomial

@[simp]
theorem ratLFunction_one (W : WeierstrassCurve ℚ) : W.LFunction 1 = 1 :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.numberField_LFunction_one W

theorem ratLFunction_mul_of_coprime (W : WeierstrassCurve ℚ) {m n : ℕ}
    (hcop : Nat.Coprime m n) :
    W.LFunction (m * n) = W.LFunction m * W.LFunction n :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.numberField_LFunction_mul_of_coprime W hcop

/-- For any integer `z : ℤ` and prime `p`, the `ℤ_[p]`-DVR valuation of `(z : ℚ_[p])` is `< 1` if
and only if `(p : ℤ) ∣ z`, and `= 1` if and only if `¬ ((p : ℤ) ∣ z)`. -/
theorem padic_dvrValuation_intCast_lt_and_eq_one_iff (p : ℕ) [Fact p.Prime] (z : ℤ) :
    (((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) (z : ℚ_[p]) < 1 ↔
      (p : ℤ) ∣ z) ∧
    (((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) (z : ℚ_[p]) = 1 ↔
      ¬ ((p : ℤ) ∣ z)) := by
  let v := (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
  have halg : (z : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] (z : ℤ_[p]) := rfl
  have hlt : v (z : ℚ_[p]) < 1 ↔ (p : ℤ) ∣ z := by
    rw [halg, valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (z : ℤ_[p])]
    change (z : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ (p : ℤ) ∣ z
    rw [← PadicInt.ker_toZMod (p := p), RingHom.mem_ker, map_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hle : v (z : ℚ_[p]) ≤ 1 := by
    rw [halg]
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (z : ℤ_[p])
  refine ⟨hlt, ?_⟩
  rw [← hlt]
  exact ⟨fun heq hlt' ↦ hlt'.ne heq, fun hnot ↦ le_antisymm hle (not_lt.mp hnot)⟩

/-- For any integer Weierstrass curve `W_int : WeierstrassCurve ℤ` whose base change to `ℚ_[p]` is
`ℤ_[p]`-minimal, its `ℤ_[p]`-integral model is `W_int.baseChange ℤ_[p]` and its residue reduction
maps under `PadicInt.residueField : ResidueField ℤ_[p] ≃+* ZMod p` to `W_int.baseChange (ZMod p)`. -/
theorem padic_integralModel_and_reduction_of_intCurve (W_int : WeierstrassCurve ℤ)
    (p : ℕ) [Fact p.Prime]
    [WeierstrassCurve.IsMinimal ℤ_[p] ((W_int.baseChange ℚ).baseChange ℚ_[p])] :
    let W_p := (W_int.baseChange ℚ).baseChange ℚ_[p]
    W_p.integralModel ℤ_[p] = W_int.baseChange ℤ_[p] ∧
    (W_p.reduction ℤ_[p]).map PadicInt.residueField.toRingHom = W_int.baseChange (ZMod p) ∧
    Nat.card (W_p.reduction ℤ_[p]).toAffine.Point =
      Nat.card (W_int.baseChange (ZMod p)).toAffine.Point := by
  let W_p := (W_int.baseChange ℚ).baseChange ℚ_[p]
  have hIM : W_p.integralModel ℤ_[p] = W_int.baseChange ℤ_[p] := by
    have h1 := WeierstrassCurve.integralModel_a₁_eq ℤ_[p] W_p
    have h2 := WeierstrassCurve.integralModel_a₂_eq ℤ_[p] W_p
    have h3 := WeierstrassCurve.integralModel_a₃_eq ℤ_[p] W_p
    have h4 := WeierstrassCurve.integralModel_a₄_eq ℤ_[p] W_p
    have h6 := WeierstrassCurve.integralModel_a₆_eq ℤ_[p] W_p
    ext
    · simpa [W_p, WeierstrassCurve.baseChange] using h1
    · simpa [W_p, WeierstrassCurve.baseChange] using h2
    · simpa [W_p, WeierstrassCurve.baseChange] using h3
    · simpa [W_p, WeierstrassCurve.baseChange] using h4
    · simpa [W_p, WeierstrassCurve.baseChange] using h6
  have hred : (W_p.reduction ℤ_[p]).map PadicInt.residueField.toRingHom =
      W_int.baseChange (ZMod p) := by
    unfold WeierstrassCurve.reduction WeierstrassCurve.baseChange
    rw [hIM, WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1
    exact Subsingleton.elim _ _
  have hcard : Nat.card (W_p.reduction ℤ_[p]).toAffine.Point =
      Nat.card (W_int.baseChange (ZMod p)).toAffine.Point := by
    rw [← hred]
    exact Nat.card_congr
      (weierstrassPointEquivOfRingEquiv (PadicInt.residueField (p := p)) (W_p.reduction ℤ_[p]))
  exact ⟨hIM, hred, hcard⟩

/-- **Good-Prime `LFunction` Value & Hecke Prime-Power Recurrence on Any Locally Minimal `ℤ`-Model**:
If `W_int : WeierstrassCurve ℤ` (`W := W_int.baseChange ℚ`, `[W.IsElliptic]`) is `ℤ_[p]`-minimal at
a prime `p` and `¬ ((p : ℤ) ∣ W_int.Δ)`, then:
1. `W.LFunction p = (p : ℤ) + 1 - Nat.card (W_int.baseChange (ZMod p)).toAffine.Point`; and
2. `∀ k : ℕ, W.LFunction (p ^ (k + 2)) = W.LFunction p * W.LFunction (p ^ (k + 1)) - (p : ℤ) * W.LFunction (p ^ k)`. -/
theorem ratLFunction_good_prime_and_recurrence (W_int : WeierstrassCurve ℤ)
    [hEll : (W_int.baseChange ℚ).IsElliptic] (p : ℕ) [hp : Fact p.Prime]
    [hmin : WeierstrassCurve.IsMinimal ℤ_[p] ((W_int.baseChange ℚ).baseChange ℚ_[p])]
    (hgood_Δ : ¬ ((p : ℤ) ∣ W_int.Δ)) :
    let W := W_int.baseChange ℚ
    W.LFunction p = (p : ℤ) + 1 - (Nat.card (W_int.baseChange (ZMod p)).toAffine.Point : ℤ) ∧
    ∀ k : ℕ,
      W.LFunction (p ^ (k + 2)) =
        W.LFunction p * W.LFunction (p ^ (k + 1)) - (p : ℤ) * W.LFunction (p ^ k) := by
  let W := W_int.baseChange ℚ
  let W_p := W.baseChange ℚ_[p]
  have hΔ_int : W_p.Δ = (W_int.Δ : ℚ_[p]) := by
    dsimp [W_p, W]
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hΔ_ne : W_p.Δ ≠ 0 := by
    dsimp [W_p]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap ℚ ℚ_[p])).mpr W.Δ'.ne_zero
  have hgood : W_p.HasGoodReduction ℤ_[p] := by
    rw [WeierstrassCurve.hasGoodReduction_iff]
    refine ⟨hmin, ?_⟩
    rw [hΔ_int]
    exact (padic_dvrValuation_intCast_lt_and_eq_one_iff p W_int.Δ).2.mpr hgood_Δ
  obtain ⟨_, _, hcard⟩ := padic_integralModel_and_reduction_of_intCurve W_int p
  let a : ℤ := (p : ℤ) + 1 - (Nat.card (W_int.baseChange (ZMod p)).toAffine.Point : ℤ)
  have hpoly : W_p.localPolynomial ℤ_[p] = 1 - C a * X + C (p : ℤ) * X ^ 2 := by
    rw [dvr_localPolynomial_eq_of_isMinimal ℤ_[p] W_p hΔ_ne,
      ite_eq_left hgood, card_padicInt_residueField p, hcard]
  let f : PowerSeries ℤ := W_p.localPowerSeries ℤ_[p]
  have hf0 : f.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact dvr_constantCoeff_localPowerSeries ℤ_[p] W_p
  have hmul : f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) 1
      (by simpa using dvr_constantCoeff_localPolynomial ℤ_[p] W_p)
  have hP_coe : (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) =
      1 - PowerSeries.X * PowerSeries.C a + PowerSeries.X ^ 2 * PowerSeries.C (p : ℤ) := by
    rw [hpoly]; push_cast; ring
  have hrel : f - (f * PowerSeries.X) * PowerSeries.C a +
      (f * PowerSeries.X ^ 2) * PowerSeries.C (p : ℤ) = 1 := by
    calc f - (f * PowerSeries.X) * PowerSeries.C a +
            (f * PowerSeries.X ^ 2) * PowerSeries.C (p : ℤ)
        = f * (1 - PowerSeries.X * PowerSeries.C a +
            PowerSeries.X ^ 2 * PowerSeries.C (p : ℤ)) := by ring
      _ = f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) := by rw [← hP_coe]
      _ = 1 := hmul
  have hf1 : f.coeff 1 = a := by
    have hc1 := congrArg (PowerSeries.coeff 1) hrel
    simp only [map_add, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_one,
      ite_eq_right one_ne_zero] at hc1
    have hx1 : PowerSeries.coeff 1 (f * PowerSeries.X) = f.coeff 0 := by simp
    have hx2 : PowerSeries.coeff 1 (f * PowerSeries.X ^ 2) = 0 := by
      rw [PowerSeries.coeff_mul_X_pow', ite_eq_right (by decide)]
    rw [hx1, hx2, hf0, one_mul, zero_mul, add_zero] at hc1
    linarith
  have hf_rec : ∀ k : ℕ, f.coeff (k + 2) = a * f.coeff (k + 1) - (p : ℤ) * f.coeff k := by
    intro k
    have hck := congrArg (PowerSeries.coeff (k + 2)) hrel
    simp only [map_add, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_one,
      ite_eq_right (by omega : k + 2 ≠ 0)] at hck
    have hx1 : PowerSeries.coeff (k + 2) (f * PowerSeries.X) = f.coeff (k + 1) := by simp
    have hx2 : PowerSeries.coeff (k + 2) (f * PowerSeries.X ^ 2) = f.coeff k := by simp
    rw [hx1, hx2] at hck
    linarith
  have hLp : W.LFunction p = a := by
    calc W.LFunction p = W.LFunction (p ^ 1) := by rw [pow_one]
      _ = f.coeff 1 := ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p 1
      _ = a := hf1
  refine ⟨hLp, fun k ↦ ?_⟩
  rw [ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p (k + 2),
    ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p (k + 1),
    ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p k,
    hLp, hf_rec k]

/-- **Additive-Prime `LFunction` Vanishing (`W.LFunction (p ^ (k + 1)) = 0`)**:
If `W_int : WeierstrassCurve ℤ` (`W := W_int.baseChange ℚ`, `[W.IsElliptic]`) is `ℤ_[p]`-minimal at
`p` with `(p : ℤ) ∣ W_int.Δ` and `(p : ℤ) ∣ W_int.c₄`, then `W.LFunction (p ^ (k + 1)) = 0` for all
`k : ℕ`. -/
theorem ratLFunction_additive_prime_pow_succ (W_int : WeierstrassCurve ℤ)
    [(W_int.baseChange ℚ).IsElliptic] (p : ℕ) [Fact p.Prime]
    [hmin : WeierstrassCurve.IsMinimal ℤ_[p] ((W_int.baseChange ℚ).baseChange ℚ_[p])]
    (hΔ_dvd : (p : ℤ) ∣ W_int.Δ) (hc₄_dvd : (p : ℤ) ∣ W_int.c₄) (k : ℕ) :
    (W_int.baseChange ℚ).LFunction (p ^ (k + 1)) = 0 := by
  let W := W_int.baseChange ℚ
  let W_p := W.baseChange ℚ_[p]
  have hΔ_int : W_p.Δ = (W_int.Δ : ℚ_[p]) := by
    dsimp [W_p, W]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hc₄_int : W_p.c₄ = (W_int.c₄ : ℚ_[p]) := by
    dsimp [W_p, W]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have hΔ_ne : W_p.Δ ≠ 0 := by
    dsimp [W_p]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap ℚ ℚ_[p])).mpr W.Δ'.ne_zero
  have hvΔ_lt : ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) W_p.Δ < 1 := by
    rw [hΔ_int]
    exact (padic_dvrValuation_intCast_lt_and_eq_one_iff p W_int.Δ).1.mpr hΔ_dvd
  have hvc₄_lt : ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) W_p.c₄ < 1 := by
    rw [hc₄_int]
    exact (padic_dvrValuation_intCast_lt_and_eq_one_iff p W_int.c₄).1.mpr hc₄_dvd
  have hnot_good : ¬ W_p.HasGoodReduction ℤ_[p] := fun hg ↦ hvΔ_lt.ne hg.goodReduction
  have hnot_mult : ¬ W_p.HasMultiplicativeReduction ℤ_[p] :=
    fun hm ↦ hvc₄_lt.ne hm.multiplicativeReduction
  have hnot_split : ¬ W_p.HasSplitMultiplicativeReduction ℤ_[p] :=
    fun hs ↦ hnot_mult hs.toHasMultiplicativeReduction
  have hpoly : W_p.localPolynomial ℤ_[p] = 1 := by
    rw [dvr_localPolynomial_eq_of_isMinimal ℤ_[p] W_p hΔ_ne,
      ite_eq_right hnot_good, ite_eq_right hnot_split, ite_eq_right hnot_mult]
  let f : PowerSeries ℤ := W_p.localPowerSeries ℤ_[p]
  have hmul : f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) 1
      (by simpa using dvr_constantCoeff_localPolynomial ℤ_[p] W_p)
  rw [hpoly, Polynomial.coe_one, mul_one] at hmul
  rw [ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p (k + 1)]
  change f.coeff (k + 1) = 0
  rw [hmul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]

/-- **Multiplicative-Prime `LFunction` Evaluation (`1` for Split, `(-1)^k` for Nonsplit)**:
If `W_int : WeierstrassCurve ℤ` (`W := W_int.baseChange ℚ`, `[W.IsElliptic]`) is `ℤ_[p]`-minimal at
`p` with `(p : ℤ) ∣ W_int.Δ` and `¬ ((p : ℤ) ∣ W_int.c₄)`, let
`HasSplitNode := ∃ x : ZMod p, (W_int.c₄ : ZMod p) * x ^ 2 + (W_int.a₁ * W_int.c₄ : ZMod p) * x -
  (54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄ : ZMod p) = 0`.
Then:
- if `HasSplitNode`, `∀ k : ℕ, W.LFunction (p ^ k) = 1`;
- if `¬ HasSplitNode`, `∀ k : ℕ, W.LFunction (p ^ k) = (-1 : ℤ) ^ k`. -/
theorem ratLFunction_multiplicative_prime_pow (W_int : WeierstrassCurve ℤ)
    [(W_int.baseChange ℚ).IsElliptic] (p : ℕ) [Fact p.Prime]
    [hmin : WeierstrassCurve.IsMinimal ℤ_[p] ((W_int.baseChange ℚ).baseChange ℚ_[p])]
    (hΔ_dvd : (p : ℤ) ∣ W_int.Δ) (hc₄_not_dvd : ¬ ((p : ℤ) ∣ W_int.c₄)) :
    let HasSplitNode : Prop :=
      ∃ x : ZMod p,
        (W_int.c₄ : ZMod p) * x ^ 2 + ((W_int.a₁ * W_int.c₄ : ℤ) : ZMod p) * x -
          ((54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄ : ℤ) : ZMod p) = 0
    (HasSplitNode → ∀ k : ℕ, (W_int.baseChange ℚ).LFunction (p ^ k) = 1) ∧
    (¬ HasSplitNode → ∀ k : ℕ, (W_int.baseChange ℚ).LFunction (p ^ k) = (-1 : ℤ) ^ k) := by
  let W := W_int.baseChange ℚ
  let W_p := W.baseChange ℚ_[p]
  have hΔ_int : W_p.Δ = (W_int.Δ : ℚ_[p]) := by
    dsimp [W_p, W]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hc₄_int : W_p.c₄ = (W_int.c₄ : ℚ_[p]) := by
    dsimp [W_p, W]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have hΔ_ne : W_p.Δ ≠ 0 := by
    dsimp [W_p]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap ℚ ℚ_[p])).mpr W.Δ'.ne_zero
  have hvΔ_lt : ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) W_p.Δ < 1 := by
    rw [hΔ_int]
    exact (padic_dvrValuation_intCast_lt_and_eq_one_iff p W_int.Δ).1.mpr hΔ_dvd
  have hvc₄_eq : ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) W_p.c₄ = 1 := by
    rw [hc₄_int]
    exact (padic_dvrValuation_intCast_lt_and_eq_one_iff p W_int.c₄).2.mpr hc₄_not_dvd
  have hnot_good : ¬ W_p.HasGoodReduction ℤ_[p] := fun hg ↦ hvΔ_lt.ne hg.goodReduction
  have hmult : W_p.HasMultiplicativeReduction ℤ_[p] :=
    (WeierstrassCurve.hasMultiplicativeReduction_iff ℤ_[p] W_p).mpr ⟨hmin, hvΔ_lt, hvc₄_eq⟩
  obtain ⟨hIM, _, _⟩ := padic_integralModel_and_reduction_of_intCurve W_int p
  have hsplit_iff :
      W_p.HasSplitMultiplicativeReduction ℤ_[p] ↔
        ∃ x : ZMod p,
          (W_int.c₄ : ZMod p) * x ^ 2 + ((W_int.a₁ * W_int.c₄ : ℤ) : ZMod p) * x -
            ((54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄ : ℤ) : ZMod p) = 0 := by
    let Q_Z : ℤ[X] :=
      C W_int.c₄ * X ^ 2 + C (W_int.a₁ * W_int.c₄) * X -
        C (54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄)
    have hQ_padic :
        C (W_int.baseChange ℤ_[p]).c₄ * X ^ 2 +
          C ((W_int.baseChange ℤ_[p]).a₁ * (W_int.baseChange ℤ_[p]).c₄) * X -
          C (54 * (W_int.baseChange ℤ_[p]).b₆ -
            3 * (W_int.baseChange ℤ_[p]).b₂ * (W_int.baseChange ℤ_[p]).b₄ +
            (W_int.baseChange ℤ_[p]).a₂ * (W_int.baseChange ℤ_[p]).c₄) =
        Polynomial.map (algebraMap ℤ ℤ_[p]) Q_Z := by
      dsimp [Q_Z]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄,
        WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_mul, map_sub, map_add, map_ofNat]
      rfl
    have hQ_zmod :
        Polynomial.map (algebraMap ℤ (ZMod p)) Q_Z =
          C (W_int.c₄ : ZMod p) * X ^ 2 + C ((W_int.a₁ * W_int.c₄ : ℤ) : ZMod p) * X -
            C ((54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄ : ℤ) : ZMod p) := by
      dsimp [Q_Z]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X]
      rfl
    have hc₄_zmod_ne : (W_int.c₄ : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
    refine ⟨fun ⟨_, hsp⟩ ↦ ?_, fun hex ↦ ⟨hmult, ?_⟩⟩
    · rw [hIM, hQ_padic, Polynomial.map_map] at hsp
      have hsp_zmod := hsp.map (PadicInt.residueField (p := p)).toRingHom
      rw [Polynomial.map_map] at hsp_zmod
      have hhom : ((PadicInt.residueField (p := p)).toRingHom.comp
          ((algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p])).comp (algebraMap ℤ ℤ_[p]))) =
          algebraMap ℤ (ZMod p) := Subsingleton.elim _ _
      rw [hhom, hQ_zmod] at hsp_zmod
      exact (quadratic_splits_iff_exists_root hc₄_zmod_ne).mp hsp_zmod
    · rw [hIM, hQ_padic, Polynomial.map_map]
      have hsp_zmod := (quadratic_splits_iff_exists_root hc₄_zmod_ne).mpr hex
      rw [← hQ_zmod] at hsp_zmod
      have hsp_res := hsp_zmod.map (PadicInt.residueField (p := p)).symm.toRingHom
      rw [Polynomial.map_map] at hsp_res
      have hhom : ((PadicInt.residueField (p := p)).symm.toRingHom.comp (algebraMap ℤ (ZMod p))) =
          (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p])).comp (algebraMap ℤ ℤ_[p]) :=
        Subsingleton.elim _ _
      rwa [hhom] at hsp_res
  let f : PowerSeries ℤ := W_p.localPowerSeries ℤ_[p]
  have hf0 : f.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact dvr_constantCoeff_localPowerSeries ℤ_[p] W_p
  have hmul : f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) 1
      (by simpa using dvr_constantCoeff_localPolynomial ℤ_[p] W_p)
  constructor
  · intro hsp_node
    have hsplit : W_p.HasSplitMultiplicativeReduction ℤ_[p] := hsplit_iff.mpr hsp_node
    have hpoly : W_p.localPolynomial ℤ_[p] = 1 - X := by
      rw [dvr_localPolynomial_eq_of_isMinimal ℤ_[p] W_p hΔ_ne,
        ite_eq_right hnot_good, ite_eq_left hsplit]
    have hrel : f - f * PowerSeries.X = 1 := by
      calc f - f * PowerSeries.X = f * (1 - PowerSeries.X) := by ring
        _ = f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) := by rw [hpoly]; push_cast; rfl
        _ = 1 := hmul
    have hcoeff : ∀ k : ℕ, f.coeff k = 1 := by
      intro k
      induction k with
      | zero => exact hf0
      | succ k ih =>
        have hck := congrArg (PowerSeries.coeff (k + 1)) hrel
        simp only [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)] at hck
        have hx : PowerSeries.coeff (k + 1) (f * PowerSeries.X) = f.coeff k := by simp
        rw [hx, ih] at hck
        linarith
    intro k
    rw [ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p k]
    exact hcoeff k
  · intro hnot_node
    have hnot_split : ¬ W_p.HasSplitMultiplicativeReduction ℤ_[p] :=
      fun hs ↦ hnot_node (hsplit_iff.mp hs)
    have hpoly : W_p.localPolynomial ℤ_[p] = 1 + X := by
      rw [dvr_localPolynomial_eq_of_isMinimal ℤ_[p] W_p hΔ_ne,
        ite_eq_right hnot_good, ite_eq_right hnot_split, ite_eq_left hmult]
    have hrel : f + f * PowerSeries.X = 1 := by
      calc f + f * PowerSeries.X = f * (1 + PowerSeries.X) := by ring
        _ = f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) := by rw [hpoly]; push_cast; rfl
        _ = 1 := hmul
    have hcoeff : ∀ k : ℕ, f.coeff k = (-1 : ℤ) ^ k := by
      intro k
      induction k with
      | zero => simp [hf0]
      | succ k ih =>
        have hck := congrArg (PowerSeries.coeff (k + 1)) hrel
        simp only [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)] at hck
        have hx : PowerSeries.coeff (k + 1) (f * PowerSeries.X) = f.coeff k := by simp
        rw [hx, ih] at hck
        rw [pow_succ]
        linarith
    intro k
    rw [ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p k]
    exact hcoeff k

end GlobalMinimalEulerProductAndRecurrence

/-! ## Section 3: Deuring Hasse-Invariant Congruence, `8`-Divisibility on `X₀(24)`, and Exact `X₀(24)^{(q)}` Quadratic-Twist `L`-Function Identity -/

section SplitCubicQuadraticTwistAndX024LFunction

/-- Every Weierstrass curve over a finite field has finitely many affine points. -/
theorem finite_weierstrassPoint_of_fintype {F : Type*} [Field F] [Fintype F]
    (W_F : WeierstrassCurve F) : Finite W_F.toAffine.Point := by
  let toOpt : W_F.toAffine.Point → Option (F × F)
    | 0 => none
    | Point.some x y _ => some (x, y)
  have hinj : Function.Injective toOpt := by
    intro P₁ P₂ h
    rcases P₁ with _ | ⟨x₁, y₁, h₁⟩ <;> rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
    · rfl
    · simp [toOpt] at h
    · simp [toOpt] at h
    · simp only [toOpt, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  exact Finite.of_injective toOpt hinj

/-- Over any finite field `F` of characteristic `≠ 2`, any elliptic Weierstrass curve `W_F` with
`W_F.a₁ = 0` and `W_F.a₃ = 0` (`y² = x³ + a₂ x² + a₄ x + a₆`) satisfies
`(|F| : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) =
  - ∑ x : F, quadraticChar F (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆)`. -/
theorem trace_frobenius_eq_neg_sum_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (W_F : WeierstrassCurve F) [W_F.IsElliptic]
    (ha₁ : W_F.a₁ = 0) (ha₃ : W_F.a₃ = 0) :
    (Fintype.card F : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) =
      - ∑ x : F, quadraticChar F (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆) := by
  let g : F → F := fun x ↦ x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆
  let S : Finset (F × F) := Finset.univ.filter (fun p : F × F ↦ p.2 ^ 2 = g p.1)
  have heq_iff : ∀ x y : F, W_F.toAffine.Nonsingular x y ↔ y ^ 2 = g x := by
    intro x y
    rw [← W_F.toAffine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    change y ^ 2 + W_F.a₁ * x * y + W_F.a₃ * y =
      x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆ ↔ y ^ 2 = g x
    rw [ha₁, ha₃]
    dsimp [g]
    constructor <;> intro h <;> linear_combination h
  let ePt : Option {p : F × F // p ∈ S} ≃ W_F.toAffine.Point :=
    { toFun := fun o ↦ match o with
        | none => 0
        | some ⟨⟨x, y⟩, hp⟩ =>
            Point.some x y ((heq_iff x y).mpr (Finset.mem_filter.mp hp).2)
      invFun := fun P ↦ match P with
        | 0 => none
        | Point.some x y h =>
            some ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (heq_iff x y).mp h⟩⟩
      left_inv := fun o ↦ by
        rcases o with _ | ⟨⟨x, y⟩, hp⟩ <;> rfl
      right_inv := fun P ↦ by
        rcases P with _ | ⟨x, y, h⟩ <;> rfl }
  have hcard_pt : Nat.card W_F.toAffine.Point = 1 + S.card := by
    rw [← Nat.card_congr ePt, Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_coe]
    omega
  have hS_fib : (S.card : ℤ) = ∑ x : F, (quadraticChar F (g x) + 1) := by
    let fib : F → Finset (F × F) := fun x ↦
      ({y : F | y ^ 2 = g x}.toFinset).map ⟨fun y ↦ (x, y), fun y₁ y₂ h ↦ (Prod.mk.inj h).2⟩
    have hbij : S = Finset.univ.biUnion fib := by
      ext ⟨x, y⟩
      simp only [S, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Set.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · intro h; exact ⟨x, y, h, rfl⟩
      · rintro ⟨a, b, hb, hmk⟩
        rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
        exact hb
    rw [hbij, Finset.card_biUnion]
    · push_cast
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp [fib]
      rw [Finset.card_map]
      exact quadraticChar_card_sqrts hchar (g x)
    · intro x₁ _ x₂ _ hne
      change Disjoint (fib x₁) (fib x₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_map.mp hp₁ with ⟨y₁, _, heq₁⟩
      rcases Finset.mem_map.mp hp₂ with ⟨y₂, _, heq₂⟩
      have hx₁ : p.1 = x₁ := congrArg Prod.fst heq₁.symm
      have hx₂ : p.1 = x₂ := congrArg Prod.fst heq₂.symm
      exact hne (hx₁.symm.trans hx₂)
  rw [hcard_pt]
  push_cast
  rw [hS_fib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

/-- Sum of `k`-th powers `∑ x : ZMod p, x ^ k` over `ZMod p` for `k < 2 * (p - 1)` (`p` odd prime):
equals `-1` at `k = p - 1` and `0` for all other `k < 2 * (p - 1)`. -/
theorem sum_zmod_pow_of_lt_two_mul_sub_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk : k < 2 * (p - 1)) :
    (∑ x : ZMod p, x ^ k) = if k = p - 1 then (-1 : ZMod p) else 0 := by
  have hp_ge3 : 3 ≤ p := by
    have h2 := hp.1.two_le
    omega
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_eq_right (by omega : 0 ≠ p - 1)]
    simp [Finset.card_univ, ZMod.card]
  · by_cases hkp : k = p - 1
    · subst hkp
      rw [ite_eq_left rfl]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
        zero_pow (by omega : p - 1 ≠ 0), zero_add]
      have hones : ∀ x ∈ (Finset.univ.erase (0 : ZMod p)), x ^ (p - 1) = 1 := by
        intro x hx
        exact ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase hx)
      rw [Finset.sum_congr rfl hones, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_sub hp.1.one_lt.le,
        ZMod.natCast_self, zero_sub]
      simp
    · rw [ite_eq_right hkp]
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hp.1]
      have hnot_dvd : ¬ (orderOf g ∣ k) := by
        rw [hord]
        rintro ⟨m, rfl⟩
        rcases m with _ | _ | m
        · simp at hk0
        · simp at hkp
        · nlinarith
      have hgk_ne1 : g ^ k ≠ 1 := fun h1 ↦ hnot_dvd (orderOf_dvd_of_pow_eq_one h1)
      have hgk_val_ne1 : ((g : ZMod p) ^ k) ≠ 1 := by
        intro h1
        apply hgk_ne1
        ext
        simpa using h1
      let S_k : ZMod p := ∑ x : ZMod p, x ^ k
      have hscale : ((g : ZMod p) ^ k) * S_k = S_k := by
        dsimp [S_k]
        rw [Finset.mul_sum]
        refine Finset.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero)
          (fun _ ↦ by simp) fun x _ ↦ ?_
        change (g : ZMod p) ^ k * x ^ k = ((g : ZMod p) * x) ^ k
        rw [mul_pow]
      have hsub0 : (((g : ZMod p) ^ k) - 1) * S_k = 0 := by
        linear_combination hscale
      exact (mul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr hgk_val_ne1)

/-- **Deuring's Polynomial Hasse-Invariant Formula Over `ZMod p` (`p` Odd Prime)**:
For any elliptic Weierstrass curve `W_F : WeierstrassCurve (ZMod p)` (`p ≠ 2`) of the form
`y² = f(x) = x³ + a₂ x² + a₄ x + a₆` (`a₁ = 0, a₃ = 0`),
`(((p : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) : ℤ) : ZMod p) =
  ((X ^ 3 + C W_F.a₂ * X ^ 2 + C W_F.a₄ * X + C W_F.a₆) ^ ((p - 1) / 2)).coeff (p - 1)`. -/
theorem deuring_hasse_coeff_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (W_F : WeierstrassCurve (ZMod p)) [W_F.IsElliptic]
    (ha₁ : W_F.a₁ = 0) (ha₃ : W_F.a₃ = 0) :
    (((p : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) : ℤ) : ZMod p) =
      ((X ^ 3 + C W_F.a₂ * X ^ 2 + C W_F.a₄ * X + C W_F.a₆ : (ZMod p)[X]) ^
        ((p - 1) / 2)).coeff (p - 1) := by
  have hp_ge3 : 3 ≤ p := by have := hp.1.two_le; omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have htr := trace_frobenius_eq_neg_sum_quadraticChar hchar W_F ha₁ ha₃
  rw [ZMod.card p] at htr
  let f : (ZMod p)[X] := X ^ 3 + C W_F.a₂ * X ^ 2 + C W_F.a₄ * X + C W_F.a₆
  let P : (ZMod p)[X] := f ^ ((p - 1) / 2)
  have hhalf_eq : p / 2 = (p - 1) / 2 := by
    have hodd : p % 2 = 1 := (hp.1.eq_two_or_odd).resolve_left hp2
    omega
  have hcast_tr :
      (((p : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) : ℤ) : ZMod p) =
        - ∑ x : ZMod p, P.eval x := by
    have hc := congrArg (Int.cast : ℤ → ZMod p) htr
    rw [Int.cast_neg, Int.cast_sum] at hc
    refine hc.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [quadraticChar_eq_pow_of_char_ne_two' hchar, ZMod.card p, hhalf_eq]
    dsimp [P, f]
    simp
  rw [hcast_tr]
  have hf_deg : f.natDegree ≤ 3 := by
    dsimp [f]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hP_deg_lt : P.natDegree < 2 * (p - 1) := by
    have h1 : P.natDegree ≤ ((p - 1) / 2) * f.natDegree := Polynomial.natDegree_pow_le
    have h2 : ((p - 1) / 2) * f.natDegree ≤ ((p - 1) / 2) * 3 :=
      Nat.mul_le_mul_left _ hf_deg
    omega
  have heval_sum : ∀ x : ZMod p,
      P.eval x = ∑ k ∈ Finset.range (2 * (p - 1)), P.coeff k * x ^ k := by
    intro x
    rw [Polynomial.eval_eq_sum_range' hP_deg_lt]
  simp_rw [heval_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range (2 * (p - 1)),
      (∑ x : ZMod p, P.coeff k * x ^ k) =
        if k = p - 1 then -P.coeff (p - 1) else 0 := by
    intro k hk
    rw [← Finset.mul_sum, sum_zmod_pow_of_lt_two_mul_sub_one hp2 (Finset.mem_range.mp hk)]
    by_cases hkp : k = p - 1
    · subst hkp; simp
    · simp [hkp]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (by omega : p - 1 < 2 * (p - 1))), neg_neg]

/-- **Split-Cubic Quadratic-Twist Trace Formula Over `ZMod p` (`p` Odd Prime)**:
For any `e₁, e₂, e₃, d : ℤ` and odd prime `p` (`p ≠ 2`) with `(d : ZMod p) ≠ 0` such that both
`W_base := (cubicCurveOver e₁ e₂ e₃).baseChange (ZMod p)` and
`W_tw := (cubicCurveOver (d * e₁) (d * e₂) (d * e₃)).baseChange (ZMod p)` are elliptic,
`((p : ℤ) + 1 - (Nat.card W_tw.toAffine.Point : ℤ)) =
  legendreSym p d * ((p : ℤ) + 1 - (Nat.card W_base.toAffine.Point : ℤ))`. -/
theorem splitCubic_quadraticTwist_trace_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (e₁ e₂ e₃ d : ℤ) (hd : (d : ZMod p) ≠ 0)
    [(cubicCurveOver e₁ e₂ e₃ |>.baseChange (ZMod p)).IsElliptic]
    [(cubicCurveOver (d * e₁) (d * e₂) (d * e₃) |>.baseChange (ZMod p)).IsElliptic] :
    let W_base := (cubicCurveOver e₁ e₂ e₃).baseChange (ZMod p)
    let W_tw := (cubicCurveOver (d * e₁) (d * e₂) (d * e₃)).baseChange (ZMod p)
    ((p : ℤ) + 1 - (Nat.card W_tw.toAffine.Point : ℤ)) =
      legendreSym p d * ((p : ℤ) + 1 - (Nat.card W_base.toAffine.Point : ℤ)) := by
  let W_base := (cubicCurveOver e₁ e₂ e₃).baseChange (ZMod p)
  let W_tw := (cubicCurveOver (d * e₁) (d * e₂) (d * e₃)).baseChange (ZMod p)
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp2
  have htr_base := trace_frobenius_eq_neg_sum_quadraticChar hchar W_base
    (by simp [W_base, cubicCurveOver, WeierstrassCurve.baseChange])
    (by simp [W_base, cubicCurveOver, WeierstrassCurve.baseChange])
  have htr_tw := trace_frobenius_eq_neg_sum_quadraticChar hchar W_tw
    (by simp [W_tw, cubicCurveOver, WeierstrassCurve.baseChange])
    (by simp [W_tw, cubicCurveOver, WeierstrassCurve.baseChange])
  rw [ZMod.card p] at htr_base htr_tw
  dsimp only
  change ((p : ℤ) + 1 - (Nat.card W_tw.toAffine.Point : ℤ)) =
    legendreSym p d * ((p : ℤ) + 1 - (Nat.card W_base.toAffine.Point : ℤ))
  rw [htr_tw, htr_base, mul_neg, neg_inj, Finset.mul_sum]
  refine (Finset.sum_equiv (Equiv.mulLeft₀ (d : ZMod p) hd) (fun _ ↦ by simp) fun u _ ↦ ?_).symm
  have hcubic_scale :
      ((d : ZMod p) * u) ^ 3 + W_tw.a₂ * ((d : ZMod p) * u) ^ 2 +
        W_tw.a₄ * ((d : ZMod p) * u) + W_tw.a₆ =
      ((d : ZMod p) ^ 2) * ((d : ZMod p) *
        (u ^ 3 + W_base.a₂ * u ^ 2 + W_base.a₄ * u + W_base.a₆)) := by
    have halg : ∀ z : ℤ, algebraMap ℤ (ZMod p) z = (z : ZMod p) := fun _ ↦ rfl
    dsimp [W_tw, W_base]
    simp only [cubicCurveOver, WeierstrassCurve.baseChange, WeierstrassCurve.map, halg]
    push_cast
    ring
  change legendreSym p d *
      quadraticChar (ZMod p) (u ^ 3 + W_base.a₂ * u ^ 2 + W_base.a₄ * u + W_base.a₆) =
    quadraticChar (ZMod p)
      (((d : ZMod p) * u) ^ 3 + W_tw.a₂ * ((d : ZMod p) * u) ^ 2 +
        W_tw.a₄ * ((d : ZMod p) * u) + W_tw.a₆)
  rw [hcubic_scale, map_mul, map_mul, quadraticChar_sq_one' hd, one_mul]
  rfl

/-- Integer Weierstrass model `y² = (x + 2)(x - 1)(x - 2) = x³ - x² - 4 x + 4` of `X₀(24)`. -/
def x024AlgCurveInt : WeierstrassCurve ℤ :=
  cubicCurveOver (-2 : ℤ) 1 2

/-- Integer Weierstrass model `y² = (x + 2 q)(x - q)(x - 2 q)` of `X₀(24)^{(q)}`. -/
def x024AlgTwistInt (q : ℕ) : WeierstrassCurve ℤ :=
  cubicCurveOver (-2 * (q : ℤ)) (q : ℤ) (2 * (q : ℤ))

theorem x024AlgCurveInt_baseChange_rat : x024AlgCurveInt.baseChange ℚ = x024AlgCurve := by
  unfold x024AlgCurve x024Curve
  rw [x024AlgCurveInt, cubicCurveOver_baseChange]
  simpa using cubicCurveOver_rat_eq (-2 : ℚ) 1 2

theorem x024AlgTwistInt_baseChange_rat (q : ℕ) :
    (x024AlgTwistInt q).baseChange ℚ = x024AlgTwist q := by
  unfold x024AlgTwist x024Twist
  rw [x024AlgTwistInt, cubicCurveOver_baseChange]
  have heq : ((-2 * (q : ℤ) : ℤ) : ℚ) = -2 * (q : ℚ) := by push_cast; ring
  have heq2 : ((2 * (q : ℤ) : ℤ) : ℚ) = 2 * (q : ℚ) := by push_cast; ring
  change cubicCurveOver ((-2 * (q : ℤ) : ℤ) : ℚ) ((q : ℤ) : ℚ) ((2 * (q : ℤ) : ℤ) : ℚ) = _
  rw [heq, Int.cast_natCast, heq2]
  exact cubicCurveOver_rat_eq (-2 * (q : ℚ)) (q : ℚ) (2 * (q : ℚ))

theorem x024AlgCurveInt_Δ_and_c₄ :
    x024AlgCurveInt.Δ = 2304 ∧ x024AlgCurveInt.c₄ = 208 := by
  constructor <;> decide

theorem x024AlgTwistInt_Δ_and_c₄ (q : ℕ) :
    (x024AlgTwistInt q).Δ = 2304 * (q : ℤ) ^ 6 ∧
    (x024AlgTwistInt q).c₄ = 208 * (q : ℤ) ^ 2 := by
  have hbc := x024AlgTwistInt_baseChange_rat q
  have hΔ := x024AlgTwist_Δ q
  have hc₄ := x024AlgTwist_c₄ q
  rw [← hbc, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at hΔ
  rw [← hbc, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄] at hc₄
  change ((x024AlgTwistInt q).Δ : ℚ) = 2304 * (q : ℚ) ^ 6 at hΔ
  change ((x024AlgTwistInt q).c₄ : ℚ) = 208 * (q : ℚ) ^ 2 at hc₄
  refine ⟨Int.cast_injective (α := ℚ) ?_, Int.cast_injective (α := ℚ) ?_⟩
  · push_cast; exact hΔ
  · push_cast; exact hc₄

/-- `x024AlgCurve` (`X₀(24)`) is a global minimal Weierstrass model over `ℤ`. -/
theorem x024AlgCurve_isGlobalMinimalModel : IsGlobalMinimalModel x024AlgCurve := by
  have hint : WeierstrassCurve.IsIntegral ℤ x024AlgCurve :=
    ⟨x024AlgCurveInt, x024AlgCurveInt_baseChange_rat.symm⟩
  have hΔ : ((2304 : ℤ) : ℚ) = x024AlgCurve.Δ := by
    rw [show x024AlgCurve = x024Curve from rfl, x024Curve_Δ]
    norm_num
  refine isGlobalMinimalModel_of_forall_padicValNat_Δ_lt_twelve x024AlgCurve hint hΔ fun p hp_pr ↦ ?_
  let hp : Fact p.Prime := ⟨hp_pr⟩
  change padicValNat p 2304 < 12
  have hfac : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
  by_cases hp2 : p = 2
  · subst hp2
    rw [hfac, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by decide)]
    omega
  · by_cases hp3 : p = 3
    · subst hp3
      rw [hfac, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.eq_zero_of_not_dvd (by decide), padicValNat.prime_pow]
      omega
    · have hnot : ¬ (p ∣ 2304) := by
        intro hd
        rw [hfac] at hd
        rcases hp.1.dvd_mul.mp hd with h2 | h3
        · exact hp2 ((Nat.Prime.eq_one_or_self_of_dvd (by decide) p (hp.1.dvd_of_dvd_pow h2)).resolve_left hp.1.ne_one)
        · exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd (by decide) p (hp.1.dvd_of_dvd_pow h3)).resolve_left hp.1.ne_one)
      rw [padicValNat.eq_zero_of_not_dvd hnot]
      omega

/-- **Complete `LFunction` Characterization of `x024AlgCurve` (`X₀(24)`) Across All Primes**:
1. `x024AlgCurve.LFunction 1 = 1` and coprime multiplicativity;
2. `∀ k, x024AlgCurve.LFunction (2 ^ (k + 1)) = 0` (additive reduction at `2`);
3. `∀ k, x024AlgCurve.LFunction (3 ^ k) = (-1 : ℤ) ^ k` (nonsplit multiplicative reduction at `3`);
4. For every prime `p ≥ 5` (`p ≠ 2, p ≠ 3`),
   `x024AlgCurve.LFunction p = (p : ℤ) + 1 - Nat.card (x024AlgCurveInt.baseChange (ZMod p)).toAffine.Point`
   and `∀ k, x024AlgCurve.LFunction (p ^ (k + 2)) = x024AlgCurve.LFunction p * x024AlgCurve.LFunction (p ^ (k + 1)) - p * x024AlgCurve.LFunction (p ^ k)`. -/
theorem x024AlgCurve_LFunction_characterization :
    x024AlgCurve.LFunction 1 = 1 ∧
    (∀ {m n : ℕ}, Nat.Coprime m n →
      x024AlgCurve.LFunction (m * n) = x024AlgCurve.LFunction m * x024AlgCurve.LFunction n) ∧
    (∀ k : ℕ, x024AlgCurve.LFunction (2 ^ (k + 1)) = 0) ∧
    (∀ k : ℕ, x024AlgCurve.LFunction (3 ^ k) = (-1 : ℤ) ^ k) ∧
    (∀ {p : ℕ}, p.Prime → p ≠ 2 → p ≠ 3 →
      x024AlgCurve.LFunction p =
        (p : ℤ) + 1 - (Nat.card (x024AlgCurveInt.baseChange (ZMod p)).toAffine.Point : ℤ) ∧
      ∀ k : ℕ,
        x024AlgCurve.LFunction (p ^ (k + 2)) =
          x024AlgCurve.LFunction p * x024AlgCurve.LFunction (p ^ (k + 1)) -
            (p : ℤ) * x024AlgCurve.LFunction (p ^ k)) := by
  have hbc := x024AlgCurveInt_baseChange_rat
  have _ : (x024AlgCurveInt.baseChange ℚ).IsElliptic := by
    rw [hbc]; infer_instance
  have hmin_all : ∀ (p : ℕ) [Fact p.Prime],
      WeierstrassCurve.IsMinimal ℤ_[p] ((x024AlgCurveInt.baseChange ℚ).baseChange ℚ_[p]) := by
    intro p _
    rw [hbc]
    exact x024AlgCurve_isGlobalMinimalModel.2 p
  obtain ⟨hΔ, hc₄⟩ := x024AlgCurveInt_Δ_and_c₄
  refine ⟨ratLFunction_one x024AlgCurve, fun hcop ↦ ratLFunction_mul_of_coprime x024AlgCurve hcop,
    ?_, ?_, ?_⟩
  · intro k
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ := hmin_all 2
    rw [← hbc]
    exact ratLFunction_additive_prime_pow_succ x024AlgCurveInt 2
      (by rw [hΔ]; decide) (by rw [hc₄]; decide) k
  · intro k
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ := hmin_all 3
    rw [← hbc]
    have hmult3 := (ratLFunction_multiplicative_prime_pow x024AlgCurveInt 3
      (by rw [hΔ]; decide) (by rw [hc₄]; decide)).2
    refine hmult3 ?_ k
    rintro ⟨x, hx⟩
    have hval : (208 : ZMod 3) * x ^ 2 - 560 = 0 := by
      simpa [x024AlgCurveInt, cubicCurveOver, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆] using hx
    revert x hval
    decide
  · intro p hp hp2 hp3
    let _ : Fact p.Prime := ⟨hp⟩
    let _ := hmin_all p
    have hnot_dvd : ¬ ((p : ℤ) ∣ x024AlgCurveInt.Δ) := by
      rw [hΔ]
      intro hd
      have hnat : p ∣ 2304 := Int.natCast_dvd_natCast.mp hd
      have hfac : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
      rw [hfac] at hnat
      rcases hp.dvd_mul.mp hnat with h2 | h3
      · exact hp2 ((Nat.Prime.eq_one_or_self_of_dvd (by decide) p (hp.dvd_of_dvd_pow h2)).resolve_left hp.ne_one)
      · exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd (by decide) p (hp.dvd_of_dvd_pow h3)).resolve_left hp.ne_one)
    rw [← hbc]
    exact ratLFunction_good_prime_and_recurrence x024AlgCurveInt p hnot_dvd

/-- **`8`-Divisibility, Trivial Bound, and Deuring Hasse-Invariant Congruence on `x024AlgCurve`
(`p ≥ 5` Prime)**:
For every prime `p ≥ 5` (`p ≠ 2, p ≠ 3`),
1. `8 ∣ Nat.card (x024AlgCurveInt.baseChange (ZMod p)).toAffine.Point`;
2. `(8 : ℤ) ∣ (((p : ℤ) + 1) - x024AlgCurve.LFunction p)` and
   `|x024AlgCurve.LFunction p| ≤ (p : ℤ) + 1`; and
3. `(x024AlgCurve.LFunction p : ZMod p) =
   (((X + C (2 : ZMod p)) * (X - C (1 : ZMod p)) * (X - C (2 : ZMod p))) ^
     ((p - 1) / 2)).coeff (p - 1)`. -/
theorem x024AlgCurve_eight_dvd_and_hasseCoeff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    8 ∣ Nat.card (x024AlgCurveInt.baseChange (ZMod p)).toAffine.Point ∧
    (8 : ℤ) ∣ (((p : ℤ) + 1) - x024AlgCurve.LFunction p) ∧
    |x024AlgCurve.LFunction p| ≤ (p : ℤ) + 1 ∧
    (x024AlgCurve.LFunction p : ZMod p) =
      (((X + C (2 : ZMod p)) * (X - C (1 : ZMod p)) * (X - C (2 : ZMod p)) : (ZMod p)[X]) ^
        ((p - 1) / 2)).coeff (p - 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    exact hp2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p hd).resolve_left hp.ne_one)
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p hd).resolve_left hp.ne_one)
  have hcurv_eq : x024AlgCurveInt.baseChange (ZMod p) =
      cubicCurveOver (2 : ZMod p) 1 (-2) := by
    unfold x024AlgCurveInt
    rw [cubicCurveOver_baseChange]
    simp only [map_neg, map_ofNat, map_one]
    calc cubicCurveOver (-2 : ZMod p) 1 2
        = cubicCurveOver (1 : ZMod p) (-2) 2 := cubicCurveOver_perm_12 1 (-2) 2
      _ = cubicCurveOver (2 : ZMod p) 1 (-2) := (cubicCurveOver_perm_13 (1 : ZMod p) (-2) 2).symm
  have h12_ne : (2 : ZMod p) ≠ 1 := by
    intro h; apply (one_ne_zero (α := ZMod p)); linear_combination h
  have h23_ne : (1 : ZMod p) ≠ -2 := by
    intro h; apply h3_ne; linear_combination h
  have h31_ne : (-2 : ZMod p) ≠ 2 := by
    intro h
    have h4 : (2 : ZMod p) * (2 : ZMod p) = 0 := by linear_combination -h
    exact mul_ne_zero h2_ne h2_ne h4
  have _ : Finite (cubicCurveOver (2 : ZMod p) 1 (-2)).toAffine.Point :=
    finite_weierstrassPoint_of_fintype _
  have h8_nat : 8 ∣ Nat.card (x024AlgCurveInt.baseChange (ZMod p)).toAffine.Point := by
    rw [hcurv_eq]
    exact eight_dvd_card_cubicCurveOver_of_isSquare_sub h2_ne h12_ne h23_ne h31_ne
      ⟨1, by ring⟩ ⟨2, by ring⟩
  have hLp : x024AlgCurve.LFunction p =
      (p : ℤ) + 1 - (Nat.card (x024AlgCurveInt.baseChange (ZMod p)).toAffine.Point : ℤ) :=
    (x024AlgCurve_LFunction_characterization.2.2.2.2 hp hp2 hp3).1
  have h8_int : (8 : ℤ) ∣ (((p : ℤ) + 1) - x024AlgCurve.LFunction p) := by
    have hsub : ((p : ℤ) + 1) - x024AlgCurve.LFunction p =
        (Nat.card (x024AlgCurveInt.baseChange (ZMod p)).toAffine.Point : ℤ) := by linarith
    rw [hsub]
    exact Int.natCast_dvd_natCast.mpr h8_nat
  let W_F := x024AlgCurveInt.baseChange (ZMod p)
  have hΔ_F : W_F.Δ ≠ 0 := by
    dsimp [W_F]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, x024AlgCurveInt_Δ_and_c₄.1]
    change ((2304 : ℤ) : ZMod p) ≠ 0
    have hfac : ((2304 : ℤ) : ZMod p) = (2 : ZMod p) ^ 8 * (3 : ZMod p) ^ 2 := by norm_num
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 8 h2_ne) (pow_ne_zero 2 h3_ne)
  let _ : W_F.IsElliptic := ⟨IsUnit.mk0 W_F.Δ hΔ_F⟩
  have htr_F := trace_frobenius_eq_neg_sum_quadraticChar
    (by rw [ZMod.ringChar_zmod_n]; exact hp2) W_F
    (by simp [W_F, x024AlgCurveInt, cubicCurveOver, WeierstrassCurve.baseChange])
    (by simp [W_F, x024AlgCurveInt, cubicCurveOver, WeierstrassCurve.baseChange])
  rw [ZMod.card p] at htr_F
  have habs_le : |x024AlgCurve.LFunction p| ≤ (p : ℤ) + 1 := by
    rw [hLp, htr_F, abs_neg]
    have hterm_le : ∀ x : ZMod p,
        |quadraticChar (ZMod p) (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆)| ≤ (1 : ℤ) := by
      intro x
      set c := x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆
      by_cases hc0 : c = 0
      · rw [hc0, quadraticChar_zero, abs_zero]; norm_num
      · rcases quadraticChar_dichotomy hc0 with h1 | hn1
        · rw [h1]; norm_num
        · rw [hn1]; norm_num
    calc |∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆)|
        ≤ ∑ x : ZMod p, |quadraticChar (ZMod p) (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : ZMod p, (1 : ℤ) := Finset.sum_le_sum fun x _ ↦ hterm_le x
      _ = (p : ℤ) := by simp [Finset.card_univ, ZMod.card]
      _ ≤ (p : ℤ) + 1 := by omega
  have hhasse := deuring_hasse_coeff_zmod hp2 W_F
    (by simp [W_F, x024AlgCurveInt, cubicCurveOver, WeierstrassCurve.baseChange])
    (by simp [W_F, x024AlgCurveInt, cubicCurveOver, WeierstrassCurve.baseChange])
  rw [← hLp] at hhasse
  have hpoly_eq :
      (X ^ 3 + C W_F.a₂ * X ^ 2 + C W_F.a₄ * X + C W_F.a₆ : (ZMod p)[X]) =
        (X + C (2 : ZMod p)) * (X - C (1 : ZMod p)) * (X - C (2 : ZMod p)) := by
    have ha₂ : W_F.a₂ = (-1 : ZMod p) := by
      dsimp [W_F, x024AlgCurveInt]; simp [cubicCurveOver, WeierstrassCurve.baseChange]
    have ha₄ : W_F.a₄ = (-4 : ZMod p) := by
      dsimp [W_F, x024AlgCurveInt]; simp [cubicCurveOver, WeierstrassCurve.baseChange]
    have ha₆ : W_F.a₆ = (4 : ZMod p) := by
      dsimp [W_F, x024AlgCurveInt]; simp [cubicCurveOver, WeierstrassCurve.baseChange]
    rw [ha₂, ha₄, ha₆]
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [hpoly_eq] at hhasse
  exact ⟨h8_nat, h8_int, habs_le, hhasse⟩

private theorem exists_prime_pow_mul_coprime {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∃ k m : ℕ, 1 ≤ m ∧ ¬ (p ∣ m) ∧ n = p ^ k * m := by
  intro n
  refine Nat.strong_induction_on n fun n ih hn ↦ ?_
  by_cases hd : p ∣ n
  · obtain ⟨n', rfl⟩ := hd
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hn'_pos : 1 ≤ n' := by
      by_contra h0; push Not at h0
      have : n' = 0 := by omega
      subst this; omega
    obtain ⟨k', m, hm_pos, hnot, rfl⟩ := ih n' (by nlinarith) hn'_pos
    exact ⟨k' + 1, m, hm_pos, hnot, by ring⟩
  · exact ⟨0, n, hn, hd, by simp⟩

/-- **Exact Quadratic-Twist `LFunction` Character Identity for `X₀(24)^{(q)}` (`q` Prime, `q % 24 = 5`)**:
For every prime `q` with `q % 24 = 5` and every `n : ℕ` (including `n = 0`, all powers of the bad
primes `2, 3, q`, and all prime powers `p ^ k` at good primes `p ≥ 5`),
`(x024AlgTwist q).LFunction n = legendreSym q (n : ℤ) * x024AlgCurve.LFunction n`. -/
theorem x024AlgTwist_LFunction_eq_legendreSym_mul (q : ℕ) [hq : Fact q.Prime]
    (hq24 : q % 24 = 5) :
    ∀ n : ℕ, (x024AlgTwist q).LFunction n = legendreSym q (n : ℤ) * x024AlgCurve.LFunction n := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  have hq4 : q % 4 = 1 := by omega
  have hbc_tw := x024AlgTwistInt_baseChange_rat q
  have _ : ((x024AlgTwistInt q).baseChange ℚ).IsElliptic := by
    rw [hbc_tw]; infer_instance
  have hmin_tw : ∀ (p : ℕ) [Fact p.Prime],
      WeierstrassCurve.IsMinimal ℤ_[p] (((x024AlgTwistInt q).baseChange ℚ).baseChange ℚ_[p]) := by
    intro p _
    rw [hbc_tw]
    exact (x024Twist_isGlobalMinimalModel q hq2 hq3).2 p
  obtain ⟨hΔ_tw, hc₄_tw⟩ := x024AlgTwistInt_Δ_and_c₄ q
  obtain ⟨hL1_base, hLcop_base, hL2_base, hL3_base, hLgood_base⟩ :=
    x024AlgCurve_LFunction_characterization
  have hppow : ∀ (p : ℕ), p.Prime → ∀ k : ℕ,
      (x024AlgTwist q).LFunction (p ^ k) =
        legendreSym q ((p ^ k : ℕ) : ℤ) * x024AlgCurve.LFunction (p ^ k) := by
    intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      intro k
      cases k with
      | zero => simp [ratLFunction_one, hL1_base]
      | succ k =>
        let _ := hmin_tw 2
        have htw0 : (x024AlgTwist q).LFunction (2 ^ (k + 1)) = 0 := by
          rw [← hbc_tw]
          refine ratLFunction_additive_prime_pow_succ (x024AlgTwistInt q) 2 ?_ ?_ k
          · rw [hΔ_tw]; exact dvd_mul_of_dvd_left (by decide) _
          · rw [hc₄_tw]; exact dvd_mul_of_dvd_left (by decide) _
        rw [htw0, hL2_base k, mul_zero]
    · by_cases hp3 : p = 3
      · subst hp3
        let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        let _ := hmin_tw 3
        have hq_mod3 : (q : ZMod 3) = 2 := by
          have hm : q % 3 = 2 := by omega
          rw [← Nat.div_add_mod q 3, hm]
          push_cast
          have h30 : (3 : ZMod 3) = 0 := rfl
          rw [h30, zero_mul, zero_add]
        have hleg_q3 : legendreSym q ((3 : ℕ) : ℤ) = -1 := by
          rw [← legendreSym.quadratic_reciprocity_one_mod_four hq4 (by decide : 3 ≠ 2)]
          rw [legendreSym, quadraticChar_neg_one_iff_not_isSquare, Int.cast_natCast, hq_mod3]
          decide
        have hc₄_not3 : ¬ (((3 : ℕ) : ℤ) ∣ (x024AlgTwistInt q).c₄) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hc₄_tw]
          push_cast
          rw [hq_mod3]
          decide
        have hsplit3 : ∀ k : ℕ, (x024AlgTwist q).LFunction (3 ^ k) = 1 := by
          rw [← hbc_tw]
          refine (ratLFunction_multiplicative_prime_pow (x024AlgTwistInt q) 3
            (by rw [hΔ_tw]; exact dvd_mul_of_dvd_left (by decide) _) hc₄_not3).1 ?_
          refine ⟨(1 : ZMod 3), ?_⟩
          simp only [x024AlgTwistInt, cubicCurveOver, WeierstrassCurve.c₄,
            WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
          push_cast
          rw [hq_mod3]
          decide
        intro k
        rw [hsplit3 k, hL3_base k, Nat.cast_pow,
          ← legendreSym.hom_apply, map_pow, legendreSym.hom_apply, hleg_q3, ← mul_pow]
        norm_num
      · by_cases hpq : p = q
        · subst hpq
          intro k
          cases k with
          | zero => simp [ratLFunction_one, hL1_base]
          | succ k =>
            let _ := hmin_tw p
            have htw0 : (x024AlgTwist p).LFunction (p ^ (k + 1)) = 0 := by
              rw [← x024AlgTwistInt_baseChange_rat p]
              refine ratLFunction_additive_prime_pow_succ (x024AlgTwistInt p) p ?_ ?_ k
              · rw [(x024AlgTwistInt_Δ_and_c₄ p).1]
                exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by decide)) _
              · rw [(x024AlgTwistInt_Δ_and_c₄ p).2]
                exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by decide)) _
            have hleg0 : legendreSym p (((p ^ (k + 1) : ℕ) : ℤ)) = 0 := by
              rw [Nat.cast_pow, ← legendreSym.hom_apply, map_pow, legendreSym.hom_apply]
              have hp0 : legendreSym p (p : ℤ) = 0 := by
                rw [legendreSym.eq_zero_iff, Int.cast_natCast, ZMod.natCast_self]
              rw [hp0, zero_pow (Nat.succ_ne_zero k)]
            rw [htw0, hleg0, zero_mul]
        · -- Good prime `p ∉ {2, 3, q}`
          let _ := hmin_tw p
          have hnot_dvd_tw : ¬ ((p : ℤ) ∣ (x024AlgTwistInt q).Δ) := by
            rw [hΔ_tw]
            intro hd
            have hnat : p ∣ 2304 * q ^ 6 := by
              have hcast : ((2304 * q ^ 6 : ℕ) : ℤ) = 2304 * (q : ℤ) ^ 6 := by push_cast; ring
              rw [← hcast] at hd
              exact Int.natCast_dvd_natCast.mp hd
            rcases hp.dvd_mul.mp hnat with h2304 | hq6
            · have hfac : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
              rw [hfac] at h2304
              rcases hp.dvd_mul.mp h2304 with h2 | h3
              · exact hp2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p (hp.dvd_of_dvd_pow h2)).resolve_left hp.ne_one)
              · exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p (hp.dvd_of_dvd_pow h3)).resolve_left hp.ne_one)
            · exact hpq ((hq.1.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hq6)).resolve_left hp.ne_one)
          have hgood_tw :
              (x024AlgTwist q).LFunction p =
                (p : ℤ) + 1 - (Nat.card ((x024AlgTwistInt q).baseChange (ZMod p)).toAffine.Point : ℤ) ∧
              ∀ k : ℕ,
                (x024AlgTwist q).LFunction (p ^ (k + 2)) =
                  (x024AlgTwist q).LFunction p * (x024AlgTwist q).LFunction (p ^ (k + 1)) -
                    (p : ℤ) * (x024AlgTwist q).LFunction (p ^ k) := by
            rw [← hbc_tw]
            exact ratLFunction_good_prime_and_recurrence (x024AlgTwistInt q) p hnot_dvd_tw
          have hq_zmod_ne : ((q : ℤ) : ZMod p) ≠ 0 := by
            rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
            intro hd
            exact hpq ((hq.1.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
          have hp_zmod_q_ne : ((p : ℤ) : ZMod q) ≠ 0 := by
            rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
            intro hd
            exact hpq ((hp.eq_one_or_self_of_dvd q hd).resolve_left hq.1.ne_one).symm
          have _ : ((cubicCurveOver (-2 : ℤ) 1 2).baseChange (ZMod p)).IsElliptic := by
            have hΔ_F : ((cubicCurveOver (-2 : ℤ) 1 2).baseChange (ZMod p)).Δ ≠ 0 := by
              change (x024AlgCurveInt.baseChange (ZMod p)).Δ ≠ 0
              rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, x024AlgCurveInt_Δ_and_c₄.1]
              change ((2304 : ℤ) : ZMod p) ≠ 0
              intro h0
              have hd : (p : ℤ) ∣ 2304 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2304 p).mp h0
              exact hnot_dvd_tw (hΔ_tw ▸ dvd_mul_of_dvd_left hd _)
            exact ⟨IsUnit.mk0 _ hΔ_F⟩
          have htw_int_eq :
              x024AlgTwistInt q =
                cubicCurveOver ((q : ℤ) * (-2)) ((q : ℤ) * 1) ((q : ℤ) * 2) := by
            dsimp [x024AlgTwistInt]
            congr 1 <;> ring
          have _ : ((cubicCurveOver ((q : ℤ) * (-2)) ((q : ℤ) * 1) ((q : ℤ) * 2)).baseChange (ZMod p)).IsElliptic := by
            rw [← htw_int_eq]
            have hΔ_F : ((x024AlgTwistInt q).baseChange (ZMod p)).Δ ≠ 0 := by
              rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
              change ((x024AlgTwistInt q).Δ : ZMod p) ≠ 0
              rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
            exact ⟨IsUnit.mk0 _ hΔ_F⟩
          have hLp_eq :
              (x024AlgTwist q).LFunction p = legendreSym q (p : ℤ) * x024AlgCurve.LFunction p := by
            rw [hgood_tw.1, (hLgood_base hp hp2 hp3).1, htw_int_eq]
            change ((p : ℤ) + 1 - (Nat.card ((cubicCurveOver ((q : ℤ) * (-2)) ((q : ℤ) * 1) ((q : ℤ) * 2)).baseChange (ZMod p)).toAffine.Point : ℤ)) =
              legendreSym q (p : ℤ) *
                ((p : ℤ) + 1 - (Nat.card ((cubicCurveOver (-2 : ℤ) 1 2).baseChange (ZMod p)).toAffine.Point : ℤ))
            rw [splitCubic_quadraticTwist_trace_zmod hp2 (-2) 1 2 (q : ℤ) hq_zmod_ne,
              legendreSym.quadratic_reciprocity_one_mod_four hq4 hp2]
          have hchi_sq : legendreSym q (p : ℤ) ^ 2 = 1 :=
            legendreSym.sq_one q hp_zmod_q_ne
          have hleg_pow : ∀ r : ℕ,
              legendreSym q (((p ^ r : ℕ) : ℤ)) = (legendreSym q (p : ℤ)) ^ r := fun r ↦ by
            rw [Nat.cast_pow, ← legendreSym.hom_apply, map_pow, legendreSym.hom_apply]
          intro k
          refine Nat.strong_induction_on k fun k ih ↦ ?_
          match k with
          | 0 => simp [ratLFunction_one, hL1_base]
          | 1 => simpa using hLp_eq
          | m + 2 =>
            rw [hgood_tw.2 m, (hLgood_base hp hp2 hp3).2 m, hLp_eq,
              ih (m + 1) (by omega), ih m (by omega),
              hleg_pow (m + 2), hleg_pow (m + 1), hleg_pow m]
            set χ : ℤ := legendreSym q (p : ℤ)
            calc (χ * x024AlgCurve.LFunction p) * (χ ^ (m + 1) * x024AlgCurve.LFunction (p ^ (m + 1))) -
                    (p : ℤ) * (χ ^ m * x024AlgCurve.LFunction (p ^ m))
                = χ ^ (m + 2) * (x024AlgCurve.LFunction p * x024AlgCurve.LFunction (p ^ (m + 1))) -
                    (χ ^ 2) * (p : ℤ) * (χ ^ m * x024AlgCurve.LFunction (p ^ m)) := by
                      rw [hchi_sq, one_mul]; ring
              _ = χ ^ (m + 2) * (x024AlgCurve.LFunction p * x024AlgCurve.LFunction (p ^ (m + 1)) -
                    (p : ℤ) * x024AlgCurve.LFunction (p ^ m)) := by ring
  intro n
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hn1 : n = 1
    · subst hn1; simp [ratLFunction_one, hL1_base]
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      obtain ⟨k, m, hm_pos, hnot_dvd, hfac⟩ := exists_prime_pow_mul_coprime hp n (by omega)
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk_z : k = 0 := by omega
        rw [hk_z, pow_zero, one_mul] at hfac
        exact hnot_dvd (hfac ▸ Nat.minFac_dvd n)
      have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left k
      by_cases hm1 : m = 1
      · rw [hfac, hm1, mul_one]
        exact hppow p hp k
      · have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        have hm_lt : m < n := by
          rw [hfac]
          calc m = 1 * m := (one_mul m).symm
            _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
        rw [hfac, ratLFunction_mul_of_coprime (x024AlgTwist q) hcop, hLcop_base hcop,
          hppow p hp k, ih m hm_lt, Nat.cast_mul, legendreSym.mul]
        ring

end SplitCubicQuadraticTwistAndX024LFunction


/-! ## Section 8: Bounded-Twist `{3 / 2 < s.re}` Convergence & Rational `IsNumberFieldGlobalMinimalModel` Bridge -/

section BoundedTwistLSeriesAndRatMinimalModel

/-- For every `W : WeierstrassCurve ℚ` and every bounded complex sequence `c : ℕ → ℂ`
(`∀ n, ‖c n‖ ≤ 1`), `LSeries.abscissaOfAbsConv (fun n ↦ c n * (W.LFunction n : ℂ)) ≤ 3 / 2`. -/
theorem abscissaOfAbsConv_bounded_twist_LFunction_le
    (W : WeierstrassCurve ℚ) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    LSeries.abscissaOfAbsConv (fun n : ℕ ↦ c n * (W.LFunction n : ℂ)) ≤ ((3 : ℝ) / 2 : ℝ) := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
  have hbase : LSeriesSummable ((↑) ∘ W.LFunction) (y : ℂ) := by
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    simpa using lt_of_le_of_lt (abscissaOfAbsConv_LFunction_le W) (EReal.coe_lt_coe_iff.mpr hy)
  refine Summable.of_norm_bounded hbase.norm fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp
  · rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hn, ite_eq_right hn]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc n)

/-- Every bounded complex twist `n ↦ c n * (W.LFunction n : ℂ)` (`∀ n, ‖c n‖ ≤ 1`) of a rational
Weierstrass curve `W : WeierstrassCurve ℚ` is `LSeriesSummable` and complex-analytic on
`{s : ℂ | (3 : ℝ) / 2 < s.re}`. -/
theorem lSeriesSummable_and_analyticOnNhd_bounded_twist
    (W : WeierstrassCurve ℚ) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    AnalyticOnNhd ℂ (LSeries fun n : ℕ ↦ c n * (W.LFunction n : ℂ))
      {s : ℂ | (3 : ℝ) / 2 < s.re} ∧
    ∀ s : ℂ, (3 : ℝ) / 2 < s.re →
      LSeriesSummable (fun n : ℕ ↦ c n * (W.LFunction n : ℂ)) s := by
  have habs := abscissaOfAbsConv_bounded_twist_LFunction_le W c hc
  refine ⟨(LSeries_analyticOnNhd _).mono fun s hs ↦
      lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hs),
    fun s hs ↦ LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hs))⟩

/-- Every `IsGlobalMinimalModel W` (`W : WeierstrassCurve ℚ`) is an
`IsNumberFieldGlobalMinimalModel W` over `K = ℚ`. -/
theorem isNumberFieldGlobalMinimalModel_of_isGlobalMinimalModel_rat
    {W : WeierstrassCurve ℚ} (hmin : IsGlobalMinimalModel W) :
    IsNumberFieldGlobalMinimalModel W := by
  obtain ⟨hintZ, hadic⟩ := (isGlobalMinimalModel_iff_forall_adicCompletion W).mp hmin
  obtain ⟨W_Z, hW_Z⟩ := hintZ.integral
  refine ⟨⟨W_Z.map (algebraMap ℤ (𝓞 ℚ)), ?_⟩, hadic⟩
  rw [hW_Z]
  unfold WeierstrassCurve.baseChange
  rw [WeierstrassCurve.map_map,
    RingHom.ext_int ((algebraMap (𝓞 ℚ) ℚ).comp (algebraMap ℤ (𝓞 ℚ))) (algebraMap ℤ ℚ)]

theorem isNumberFieldGlobalMinimalModel_x024Curve_rat :
    IsNumberFieldGlobalMinimalModel x024Curve :=
  isNumberFieldGlobalMinimalModel_of_isGlobalMinimalModel_rat x024AlgCurve_isGlobalMinimalModel

theorem isNumberFieldGlobalMinimalModel_x024Twist_rat
    (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    IsNumberFieldGlobalMinimalModel (x024Twist q) :=
  isNumberFieldGlobalMinimalModel_of_isGlobalMinimalModel_rat
    (x024Twist_isGlobalMinimalModel q hq2 hq3)

end BoundedTwistLSeriesAndRatMinimalModel

end TruthMines.CyclicCubicTwoPartBsd

end
