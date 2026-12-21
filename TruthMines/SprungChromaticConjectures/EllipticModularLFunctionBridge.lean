module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.RingHoms
public import TruthMines.SprungChromaticConjectures.EllipticCurveAndHasse
public import TruthMines.SprungChromaticConjectures.CuspFormSignedExistence

/-!
# Direct `WeierstrassCurve.LFunction` Bridge to `CuspForm (Gamma0 N) 2` and Period-Free
  Chromatic Signed `p`-Adic `L`-Pairs

Connects Mathlib's canonical global Euler product `WeierstrassCurve.LFunction` on any rational
elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) directly to the period-free cusp-form
signed interpolation engine (`0 sorry`):

1. **`RationalEuler`**: Transports Mathlib's Dedekind-spectrum `localEulerFactor` across
   `Rat.HeightOneSpectrum.adicCompletion.padicEquiv` to `ℤ_[p]` minimal models and proves
   `W.LFunction (p ^ k) = coeff k ((W.baseChange ℚ_[p]).localPowerSeries ℤ_[p])`.
2. **`EulerBounds`**: Combines the reciprocal local Euler energy identity
   `u_{k+1}^2 - a_p u_{k+1} u_k + p u_k^2 = p^{k+1}` with Hasse's inequality `a_p^2 ≤ 4 p` from
   `EllipticCurveAndHasse` to prove uniform polynomial growth
   `|(W.LFunction n : ℝ)|^8 ≤ ((8 : ℝ)^256)^8 * n^5` and the exact good-prime Hecke `T_p`
   recursion `Hecke p (apTrace W p) (fromCurve W)` with zero external growth or Euler hypotheses.
3. **`WeierstrassSigned`**: Under classical modularity alone
   (`∀ j ≠ 0, coeff j (qExpansion 1 f) = W.LFunction j` and `Fricke f w` on
   `f : CuspForm (Gamma0 N) 2`, `¬ p ∣ N`), constructs the unique bounded signed pair
   `V : ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧` interpolating `W`'s intrinsic modular-symbol table
   `symbols W N w η` across all `(p, apTrace W p) ∈ {(2, ±2), (3, ±3)}` and all tame characters
   `η : TameDelta p →* ℤ_[p]ˣ`, proves two-way (`↔`) rigid-analytic `sprungLogMatrix`
   primitive-root evaluation equivalence, and proves simultaneous nonvanishing (`V.1 ≠ 0`,
   `V.2 ≠ 0`) and `ℂ_[p]`-linear independence (`exceptional_with_cubic`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungChromaticConjectures

section RationalEulerSection

open Filter Topology Polynomial NumberField
open WeierstrassCurve WeierstrassCurve.Affine
open IsDiscreteValuationRing IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WithZero Multiplicative
open scoped Classical BigOperators

namespace RationalEuler

section FieldVariableChangeBijection

variable {F : Type*} [Field F]

/-- Forward affine `x`-coordinate map `(x', y') ↦ u² x' + r` from `C • W` to `W`. -/
def variableChangeX (C : VariableChange F) (x' : F) : F :=
  (C.u : F) ^ 2 * x' + C.r

/-- Forward affine `y`-coordinate map `(x', y') ↦ u³ y' + u² s x' + t` from `C • W` to `W`. -/
def variableChangeY (C : VariableChange F) (x' y' : F) : F :=
  (C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t

/-- Inverse affine `x`-coordinate map `x ↦ u⁻² (x - r)` from `W` to `C • W`. -/
def variableChangeXInv (C : VariableChange F) (x : F) : F :=
  (C.u : F)⁻¹ ^ 2 * (x - C.r)

/-- Inverse affine `y`-coordinate map `(x, y) ↦ u⁻³ (y - s (x - r) - t)` from `W` to `C • W`. -/
def variableChangeYInv (C : VariableChange F) (x y : F) : F :=
  (C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)

lemma variableChangeX_left_inv (C : VariableChange F) (x' : F) :
    variableChangeXInv C (variableChangeX C x') = x' := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  unfold variableChangeXInv variableChangeX
  field_simp [hu]
  ring

lemma variableChangeX_right_inv (C : VariableChange F) (x : F) :
    variableChangeX C (variableChangeXInv C x) = x := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  unfold variableChangeX variableChangeXInv
  field_simp [hu]
  ring

lemma variableChangeY_left_inv (C : VariableChange F) (x' y' : F) :
    variableChangeYInv C (variableChangeX C x') (variableChangeY C x' y') = y' := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  unfold variableChangeYInv variableChangeX variableChangeY
  field_simp [hu]
  ring

lemma variableChangeY_right_inv (C : VariableChange F) (x y : F) :
    variableChangeY C (variableChangeXInv C x) (variableChangeYInv C x y) = y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  unfold variableChangeY variableChangeXInv variableChangeYInv
  field_simp [hu]
  ring

lemma variableChange_equation_iff (C : VariableChange F) (W : WeierstrassCurve F) (x' y' : F) :
    (C • W).toAffine.Equation x' y' ↔
      W.toAffine.Equation (variableChangeX C x') (variableChangeY C x' y') := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hu_inv : (↑(C.u⁻¹) : F) = (C.u : F)⁻¹ := Units.val_inv_eq_inv_val C.u
  rw [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff,
    variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆,
    hu_inv]
  unfold variableChangeX variableChangeY
  constructor <;> intro h
  · have h6 : (C.u : F) ^ 6 * (y' ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x' * y' +
        (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y') =
        (C.u : F) ^ 6 * (x' ^ 3 +
          (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x' ^ 2 +
          (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
            3 * C.r ^ 2 - 2 * C.s * C.t) * x' +
          (C.u : F)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
            C.t ^ 2 - C.r * C.t * W.a₁)) := by
      rw [h]
    field_simp [hu] at h6
    linear_combination h6
  · field_simp [hu]
    linear_combination h

lemma variableChange_nonsingular_iff (C : VariableChange F) (W : WeierstrassCurve F)
    (x' y' : F) :
    (C • W).toAffine.Nonsingular x' y' ↔
      W.toAffine.Nonsingular (variableChangeX C x') (variableChangeY C x' y') := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hu_inv : (↑(C.u⁻¹) : F) = (C.u : F)⁻¹ := Units.val_inv_eq_inv_val C.u
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.nonsingular_iff',
    variableChange_equation_iff, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, hu_inv]
  unfold variableChangeX variableChangeY
  refine and_congr_right fun _ ↦ ?_
  have hY : (2 * ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) +
      W.a₁ * ((C.u : F) ^ 2 * x' + C.r) + W.a₃) =
      (C.u : F) ^ 3 * (2 * y' + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x' +
        (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t)) := by
    field_simp [hu]; ring
  have hX : (W.a₁ * ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) -
      (3 * ((C.u : F) ^ 2 * x' + C.r) ^ 2 + 2 * W.a₂ * ((C.u : F) ^ 2 * x' + C.r) + W.a₄)) =
      (C.u : F) ^ 4 * ((C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * y' -
        (3 * x' ^ 2 + 2 * ((C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2)) * x' +
          (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
            3 * C.r ^ 2 - 2 * C.s * C.t))) -
      (C.u : F) ^ 3 * C.s * (2 * y' + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x' +
        (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t)) := by
    field_simp [hu]; ring
  constructor
  · rintro (hx | hy)
    · by_cases hy' : 2 * y' + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x' +
          (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) = 0
      · left
        rw [hX, hy', mul_zero, sub_zero]
        exact mul_ne_zero (pow_ne_zero 4 hu) hx
      · right
        rw [hY]
        exact mul_ne_zero (pow_ne_zero 3 hu) hy'
    · right
      rw [hY]
      exact mul_ne_zero (pow_ne_zero 3 hu) hy
  · rintro (hx | hy)
    · by_cases hy' : 2 * y' + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x' +
          (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) = 0
      · left
        rw [hX, hy', mul_zero, sub_zero] at hx
        exact right_ne_zero_of_mul hx
      · right
        exact hy'
    · right
      rw [hY] at hy
      exact right_ne_zero_of_mul hy

/-- Bijection `(C • W).toAffine.Point ≃ W.toAffine.Point` induced by `C : VariableChange F`. -/
def variableChangeAffinePointEquiv (C : VariableChange F) (W : WeierstrassCurve F) :
    (C • W).toAffine.Point ≃ W.toAffine.Point where
  toFun
    | 0 => 0
    | .some x' y' h => .some (variableChangeX C x') (variableChangeY C x' y')
        ((variableChange_nonsingular_iff C W x' y').mp h)
  invFun
    | 0 => 0
    | .some x y h => .some (variableChangeXInv C x) (variableChangeYInv C x y) (by
        rw [variableChange_nonsingular_iff, variableChangeX_right_inv, variableChangeY_right_inv]
        exact h)
  left_inv P := by
    cases P with
    | zero => rfl
    | some x' y' _ =>
      dsimp only
      congr 1
      · exact variableChangeX_left_inv C x'
      · exact variableChangeY_left_inv C x' y'
  right_inv P := by
    cases P with
    | zero => rfl
    | some x y _ =>
      dsimp only
      congr 1
      · exact variableChangeX_right_inv C x
      · exact variableChangeY_right_inv C x y

end FieldVariableChangeBijection

section DvrEquivAndPadicEulerFactorBridge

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
      (variableChangeAffinePointEquiv (CR.map (IsLocalRing.residue R)) (W₁.reduction R))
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
  have hmap_poly' : ∀ (I : WeierstrassCurve R),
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
    rw [hmap_poly' I₂, quadratic_splits_iff_exists_root hc₂] at hsp₂
    rw [hmap_poly' I₁, quadratic_splits_iff_exists_root hc₁]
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
    rw [hmap_poly' I₁, quadratic_splits_iff_exists_root hc₁] at hsp₁
    rw [hmap_poly' I₂, quadratic_splits_iff_exists_root hc₂]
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

theorem dvrEquiv_mem_maximalIdeal_iff (eR : R₁ ≃+* R₂) (r : R₁) :
    eR r ∈ IsLocalRing.maximalIdeal R₂ ↔ r ∈ IsLocalRing.maximalIdeal R₁ := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_congr ⟨fun hu ↦ by simpa using hu.map eR.symm.toRingHom,
    fun hu ↦ hu.map eR.toRingHom⟩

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

theorem weierstrass_map_variableChange_smul {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (C : VariableChange A) (W : WeierstrassCurve A) :
    (C.map f) • (W.map f) = (C • W).map f := by
  ext <;> simp [WeierstrassCurve.variableChange_def, VariableChange.map, map_ofNat]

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

section GlobalMinimalEulerProductAndRecurrence

theorem card_adicCompletionIntegers_rat_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v).1 := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let _ : Fact p.1.Prime := ⟨p.2⟩
  rw [Nat.card_congr
    (dvrResidueRingEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).toEquiv]
  exact natCard_residueField_padicInt p.1

instance instNorthcottCardResidueAdicRat :
    Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) where
  finite_le B := by
    let f : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
      fun v ↦ (Rat.HeightOneSpectrum.primesEquiv v).1
    have hf_inj : Function.Injective f :=
      Subtype.val_injective.comp (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
    have hset : {v : HeightOneSpectrum (𝓞 ℚ) |
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≤ B} =
        f ⁻¹' Set.Iic B := by
      ext v
      simp [f, card_adicCompletionIntegers_rat_eq_prime]
    rw [hset]
    exact (Set.finite_Iic B).preimage hf_inj.injOn

theorem dvr_constantCoeff_localPowerSeries
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W_loc : WeierstrassCurve K) :
    (W_loc.localPowerSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, WeierstrassCurve.localPowerSeries,
    PowerSeries.coeff_invOfUnit]
  simp

theorem ratLFunction_isMultiplicative (W : WeierstrassCurve ℚ) :
    ArithmeticFunction.IsMultiplicative W.LFunction := by
  unfold WeierstrassCurve.LFunction
  refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun v ↦ ?_
  unfold WeierstrassCurve.localEulerFactor
  refine ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ ?_ _
    (dvr_constantCoeff_localPowerSeries _ _)
  rw [card_adicCompletionIntegers_rat_eq_prime]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow

theorem ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    W.LFunction (p ^ k) = ((W.baseChange ℚ_[p]).localPowerSeries ℤ_[p]).coeff k := by
  let q_fn : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun v ↦ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let ps_fn : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ :=
    fun v ↦ (W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let ef_fn : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ :=
    fun v ↦ ArithmeticFunction.ofPowerSeries (q_fn v) (ps_fn v)
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q_fn ps_fn
    (fun v ↦ dvr_constantCoeff_localPowerSeries _ _) (p ^ k)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S₀, hS₀⟩ := hev
  let v₀ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.1⟩
  have hv₀_prime : Rat.HeightOneSpectrum.primesEquiv v₀ = ⟨p, hp.1⟩ :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp.1⟩
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v₀ S₀
  have hS_ge : S₀ ≤ S := Finset.subset_insert v₀ S₀
  have hprod_eq : (∏ v ∈ S, ef_fn v) (p ^ k) = W.LFunction (p ^ k) := hS₀ S hS_ge
  have hef_other : ∀ {v : HeightOneSpectrum (𝓞 ℚ)}, v ≠ v₀ →
      ∀ {d : ℕ}, d ∣ p ^ k → ef_fn v d = if d = 1 then 1 else 0 := by
    intro v hv_ne d hdvd
    by_cases hd1 : d = 1
    · subst hd1
      rw [ite_eq_left rfl]
      dsimp [ef_fn]
      rw [ArithmeticFunction.ofPowerSeries_apply_one]
      exact dvr_constantCoeff_localPowerSeries _ _
    · rw [ite_eq_right hd1]
      by_cases hd0 : d = 0
      · subst hd0; simp [ef_fn]
      · have hqv_eq : q_fn v = (Rat.HeightOneSpectrum.primesEquiv v).1 :=
          card_adicCompletionIntegers_rat_eq_prime v
        have hqv_prime : (q_fn v).Prime := hqv_eq ▸ (Rat.HeightOneSpectrum.primesEquiv v).2
        have hqv_ne_p : q_fn v ≠ p := by
          intro heq
          apply hv_ne
          apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
          rw [hv₀_prime]
          exact Subtype.ext (hqv_eq.symm.trans heq)
        dsimp [ef_fn]
        rw [ArithmeticFunction.ofPowerSeries_apply hqv_prime.one_lt,
          Function.extend_apply', Pi.zero_apply]
        rintro ⟨j, hj⟩
        by_cases hj0 : j = 0
        · subst hj0; simp at hj; exact hd1 hj.symm
        · have hqv_dvd_d : q_fn v ∣ d := hj ▸ dvd_pow_self (q_fn v) hj0
          have hqv_dvd_p : q_fn v ∣ p := hqv_prime.dvd_of_dvd_pow (dvd_trans hqv_dvd_d hdvd)
          exact hqv_ne_p ((hp.1.eq_one_or_self_of_dvd (q_fn v) hqv_dvd_p).resolve_left
            hqv_prime.ne_one)
  have hfin_other : ∀ (T : Finset (HeightOneSpectrum (𝓞 ℚ))), v₀ ∉ T →
      ∀ {d : ℕ}, d ∣ p ^ k → (∏ v ∈ T, ef_fn v) d = if d = 1 then 1 else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ d _
      by_cases hd1 : d = 1
      · subst hd1; simp
      · rw [Finset.prod_empty, ite_eq_right hd1, ArithmeticFunction.one_apply_ne hd1]
    | @insert v T hv_notMem ih =>
      intro hv₀_notMem d hdvd
      have hv_ne : v ≠ v₀ := fun h ↦ hv₀_notMem (h ▸ Finset.mem_insert_self v T)
      have hv₀_notT : v₀ ∉ T := fun h ↦ hv₀_notMem (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hv_notMem, ArithmeticFunction.mul_apply]
      by_cases hd1 : d = 1
      · subst hd1
        rw [ite_eq_left rfl, Nat.divisorsAntidiagonal_one, Finset.sum_singleton,
          hef_other hv_ne (one_dvd _), ih hv₀_notT (one_dvd _)]
        simp
      · rw [ite_eq_right hd1]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hmul_ab : ab.1 * ab.2 = d := (Nat.mem_divisorsAntidiagonal.mp hab).1
        have ha_dvd : ab.1 ∣ p ^ k := dvd_trans ⟨ab.2, hmul_ab.symm⟩ hdvd
        have hb_dvd : ab.2 ∣ p ^ k := dvd_trans ⟨ab.1, by rw [mul_comm, hmul_ab]⟩ hdvd
        rw [hef_other hv_ne ha_dvd, ih hv₀_notT hb_dvd]
        by_cases ha1 : ab.1 = 1
        · have hb_ne1 : ab.2 ≠ 1 := fun hb1 ↦ hd1 (by rw [← hmul_ab, ha1, hb1, one_mul])
          simp [ha1, hb_ne1]
        · simp [ha1]
  have hv₀_mem : v₀ ∈ S := Finset.mem_insert_self v₀ S₀
  rw [← hprod_eq, ← Finset.mul_prod_erase S ef_fn hv₀_mem, ArithmeticFunction.mul_apply]
  have herase : v₀ ∉ S.erase v₀ := Finset.notMem_erase v₀ S
  have hpair_mem : (p ^ k, 1) ∈ (p ^ k).divisorsAntidiagonal := by
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨mul_one (p ^ k), (pow_pos hp.1.pos k).ne'⟩
  rw [Finset.sum_eq_single (p ^ k, 1)]
  · rw [hfin_other (S.erase v₀) herase (one_dvd _), ite_eq_left rfl, mul_one]
    have hef_eq : ef_fn v₀ = (W.baseChange ℚ_[p]).localEulerFactor ℤ_[p] := by
      have htr := (localEulerFactor_adicCompletion_eq_padic W v₀).2.2
      have haux : ∀ (q_pr : Nat.Primes), Rat.HeightOneSpectrum.primesEquiv v₀ = q_pr →
          letI : Fact q_pr.1.Prime := ⟨q_pr.2⟩
          ef_fn v₀ = (W.baseChange ℚ_[q_pr.1]).localEulerFactor ℤ_[q_pr.1] := by
        intro q_pr hq
        subst hq
        exact htr.symm
      exact haux ⟨p, hp.1⟩ hv₀_prime
    rw [hef_eq]
    unfold WeierstrassCurve.localEulerFactor
    rw [natCard_residueField_padicInt p, ArithmeticFunction.ofPowerSeries_apply_pow hp.1.one_lt]
  · intro ab hab hne
    have hmul_ab : ab.1 * ab.2 = p ^ k := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hb_dvd : ab.2 ∣ p ^ k := ⟨ab.1, by rw [mul_comm, hmul_ab]⟩
    have hb_ne1 : ab.2 ≠ 1 := by
      intro hb1
      apply hne
      have ha_eq : ab.1 = p ^ k := by rw [← hmul_ab, hb1, mul_one]
      exact Prod.ext ha_eq hb1
    rw [hfin_other (S.erase v₀) herase hb_dvd, ite_eq_right hb_ne1, mul_zero]
  · intro hnot
    exact (hnot hpair_mem).elim

end GlobalMinimalEulerProductAndRecurrence

end RationalEuler

end RationalEulerSection

section EulerBoundsSection

open Finset PowerSeries

namespace EulerBounds

variable {p n k : ℕ} {W : WeierstrassCurve ℚ}

def part (W : WeierstrassCurve ℚ) (p k : ℕ) : ℤ :=
  if h : p.Prime then
    let _ : Fact p.Prime := ⟨h⟩
    coeff k ((W.baseChange ℚ_[p]).localPowerSeries ℤ_[p])
  else 1

def Rec (u : ℕ → ℤ) (a q : ℤ) : Prop :=
  u 0 = 1 ∧ u 1 = a ∧ ∀ k, u (k + 2) = a * u (k + 1) - q * u k

lemma rec_inv {a q : ℤ} {f : ℤ⟦X⟧}
    (h : f = 1 - C a * X + C q * X ^ 2) :
    Rec (fun k => coeff k (invOfUnit f 1)) a q := by
  let g := invOfUnit f 1
  have h0 : g * f = 1 := invOfUnit_mul f 1 (by simp [h])
  have h1 : g - g * C a * X + g * C q * X ^ 2 = 1 := by
    rw [h, mul_add, mul_sub, mul_one, ← mul_assoc, ← mul_assoc] at h0
    exact h0
  have hg : constantCoeff g = 1 := by
    simpa using congrArg constantCoeff h1
  have ht : coeff 1 g = a := by
    have hh := congrArg (coeff 1) h1
    rw [map_add, map_sub, coeff_mul_X_pow'] at hh
    simp only [show ¬2 ≤ 1 by decide, ite_false, add_zero] at hh
    rw [show 1 = 0 + 1 by rfl, coeff_succ_mul_X, coeff_zero_eq_constantCoeff_apply,
      map_mul, hg, constantCoeff_C, one_mul] at hh
    simpa [sub_eq_zero] using hh
  refine ⟨by change coeff 0 g = _; rwa [coeff_zero_eq_constantCoeff_apply], ht, ?_⟩
  intro k
  have hh := congrArg (coeff (k + 2)) h1
  rw [map_add, map_sub, coeff_mul_X_pow, coeff_succ_mul_X, coeff_mul_C, coeff_mul_C, coeff_one,
    ite_eq_right (by omega)] at hh
  change coeff (k + 2) g = a * coeff (k + 1) g - q * coeff k g
  linear_combination hh

variable [Fact p.Prime]

lemma part_eq (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] :
    part W p = fun k => coeff k ((W.baseChange ℚ_[p]).localPowerSeries ℤ_[p]) := by
  funext k
  exact dite_eq_left (Fact.out : p.Prime)

lemma good (h : HasGoodReductionAt W p) : Rec (part W p) (apTrace W p) p := by
  rw [part_eq, WeierstrassCurve.localPowerSeries]
  apply rec_inv
  unfold HasGoodReductionAt at h
  unfold WeierstrassCurve.localPolynomial
  rw [ite_eq_left h, natCard_residueField_padicInt]
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one, apTrace]

lemma bad (h : ¬ HasGoodReductionAt W p) :
    ∃ a : ℤ, (a = 0 ∨ a = 1 ∨ a = -1) ∧ Rec (part W p) a 0 := by
  rw [part_eq, WeierstrassCurve.localPowerSeries]
  unfold HasGoodReductionAt at h
  unfold WeierstrassCurve.localPolynomial
  rw [ite_eq_right h]
  split
  · refine ⟨1, Or.inr (Or.inl rfl), rec_inv ?_⟩
    simp
  split
  · refine ⟨-1, Or.inr (Or.inr rfl), rec_inv ?_⟩
    simp
  exact ⟨0, Or.inl rfl, rec_inv (by simp)⟩

lemma part_zero (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : part W p 0 = 1 := by
  by_cases h : HasGoodReductionAt W p
  · exact (good h).1
  obtain ⟨a, _, ha⟩ := bad h
  exact ha.1

omit [Fact p.Prime] in
lemma energy {u : ℕ → ℤ} {a q : ℤ} (h : Rec u a q) (k : ℕ) :
    (u (k + 1)) ^ 2 - a * u (k + 1) * u k + q * (u k) ^ 2 = q ^ (k + 1) := by
  induction k with
  | zero => rw [h.1, h.2.1]; ring
  | succ k ih =>
    rw [h.2.2 k, pow_succ _ (k + 1)]
    linear_combination q * ih

omit [Fact p.Prime] in
lemma estimate {u : ℕ → ℤ} {a q : ℤ} (h : Rec u a q) (ha : a ^ 2 ≤ 4 * q) (k : ℕ) :
    |(u k : ℝ)| ≤ (k + 1 : ℝ) * (Real.sqrt q) ^ k := by
  have hq : 0 ≤ (q : ℝ) := by exact_mod_cast (by nlinarith : 0 ≤ q)
  have h₀ : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast ha
  let s := Real.sqrt (q : ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have he : s ^ 2 = q := Real.sq_sqrt hq
  have hx : |(a : ℝ)| ≤ 2 * s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, he]
    linarith
  induction k with
  | zero => simp [h.1]
  | succ k ih =>
    have ht : (u (k + 1) : ℝ) ^ 2 - a * (u (k + 1) : ℝ) * u k + q * (u k : ℝ) ^ 2 =
        (q : ℝ) ^ (k + 1) := by
      exact_mod_cast energy h k
    have hl : |2 * (u (k + 1) : ℝ) - (a : ℝ) * u k| ≤ 2 * s ^ (k + 1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs, mul_pow 2, ← pow_mul, mul_comm (k + 1) 2, pow_mul, he]
      have hq0 := mul_le_mul_of_nonneg_right h₀ (sq_nonneg (u k : ℝ))
      nlinarith
    have hm : |(a : ℝ) * u k| ≤ 2 * s * ((k + 1 : ℝ) * s ^ k) := by
      rw [abs_mul]
      exact mul_le_mul hx ih (abs_nonneg _) (by positivity)
    have hsum := (abs_add_le (2 * (u (k + 1) : ℝ) - (a : ℝ) * u k) ((a : ℝ) * u k)).trans
      (add_le_add hl hm)
    rw [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_succ] at hsum
    change |(u (k + 1) : ℝ)| ≤ ((↑(k + 1 : ℕ) : ℝ) + 1) * s ^ (k + 1)
    rw [Nat.cast_succ, pow_succ]
    linarith

lemma part_bound (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    |(part W p k : ℝ)| ≤ (k + 1 : ℝ) * (Real.sqrt p) ^ k := by
  by_cases h : HasGoodReductionAt W p
  · simpa using estimate (good h) (apTrace_sq_le_four_mul_prime _ _ h) k
  obtain ⟨a, ha, hr⟩ := bad h
  have hl : |(part W p k : ℝ)| ≤ 1 := by
    have hb (i : ℕ) : part W p i ∈ ({-1, 0, 1} : Set ℤ) := by
      induction i using Nat.twoStepInduction with
      | zero => simp [hr.1]
      | one => simp [hr.2.1]; rcases ha with rfl | rfl | rfl <;> simp
      | more i _ ih =>
        rw [hr.2.2]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ih ⊢
        rcases ha with rfl | rfl | rfl <;> rcases ih with hi | hi | hi <;> simp [hi]
    have he := hb k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with he | he | he <;> simp [he]
  apply hl.trans
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  exact one_le_mul_of_one_le_of_one_le (by simp)
    (one_le_pow₀ (Real.one_le_sqrt.mpr hp))

omit [Fact p.Prime] in
lemma divisor_local (hp : 2 ≤ p) (k : ℕ) :
    (k + 1) ^ 8 ≤ (if p < 256 then 8 else 1) ^ 8 * p ^ k := by
  split
  · have h : k + 1 ≤ 8 * 2 ^ (k / 8) := by
      have h0 := Nat.lt_two_pow_self (n := k / 8)
      omega
    apply (Nat.pow_le_pow_left h 8).trans
    rw [mul_pow, ← pow_mul]
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_right (by decide) (show k / 8 * 8 ≤ k by omega)).trans
      (Nat.pow_le_pow_left hp _)
  · rename_i h
    rw [one_pow, one_mul]
    have he : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    apply (Nat.pow_le_pow_left he 8).trans
    rw [← pow_mul, mul_comm k 8, pow_mul]
    exact Nat.pow_le_pow_left (show 2 ^ 8 ≤ p by omega) k

def weight (p : ℕ) : ℝ := if p < 256 then 8 else 1

lemma part_eighth (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    |(part W p k : ℝ)| ^ 8 ≤ (weight p) ^ 8 * ((p : ℝ) ^ k) ^ 5 := by
  have h0 : ((k : ℝ) + 1) ^ 8 ≤ (weight p) ^ 8 * (p : ℝ) ^ k := by
    have h := divisor_local (Fact.out : p.Prime).two_le k
    unfold weight
    split <;> rename_i ht <;> simp only [ht, ite_true, ite_false] at h <;> exact_mod_cast h
  have hs : (Real.sqrt (p : ℝ) ^ k) ^ 8 = ((p : ℝ) ^ k) ^ 4 := by
    rw [show 8 = 2 * 4 by decide, pow_mul, ← pow_mul (Real.sqrt (p : ℝ)) k 2,
      mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ((k + 1 : ℝ) * Real.sqrt p ^ k) ^ 8 :=
      pow_le_pow_left₀ (abs_nonneg _) (part_bound W p k) _
    _ = ((k : ℝ) + 1) ^ 8 * ((p : ℝ) ^ k) ^ 4 := by rw [mul_pow, hs]
    _ ≤ (weight p) ^ 8 * (p : ℝ) ^ k * ((p : ℝ) ^ k) ^ 4 :=
      mul_le_mul_of_nonneg_right h0 (by positivity)
    _ = _ := by ring

lemma weights (S : Finset ℕ) : ∏ p ∈ S, weight p ≤ (8 : ℝ) ^ 256 := by
  have he : ∏ p ∈ S, weight p = ∏ p ∈ S.filter (· < 256), (8 : ℝ) := by
    rw [Finset.prod_filter]
    rfl
  have hs : S.filter (· < 256) ⊆ range 256 :=
    fun i hi => mem_range.mpr (mem_filter.mp hi).2
  rw [he, Finset.prod_const]
  exact pow_le_pow_right₀ (by norm_num) ((card_le_card hs).trans (by rw [card_range]))

def globalCoeff (W : WeierstrassCurve ℚ) (n : ℕ) : ℤ :=
  ∏ q ∈ n.primeFactors, part W q (n.factorization q)

theorem bound (W : WeierstrassCurve ℚ) {n : ℕ} (hn : n ≠ 0) :
    |(globalCoeff W n : ℝ)| ^ 8 ≤ ((8 : ℝ) ^ 256) ^ 8 * (n : ℝ) ^ 5 := by
  have he : ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  have hw : 0 ≤ ∏ p ∈ n.primeFactors, weight p :=
    Finset.prod_nonneg (fun i _ => by unfold weight; split <;> norm_num)
  rw [globalCoeff, Int.cast_prod, Finset.abs_prod, ← Finset.prod_pow]
  apply le_trans (b := ∏ q ∈ n.primeFactors, (weight q) ^ 8 * ((q : ℝ) ^ (n.factorization q)) ^ 5)
  · apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro q hq
    have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    exact part_eighth W q _
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow, he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw (weights _) 8) (by positivity)

def away (W : WeierstrassCurve ℚ) (p n : ℕ) : ℤ :=
  ∏ q ∈ n.primeFactors.erase p, part W q (n.factorization q)

lemma decompose (W : WeierstrassCurve ℚ) (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    globalCoeff W n = part W p (n.factorization p) * away W p n := by
  unfold globalCoeff away
  by_cases hp : p ∣ n
  · exact (Finset.mul_prod_erase _ (fun q => part W q (n.factorization q))
      (Nat.mem_primeFactors.mpr ⟨Fact.out, hp, hn⟩)).symm
  rw [Nat.factorization_eq_zero_of_not_dvd hp, part_zero, one_mul,
    Finset.erase_eq_of_notMem (fun hm => hp (Nat.mem_primeFactors.mp hm).2.1)]

lemma away_mul (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    away W p (p * n) = away W p n := by
  have hp := (Fact.out : p.Prime)
  have hs : (p * n).primeFactors.erase p = n.primeFactors.erase p := by
    rw [Nat.primeFactors_mul hp.ne_zero hn, hp.primeFactors, Finset.singleton_union]
    ext q
    simp
  unfold away
  rw [hs]
  apply Finset.prod_congr rfl
  intro q hq
  have hqp := (Finset.mem_erase.mp hq).1
  rw [Nat.factorization_mul hp.ne_zero hn, Finsupp.add_apply, hp.factorization,
    Finsupp.single_eq_of_ne hqp, zero_add]

lemma val_mul (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    (p * n).factorization p = n.factorization p + 1 := by
  have hp := (Fact.out : p.Prime)
  rw [Nat.factorization_mul hp.ne_zero hn, Finsupp.add_apply, hp.factorization_self, add_comm]

theorem relation (h : HasGoodReductionAt W p) (hn : n ≠ 0) :
    globalCoeff W (p * n) = apTrace W p * globalCoeff W n -
      if p ∣ n then (p : ℤ) * globalCoeff W (n / p) else 0 := by
  have hp := (Fact.out : p.Prime)
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd]
    obtain ⟨m, rfl⟩ := hd
    have hm : m ≠ 0 := right_ne_zero_of_mul hn
    rw [Nat.mul_div_cancel_left _ hp.pos, decompose W p _ (mul_ne_zero hp.ne_zero hn),
      decompose W p _ hn, decompose W p _ hm, away_mul W p hn, away_mul W p hm,
      val_mul p hn, val_mul p hm, (good h).2.2]
    ring
  rw [ite_eq_right hd, sub_zero, decompose W p _ (mul_ne_zero hp.ne_zero hn), decompose W p _ hn,
    away_mul W p hn, val_mul p hn, Nat.factorization_eq_zero_of_not_dvd hd,
    part_zero, one_mul, (good h).2.1]

open FrickeForms FrickeInterpolation SplitSymbol HeckeTrace UpperHalfPlane

variable {N : ℕ} {f : S2 N} {w e : ℂ}

def Matches (W : WeierstrassCurve ℚ) (f : S2 N) : Prop :=
  ∀ j : ℕ, j ≠ 0 → PowerSeries.coeff j (qExpansion 1 f) = (globalCoeff W j : ℂ)

lemma Matches.coeff (h : Matches W f) (n : ℕ) :
    coeffs f n = (globalCoeff W (n + 1) : ℂ) / (↑(n + 1 : ℕ) : ℂ) := by
  unfold coeffs
  rw [h _ (Nat.succ_ne_zero n), Nat.cast_succ]

lemma Matches.growth (h : Matches W f) : Coeff (coeffs f) ((8 : ℝ) ^ 256) := by
  refine ⟨by positivity, ?_, ?_⟩
  · rw [h.coeff]
    simp [globalCoeff]
  intro n
  have hh := bound W (Nat.succ_ne_zero n)
  rw [h.coeff, norm_div, Complex.norm_natCast, Complex.norm_intCast,
    ← Nat.cast_succ, div_pow, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [mul_assoc, ← pow_add]

lemma Matches.padded (h : Matches W f) {j : ℕ} (hj : j ≠ 0) :
    pad (coeffs f) j = (globalCoeff W j : ℂ) / (j : ℂ) := by
  cases j with
  | zero => exact (hj rfl).elim
  | succ j => exact h.coeff j

lemma Matches.at_good (h : Matches W f) (hg : HasGoodReductionAt W p) :
    Hecke p (apTrace W p) (coeffs f) := by
  intro k
  by_cases hk : k = 0
  · simp [hk, pad]
  have hp := (Fact.out : p.Prime)
  have h0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [h.padded (mul_ne_zero hp.ne_zero hk), h.padded hk, Nat.cast_mul,
    relation hg hk]
  by_cases hd : p ∣ k
  · have he := Nat.mul_div_cancel' hd
    have hd0 : k / p ≠ 0 := right_ne_zero_of_mul (show p * (k / p) ≠ 0 by rwa [he])
    rw [ite_eq_left hd, ite_eq_left hd, h.padded hd0]
    push_cast
    have hh : (k : ℂ) = p * (↑(k / p) : ℂ) := by exact_mod_cast he.symm
    rw [hh]
    have h2 : (↑(k / p) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    field_simp
  rw [ite_eq_right hd, ite_eq_right hd]
  push_cast
  field_simp
  simp

open CuspSigned PeriodLift

variable [NeZero N]

theorem elliptic_with_cubic (h : Matches W f) (hf : Fricke f w) (hw : Sign w) (he : Sign e)
    (hN : ¬ p ∣ N) (hss : HasGoodSupersingularReductionAt W p)
    (hn : apTrace W p ≠ 0) (ι : ℂ →+* ℂ_[p]) :
    let c := if p = 2 then 2 else 1
    let F := cuspTable p (coeffs f) (kappa N) w e N (1 + p ^ c) c
    ∃ V : SeriesPair p,
      Interpolation F ι (apTrace W p) V ∧
      (∀ U, Interpolation F ι (apTrace W p) U → U = V) ∧
      V.1 ≠ 0 ∧ V.2 ≠ 0 ∧
      ∀ c₁ c₂ : ℂ_[p], (c₁ ≠ 0 ∨ c₂ ≠ 0) →
        C c₁ * V.1 + C c₂ * V.2 ≠ 0 := by
  have hp : FrickeInterpolation.Small p (if p = 2 then 2 else 1) := by
    rcases nonzero_supersingular_trace_classification _ _ hss hn with h' | h' <;>
      simp [FrickeInterpolation.Small, h'.1]
  exact CuspSigned.signed_with_cubic hp (canonical hp) hf h.growth
    hw he hN (h.at_good hss.1) hss.2 hn ι

end EulerBounds

end EulerBoundsSection

section WeierstrassSignedSection

open Finset PowerSeries Matrix RationalEuler EulerBounds UpperHalfPlane
open FrickeForms FrickeInterpolation CuspSigned PeriodLift

namespace WeierstrassSigned

variable {p N n : ℕ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
open scoped Classical

theorem local_product (W : WeierstrassCurve ℚ) [W.IsElliptic] {n : ℕ} (hn : n ≠ 0) :
    W.LFunction n = globalCoeff W n := by
  rw [(ratLFunction_isMultiplicative W).multiplicative_factorization _ hn]
  apply Finset.prod_congr n.support_factorization
  intro q hq
  have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  rw [part_eq]
  exact ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W q _

private lemma units_zmod4_eq_one_or_neg_one : ∀ u : (ZMod 4)ˣ, u = 1 ∨ u = -1 := by
  decide

private lemma units_zmod3_eq_one_or_neg_one : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by
  decide

def fromCurve (W : WeierstrassCurve ℚ) (n : ℕ) : ℂ :=
  (W.LFunction (n + 1) : ℂ) / ((n : ℂ) + 1)

variable [Fact p.Prime]

def tame (η : TameDelta p →* ℤ_[p]ˣ) : ℂ := if η (-1) = 1 then 1 else -1

lemma tame_sign (η : TameDelta p →* ℤ_[p]ˣ) : Sign (tame η) := by
  unfold tame
  split <;> simp [Sign]

/-- At `p ∈ {2, 3}`, `TameDelta p` has order `2` and consists strictly of `{1, -1}`, so every tame
character `η : TameDelta p →* G` is uniquely determined by `η (-1)`. -/
lemma tameDelta_eq_one_or_neg_one {W : WeierstrassCurve ℚ}
    (hss : HasGoodSupersingularReductionAt W p) (hne : apTrace W p ≠ 0)
    (u : TameDelta p) : u = 1 ∨ u = -1 := by
  rcases nonzero_supersingular_trace_classification W p hss hne with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact units_zmod4_eq_one_or_neg_one u
  · exact units_zmod3_eq_one_or_neg_one u

def symbols (W : WeierstrassCurve ℚ) (N : ℕ) (w : ℂ)
    (η : TameDelta p →* ℤ_[p]ˣ) : Table p ℂ :=
  let c := if p = 2 then 2 else 1
  cuspTable p (fromCurve W) (kappa N) w (tame η) N (1 + p ^ c) c

variable [NeZero N] {f : S2 N} {w : ℂ}

/-- Internal elliptic-curve bridge lemma connecting `W.LFunction` and a matching weight-2 Fricke
cusp form `f : CuspForm (Gamma0 N) 2` (`¬ p ∣ N`) to `CuspSigned.signed_with_cubic` and
`rigid_sprungLogMatrix_bounded_interpolation_iff`. -/
theorem exceptional_with_cubic
    (hg : HasGoodSupersingularReductionAt W p) (hne : apTrace W p ≠ 0) (hN : ¬ p ∣ N)
    (hw : Sign w) (hf : Fricke f w)
    (hm : ∀ j : ℕ, j ≠ 0 → PowerSeries.coeff j (qExpansion 1 f) = (W.LFunction j : ℂ))
    (η : TameDelta p →* ℤ_[p]ˣ) (ι : ℂ →+* ℂ_[p]) :
    ∃ V : SeriesPair p,
      Interpolation (symbols W N w η) ι (apTrace W p) V ∧
      (∀ U, Interpolation (symbols W N w η) ι (apTrace W p) U → U = V) ∧
      (∀ (α β : ℂ_[p]), α + β = (apTrace W p : ℂ_[p]) → α * β = (p : ℂ_[p]) → α ≠ β →
        (Interpolation (symbols W N w η) ι (apTrace W p) V ↔
          ∃ hB : CuspSigned.Bounded V,
            ∀ (m : ℕ) (v : ZMod (p ^ (m + 1))) (hv : IsUnit v),
              let hs := SignedReciprocity.root_small
                (((FrickeInterpolation.root_char v hv).map_of_injective ι.injective).pow_eq_one)
              ![evalDiscHom hs (boundedFirstToDisc hB),
                  evalDiscHom hs (boundedSecondToDisc hB)] ᵥ*
                  (sprungLogMatrix ℂ_[p] p (apTrace W p) (Fact.out : p.Prime)
                    (padicComplex_norm_p p) hg.2 α β).map (evalDiscHom hs) =
                ![(α⁻¹) ^ (m + 1 + sprungCExp p) *
                    ι (FrickeInterpolation.dft (symbols W N w η (m + 1)) v),
                  (β⁻¹) ^ (m + 1 + sprungCExp p) *
                    ι (FrickeInterpolation.dft (symbols W N w η (m + 1)) v)])) ∧
      V.1 ≠ 0 ∧ V.2 ≠ 0 ∧
      ∀ c₁ c₂ : ℂ_[p], (c₁ ≠ 0 ∨ c₂ ≠ 0) →
        C c₁ * V.1 + C c₂ * V.2 ≠ 0 := by
  have hm' : Matches W f := fun j hj => by rw [hm j hj, local_product W hj]
  have hF : fromCurve W = coeffs f := by
    funext j
    rw [fromCurve, coeffs, hm _ (Nat.succ_ne_zero j)]
  have hsym : symbols W N w η =
      cuspTable p (coeffs f) (kappa N) w (tame η) N
        (1 + p ^ (if p = 2 then 2 else 1)) (if p = 2 then 2 else 1) := by
    unfold symbols
    rw [hF]
  obtain ⟨V, hV, hU, h1, h2, hlin⟩ :=
    elliptic_with_cubic hm' hf hw (tame_sign η) hN hg hne ι
  rw [← hsym] at hV hU
  refine ⟨V, hV, hU, ?_, h1, h2, hlin⟩
  intro α β hsum hprod hdiff
  exact rigid_sprungLogMatrix_bounded_interpolation_iff hg.2 hsum hprod hdiff

end WeierstrassSigned

end WeierstrassSignedSection

end TruthMines.SprungChromaticConjectures
end
