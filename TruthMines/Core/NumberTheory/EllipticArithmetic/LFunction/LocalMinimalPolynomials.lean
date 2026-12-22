module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Minimal Weierstrass local polynomials

Integral variable changes preserve the reduction data of a minimal
Weierstrass equation and hence its Mathlib local polynomial. This
consolidates the former proof in SprungChromaticConjectures.
-/


@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler

open Filter Topology Polynomial NumberField
open WeierstrassCurve WeierstrassCurve.Affine
open IsDiscreteValuationRing IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WithZero Multiplicative
open scoped Classical BigOperators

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

theorem quadratic_splits_iff_exists_root {F : Type*} [Field F] {a b d : F} (ha : a ≠ 0) :
    Splits (C a * X ^ 2 + C b * X - C d) ↔ ∃ x : F, a * x ^ 2 + b * x - d = 0 := by
  let P : F[X] := C a * X ^ 2 + C b * X - C d
  have hdeg : P.degree = 2 := by
    simpa only [P, sub_eq_add_neg, map_neg] using
      (Polynomial.degree_quadratic (a := a) (b := b) (c := -d) ha)
  constructor
  · intro hsp
    have hne : P.degree ≠ 0 := by rw [hdeg]; decide
    obtain ⟨x, hx⟩ := hsp.exists_eval_eq_zero hne
    exact ⟨x, by simpa [P] using hx⟩
  · rintro ⟨x, hx⟩
    exact Splits.of_degree_eq_two (f := P) hdeg (x := x) (by simpa [P] using hx)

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
    have hbc : (CR • W₁.integralModel R).baseChange K = W₂ := calc
      _ = CR.baseChange K • (W₁.integralModel R).baseChange K :=
        (WeierstrassCurve.map_variableChange (W₁.integralModel R) CR (algebraMap R K)).symm
      _ = W₂ := by rw [WeierstrassCurve.baseChange_integralModel_eq, hCR]
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    exact (WeierstrassCurve.baseChange_integralModel_eq R W₂).trans hbc.symm
  have hred : W₂.reduction R = (CR.map (IsLocalRing.residue R)) • (W₁.reduction R) := by
    unfold WeierstrassCurve.reduction
    rw [hIM, ← WeierstrassCurve.map_variableChange]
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

/-- The local polynomial is unchanged when its point-count and reduction-class inputs agree. -/
theorem localPolyBranch_congr {g₁ g₂ s₁ s₂ m₁ m₂ : Prop} {q a₁ a₂ : ℤ}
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

end TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
