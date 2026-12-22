module

public import TruthMines.CyclicCubicTwoPartBsd.Defs
public import TruthMines.CyclicCubicTwoPartBsd.CyclicCubicStructureAndClassOne
public import TruthMines.CyclicCubicTwoPartBsd.CyclicCubicClassGroupAndKummerUnits
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified

/-!
# Global Minimal Models, Local & Global Tamagawa Numbers, and `2`-Adic Torsion Over `CyclicCubicField p`

Establishes the local nonarchimedean reduction, global minimal model, Tamagawa product,
`2`-adic duplication, torsion cardinality, non-CM `j`-invariant, and pairwise non-isomorphism
theorems for `x024Curve.baseChange (CyclicCubicField p)` and
`(x024Twist q).baseChange (CyclicCubicField p)` (`p ≡ 1 (mod 3)` prime, `q ≡ 5 (mod 24)` prime):

* `variableChangePointEquiv`: group isomorphism `(C • W).toAffine.Point ≃+ W.toAffine.Point`
  induced by any Weierstrass coordinate change `C : VariableChange F`.
* `nonsingularReductionSubgroup_coe`, `mem_nonsingularReductionSubgroup_iff`,
  `nonsingularReductionSubgroup_index_eq_of_isMinimal`, and
  `nonsingularReductionSubgroup_index_eq_one_of_hasGoodReduction`: over any discrete valuation ring
  `R` (including residue characteristics `2` and `3`), `nonsingularReductionSet R W_loc` is closed
  under `0`, `-`, and `+`, is invariant across `R`-minimal models, and has index `1` at every place
  of good reduction.
* `isNumberFieldGlobalMinimalModel_x024Curve_cyclicCubic`,
  `isNumberFieldGlobalMinimalModel_x024Twist_cyclicCubic`,
  `x024Twist_j_not_integral_cyclicCubic`, and `x024Twist_not_isomorphic_cyclicCubic`: global
  `𝓞 K_p`-minimality of `E_p` and `E_{p, q}` (`q ≠ p`), non-integrality of `j = 35152 / 9` in
  `𝓞 K_p`, and pairwise `K_p`-non-isomorphism across distinct twist primes `q₁ ≠ q₂`.
* `numberFieldGlobalTamagawa_x024Curve_cyclicCubic` (`8`) and
  `numberFieldGlobalTamagawa_x024Twist_cyclicCubic` (`16`): exact local and global Tamagawa numbers
  over `CyclicCubicField p` when `2, 3` (and `q`) are inert in `K_p`.
* `numberFieldTorsionCard_x024Curve_cyclicCubic` (`8`) and
  `numberFieldTorsionCard_x024Twist_cyclicCubic` (`4`): exact torsion subgroups over
  `CyclicCubicField p` proved via `2`-adic formal-group pole growth on `(K_p)_{(2)}`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField
open IsDiscreteValuationRing IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WithZero
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.CyclicCubicTwoPartBsd

/-! ## Section 1: Weierstrass `VariableChange` Group Isomorphism -/

section VariableChangePointEquiv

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

theorem variableChangeX_left_inv (C : VariableChange F) (x' : F) :
    variableChangeXInv C (variableChangeX C x') = x' := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  unfold variableChangeXInv variableChangeX
  field_simp [hu]
  ring

theorem variableChangeX_right_inv (C : VariableChange F) (x : F) :
    variableChangeX C (variableChangeXInv C x) = x := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  unfold variableChangeX variableChangeXInv
  field_simp [hu]
  ring

theorem variableChangeY_left_inv (C : VariableChange F) (x' y' : F) :
    variableChangeYInv C (variableChangeX C x') (variableChangeY C x' y') = y' := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  unfold variableChangeYInv variableChangeX variableChangeY
  field_simp [hu]
  ring

theorem variableChangeY_right_inv (C : VariableChange F) (x y : F) :
    variableChangeY C (variableChangeXInv C x) (variableChangeYInv C x y) = y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  unfold variableChangeY variableChangeXInv variableChangeYInv
  field_simp [hu]
  ring

theorem variableChange_equation_iff (C : VariableChange F) (W : WeierstrassCurve F) (x' y' : F) :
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

theorem variableChange_nonsingular_iff (C : VariableChange F) (W : WeierstrassCurve F)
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

/-- Forward map on affine nonsingular points `(C • W).toAffine.Point → W.toAffine.Point`. -/
def variableChangePointFun (C : VariableChange F) (W : WeierstrassCurve F) :
    (C • W).toAffine.Point → W.toAffine.Point
  | 0 => 0
  | .some x' y' h => .some (variableChangeX C x') (variableChangeY C x' y')
      ((variableChange_nonsingular_iff C W x' y').mp h)

/-- Inverse map on affine nonsingular points `W.toAffine.Point → (C • W).toAffine.Point`. -/
def variableChangePointInvFun (C : VariableChange F) (W : WeierstrassCurve F) :
    W.toAffine.Point → (C • W).toAffine.Point
  | 0 => 0
  | .some x y h => .some (variableChangeXInv C x) (variableChangeYInv C x y) (by
      rw [variableChange_nonsingular_iff, variableChangeX_right_inv, variableChangeY_right_inv]
      exact h)

theorem variableChangePointFun_left_inv (C : VariableChange F) (W : WeierstrassCurve F)
    (P : (C • W).toAffine.Point) :
    variableChangePointInvFun C W (variableChangePointFun C W P) = P := by
  cases P with
  | zero => rfl
  | some x' y' _ =>
    dsimp only [variableChangePointFun, variableChangePointInvFun]
    congr 1
    · exact variableChangeX_left_inv C x'
    · exact variableChangeY_left_inv C x' y'

theorem variableChangePointFun_right_inv (C : VariableChange F) (W : WeierstrassCurve F)
    (P : W.toAffine.Point) :
    variableChangePointFun C W (variableChangePointInvFun C W P) = P := by
  cases P with
  | zero => rfl
  | some x y _ =>
    dsimp only [variableChangePointFun, variableChangePointInvFun]
    congr 1
    · exact variableChangeX_right_inv C x
    · exact variableChangeY_right_inv C x y

theorem variableChangePointFun_add [DecidableEq F] (C : VariableChange F) (W : WeierstrassCurve F)
    (P Q : (C • W).toAffine.Point) :
    variableChangePointFun C W (P + Q) =
      variableChangePointFun C W P + variableChangePointFun C W Q := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hu_inv : (↑(C.u⁻¹) : F) = (C.u : F)⁻¹ := Units.val_inv_eq_inv_val C.u
  cases P with
  | zero => simp [variableChangePointFun, ← Affine.Point.zero_def]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => simp [variableChangePointFun, ← Affine.Point.zero_def]
    | some x₂ y₂ h₂ =>
      have hnegY : ∀ x y : F,
          variableChangeY C x ((C • W).toAffine.negY x y) =
            W.toAffine.negY (variableChangeX C x) (variableChangeY C x y) := by
        intro x y
        simp only [Affine.negY, variableChangeX, variableChangeY,
          variableChange_a₁, variableChange_a₃, hu_inv]
        field_simp [hu]; ring
      by_cases hx : x₁ = x₂
      · subst hx
        have hX_eq : variableChangeX C x₁ = variableChangeX C x₁ := rfl
        by_cases hy : y₁ = (C • W).toAffine.negY x₁ y₂
        · have hY_eq : variableChangeY C x₁ y₁ =
              W.toAffine.negY (variableChangeX C x₁) (variableChangeY C x₁ y₂) := by
            rw [hy, hnegY]
          rw [Affine.Point.add_of_Y_eq rfl hy]
          dsimp only [variableChangePointFun]
          rw [Affine.Point.add_of_Y_eq hX_eq hY_eq]
        · have hY_ne : variableChangeY C x₁ y₁ ≠
              W.toAffine.negY (variableChangeX C x₁) (variableChangeY C x₁ y₂) := by
            intro hcontra
            apply hy
            rw [← hnegY] at hcontra
            unfold variableChangeY at hcontra
            have hcancel : (C.u : F) ^ 3 * y₁ = (C.u : F) ^ 3 * ((C • W).toAffine.negY x₁ y₂) := by
              linear_combination hcontra
            exact mul_left_cancel₀ (pow_ne_zero 3 hu) hcancel
          have hy_eq : y₁ = y₂ :=
            ((C • W).toAffine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl hy)
          subst hy_eq
          rw [Affine.Point.add_self_of_Y_ne hy]
          dsimp only [variableChangePointFun]
          rw [Affine.Point.add_self_of_Y_ne hY_ne, Affine.Point.some.injEq]
          have hdenom : y₁ - (-y₁ - (C • W).a₁ * x₁ - (C • W).a₃) ≠ 0 := by
            intro hd
            apply hy
            unfold Affine.negY
            linear_combination hd
          have hdenomW : variableChangeY C x₁ y₁ -
              (-variableChangeY C x₁ y₁ - W.a₁ * variableChangeX C x₁ - W.a₃) ≠ 0 := by
            intro hd
            apply hY_ne
            unfold Affine.negY
            linear_combination hd
          have hslope : W.toAffine.slope (variableChangeX C x₁) (variableChangeX C x₁)
              (variableChangeY C x₁ y₁) (variableChangeY C x₁ y₁) =
              (C.u : F) * (C • W).toAffine.slope x₁ x₁ y₁ y₁ + C.s := by
            rw [Affine.slope_of_Y_ne rfl hY_ne, Affine.slope_of_Y_ne rfl hy]
            simp only [Affine.negY]
            have hd1 : y₁ - (-y₁ - (C • W).toAffine.a₁ * x₁ - (C • W).toAffine.a₃) =
                2 * y₁ + (C • W).a₁ * x₁ + (C • W).a₃ := by
              change y₁ - (-y₁ - (C • W).a₁ * x₁ - (C • W).a₃) = _; ring
            have hd2 : variableChangeY C x₁ y₁ -
                (-variableChangeY C x₁ y₁ - W.toAffine.a₁ * variableChangeX C x₁ - W.toAffine.a₃) =
                2 * variableChangeY C x₁ y₁ + W.a₁ * variableChangeX C x₁ + W.a₃ := by
              change variableChangeY C x₁ y₁ -
                (-variableChangeY C x₁ y₁ - W.a₁ * variableChangeX C x₁ - W.a₃) = _; ring
            have hd1_ne : 2 * y₁ + (C • W).a₁ * x₁ + (C • W).a₃ ≠ 0 := by
              rwa [← hd1]
            have hd2_ne : 2 * variableChangeY C x₁ y₁ + W.a₁ * variableChangeX C x₁ + W.a₃ ≠ 0 := by
              rwa [← hd2]
            rw [hd1, hd2]
            change (3 * variableChangeX C x₁ ^ 2 + 2 * W.a₂ * variableChangeX C x₁ + W.a₄ -
                W.a₁ * variableChangeY C x₁ y₁) /
                (2 * variableChangeY C x₁ y₁ + W.a₁ * variableChangeX C x₁ + W.a₃) =
              (C.u : F) * ((3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ -
                (C • W).a₁ * y₁) / (2 * y₁ + (C • W).a₁ * x₁ + (C • W).a₃)) + C.s
            have hden_eq : 2 * variableChangeY C x₁ y₁ + W.a₁ * variableChangeX C x₁ + W.a₃ =
                (C.u : F) ^ 3 * (2 * y₁ + (C • W).a₁ * x₁ + (C • W).a₃) := by
              simp only [variableChangeX, variableChangeY, variableChange_a₁, variableChange_a₃,
                hu_inv]
              field_simp [hu]; ring
            have hnum_eq : 3 * variableChangeX C x₁ ^ 2 + 2 * W.a₂ * variableChangeX C x₁ + W.a₄ -
                W.a₁ * variableChangeY C x₁ y₁ =
                (C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) +
                  (C.u : F) ^ 3 * C.s * (2 * y₁ + (C • W).a₁ * x₁ + (C • W).a₃) := by
              simp only [variableChangeX, variableChangeY, variableChange_a₁, variableChange_a₂,
                variableChange_a₃, variableChange_a₄, hu_inv]
              field_simp [hu]; ring
            rw [hnum_eq, hden_eq]
            set N := 3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁
            set D := 2 * y₁ + (C • W).a₁ * x₁ + (C • W).a₃
            have hD : D ≠ 0 := hd1_ne
            field_simp [hu, hD]
          refine ⟨?_, ?_⟩
          · rw [Affine.addX, hslope, Affine.addX]
            simp only [variableChangeX, variableChange_a₁, variableChange_a₂, hu_inv]
            field_simp [hu]; ring
          · rw [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, hslope,
              Affine.addY, Affine.negAddY, Affine.negY, Affine.addX]
            simp only [variableChangeX, variableChangeY, variableChange_a₁, variableChange_a₂,
              variableChange_a₃, hu_inv]
            field_simp [hu]; ring
      · have hX_ne : variableChangeX C x₁ ≠ variableChangeX C x₂ := by
          intro hcontra
          apply hx
          unfold variableChangeX at hcontra
          exact mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hcontra)
        rw [Affine.Point.add_of_X_ne hx]
        dsimp only [variableChangePointFun]
        rw [Affine.Point.add_of_X_ne hX_ne, Affine.Point.some.injEq]
        have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        have hsub_u : (C.u : F) ^ 2 * x₁ - (C.u : F) ^ 2 * x₂ ≠ 0 := by
          intro h0
          exact hsub (mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination h0))
        have hslope : W.toAffine.slope (variableChangeX C x₁) (variableChangeX C x₂)
            (variableChangeY C x₁ y₁) (variableChangeY C x₂ y₂) =
            (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
          rw [Affine.slope_of_X_ne hX_ne, Affine.slope_of_X_ne hx]
          have hdx : variableChangeX C x₁ - variableChangeX C x₂ =
              (C.u : F) ^ 2 * x₁ - (C.u : F) ^ 2 * x₂ := by
            unfold variableChangeX; ring
          rw [hdx]
          unfold variableChangeY
          field_simp [hu, hsub, hsub_u]
          ring
        refine ⟨?_, ?_⟩
        · rw [Affine.addX, hslope, Affine.addX]
          simp only [variableChangeX, variableChange_a₁, variableChange_a₂, hu_inv]
          field_simp [hu]; ring
        · rw [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, hslope,
            Affine.addY, Affine.negAddY, Affine.negY, Affine.addX]
          simp only [variableChangeX, variableChangeY, variableChange_a₁, variableChange_a₂,
            variableChange_a₃, hu_inv]
          field_simp [hu]; ring

/-- Group isomorphism `(C • W).toAffine.Point ≃+ W.toAffine.Point` induced by `C : VariableChange F`. -/
def variableChangePointEquiv [DecidableEq F] (C : VariableChange F) (W : WeierstrassCurve F) :
    (C • W).toAffine.Point ≃+ W.toAffine.Point where
  toFun := variableChangePointFun C W
  invFun := variableChangePointInvFun C W
  left_inv := variableChangePointFun_left_inv C W
  right_inv := variableChangePointFun_right_inv C W
  map_add' := variableChangePointFun_add C W

end VariableChangePointEquiv

/-! ## Section 2: Chord-and-Tangent Subgroup Closure and DVR Minimal-Model Invariance -/

section LocalNonsingularReductionSubgroup

open Multiplicative

private theorem zm0_one_lt_iff_toAdd_pos {u : Multiplicative ℤ} :
    (1 : ℤᵐ⁰) < (u : ℤᵐ⁰) ↔ 0 < Multiplicative.toAdd u := by
  change ((1 : Multiplicative ℤ) : ℤᵐ⁰) < (u : ℤᵐ⁰) ↔ _
  rw [WithZero.coe_lt_coe]
  rfl

private theorem zm0_coe_lt_coe_iff {u w : Multiplicative ℤ} :
    (u : ℤᵐ⁰) < (w : ℤᵐ⁰) ↔ Multiplicative.toAdd u < Multiplicative.toAdd w := by
  rw [WithZero.coe_lt_coe]
  rfl

private theorem zm0_coe_eq_coe_iff {u w : Multiplicative ℤ} :
    (u : ℤᵐ⁰) = (w : ℤᵐ⁰) ↔ Multiplicative.toAdd u = Multiplicative.toAdd w := by
  rw [WithZero.coe_inj]
  exact Multiplicative.toAdd.injective.eq_iff.symm

private theorem zm0_pow_two_lt_pow_three {a : ℤᵐ⁰} (ha : 1 < a) : a ^ 2 < a ^ 3 := by
  cases a with
  | zero => exact absurd ha (not_lt_of_ge zero_le)
  | coe u =>
    have hu : 0 < Multiplicative.toAdd u := zm0_one_lt_iff_toAdd_pos.mp ha
    change ((u ^ 2 : Multiplicative ℤ) : ℤᵐ⁰) < ((u ^ 3 : Multiplicative ℤ) : ℤᵐ⁰)
    rw [zm0_coe_lt_coe_iff, toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul]
    omega

private theorem zm0_lt_pow_two {a : ℤᵐ⁰} (ha : 1 < a) : a < a ^ 2 := by
  cases a with
  | zero => exact absurd ha (not_lt_of_ge zero_le)
  | coe u =>
    have hu : 0 < Multiplicative.toAdd u := zm0_one_lt_iff_toAdd_pos.mp ha
    change (u : ℤᵐ⁰) < ((u ^ 2 : Multiplicative ℤ) : ℤᵐ⁰)
    rw [zm0_coe_lt_coe_iff, toAdd_pow, nsmul_eq_mul]
    omega

private theorem zm0_lt_pow_three {a : ℤᵐ⁰} (ha : 1 < a) : a < a ^ 3 :=
  (zm0_lt_pow_two ha).trans (zm0_pow_two_lt_pow_three ha)

private theorem zm0_formal_bounds {vx vy : ℤᵐ⁰} (hx : 1 < vx) (heq : vy ^ 2 = vx ^ 3) :
    1 < vy ∧ vx < vy ∧ vy < vx ^ 2 ∧ vx * vy < vx ^ 3 := by
  cases vx with
  | zero => exact absurd hx (not_lt_of_ge zero_le)
  | coe ux =>
    have hux : 0 < Multiplicative.toAdd ux := zm0_one_lt_iff_toAdd_pos.mp hx
    cases vy with
    | zero =>
      change (0 : ℤᵐ⁰) ^ 2 = ((ux ^ 3 : Multiplicative ℤ) : ℤᵐ⁰) at heq
      rw [zero_pow (by decide : 2 ≠ 0)] at heq
      exact absurd heq.symm WithZero.coe_ne_zero
    | coe uy =>
      change ((uy ^ 2 : Multiplicative ℤ) : ℤᵐ⁰) = ((ux ^ 3 : Multiplicative ℤ) : ℤᵐ⁰) at heq
      rw [zm0_coe_eq_coe_iff, toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul] at heq
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [zm0_one_lt_iff_toAdd_pos]; omega
      · rw [zm0_coe_lt_coe_iff]; omega
      · change (uy : ℤᵐ⁰) < ((ux ^ 2 : Multiplicative ℤ) : ℤᵐ⁰)
        rw [zm0_coe_lt_coe_iff, toAdd_pow, nsmul_eq_mul]; omega
      · change ((ux * uy : Multiplicative ℤ) : ℤᵐ⁰) < ((ux ^ 3 : Multiplicative ℤ) : ℤᵐ⁰)
        rw [zm0_coe_lt_coe_iff, toAdd_mul, toAdd_pow, nsmul_eq_mul]; omega

private theorem zm0_mul_le_of_le_one_left {a b c : ℤᵐ⁰} (ha : a ≤ 1) (hb : b ≤ c) :
    a * b ≤ c := by
  calc a * b ≤ 1 * c := mul_le_mul' ha hb
    _ = c := one_mul c

private theorem zm0_lt_one_of_mul_lt {d x : ℤᵐ⁰} (hd : d ≠ 0) (h : d * x < d) : x < 1 := by
  cases d with
  | zero => exact absurd rfl hd
  | coe ud =>
    cases x with
    | zero => exact zero_lt_one
    | coe ux =>
      change ((ud * ux : Multiplicative ℤ) : ℤᵐ⁰) < (ud : ℤᵐ⁰) at h
      change (ux : ℤᵐ⁰) < ((1 : Multiplicative ℤ) : ℤᵐ⁰)
      rw [zm0_coe_lt_coe_iff, toAdd_mul] at h
      rw [zm0_coe_lt_coe_iff, toAdd_one]
      omega

private theorem zm0_one_lt_div {a b : ℤᵐ⁰} (ha : a = 1) (hb0 : b ≠ 0) (hb : b < 1) :
    1 < a / b := by
  subst ha
  cases b with
  | zero => exact absurd rfl hb0
  | coe ub =>
    change (ub : ℤᵐ⁰) < ((1 : Multiplicative ℤ) : ℤᵐ⁰) at hb
    rw [zm0_coe_lt_coe_iff, toAdd_one] at hb
    change ((1 : Multiplicative ℤ) : ℤᵐ⁰) < ((1 / ub : Multiplicative ℤ) : ℤᵐ⁰)
    rw [zm0_coe_lt_coe_iff, toAdd_one, toAdd_div, toAdd_one]
    omega

private theorem val_add_eq_left_of_lt {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) {x y : F}
    (h : v y < v x) : v (x + y) = v x := by
  apply le_antisymm
  · exact (v.map_add x y).trans (max_le le_rfl h.le)
  · by_contra hnot
    have hlt : v (x + y) < v x := lt_of_not_ge hnot
    have hx_eq : x = (x + y) - y := by ring
    have hle : v x ≤ max (v (x + y)) (v y) := by
      conv_lhs => rw [hx_eq]
      exact v.map_sub (x + y) y
    exact not_lt_of_ge hle (max_lt hlt h)

private theorem val_sub_eq_left_of_lt {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) {x y : F}
    (h : v y < v x) : v (x - y) = v x := by
  rw [sub_eq_add_neg]
  exact val_add_eq_left_of_lt v (by rwa [v.map_neg])

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private theorem dvr_mem_range_iff_val_le_one (z : K) :
    (∃ z₀ : R, algebraMap R K z₀ = z) ↔
      valuation K (IsDiscreteValuationRing.maximalIdeal R) z ≤ 1 := by
  constructor
  · rintro ⟨z₀, rfl⟩
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) z₀
  · exact IsDiscreteValuationRing.exists_lift_of_le_one

private theorem dvr_not_mem_range_iff_one_lt_val (z : K) :
    (¬ ∃ z₀ : R, algebraMap R K z₀ = z) ↔
      1 < valuation K (IsDiscreteValuationRing.maximalIdeal R) z := by
  rw [dvr_mem_range_iff_val_le_one, not_le]

private theorem dvr_residue_eq_zero_iff_val_lt_one (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (x₀ : R) :
    IsLocalRing.residue R x₀ = 0 ↔
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K x₀) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  exact (valuation_lt_one_iff_mem (K := K) (IsDiscreteValuationRing.maximalIdeal R) x₀).symm

private theorem dvr_residue_eq_iff_val_sub_lt_one (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (x₀ y₀ : R) :
    IsLocalRing.residue R x₀ = IsLocalRing.residue R y₀ ↔
      valuation K (IsDiscreteValuationRing.maximalIdeal R)
        (algebraMap R K x₀ - algebraMap R K y₀) < 1 := by
  rw [← sub_eq_zero, ← map_sub, dvr_residue_eq_zero_iff_val_lt_one R K, map_sub]

private theorem dvr_exists_lift_div_of_residue_ne_zero (a₀ b₀ : R)
    (hb : IsLocalRing.residue R b₀ ≠ 0) :
    ∃ q₀ : R,
      algebraMap R K q₀ = algebraMap R K a₀ / algebraMap R K b₀ ∧
        IsLocalRing.residue R q₀ = IsLocalRing.residue R a₀ / IsLocalRing.residue R b₀ := by
  have hb_not_mem : b₀ ∉ IsLocalRing.maximalIdeal R := by
    rwa [← IsLocalRing.residue_eq_zero_iff]
  have hb_unit : IsUnit b₀ := IsLocalRing.notMem_maximalIdeal.mp hb_not_mem
  let u_b : Rˣ := hb_unit.unit
  have hub_val : (u_b : R) = b₀ := IsUnit.unit_spec hb_unit
  let q₀ : R := a₀ * (↑u_b⁻¹ : R)
  have hmul_R : q₀ * b₀ = a₀ := by
    dsimp [q₀]
    rw [mul_assoc, ← hub_val, Units.inv_mul, mul_one]
  have hb_K_ne : algebraMap R K b₀ ≠ 0 := by
    intro h0
    apply hb
    have h1 : b₀ = 0 := IsFractionRing.injective R K (h0.trans (map_zero _).symm)
    rw [h1, map_zero]
  refine ⟨q₀, ?_, ?_⟩
  · apply eq_div_of_mul_eq hb_K_ne
    rw [← map_mul, hmul_R]
  · apply eq_div_of_mul_eq hb
    rw [← map_mul, hmul_R]

private theorem dvr_val_poly_le_one {W_loc : WeierstrassCurve K}
    [WeierstrassCurve.IsIntegral R W_loc] (x₀ : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K x₀) ≤ 1 :=
  valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) x₀

/-- On an `R`-integral Weierstrass curve `W_loc`, any affine point `(x, y)` whose `x`-coordinate
lies in `R` also has its `y`-coordinate in `R`. -/
theorem exists_integral_y_of_integral_x {W_loc : WeierstrassCurve K}
    [WeierstrassCurve.IsIntegral R W_loc] {x y : K}
    (heq : W_loc.toAffine.Equation x y) (hx : ∃ x₀ : R, algebraMap R K x₀ = x) :
    ∃ y₀ : R, algebraMap R K y₀ = y := by
  rw [dvr_mem_range_iff_val_le_one]
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  obtain ⟨x₀, rfl⟩ := hx
  let I := W_loc.integralModel R
  have ha₁ : algebraMap R K I.a₁ = W_loc.a₁ := integralModel_a₁_eq R W_loc
  have ha₂ : algebraMap R K I.a₂ = W_loc.a₂ := integralModel_a₂_eq R W_loc
  have ha₃ : algebraMap R K I.a₃ = W_loc.a₃ := integralModel_a₃_eq R W_loc
  have ha₄ : algebraMap R K I.a₄ = W_loc.a₄ := integralModel_a₄_eq R W_loc
  have ha₆ : algebraMap R K I.a₆ = W_loc.a₆ := integralModel_a₆_eq R W_loc
  by_contra hnot
  have hy_gt1 : 1 < v y := lt_of_not_ge hnot
  have hy_lt_sq : v y < v y ^ 2 := zm0_lt_pow_two hy_gt1
  have hrhs_le1 : v (algebraMap R K x₀ ^ 3 + W_loc.a₂ * algebraMap R K x₀ ^ 2 +
      W_loc.a₄ * algebraMap R K x₀ + W_loc.a₆) ≤ 1 := by
    have hmap : algebraMap R K (x₀ ^ 3 + I.a₂ * x₀ ^ 2 + I.a₄ * x₀ + I.a₆) =
        algebraMap R K x₀ ^ 3 + W_loc.a₂ * algebraMap R K x₀ ^ 2 +
          W_loc.a₄ * algebraMap R K x₀ + W_loc.a₆ := by
      simp only [map_add, map_mul, map_pow, ha₂, ha₄, ha₆]
    rw [← hmap]
    exact valuation_le_one _ _
  have hlin_lt : v ((W_loc.a₁ * algebraMap R K x₀ + W_loc.a₃) * y) < v (y ^ 2) := by
    rw [v.map_mul, v.map_pow]
    have hc_le1 : v (W_loc.a₁ * algebraMap R K x₀ + W_loc.a₃) ≤ 1 := by
      have hmap : algebraMap R K (I.a₁ * x₀ + I.a₃) =
          W_loc.a₁ * algebraMap R K x₀ + W_loc.a₃ := by
        simp only [map_add, map_mul, ha₁, ha₃]
      rw [← hmap]; exact valuation_le_one _ _
    exact (zm0_mul_le_of_le_one_left hc_le1 le_rfl).trans_lt hy_lt_sq
  have hlhs_eq : v (y ^ 2 + W_loc.a₁ * algebraMap R K x₀ * y + W_loc.a₃ * y) = v y ^ 2 := by
    have hrew : y ^ 2 + W_loc.a₁ * algebraMap R K x₀ * y + W_loc.a₃ * y =
        y ^ 2 + (W_loc.a₁ * algebraMap R K x₀ + W_loc.a₃) * y := by ring
    rw [hrew, val_add_eq_left_of_lt v hlin_lt, v.map_pow]
  have heq' := (W_loc.toAffine.equation_iff (algebraMap R K x₀) y).mp heq
  have hv_eq : v y ^ 2 ≤ 1 := by
    rw [← hlhs_eq, heq']
    exact hrhs_le1
  exact not_lt_of_ge hv_eq (hy_gt1.trans hy_lt_sq)

/-- On an `R`-integral Weierstrass curve `W_loc`, any formal-group affine point `(x, y)` with
`1 < v(x)` satisfies `v(y)² = v(x)³` (hence `1 < v(x) < v(y) < v(x)²`). -/
theorem formal_point_val_y_sq_eq_x_cube {W_loc : WeierstrassCurve K}
    [WeierstrassCurve.IsIntegral R W_loc] {x y : K}
    (heq : W_loc.toAffine.Equation x y)
    (hx : 1 < valuation K (IsDiscreteValuationRing.maximalIdeal R) x) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) y ^ 2 =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) x ^ 3 := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have ha₁ : v W_loc.a₁ ≤ 1 := by
    rw [← integralModel_a₁_eq R W_loc]; exact valuation_le_one _ _
  have ha₂ : v W_loc.a₂ ≤ 1 := by
    rw [← integralModel_a₂_eq R W_loc]; exact valuation_le_one _ _
  have ha₃ : v W_loc.a₃ ≤ 1 := by
    rw [← integralModel_a₃_eq R W_loc]; exact valuation_le_one _ _
  have ha₄ : v W_loc.a₄ ≤ 1 := by
    rw [← integralModel_a₄_eq R W_loc]; exact valuation_le_one _ _
  have ha₆ : v W_loc.a₆ ≤ 1 := by
    rw [← integralModel_a₆_eq R W_loc]; exact valuation_le_one _ _
  have hx2_lt_x3 : v x ^ 2 < v x ^ 3 := zm0_pow_two_lt_pow_three hx
  have hx_lt_x3 : v x < v x ^ 3 := zm0_lt_pow_three hx
  have h1_lt_x3 : (1 : ℤᵐ⁰) < v x ^ 3 := hx.trans hx_lt_x3
  have hrhs_tail : v (W_loc.a₂ * x ^ 2 + W_loc.a₄ * x + W_loc.a₆) < v (x ^ 3) := by
    rw [v.map_pow]
    refine ((v.map_add _ _).trans (max_le_max_right _ (v.map_add _ _))).trans_lt ?_
    refine max_lt (max_lt ?_ ?_) (ha₆.trans_lt h1_lt_x3)
    · rw [v.map_mul, v.map_pow]
      exact (zm0_mul_le_of_le_one_left ha₂ le_rfl).trans_lt hx2_lt_x3
    · rw [v.map_mul]
      exact (zm0_mul_le_of_le_one_left ha₄ le_rfl).trans_lt hx_lt_x3
  have hrhs_val : v (x ^ 3 + W_loc.a₂ * x ^ 2 + W_loc.a₄ * x + W_loc.a₆) = v x ^ 3 := by
    have hrew : x ^ 3 + W_loc.a₂ * x ^ 2 + W_loc.a₄ * x + W_loc.a₆ =
        x ^ 3 + (W_loc.a₂ * x ^ 2 + W_loc.a₄ * x + W_loc.a₆) := by ring
    rw [hrew, val_add_eq_left_of_lt v hrhs_tail, v.map_pow]
  have heq' := (W_loc.toAffine.equation_iff x y).mp heq
  have hx_lt_y : v x < v y := by
    by_contra hle
    have hy_le_x : v y ≤ v x := le_of_not_gt hle
    have hlhs_le : v (y ^ 2 + W_loc.a₁ * x * y + W_loc.a₃ * y) ≤ v x ^ 2 := by
      refine ((v.map_add _ _).trans (max_le_max_right _ (v.map_add _ _))).trans
        (max_le (max_le ?_ ?_) ?_)
      · rw [v.map_pow]; exact pow_le_pow_left' hy_le_x 2
      · rw [v.map_mul, v.map_mul, sq]
        exact mul_le_mul' (zm0_mul_le_of_le_one_left ha₁ le_rfl) hy_le_x
      · rw [v.map_mul]
        exact (zm0_mul_le_of_le_one_left ha₃ hy_le_x).trans (zm0_lt_pow_two hx).le
    have hv_eq : v x ^ 3 ≤ v x ^ 2 := by
      rw [← hrhs_val, ← heq']
      exact hlhs_le
    exact not_lt_of_ge hv_eq hx2_lt_x3
  have hlhs_tail : v ((W_loc.a₁ * x + W_loc.a₃) * y) < v (y ^ 2) := by
    rw [v.map_mul, v.map_pow, sq]
    have hc_le_x : v (W_loc.a₁ * x + W_loc.a₃) ≤ v x := by
      refine (v.map_add _ _).trans (max_le ?_ (ha₃.trans hx.le))
      rw [v.map_mul]; exact zm0_mul_le_of_le_one_left ha₁ le_rfl
    have hy_ne0 : v y ≠ 0 := fun h0 ↦ absurd (hx.trans hx_lt_y) (by rw [h0]; exact not_lt_of_ge zero_le)
    cases hvx : v x with
    | zero => exact absurd hx (by rw [hvx]; exact not_lt_of_ge zero_le)
    | coe ux =>
      cases hvy : v y with
      | zero => exact absurd hvy hy_ne0
      | coe uy =>
        have hlt_u : (ux : ℤᵐ⁰) < (uy : ℤᵐ⁰) := by rwa [← hvx, ← hvy]
        have hle1 : v (W_loc.a₁ * x + W_loc.a₃) * (uy : ℤᵐ⁰) ≤ (ux : ℤᵐ⁰) * (uy : ℤᵐ⁰) :=
          mul_le_mul' (hvx ▸ hc_le_x) le_rfl
        refine hle1.trans_lt ?_
        change ((ux * uy : Multiplicative ℤ) : ℤᵐ⁰) < ((uy * uy : Multiplicative ℤ) : ℤᵐ⁰)
        rw [zm0_coe_lt_coe_iff] at hlt_u ⊢
        rw [toAdd_mul, toAdd_mul]
        omega
  have hlhs_val : v (y ^ 2 + W_loc.a₁ * x * y + W_loc.a₃ * y) = v y ^ 2 := by
    have hrew : y ^ 2 + W_loc.a₁ * x * y + W_loc.a₃ * y =
        y ^ 2 + (W_loc.a₁ * x + W_loc.a₃) * y := by ring
    rw [hrew, val_add_eq_left_of_lt v hlhs_tail, v.map_pow]
  rw [← hlhs_val, heq', hrhs_val]

private theorem reduction_equation_of_lifts {W_loc : WeierstrassCurve K}
    [WeierstrassCurve.IsMinimal R W_loc] {x y : K}
    (heq : W_loc.toAffine.Equation x y) {x₀ y₀ : R}
    (hx₀ : algebraMap R K x₀ = x) (hy₀ : algebraMap R K y₀ = y) :
    (W_loc.reduction R).toAffine.Equation
      (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀) := by
  have heq_R : (W_loc.integralModel R).toAffine.Equation x₀ y₀ := by
    rw [WeierstrassCurve.Affine.equation_iff]
    apply IsFractionRing.injective R K
    simp only [map_add, map_mul, map_pow, hx₀, hy₀,
      integralModel_a₁_eq R W_loc, integralModel_a₂_eq R W_loc,
      integralModel_a₃_eq R W_loc, integralModel_a₄_eq R W_loc,
      integralModel_a₆_eq R W_loc]
    exact (W_loc.toAffine.equation_iff x y).mp heq
  exact heq_R.map (IsLocalRing.residue R)

private theorem unified_slope_of_Y_ne_negY {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hy : y₁ ≠ W.toAffine.negY x₂ y₂) :
    W.toAffine.slope x₁ x₂ y₁ y₂ =
      (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) /
        (y₁ + y₂ + W.a₁ * x₂ + W.a₃) := by
  have hden_ne : y₁ + y₂ + W.a₁ * x₂ + W.a₃ ≠ 0 := by
    intro h0
    apply hy
    unfold WeierstrassCurve.Affine.negY
    linear_combination h0
  by_cases hx : x₁ = x₂
  · have hy_eq : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx; subst hy_eq
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    congr 1
    · change 3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ = _; ring
    · unfold WeierstrassCurve.Affine.negY; change y₁ - (-y₁ - W.a₁ * x₁ - W.a₃) = _; ring
  · rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hx_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [div_eq_div_iff hx_ne hden_ne]
    have heq₁ := (W.toAffine.equation_iff' x₁ y₁).mp h₁
    have heq₂ := (W.toAffine.equation_iff' x₂ y₂).mp h₂
    linear_combination heq₁ - heq₂

/-- **Mixed Formal-Group + Integral Addition Lemma**:
Adding a formal-group point `P₁ = Point.some x₁ y₁ h₁` (`1 < v(x₁)`) to an `R`-integral affine
point `Q = Point.some x₂ y₂ h₂` (`x₂ ∈ range (algebraMap R K)`) produces an `R`-integral affine
point `Point.some x₃ y₃ h₃` congruent to `Q` modulo the maximal ideal (`v(x₃ - x₂) < 1` and
`v(y₃ - y₂) < 1`). -/
private theorem formal_add_integral_val_sub_lt_one {W_loc : WeierstrassCurve K}
    [DecidableEq K] [WeierstrassCurve.IsIntegral R W_loc]
    {x₁ y₁ x₂ y₂ : K}
    {h₁ : W_loc.toAffine.Nonsingular x₁ y₁} {h₂ : W_loc.toAffine.Nonsingular x₂ y₂}
    (hx₁ : 1 < valuation K (IsDiscreteValuationRing.maximalIdeal R) x₁)
    (hx₂ : ∃ x₂₀ : R, algebraMap R K x₂₀ = x₂) :
    ∃ (x₃ y₃ : K) (h₃ : W_loc.toAffine.Nonsingular x₃ y₃),
      Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some x₃ y₃ h₃ ∧
        valuation K (IsDiscreteValuationRing.maximalIdeal R) (x₃ - x₂) < 1 ∧
        valuation K (IsDiscreteValuationRing.maximalIdeal R) (y₃ - y₂) < 1 := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  obtain ⟨y₂₀, hy₂₀⟩ := exists_integral_y_of_integral_x R h₂.1 hx₂
  obtain ⟨x₂₀, hx₂₀⟩ := hx₂
  have hv_x₂ : v x₂ ≤ 1 := hx₂₀ ▸ valuation_le_one _ x₂₀
  have hv_y₂ : v y₂ ≤ 1 := hy₂₀ ▸ valuation_le_one _ y₂₀
  have hx_ne : x₁ ≠ x₂ := by
    intro heq; rw [heq] at hx₁; exact not_lt_of_ge hv_x₂ hx₁
  have hx_sub_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx_ne
  have hv_sub_eq : v (x₁ - x₂) = v x₁ := val_sub_eq_left_of_lt v (hv_x₂.trans_lt hx₁)
  have hvy₁_sq : v y₁ ^ 2 = v x₁ ^ 3 := formal_point_val_y_sq_eq_x_cube R h₁.1 hx₁
  obtain ⟨hvy₁_gt1, hvx_lt_vy, hvy_lt_vx2, hvxy_lt_vx3⟩ := zm0_formal_bounds hx₁ hvy₁_sq
  have hvx₁_ne0 : v x₁ ≠ 0 := fun h0 ↦ absurd hx₁ (by rw [h0]; exact not_lt_of_ge zero_le)
  set L : K := W_loc.toAffine.slope x₁ x₂ y₁ y₂
  have hL_eq : L = (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hx_ne
  set x₃ : K := W_loc.toAffine.addX x₁ x₂ L
  set y₃ : K := W_loc.toAffine.addY x₁ x₂ y₁ L
  have hns₃ : W_loc.toAffine.Nonsingular x₃ y₃ :=
    W_loc.toAffine.nonsingular_add h₁ h₂ (fun h ↦ hx_ne h.1)
  have hsum_eq : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some x₃ y₃ hns₃ :=
    Point.add_of_X_ne hx_ne
  let I := W_loc.integralModel R
  have ha₁ : algebraMap R K I.a₁ = W_loc.a₁ := integralModel_a₁_eq R W_loc
  have ha₂ : algebraMap R K I.a₂ = W_loc.a₂ := integralModel_a₂_eq R W_loc
  have ha₃ : algebraMap R K I.a₃ = W_loc.a₃ := integralModel_a₃_eq R W_loc
  have ha₄ : algebraMap R K I.a₄ = W_loc.a₄ := integralModel_a₄_eq R W_loc
  have ha₆ : algebraMap R K I.a₆ = W_loc.a₆ := integralModel_a₆_eq R W_loc
  have heq₁ := (W_loc.toAffine.equation_iff' x₁ y₁).mp h₁.1
  have heq₂ := (W_loc.toAffine.equation_iff' x₂ y₂).mp h₂.1
  -- Step A: `v (x₃ - x₂) < 1`:
  let D₀_R : R := -x₂₀ ^ 3 - I.a₃ * y₂₀ + I.a₄ * x₂₀ + 2 * I.a₆
  let Dₓ_R : R := 3 * x₂₀ ^ 2 + 2 * I.a₂ * x₂₀ - I.a₁ * y₂₀ + I.a₄
  let Dᵧ_R : R := -2 * y₂₀ - I.a₁ * x₂₀ - I.a₃
  have hx₃_id : (x₁ - x₂) ^ 2 * (x₃ - x₂) =
      algebraMap R K D₀_R + algebraMap R K Dₓ_R * x₁ + algebraMap R K Dᵧ_R * y₁ := by
    dsimp [x₃, WeierstrassCurve.Affine.addX, D₀_R, Dₓ_R, Dᵧ_R]
    rw [hL_eq]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
      ha₁, ha₂, ha₃, ha₄, ha₆, hx₂₀, hy₂₀]
    field_simp [hx_sub_ne]
    linear_combination heq₁ + heq₂
  have hv_x₃_num : v ((x₁ - x₂) ^ 2 * (x₃ - x₂)) < v x₁ ^ 2 := by
    rw [hx₃_id]
    have h1_lt_vx2 : (1 : ℤᵐ⁰) < v x₁ ^ 2 := hx₁.trans (zm0_lt_pow_two hx₁)
    refine ((v.map_add _ _).trans (max_le_max_right _ (v.map_add _ _))).trans_lt ?_
    refine max_lt (max_lt ?_ ?_) ?_
    · exact (valuation_le_one _ D₀_R).trans_lt h1_lt_vx2
    · rw [v.map_mul]
      exact (zm0_mul_le_of_le_one_left (valuation_le_one _ Dₓ_R) le_rfl).trans_lt
        (zm0_lt_pow_two hx₁)
    · rw [v.map_mul]
      exact (zm0_mul_le_of_le_one_left (valuation_le_one _ Dᵧ_R) le_rfl).trans_lt hvy_lt_vx2
  have hv_x₃_lt1 : v (x₃ - x₂) < 1 := by
    rw [v.map_mul, v.map_pow, hv_sub_eq] at hv_x₃_num
    exact zm0_lt_one_of_mul_lt (pow_ne_zero 2 hvx₁_ne0) hv_x₃_num
  -- Step B: `v (y₃ - y₂) < 1`:
  let E₀_R : R :=
    I.a₁ * I.a₄ * x₂₀ ^ 2 + 3 * I.a₁ * I.a₆ * x₂₀ - I.a₂ * I.a₃ * x₂₀ ^ 2 +
      I.a₃ ^ 2 * y₂₀ - I.a₃ * I.a₄ * x₂₀ + I.a₄ * x₂₀ * y₂₀ + 4 * I.a₆ * y₂₀ + x₂₀ ^ 3 * y₂₀
  let Eₓ_R : R :=
    I.a₁ * I.a₂ * x₂₀ ^ 2 + 2 * I.a₁ * I.a₃ * y₂₀ - 3 * I.a₁ * I.a₆ + 2 * I.a₂ * x₂₀ * y₂₀ +
      I.a₃ * I.a₄ - 3 * I.a₃ * x₂₀ ^ 2 + 3 * I.a₄ * y₂₀ - 3 * x₂₀ ^ 2 * y₂₀
  let Eᵧ_R : R :=
    -I.a₁ ^ 2 * x₂₀ ^ 2 - 2 * I.a₁ * I.a₃ * x₂₀ - I.a₁ * x₂₀ * y₂₀ - 2 * I.a₂ * x₂₀ ^ 2 -
      I.a₃ ^ 2 - 3 * I.a₄ * x₂₀ - 4 * I.a₆ - x₂₀ ^ 3
  let Eₓ₂_R : R :=
    I.a₁ ^ 2 * y₂₀ - I.a₁ * I.a₂ * x₂₀ - I.a₁ * I.a₄ + I.a₂ * I.a₃ + 2 * I.a₂ * y₂₀ +
      3 * I.a₃ * x₂₀ + 6 * x₂₀ * y₂₀
  let Eₓᵧ_R : R := I.a₁ * y₂₀ - 2 * I.a₂ * x₂₀ - I.a₄ - 3 * x₂₀ ^ 2
  have hy₃_id : (x₁ - x₂) ^ 3 * (y₃ - y₂) =
      algebraMap R K E₀_R + algebraMap R K Eₓ_R * x₁ + algebraMap R K Eᵧ_R * y₁ +
        algebraMap R K Eₓ₂_R * x₁ ^ 2 + algebraMap R K Eₓᵧ_R * (x₁ * y₁) := by
    dsimp [y₃, x₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, E₀_R, Eₓ_R, Eᵧ_R, Eₓ₂_R, Eₓᵧ_R]
    rw [hL_eq]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
      ha₁, ha₂, ha₃, ha₄, ha₆, hx₂₀, hy₂₀]
    field_simp [hx_sub_ne]
    linear_combination
      (-W_loc.a₁ * x₁ + 2 * W_loc.a₁ * x₂ + W_loc.a₃ - y₁ + 3 * y₂) * heq₁ +
      (-2 * W_loc.a₁ * x₁ + W_loc.a₁ * x₂ - W_loc.a₃ - 3 * y₁ + y₂) * heq₂
  have hv_y₃_num : v ((x₁ - x₂) ^ 3 * (y₃ - y₂)) < v x₁ ^ 3 := by
    rw [hy₃_id]
    have hx2_lt_x3 : v x₁ ^ 2 < v x₁ ^ 3 := zm0_pow_two_lt_pow_three hx₁
    have hx_lt_x3 : v x₁ < v x₁ ^ 3 := zm0_lt_pow_three hx₁
    have h1_lt_x3 : (1 : ℤᵐ⁰) < v x₁ ^ 3 := hx₁.trans hx_lt_x3
    have hy_lt_x3 : v y₁ < v x₁ ^ 3 := hvy_lt_vx2.trans hx2_lt_x3
    have hadd5 :
        v (algebraMap R K E₀_R + algebraMap R K Eₓ_R * x₁ + algebraMap R K Eᵧ_R * y₁ +
            algebraMap R K Eₓ₂_R * x₁ ^ 2 + algebraMap R K Eₓᵧ_R * (x₁ * y₁)) ≤
          max (max (max (max (v (algebraMap R K E₀_R)) (v (algebraMap R K Eₓ_R * x₁)))
            (v (algebraMap R K Eᵧ_R * y₁))) (v (algebraMap R K Eₓ₂_R * x₁ ^ 2)))
            (v (algebraMap R K Eₓᵧ_R * (x₁ * y₁))) := by
      refine (v.map_add _ _).trans (max_le_max_right _ ?_)
      refine (v.map_add _ _).trans (max_le_max_right _ ?_)
      refine (v.map_add _ _).trans (max_le_max_right _ (v.map_add _ _))
    refine hadd5.trans_lt (max_lt (max_lt (max_lt (max_lt ?_ ?_) ?_) ?_) ?_)
    · exact (valuation_le_one _ E₀_R).trans_lt h1_lt_x3
    · rw [v.map_mul]
      exact (zm0_mul_le_of_le_one_left (valuation_le_one _ Eₓ_R) le_rfl).trans_lt hx_lt_x3
    · rw [v.map_mul]
      exact (zm0_mul_le_of_le_one_left (valuation_le_one _ Eᵧ_R) le_rfl).trans_lt hy_lt_x3
    · rw [v.map_mul, v.map_pow]
      exact (zm0_mul_le_of_le_one_left (valuation_le_one _ Eₓ₂_R) le_rfl).trans_lt hx2_lt_x3
    · rw [v.map_mul, v.map_mul]
      exact (zm0_mul_le_of_le_one_left (valuation_le_one _ Eₓᵧ_R) le_rfl).trans_lt hvxy_lt_vx3
  have hv_y₃_lt1 : v (y₃ - y₂) < 1 := by
    rw [v.map_mul, v.map_pow, hv_sub_eq] at hv_y₃_num
    exact zm0_lt_one_of_mul_lt (pow_ne_zero 3 hvx₁_ne0) hv_y₃_num
  exact ⟨x₃, y₃, hns₃, hsum_eq, hv_x₃_lt1, hv_y₃_lt1⟩

/-- Total smooth-locus reduction map `W_loc(K) → W̃_ns(k)` (sending `0`, formal-group points, and
singular-reduction points to `0`, and smooth `R`-integral points `(x₀, y₀)` to `(x_bar₀, ȳ₀)`). -/
def nonsingularReductionFun (W_loc : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W_loc]
    (P : W_loc.toAffine.Point) : (W_loc.reduction R).toAffine.Point :=
  match P with
  | 0 => 0
  | Point.some x y _ =>
      if h_ex : ∃ (x₀ y₀ : R), algebraMap R K x₀ = x ∧ algebraMap R K y₀ = y ∧
          (W_loc.reduction R).toAffine.Nonsingular
            (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀) then
        Point.some (IsLocalRing.residue R h_ex.choose)
          (IsLocalRing.residue R h_ex.choose_spec.choose)
          h_ex.choose_spec.choose_spec.2.2
      else 0

private theorem nonsingularReductionFun_zero (W_loc : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W_loc] :
    nonsingularReductionFun R W_loc 0 = 0 := rfl

private theorem nonsingularReductionFun_of_not_integral (W_loc : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W_loc] {x y : K}
    {h : W_loc.toAffine.Nonsingular x y}
    (hx : ¬ ∃ x₀ : R, algebraMap R K x₀ = x) :
    nonsingularReductionFun R W_loc (Point.some x y h) = 0 := by
  dsimp [nonsingularReductionFun]
  split_ifs with hex
  · rcases hex with ⟨x₀, _, hx₀, _, _⟩
    exact False.elim (hx ⟨x₀, hx₀⟩)
  · rfl

private theorem nonsingularReductionFun_of_lifts (W_loc : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W_loc] {x y : K}
    {h : W_loc.toAffine.Nonsingular x y}
    {x₀ y₀ : R} (hx₀ : algebraMap R K x₀ = x) (hy₀ : algebraMap R K y₀ = y)
    (hns_red : (W_loc.reduction R).toAffine.Nonsingular
      (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀)) :
    nonsingularReductionFun R W_loc (Point.some x y h) =
      Point.some (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀) hns_red := by
  dsimp [nonsingularReductionFun]
  split_ifs with hex
  · have hx_eq : hex.choose = x₀ :=
      IsFractionRing.injective R K (hex.choose_spec.choose_spec.1.trans hx₀.symm)
    have hy_eq : hex.choose_spec.choose = y₀ :=
      IsFractionRing.injective R K (hex.choose_spec.choose_spec.2.1.trans hy₀.symm)
    congr 1
    · exact congrArg (IsLocalRing.residue R) hx_eq
    · exact congrArg (IsLocalRing.residue R) hy_eq
  · exact False.elim (hex ⟨x₀, y₀, hx₀, hy₀, hns_red⟩)

theorem zero_mem_nonsingularReductionSet (W_loc : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W_loc] :
    (0 : W_loc.toAffine.Point) ∈ nonsingularReductionSet R W_loc :=
  trivial

theorem neg_mem_nonsingularReductionSet {W_loc : WeierstrassCurve K}
    [WeierstrassCurve.IsMinimal R W_loc] {P : W_loc.toAffine.Point}
    (hP : P ∈ nonsingularReductionSet R W_loc) :
    -P ∈ nonsingularReductionSet R W_loc := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, neg_zero]; exact trivial
  · rw [Point.neg_some h]
    rcases hP with hnot | ⟨x₀, y₀, hx₀, hy₀, hns_red⟩
    · exact Or.inl hnot
    · refine Or.inr ⟨x₀, (W_loc.integralModel R).toAffine.negY x₀ y₀, hx₀, ?_, ?_⟩
      · simp only [WeierstrassCurve.Affine.negY, map_sub, map_neg, map_mul,
          hx₀, hy₀, integralModel_a₁_eq R W_loc, integralModel_a₃_eq R W_loc]
      · have hneg_res :
            IsLocalRing.residue R ((W_loc.integralModel R).toAffine.negY x₀ y₀) =
              (W_loc.reduction R).toAffine.negY
                (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀) := by
          simp [WeierstrassCurve.reduction, WeierstrassCurve.Affine.negY]
        rw [hneg_res]
        exact ((W_loc.reduction R).toAffine.nonsingular_neg _ _).mpr hns_red

private theorem add_mem_nonsingularReductionSet_and_map_add_formal_left
    {W_loc : WeierstrassCurve K} [WeierstrassCurve.IsMinimal R W_loc]
    {x₁ y₁ : K} {h₁ : W_loc.toAffine.Nonsingular x₁ y₁}
    (hx₁_not : ¬ ∃ x₀ : R, algebraMap R K x₀ = x₁)
    {P₂ : W_loc.toAffine.Point} (hP₂ : P₂ ∈ nonsingularReductionSet R W_loc) :
    Point.some x₁ y₁ h₁ + P₂ ∈ nonsingularReductionSet R W_loc ∧
      nonsingularReductionFun R W_loc (Point.some x₁ y₁ h₁ + P₂) =
        nonsingularReductionFun R W_loc P₂ := by
  let _ : DecidableEq K := Classical.decEq K
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hx₁_gt1 : 1 < v x₁ := (dvr_not_mem_range_iff_one_lt_val R x₁).mp hx₁_not
  rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
  · rw [← Point.zero_def, add_zero]
    exact ⟨Or.inl hx₁_not, nonsingularReductionFun_of_not_integral R W_loc hx₁_not⟩
  · rcases hP₂ with hx₂_not | ⟨x₂₀, y₂₀, hx₂₀, hy₂₀, hns_red₂⟩
    · -- Both `P₁` and `P₂` lie in the formal group (`1 < v(x₁)` and `1 < v(x₂)`):
      have hx₂_gt1 : 1 < v x₂ := (dvr_not_mem_range_iff_one_lt_val R x₂).mp hx₂_not
      rcases hsum_pt : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ with _ | ⟨x₃, y₃, h₃⟩
      · rw [← Point.zero_def]
        exact ⟨trivial,
          (nonsingularReductionFun_zero R W_loc).trans
            (nonsingularReductionFun_of_not_integral R W_loc hx₂_not).symm⟩
      · have hx₃_not : ¬ ∃ x₃₀ : R, algebraMap R K x₃₀ = x₃ := by
          intro hx₃_int
          have hneg₂ : -Point.some x₂ y₂ h₂ =
              Point.some x₂ (W_loc.toAffine.negY x₂ y₂)
                ((W_loc.toAffine.nonsingular_neg x₂ y₂).mpr h₂) :=
            Point.neg_some h₂
          obtain ⟨x₁', y₁', h₁', hsum_back, hv_diff, _⟩ :=
            formal_add_integral_val_sub_lt_one R
              (h₁ := (W_loc.toAffine.nonsingular_neg x₂ y₂).mpr h₂) (h₂ := h₃)
              hx₂_gt1 hx₃_int
          have hback_eq : Point.some x₁' y₁' h₁' = Point.some x₁ y₁ h₁ := by
            rw [← hsum_back, ← hneg₂, ← hsum_pt, add_comm, add_neg_cancel_right]
          have hx₁_eq : x₁' = x₁ := (Point.some.inj hback_eq).1
          rw [hx₁_eq] at hv_diff
          have hvx₃_le1 : v x₃ ≤ 1 := (dvr_mem_range_iff_val_le_one R x₃).mp hx₃_int
          have hvx₁_le1 : v x₁ ≤ 1 := by
            have hrew : x₁ = (x₁ - x₃) + x₃ := by ring
            rw [hrew]
            exact (v.map_add _ _).trans (max_le hv_diff.le hvx₃_le1)
          exact not_lt_of_ge hvx₁_le1 hx₁_gt1
        exact ⟨Or.inl hx₃_not,
          (nonsingularReductionFun_of_not_integral R W_loc hx₃_not).trans
            (nonsingularReductionFun_of_not_integral R W_loc hx₂_not).symm⟩
    · -- `P₁` formal (`1 < v(x₁)`) and `P₂` smooth integral (`(x₂₀, y₂₀)`):
      obtain ⟨x₃, y₃, h₃, hsum_eq, hv_x_lt1, hv_y_lt1⟩ :=
        formal_add_integral_val_sub_lt_one R (h₁ := h₁) (h₂ := h₂) hx₁_gt1 ⟨x₂₀, hx₂₀⟩
      have hv_x₃_le1 : v x₃ ≤ 1 := by
        have hrew : x₃ = (x₃ - x₂) + algebraMap R K x₂₀ := by rw [hx₂₀]; ring
        rw [hrew]
        exact (v.map_add _ _).trans (max_le hv_x_lt1.le (valuation_le_one _ x₂₀))
      have hv_y₃_le1 : v y₃ ≤ 1 := by
        have hrew : y₃ = (y₃ - y₂) + algebraMap R K y₂₀ := by rw [hy₂₀]; ring
        rw [hrew]
        exact (v.map_add _ _).trans (max_le hv_y_lt1.le (valuation_le_one _ y₂₀))
      obtain ⟨x₃₀, hx₃₀⟩ := (dvr_mem_range_iff_val_le_one R x₃).mpr hv_x₃_le1
      obtain ⟨y₃₀, hy₃₀⟩ := (dvr_mem_range_iff_val_le_one R y₃).mpr hv_y₃_le1
      have hres_x : IsLocalRing.residue R x₃₀ = IsLocalRing.residue R x₂₀ := by
        rw [dvr_residue_eq_iff_val_sub_lt_one R K, hx₃₀, hx₂₀]
        exact hv_x_lt1
      have hres_y : IsLocalRing.residue R y₃₀ = IsLocalRing.residue R y₂₀ := by
        rw [dvr_residue_eq_iff_val_sub_lt_one R K, hy₃₀, hy₂₀]
        exact hv_y_lt1
      have hns_red₃ : (W_loc.reduction R).toAffine.Nonsingular
          (IsLocalRing.residue R x₃₀) (IsLocalRing.residue R y₃₀) := by
        rwa [hres_x, hres_y]
      rw [hsum_eq]
      refine ⟨Or.inr ⟨x₃₀, y₃₀, hx₃₀, hy₃₀, hns_red₃⟩, ?_⟩
      rw [nonsingularReductionFun_of_lifts R W_loc hx₃₀ hy₃₀ hns_red₃,
        nonsingularReductionFun_of_lifts R W_loc hx₂₀ hy₂₀ hns_red₂]
      congr 1

private theorem add_mem_nonsingularReductionSet_and_map_add
    {W_loc : WeierstrassCurve K} [WeierstrassCurve.IsMinimal R W_loc]
    {P₁ P₂ : W_loc.toAffine.Point}
    (hP₁ : P₁ ∈ nonsingularReductionSet R W_loc)
    (hP₂ : P₂ ∈ nonsingularReductionSet R W_loc) :
    P₁ + P₂ ∈ nonsingularReductionSet R W_loc ∧
      nonsingularReductionFun R W_loc (P₁ + P₂) =
        nonsingularReductionFun R W_loc P₁ +
          nonsingularReductionFun R W_loc P₂ := by
  let _ : DecidableEq K := Classical.decEq K
  let _ : DecidableEq (ResidueField R) := Classical.decEq (ResidueField R)
  rcases P₁ with _ | ⟨x₁, y₁, h₁⟩
  · rw [← Point.zero_def, zero_add, nonsingularReductionFun_zero, zero_add]
    exact ⟨hP₂, rfl⟩
  · rcases hP₁ with hx₁_not | ⟨x₁₀, y₁₀, hx₁₀, hy₁₀, hns_red₁⟩
    · obtain ⟨hsum, heq⟩ :=
        add_mem_nonsingularReductionSet_and_map_add_formal_left R hx₁_not hP₂
      rw [nonsingularReductionFun_of_not_integral R W_loc hx₁_not, zero_add]
      exact ⟨hsum, heq⟩
    · rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
      · rw [← Point.zero_def, add_zero, nonsingularReductionFun_zero, add_zero]
        exact ⟨Or.inr ⟨x₁₀, y₁₀, hx₁₀, hy₁₀, hns_red₁⟩, rfl⟩
      · rcases hP₂ with hx₂_not | ⟨x₂₀, y₂₀, hx₂₀, hy₂₀, hns_red₂⟩
        · have hmem₁ : Point.some x₁ y₁ h₁ ∈ nonsingularReductionSet R W_loc :=
            Or.inr ⟨x₁₀, y₁₀, hx₁₀, hy₁₀, hns_red₁⟩
          obtain ⟨hsum', heq'⟩ :=
            add_mem_nonsingularReductionSet_and_map_add_formal_left R (W_loc := W_loc)
              hx₂_not hmem₁
          rw [add_comm (Point.some x₁ y₁ h₁) (Point.some x₂ y₂ h₂),
            nonsingularReductionFun_of_not_integral R W_loc hx₂_not, add_zero]
          exact ⟨hsum', heq'⟩
        · -- Both `P₁` and `P₂` are smooth `R`-integral points:
          let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
          let I := W_loc.integralModel R
          let W_red := W_loc.reduction R
          set xr₁ := IsLocalRing.residue R x₁₀
          set yr₁ := IsLocalRing.residue R y₁₀
          set xr₂ := IsLocalRing.residue R x₂₀
          set yr₂ := IsLocalRing.residue R y₂₀
          have hred₁ : nonsingularReductionFun R W_loc (Point.some x₁ y₁ h₁) =
              Point.some xr₁ yr₁ hns_red₁ :=
            nonsingularReductionFun_of_lifts R W_loc hx₁₀ hy₁₀ hns_red₁
          have hred₂ : nonsingularReductionFun R W_loc (Point.some x₂ y₂ h₂) =
              Point.some xr₂ yr₂ hns_red₂ :=
            nonsingularReductionFun_of_lifts R W_loc hx₂₀ hy₂₀ hns_red₂
          have ha₁ : algebraMap R K I.a₁ = W_loc.a₁ := integralModel_a₁_eq R W_loc
          have ha₂ : algebraMap R K I.a₂ = W_loc.a₂ := integralModel_a₂_eq R W_loc
          have ha₃ : algebraMap R K I.a₃ = W_loc.a₃ := integralModel_a₃_eq R W_loc
          have ha₄ : algebraMap R K I.a₄ = W_loc.a₄ := integralModel_a₄_eq R W_loc
          by_cases hxy_red : xr₁ = xr₂ ∧ yr₁ = W_red.toAffine.negY xr₂ yr₂
          · -- Subcase S1: opposite smooth residue points (`red(P₁) + red(P₂) = 0`):
            have hred_sum0 :
                Point.some xr₁ yr₁ hns_red₁ + Point.some xr₂ yr₂ hns_red₂ = 0 :=
              Point.add_of_Y_eq hxy_red.1 hxy_red.2
            by_cases hxy_K : x₁ = x₂ ∧ y₁ = W_loc.toAffine.negY x₂ y₂
            · rw [Point.add_of_Y_eq hxy_K.1 hxy_K.2, hred₁, hred₂, hred_sum0]
              exact ⟨trivial, nonsingularReductionFun_zero R W_loc⟩
            · -- `P₁ + P₂ = Point.some x₃ y₃ h₃` lies in the formal group (`1 < v(x₃)`):
              set L : K := W_loc.toAffine.slope x₁ x₂ y₁ y₂
              set x₃ : K := W_loc.toAffine.addX x₁ x₂ L
              set y₃ : K := W_loc.toAffine.addY x₁ x₂ y₁ L
              have hns₃ : W_loc.toAffine.Nonsingular x₃ y₃ :=
                W_loc.toAffine.nonsingular_add h₁ h₂ hxy_K
              have hsum_eq : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
                  Point.some x₃ y₃ hns₃ :=
                Point.add_some hxy_K
              have hvL_gt1 : 1 < v L := by
                by_cases hybar_eq : yr₁ = yr₂
                · -- Smooth 2-torsion residue point (`yr₁ = yr₂ = negY xr₁ yr₁`):
                  have h2y_zero : 2 * yr₁ + W_red.a₁ * xr₁ + W_red.a₃ = 0 := by
                    have hneg := hxy_red.2
                    rw [← hxy_red.1, ← hybar_eq] at hneg
                    unfold WeierstrassCurve.Affine.negY at hneg
                    linear_combination hneg
                  have hX_deriv_ne :
                      W_red.a₁ * yr₁ - (3 * xr₁ ^ 2 + 2 * W_red.a₂ * xr₁ + W_red.a₄) ≠ 0 :=
                    ((W_red.toAffine.nonsingular_iff' xr₁ yr₁).mp hns_red₁).2.resolve_right
                      (not_not.mpr h2y_zero)
                  let M₀ : R :=
                    x₁₀ ^ 2 + x₁₀ * x₂₀ + x₂₀ ^ 2 + I.a₂ * (x₁₀ + x₂₀) + I.a₄ - I.a₁ * y₁₀
                  have hM₀_res_ne : IsLocalRing.residue R M₀ ≠ 0 := by
                    intro h0
                    apply hX_deriv_ne
                    have hm : IsLocalRing.residue R M₀ =
                        3 * xr₁ ^ 2 + 2 * W_red.a₂ * xr₁ + W_red.a₄ - W_red.a₁ * yr₁ := by
                      have hx12 : IsLocalRing.residue R x₁₀ = IsLocalRing.residue R x₂₀ :=
                        hxy_red.1
                      dsimp [M₀, W_red, WeierstrassCurve.reduction, xr₁, yr₁]
                      simp only [map_sub, map_add, map_mul, map_pow,
                        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄]
                      rw [← hx12]
                      ring
                    rw [hm] at h0
                    linear_combination -h0
                  have hv_M₀ : v (algebraMap R K M₀) = 1 :=
                    le_antisymm (valuation_le_one _ M₀) (le_of_not_gt fun hlt ↦
                      hM₀_res_ne ((dvr_residue_eq_zero_iff_val_lt_one R K M₀).mpr hlt))
                  have hM₀_K_ne : algebraMap R K M₀ ≠ 0 :=
                    fun h0 ↦ by rw [h0, v.map_zero] at hv_M₀; exact zero_ne_one hv_M₀
                  have hM₀_map : algebraMap R K M₀ =
                      x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W_loc.a₂ * (x₁ + x₂) +
                        W_loc.a₄ - W_loc.a₁ * y₁ := by
                    dsimp [M₀]
                    simp only [map_sub, map_add, map_mul, map_pow, ha₁, ha₂, ha₄,
                      hx₁₀, hx₂₀, hy₁₀]
                  have hy_ne_negK : y₁ ≠ W_loc.toAffine.negY x₂ y₂ := by
                    intro hy_eqK
                    apply hxy_K
                    refine ⟨?_, hy_eqK⟩
                    have hden0 : y₁ + y₂ + W_loc.a₁ * x₂ + W_loc.a₃ = 0 := by
                      rw [hy_eqK]; unfold WeierstrassCurve.Affine.negY; ring
                    have hdiff_eq :
                        (x₁ - x₂) * algebraMap R K M₀ =
                          (y₁ - y₂) * (y₁ + y₂ + W_loc.a₁ * x₂ + W_loc.a₃) := by
                      rw [hM₀_map]
                      have heq₁ := (W_loc.toAffine.equation_iff' x₁ y₁).mp h₁.1
                      have heq₂ := (W_loc.toAffine.equation_iff' x₂ y₂).mp h₂.1
                      linear_combination heq₂ - heq₁
                    rw [hden0, mul_zero] at hdiff_eq
                    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff_eq).resolve_right hM₀_K_ne)
                  have hL_unif : L = algebraMap R K M₀ / (y₁ + y₂ + W_loc.a₁ * x₂ + W_loc.a₃) := by
                    rw [hM₀_map]
                    exact unified_slope_of_Y_ne_negY W_loc h₁.1 h₂.1 hy_ne_negK
                  let D₀ : R := y₁₀ + y₂₀ + I.a₁ * x₂₀ + I.a₃
                  have hD₀_map : algebraMap R K D₀ = y₁ + y₂ + W_loc.a₁ * x₂ + W_loc.a₃ := by
                    dsimp [D₀]
                    simp only [map_add, map_mul, hy₁₀, hy₂₀, hx₂₀, ha₁, ha₃]
                  have hD₀_K_ne : algebraMap R K D₀ ≠ 0 := by
                    rw [hD₀_map]
                    intro h0
                    apply hy_ne_negK
                    unfold WeierstrassCurve.Affine.negY
                    linear_combination h0
                  have hD₀_res0 : IsLocalRing.residue R D₀ = 0 := by
                    dsimp [D₀]
                    simp only [map_add, map_mul]
                    change yr₁ + yr₂ + W_red.a₁ * xr₂ + W_red.a₃ = 0
                    rw [hxy_red.2]
                    unfold WeierstrassCurve.Affine.negY
                    ring
                  have hv_D₀_lt1 : v (algebraMap R K D₀) < 1 :=
                    (dvr_residue_eq_zero_iff_val_lt_one R K D₀).mp hD₀_res0
                  have hv_D₀_ne0 : v (algebraMap R K D₀) ≠ 0 :=
                    (Valuation.ne_zero_iff v).mpr hD₀_K_ne
                  rw [hL_unif, ← hD₀_map, v.map_div]
                  exact zm0_one_lt_div hv_M₀ hv_D₀_ne0 hv_D₀_lt1
                · -- Non-2-torsion residue point (`yr₁ ≠ yr₂`):
                  have hx_ne_K : x₁ ≠ x₂ := by
                    intro hx_eqK
                    have hy_ne_negK : y₁ ≠ W_loc.toAffine.negY x₂ y₂ :=
                      fun hy_eqK ↦ hxy_K ⟨hx_eqK, hy_eqK⟩
                    have hy_eqK : y₁ = y₂ :=
                      WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx_eqK hy_ne_negK
                    have hy₀_eq : y₁₀ = y₂₀ :=
                      IsFractionRing.injective R K (hy₁₀.trans (hy_eqK.trans hy₂₀.symm))
                    exact hybar_eq (congrArg (IsLocalRing.residue R) hy₀_eq)
                  rw [show L = (y₁ - y₂) / (x₁ - x₂) from
                    WeierstrassCurve.Affine.slope_of_X_ne hx_ne_K]
                  have hv_num1 : v (y₁ - y₂) = 1 := by
                    have hmap : algebraMap R K (y₁₀ - y₂₀) = y₁ - y₂ := by
                      rw [map_sub, hy₁₀, hy₂₀]
                    rw [← hmap]
                    apply le_antisymm (valuation_le_one _ _)
                    by_contra hlt
                    have hres0 := (dvr_residue_eq_zero_iff_val_lt_one R K (y₁₀ - y₂₀)).mpr
                      (lt_of_not_ge hlt)
                    rw [map_sub, sub_eq_zero] at hres0
                    exact hybar_eq hres0
                  have hv_den_lt1 : v (x₁ - x₂) < 1 := by
                    rw [← hx₁₀, ← hx₂₀]
                    exact (dvr_residue_eq_iff_val_sub_lt_one R K x₁₀ x₂₀).mp hxy_red.1
                  have hv_den_ne0 : v (x₁ - x₂) ≠ 0 :=
                    (Valuation.ne_zero_iff v).mpr (sub_ne_zero.mpr hx_ne_K)
                  rw [v.map_div]
                  exact zm0_one_lt_div hv_num1 hv_den_ne0 hv_den_lt1
              have hv_x₃_gt1 : 1 < v x₃ := by
                have htail_lt :
                    v (W_loc.a₁ * L - W_loc.a₂ - x₁ - x₂) < v (L ^ 2) := by
                  rw [v.map_pow]
                  have hL_lt_L2 : v L < v L ^ 2 := zm0_lt_pow_two hvL_gt1
                  have h1_lt_L2 : (1 : ℤᵐ⁰) < v L ^ 2 := hvL_gt1.trans hL_lt_L2
                  have hadd4 :
                      v (W_loc.a₁ * L - W_loc.a₂ - x₁ - x₂) ≤
                        max (max (max (v (W_loc.a₁ * L)) (v W_loc.a₂)) (v x₁)) (v x₂) := by
                    refine (v.map_sub _ _).trans (max_le_max_right _ ?_)
                    refine (v.map_sub _ _).trans (max_le_max_right _ (v.map_sub _ _))
                  refine hadd4.trans_lt (max_lt (max_lt (max_lt ?_ ?_) ?_) ?_)
                  · rw [v.map_mul, ← ha₁]
                    exact (zm0_mul_le_of_le_one_left (valuation_le_one _ I.a₁) le_rfl).trans_lt
                      hL_lt_L2
                  · rw [← ha₂]; exact (valuation_le_one _ I.a₂).trans_lt h1_lt_L2
                  · rw [← hx₁₀]; exact (valuation_le_one _ x₁₀).trans_lt h1_lt_L2
                  · rw [← hx₂₀]; exact (valuation_le_one _ x₂₀).trans_lt h1_lt_L2
                have hx₃_rew : x₃ = L ^ 2 + (W_loc.a₁ * L - W_loc.a₂ - x₁ - x₂) := by
                  dsimp [x₃, WeierstrassCurve.Affine.addX]; ring
                rw [hx₃_rew, val_add_eq_left_of_lt v htail_lt, v.map_pow]
                exact hvL_gt1.trans (zm0_lt_pow_two hvL_gt1)
              have hx₃_not : ¬ ∃ x₃₀ : R, algebraMap R K x₃₀ = x₃ :=
                (dvr_not_mem_range_iff_one_lt_val R x₃).mpr hv_x₃_gt1
              rw [hsum_eq, hred₁, hred₂, hred_sum0]
              exact ⟨Or.inl hx₃_not, nonsingularReductionFun_of_not_integral R W_loc hx₃_not⟩
          · -- Subcase S2: non-opposite smooth residue points (`red(P₁) + red(P₂)` is affine smooth):
            have hxy_K : ¬ (x₁ = x₂ ∧ y₁ = W_loc.toAffine.negY x₂ y₂) := by
              rintro ⟨hx_eqK, hy_eqK⟩
              apply hxy_red
              have hx₀_eq : x₁₀ = x₂₀ :=
                IsFractionRing.injective R K (hx₁₀.trans (hx_eqK.trans hx₂₀.symm))
              have hy₀_eq : y₁₀ = I.toAffine.negY x₂₀ y₂₀ := by
                apply IsFractionRing.injective R K
                simp only [WeierstrassCurve.Affine.negY, map_sub, map_neg, map_mul,
                  hy₁₀, hy₂₀, hx₂₀, ha₁, ha₃]
                exact hy_eqK
              refine ⟨congrArg (IsLocalRing.residue R) hx₀_eq, ?_⟩
              have hres_y := congrArg (IsLocalRing.residue R) hy₀_eq
              simpa [W_red, WeierstrassCurve.reduction, WeierstrassCurve.Affine.negY] using hres_y
            set L : K := W_loc.toAffine.slope x₁ x₂ y₁ y₂
            set L_red : ResidueField R := W_red.toAffine.slope xr₁ xr₂ yr₁ yr₂
            obtain ⟨L₀, hL₀_K, hL₀_res⟩ :
                ∃ L₀ : R, algebraMap R K L₀ = L ∧ IsLocalRing.residue R L₀ = L_red := by
              by_cases hx_red : xr₁ = xr₂
              · have hy_red : yr₁ ≠ W_red.toAffine.negY xr₂ yr₂ :=
                  fun hy ↦ hxy_red ⟨hx_red, hy⟩
                let M₀ : R :=
                  x₁₀ ^ 2 + x₁₀ * x₂₀ + x₂₀ ^ 2 + I.a₂ * (x₁₀ + x₂₀) + I.a₄ - I.a₁ * y₁₀
                let D₀ : R := y₁₀ + y₂₀ + I.a₁ * x₂₀ + I.a₃
                have hD₀_res : IsLocalRing.residue R D₀ = yr₁ + yr₂ + W_red.a₁ * xr₂ + W_red.a₃ := by
                  dsimp [D₀, W_red, WeierstrassCurve.reduction, I, xr₂, yr₁, yr₂]
                  simp only [map_add, map_mul, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
                have hD₀_res_ne : IsLocalRing.residue R D₀ ≠ 0 := by
                  rw [hD₀_res]
                  intro h0
                  apply hy_red
                  unfold WeierstrassCurve.Affine.negY
                  linear_combination h0
                have hy_K : y₁ ≠ W_loc.toAffine.negY x₂ y₂ := by
                  intro hy_eqK
                  apply hD₀_res_ne
                  have hD₀_K0 : algebraMap R K D₀ = 0 := by
                    dsimp [D₀]
                    simp only [map_add, map_mul, hy₁₀, hy₂₀, hx₂₀, ha₁, ha₃]
                    rw [hy_eqK]
                    unfold WeierstrassCurve.Affine.negY
                    ring
                  have hD₀_0 : D₀ = 0 :=
                    IsFractionRing.injective R K (hD₀_K0.trans (map_zero _).symm)
                  rw [hD₀_0, map_zero]
                obtain ⟨L₀, hL₀_K, hL₀_res⟩ :=
                  dvr_exists_lift_div_of_residue_ne_zero R (K := K) M₀ D₀ hD₀_res_ne
                refine ⟨L₀, ?_, ?_⟩
                · rw [hL₀_K, show L = _ from unified_slope_of_Y_ne_negY W_loc h₁.1 h₂.1 hy_K]
                  congr 1
                  · dsimp [M₀]
                    simp only [map_sub, map_add, map_mul, map_pow, hx₁₀, hx₂₀, hy₁₀,
                      ha₁, ha₂, ha₄]
                  · dsimp [D₀]
                    simp only [map_add, map_mul, hy₁₀, hy₂₀, hx₂₀, ha₁, ha₃]
                · rw [hL₀_res,
                    show L_red = _ from
                      unified_slope_of_Y_ne_negY W_red hns_red₁.1 hns_red₂.1 hy_red]
                  have hM₀_res : IsLocalRing.residue R M₀ =
                      xr₁ ^ 2 + xr₁ * xr₂ + xr₂ ^ 2 + W_red.a₂ * (xr₁ + xr₂) +
                        W_red.a₄ - W_red.a₁ * yr₁ := by
                    dsimp [M₀, W_red, WeierstrassCurve.reduction, I, xr₁, xr₂, yr₁]
                    simp only [map_sub, map_add, map_mul, map_pow,
                      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄]
                  rw [hM₀_res, hD₀_res]
              · have hx_K : x₁ ≠ x₂ := fun hx_eqK ↦ hx_red <|
                  congrArg (IsLocalRing.residue R)
                    (IsFractionRing.injective R K (hx₁₀.trans (hx_eqK.trans hx₂₀.symm)))
                have hden_res_ne : IsLocalRing.residue R (x₁₀ - x₂₀) ≠ 0 := by
                  rw [map_sub]; exact sub_ne_zero.mpr hx_red
                obtain ⟨L₀, hL₀_K, hL₀_res⟩ :=
                  dvr_exists_lift_div_of_residue_ne_zero R (K := K) (y₁₀ - y₂₀) (x₁₀ - x₂₀) hden_res_ne
                refine ⟨L₀, ?_, ?_⟩
                · rw [hL₀_K, show L = (y₁ - y₂) / (x₁ - x₂) from
                    WeierstrassCurve.Affine.slope_of_X_ne hx_K, map_sub, map_sub,
                    hx₁₀, hx₂₀, hy₁₀, hy₂₀]
                · rw [hL₀_res, show L_red = (yr₁ - yr₂) / (xr₁ - xr₂) from
                    WeierstrassCurve.Affine.slope_of_X_ne hx_red, map_sub, map_sub]
            let x₃₀ : R := I.toAffine.addX x₁₀ x₂₀ L₀
            let y₃₀ : R := I.toAffine.addY x₁₀ x₂₀ y₁₀ L₀
            set x₃ : K := W_loc.toAffine.addX x₁ x₂ L
            set y₃ : K := W_loc.toAffine.addY x₁ x₂ y₁ L
            have hx₃₀ : algebraMap R K x₃₀ = x₃ := by
              dsimp [x₃₀, x₃, WeierstrassCurve.Affine.addX]
              simp only [map_sub, map_add, map_mul, map_pow, hL₀_K, ha₁, ha₂, hx₁₀, hx₂₀]
            have hy₃₀ : algebraMap R K y₃₀ = y₃ := by
              dsimp [y₃₀, y₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
                WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX]
              simp only [map_sub, map_neg, map_add, map_mul, map_pow, hL₀_K,
                ha₁, ha₂, ha₃, hx₁₀, hx₂₀, hy₁₀]
            have hx₃₀_res : IsLocalRing.residue R x₃₀ = W_red.toAffine.addX xr₁ xr₂ L_red := by
              dsimp [x₃₀, W_red, WeierstrassCurve.reduction, WeierstrassCurve.Affine.addX,
                xr₁, xr₂]
              simp only [map_sub, map_add, map_mul, map_pow, hL₀_res]
              rfl
            have hy₃₀_res : IsLocalRing.residue R y₃₀ = W_red.toAffine.addY xr₁ xr₂ yr₁ L_red := by
              dsimp [y₃₀, W_red, WeierstrassCurve.reduction, WeierstrassCurve.Affine.addY,
                WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
                WeierstrassCurve.Affine.addX, xr₁, xr₂, yr₁]
              simp only [map_sub, map_neg, map_add, map_mul, map_pow, hL₀_res]
              rfl
            have hns_red₃ : W_red.toAffine.Nonsingular
                (IsLocalRing.residue R x₃₀) (IsLocalRing.residue R y₃₀) := by
              rw [hx₃₀_res, hy₃₀_res]
              exact W_red.toAffine.nonsingular_add hns_red₁ hns_red₂ hxy_red
            have hns₃ : W_loc.toAffine.Nonsingular x₃ y₃ :=
              W_loc.toAffine.nonsingular_add h₁ h₂ hxy_K
            have hsum_eq : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
                Point.some x₃ y₃ hns₃ :=
              Point.add_some hxy_K
            rw [hsum_eq, hred₁, hred₂, Point.add_some hxy_red]
            refine ⟨Or.inr ⟨x₃₀, y₃₀, hx₃₀, hy₃₀, hns_red₃⟩, ?_⟩
            rw [nonsingularReductionFun_of_lifts R W_loc hx₃₀ hy₃₀ hns_red₃]
            congr 1

theorem add_mem_nonsingularReductionSet {W_loc : WeierstrassCurve K}
    [WeierstrassCurve.IsMinimal R W_loc]
    {P₁ P₂ : W_loc.toAffine.Point}
    (hP₁ : P₁ ∈ nonsingularReductionSet R W_loc)
    (hP₂ : P₂ ∈ nonsingularReductionSet R W_loc) :
    P₁ + P₂ ∈ nonsingularReductionSet R W_loc :=
  (add_mem_nonsingularReductionSet_and_map_add R hP₁ hP₂).1

/-- **Underlying-Set Theorem for `nonsingularReductionSubgroup`**:
Over any discrete valuation ring `R` (including residue characteristics `2` and `3` and singular
special fibers), `nonsingularReductionSet R W_loc` is already closed under `0`, `+`, and `-`, so
the carrier set of `nonsingularReductionSubgroup R W_loc` equals `nonsingularReductionSet R W_loc`. -/
theorem nonsingularReductionSubgroup_coe (W_loc : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W_loc] :
    (nonsingularReductionSubgroup R W_loc : Set W_loc.toAffine.Point) =
      nonsingularReductionSet R W_loc := by
  let H : AddSubgroup W_loc.toAffine.Point :=
    { carrier := nonsingularReductionSet R W_loc
      zero_mem' := zero_mem_nonsingularReductionSet R W_loc
      add_mem' := fun h₁ h₂ ↦ add_mem_nonsingularReductionSet R h₁ h₂
      neg_mem' := fun h ↦ neg_mem_nonsingularReductionSet R h }
  change (AddSubgroup.closure (H : Set W_loc.toAffine.Point) : Set W_loc.toAffine.Point) =
    (H : Set W_loc.toAffine.Point)
  rw [AddSubgroup.closure_eq]

theorem mem_nonsingularReductionSubgroup_iff (W_loc : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W_loc] (P : W_loc.toAffine.Point) :
    P ∈ nonsingularReductionSubgroup R W_loc ↔ P ∈ nonsingularReductionSet R W_loc := by
  rw [← SetLike.mem_coe, nonsingularReductionSubgroup_coe]

theorem nonsingularReductionFun_add {W_loc : WeierstrassCurve K}
    [WeierstrassCurve.IsMinimal R W_loc]
    {P₁ P₂ : W_loc.toAffine.Point}
    (hP₁ : P₁ ∈ nonsingularReductionSet R W_loc)
    (hP₂ : P₂ ∈ nonsingularReductionSet R W_loc) :
    nonsingularReductionFun R W_loc (P₁ + P₂) =
      nonsingularReductionFun R W_loc P₁ + nonsingularReductionFun R W_loc P₂ :=
  (add_mem_nonsingularReductionSet_and_map_add R hP₁ hP₂).2

/-- **Smooth-Locus Reduction Homomorphism `W_{loc, 0}(K) →+ W̃_ns(k)`**:
Reduction modulo the maximal ideal of `R` defines an additive group homomorphism from
`nonsingularReductionSubgroup R W_loc` to `(W_loc.reduction R).toAffine.Point`. -/
def nonsingularReductionHom (W_loc : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W_loc] :
    nonsingularReductionSubgroup R W_loc →+ (W_loc.reduction R).toAffine.Point where
  toFun P := nonsingularReductionFun R W_loc P.1
  map_zero' := rfl
  map_add' P₁ P₂ :=
    nonsingularReductionFun_add R
      ((mem_nonsingularReductionSubgroup_iff R W_loc P₁.1).mp P₁.2)
      ((mem_nonsingularReductionSubgroup_iff R W_loc P₂.1).mp P₂.2)

end LocalNonsingularReductionSubgroup


section DVRMinimalEquivalence

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private theorem dvr_valuation_u_eq_one_and_integral_variableChange_of_isMinimal
    {W₁ W₂ : WeierstrassCurve K} (hΔ : W₁.Δ ≠ 0)
    [hW₁ : WeierstrassCurve.IsMinimal R W₁] [hW₂ : WeierstrassCurve.IsMinimal R W₂]
    {CK : VariableChange K} (hCK : CK • W₁ = W₂) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (CK.u : K) = 1 ∧
      ∃ CR : VariableChange R, CR.baseChange K = CK := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hIntW₁ : WeierstrassCurve.IsIntegral R W₁ := inferInstance
  have hIntW₂ : WeierstrassCurve.IsIntegral R W₂ := inferInstance
  have hle1 : valuation_Δ_aux R (CK • W₁) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W₁) := by
    have hIntCK : WeierstrassCurve.IsIntegral R (CK • W₁) := hCK.symm ▸ hIntW₂
    by_contra hnot
    have hlt : valuation_Δ_aux R ((1 : VariableChange K) • W₁) < valuation_Δ_aux R (CK • W₁) :=
      lt_of_not_ge hnot
    exact hlt.ne (le_antisymm hlt.le (hW₁.val_Δ_maximal.2 hIntCK hlt.le))
  have hCK_inv : CK⁻¹ • W₂ = W₁ := by rw [← hCK, inv_smul_smul]
  have hle2 : valuation_Δ_aux R (CK⁻¹ • W₂) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W₂) := by
    have hIntInv : WeierstrassCurve.IsIntegral R (CK⁻¹ • W₂) := hCK_inv.symm ▸ hIntW₁
    by_contra hnot
    have hlt : valuation_Δ_aux R ((1 : VariableChange K) • W₂) < valuation_Δ_aux R (CK⁻¹ • W₂) :=
      lt_of_not_ge hnot
    exact hlt.ne (le_antisymm hlt.le (hW₂.val_Δ_maximal.2 hIntInv hlt.le))
  rw [one_smul, hCK] at hle1
  rw [one_smul, hCK_inv] at hle2
  have hval_aux_eq : valuation_Δ_aux R W₂ = valuation_Δ_aux R W₁ := le_antisymm hle1 hle2
  have hval_Δ_eq : v W₂.Δ = v W₁.Δ := by
    have h1 := congrArg Subtype.val hval_aux_eq
    rwa [valuation_Δ_aux_eq_of_isIntegral R W₂, valuation_Δ_aux_eq_of_isIntegral R W₁] at h1
  have hval_Δ_ne0 : v W₁.Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr hΔ
  have hval_u12 : (v (CK.u : K))⁻¹ ^ 12 = 1 := by
    have hΔ_rel : W₂.Δ = (↑CK.u⁻¹ : K) ^ 12 * W₁.Δ := by
      rw [← hCK, variableChange_Δ]
    rw [hΔ_rel, Valuation.map_mul, Valuation.map_pow, Units.val_inv_eq_inv_val, map_inv₀]
      at hval_Δ_eq
    exact mul_right_cancel₀ hval_Δ_ne0 (hval_Δ_eq.trans (one_mul _).symm)
  have hval_u_ne0 : v (CK.u : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr CK.u.ne_zero
  have hval_u_eq1 : v (CK.u : K) = 1 := by
    rcases lt_trichotomy (v (CK.u : K)) 1 with hlt | heq | hgt
    · have hgt_inv : (1 : ℤᵐ⁰) < (v (CK.u : K))⁻¹ :=
        one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr hval_u_ne0, hlt⟩
      exact absurd hval_u12 (one_lt_pow' hgt_inv (by decide : 12 ≠ 0)).ne'
    · exact heq
    · have hlt_inv : (v (CK.u : K))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      have hpow_lt : (v (CK.u : K))⁻¹ ^ 12 < 1 ^ 12 :=
        pow_lt_pow_left₀ hlt_inv zero_le (by decide : 12 ≠ 0)
      rw [one_pow] at hpow_lt
      exact absurd hval_u12 hpow_lt.ne
  refine ⟨hval_u_eq1, ?_⟩
  obtain ⟨u₀, hu₀⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hval_u_eq1.le
  have hinv1 : v (↑CK.u⁻¹ : K) ≤ 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hval_u_eq1, inv_one]
  obtain ⟨v₀, hv₀⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hinv1
  have huv : u₀ * v₀ = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_one, hu₀, hv₀, Units.mul_inv]
  let u_unit : Rˣ := ⟨u₀, v₀, huv, mul_comm u₀ v₀ ▸ huv⟩
  exact variableChange_integral_of_u_integral hCK (u := u_unit) hu₀

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem dvr_integralModel_smul_eq_of_baseChange
    {W₁ W₂ : WeierstrassCurve K} [WeierstrassCurve.IsIntegral R W₁]
    [WeierstrassCurve.IsIntegral R W₂]
    {CR : VariableChange R} (hCR : CR.baseChange K • W₁ = W₂) :
    CR • W₁.integralModel R = W₂.integralModel R := by
  have hinj := IsFractionRing.injective R K
  have heq_map : (CR • W₁.integralModel R).baseChange K = (W₂.integralModel R).baseChange K := by
    calc (CR • W₁.integralModel R).baseChange K
        = (CR.map (algebraMap R K)) • ((W₁.integralModel R).map (algebraMap R K)) :=
            (WeierstrassCurve.map_variableChange (W₁.integralModel R) CR (algebraMap R K)).symm
      _ = CR.baseChange K • (W₁.integralModel R).baseChange K := rfl
      _ = W₂ := by rw [baseChange_integralModel_eq R W₁, hCR]
      _ = (W₂.integralModel R).baseChange K := (baseChange_integralModel_eq R W₂).symm
  ext <;> apply hinj
  · exact congrArg WeierstrassCurve.a₁ heq_map
  · exact congrArg WeierstrassCurve.a₂ heq_map
  · exact congrArg WeierstrassCurve.a₃ heq_map
  · exact congrArg WeierstrassCurve.a₄ heq_map
  · exact congrArg WeierstrassCurve.a₆ heq_map

private theorem addSubgroup_index_eq_of_addEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (e : G₂ ≃+ G₁) (H₁ : AddSubgroup G₁) (H₂ : AddSubgroup G₂)
    (hmem : ∀ x : G₂, x ∈ H₂ ↔ e x ∈ H₁) :
    H₂.index = H₁.index := by
  unfold AddSubgroup.index
  have hle₁ : H₂ ≤ H₁.comap e.toAddMonoidHom := fun x hx ↦ (hmem x).mp hx
  have hle₂ : H₁ ≤ H₂.comap e.symm.toAddMonoidHom := fun y hy ↦
    (hmem (e.symm y)).mpr (by simpa using hy)
  let f := QuotientAddGroup.map H₂ H₁ e.toAddMonoidHom hle₁
  let g := QuotientAddGroup.map H₁ H₂ e.symm.toAddMonoidHom hle₂
  refine Nat.card_congr
    { toFun := f
      invFun := g
      left_inv := fun q ↦ by
        induction q using QuotientAddGroup.induction_on with
        | H x =>
          change QuotientAddGroup.mk (e.symm (e x)) = QuotientAddGroup.mk x
          rw [e.symm_apply_apply]
      right_inv := fun q ↦ by
        induction q using QuotientAddGroup.induction_on with
        | H y =>
          change QuotientAddGroup.mk (e (e.symm y)) = QuotientAddGroup.mk y
          rw [e.apply_symm_apply] }

/-- **Local Tamagawa Index Invariance Across `R`-Minimal Weierstrass Models**:
Over any discrete valuation ring `R` with fraction field `K`, any `CK : VariableChange K` between
two `R`-minimal Weierstrass models `W₁` (`W₁.Δ ≠ 0`) and `W₂ = CK • W₁` induces an index-preserving
isomorphism between `nonsingularReductionSubgroup R W₂` and `nonsingularReductionSubgroup R W₁`. -/
theorem nonsingularReductionSubgroup_index_eq_of_isMinimal
    {W₁ W₂ : WeierstrassCurve K} (hΔ : W₁.Δ ≠ 0)
    [WeierstrassCurve.IsMinimal R W₁] [WeierstrassCurve.IsMinimal R W₂]
    {CK : VariableChange K} (hCK : CK • W₁ = W₂) :
    (nonsingularReductionSubgroup R W₂).index = (nonsingularReductionSubgroup R W₁).index := by
  subst hCK
  obtain ⟨_, CR, hCR⟩ :=
    dvr_valuation_u_eq_one_and_integral_variableChange_of_isMinimal R hΔ (CK := CK) rfl
  have hIM : CR • W₁.integralModel R = (CK • W₁).integralModel R :=
    dvr_integralModel_smul_eq_of_baseChange R (hCR ▸ rfl)
  have hred : (CR.map (IsLocalRing.residue R)) • W₁.reduction R = (CK • W₁).reduction R := by
    dsimp [WeierstrassCurve.reduction]
    rw [WeierstrassCurve.map_variableChange (W₁.integralModel R) CR (IsLocalRing.residue R), hIM]
  have hu_K : algebraMap R K (CR.u : R) = (CK.u : K) := by
    rw [← hCR]; rfl
  have hr_K : algebraMap R K CR.r = CK.r := by
    rw [← hCR]; rfl
  have hs_K : algebraMap R K CR.s = CK.s := by
    rw [← hCR]; rfl
  have ht_K : algebraMap R K CR.t = CK.t := by
    rw [← hCR]; rfl
  have hu_ne : (CK.u : K) ≠ 0 := CK.u.ne_zero
  have hu_mul_inv : (CR.u : R) * (↑CR.u⁻¹ : R) = 1 := Units.mul_inv CR.u
  have hinv_mul_u : (↑CR.u⁻¹ : R) * (CR.u : R) = 1 := Units.inv_mul CR.u
  refine addSubgroup_index_eq_of_addEquiv (variableChangePointEquiv CK W₁)
    (nonsingularReductionSubgroup R W₁) (nonsingularReductionSubgroup R (CK • W₁)) ?_
  intro P
  rw [mem_nonsingularReductionSubgroup_iff, mem_nonsingularReductionSubgroup_iff]
  cases P with
  | zero =>
    change True ↔ variableChangePointFun CK W₁ 0 ∈ nonsingularReductionSet R W₁
    simp [variableChangePointFun, nonsingularReductionSet]
  | some x' y' hns' =>
    change ((¬ ∃ x'₀ : R, algebraMap R K x'₀ = x') ∨
        ∃ (x'₀ y'₀ : R), algebraMap R K x'₀ = x' ∧ algebraMap R K y'₀ = y' ∧
          ((CK • W₁).reduction R).toAffine.Nonsingular
            (IsLocalRing.residue R x'₀) (IsLocalRing.residue R y'₀)) ↔
      ((¬ ∃ x₀ : R, algebraMap R K x₀ = variableChangeX CK x') ∨
        ∃ (x₀ y₀ : R), algebraMap R K x₀ = variableChangeX CK x' ∧
          algebraMap R K y₀ = variableChangeY CK x' y' ∧
          (W₁.reduction R).toAffine.Nonsingular
            (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀))
    have hx_int_iff :
        (∃ x'₀ : R, algebraMap R K x'₀ = x') ↔
          (∃ x₀ : R, algebraMap R K x₀ = variableChangeX CK x') := by
      constructor
      · rintro ⟨x'₀, hx'₀⟩
        refine ⟨(CR.u : R) ^ 2 * x'₀ + CR.r, ?_⟩
        simp only [variableChangeX, map_add, map_mul, map_pow, hu_K, hr_K, hx'₀]
      · rintro ⟨x₀, hx₀⟩
        refine ⟨(↑CR.u⁻¹ : R) ^ 2 * (x₀ - CR.r), ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero 2 hu_ne)
        have h1 : (CK.u : K) ^ 2 * algebraMap R K ((↑CR.u⁻¹ : R) ^ 2 * (x₀ - CR.r)) =
            algebraMap R K (((CR.u : R) * (↑CR.u⁻¹ : R)) ^ 2 * (x₀ - CR.r)) := by
          simp only [map_mul, map_pow, map_sub, hu_K]
          ring
        rw [h1, hu_mul_inv, one_pow, one_mul, map_sub, hx₀, hr_K]
        unfold variableChangeX
        ring
    refine or_congr (not_congr hx_int_iff) ?_
    constructor
    · rintro ⟨x'₀, y'₀, hx'₀, hy'₀, hns_red'⟩
      let x₀ : R := (CR.u : R) ^ 2 * x'₀ + CR.r
      let y₀ : R := (CR.u : R) ^ 3 * y'₀ + (CR.u : R) ^ 2 * CR.s * x'₀ + CR.t
      have hx₀ : algebraMap R K x₀ = variableChangeX CK x' := by
        dsimp [x₀, variableChangeX]
        simp only [map_add, map_mul, map_pow, hu_K, hr_K, hx'₀]
      have hy₀ : algebraMap R K y₀ = variableChangeY CK x' y' := by
        dsimp [y₀, variableChangeY]
        simp only [map_add, map_mul, map_pow, hu_K, hs_K, ht_K, hx'₀, hy'₀]
      have hx₀_res : IsLocalRing.residue R x₀ =
          variableChangeX (CR.map (IsLocalRing.residue R)) (IsLocalRing.residue R x'₀) := by
        dsimp [x₀, variableChangeX]
        simp only [map_add, map_mul, map_pow]
        rfl
      have hy₀_res : IsLocalRing.residue R y₀ =
          variableChangeY (CR.map (IsLocalRing.residue R))
            (IsLocalRing.residue R x'₀) (IsLocalRing.residue R y'₀) := by
        dsimp [y₀, variableChangeY]
        simp only [map_add, map_mul, map_pow]
        rfl
      rw [← hred] at hns_red'
      have hns_red : (W₁.reduction R).toAffine.Nonsingular
          (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀) := by
        rw [hx₀_res, hy₀_res]
        exact (variableChange_nonsingular_iff
          (CR.map (IsLocalRing.residue R)) (W₁.reduction R) _ _).mp hns_red'
      exact ⟨x₀, y₀, hx₀, hy₀, hns_red⟩
    · rintro ⟨x₀, y₀, hx₀, hy₀, hns_red⟩
      let x'₀ : R := (↑CR.u⁻¹ : R) ^ 2 * (x₀ - CR.r)
      let y'₀ : R := (↑CR.u⁻¹ : R) ^ 3 * (y₀ - CR.s * (x₀ - CR.r) - CR.t)
      have hx₀_back : (CR.u : R) ^ 2 * x'₀ + CR.r = x₀ := by
        dsimp [x'₀]
        calc (CR.u : R) ^ 2 * ((↑CR.u⁻¹ : R) ^ 2 * (x₀ - CR.r)) + CR.r
            = ((CR.u : R) * (↑CR.u⁻¹ : R)) ^ 2 * (x₀ - CR.r) + CR.r := by ring
          _ = x₀ := by rw [hu_mul_inv]; ring
      have hy₀_back : (CR.u : R) ^ 3 * y'₀ + (CR.u : R) ^ 2 * CR.s * x'₀ + CR.t = y₀ := by
        dsimp [x'₀, y'₀]
        calc (CR.u : R) ^ 3 * ((↑CR.u⁻¹ : R) ^ 3 * (y₀ - CR.s * (x₀ - CR.r) - CR.t)) +
              (CR.u : R) ^ 2 * CR.s * ((↑CR.u⁻¹ : R) ^ 2 * (x₀ - CR.r)) + CR.t
            = ((CR.u : R) * (↑CR.u⁻¹ : R)) ^ 3 * (y₀ - CR.s * (x₀ - CR.r) - CR.t) +
                ((CR.u : R) * (↑CR.u⁻¹ : R)) ^ 2 * CR.s * (x₀ - CR.r) + CR.t := by ring
          _ = y₀ := by rw [hu_mul_inv]; ring
      have hx'₀ : algebraMap R K x'₀ = x' := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hu_ne)
        have h1 : (CK.u : K) ^ 2 * algebraMap R K x'₀ + CK.r = algebraMap R K x₀ := by
          rw [← hu_K, ← hr_K, ← map_pow, ← map_mul, ← map_add, hx₀_back]
        rw [hx₀] at h1
        unfold variableChangeX at h1
        linear_combination h1
      have hy'₀ : algebraMap R K y'₀ = y' := by
        apply mul_left_cancel₀ (pow_ne_zero 3 hu_ne)
        have h1 : (CK.u : K) ^ 3 * algebraMap R K y'₀ +
            (CK.u : K) ^ 2 * CK.s * algebraMap R K x'₀ + CK.t = algebraMap R K y₀ := by
          rw [← hu_K, ← hs_K, ← ht_K, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul,
            ← map_add, ← map_add, hy₀_back]
        rw [hx'₀, hy₀] at h1
        unfold variableChangeY at h1
        linear_combination h1
      have hx₀_res : IsLocalRing.residue R x₀ =
          variableChangeX (CR.map (IsLocalRing.residue R)) (IsLocalRing.residue R x'₀) := by
        rw [← hx₀_back]
        dsimp [variableChangeX]
        simp only [map_add, map_mul, map_pow]
        rfl
      have hy₀_res : IsLocalRing.residue R y₀ =
          variableChangeY (CR.map (IsLocalRing.residue R))
            (IsLocalRing.residue R x'₀) (IsLocalRing.residue R y'₀) := by
        rw [← hy₀_back]
        dsimp [variableChangeY]
        simp only [map_add, map_mul, map_pow]
        rfl
      have hns_red' : ((CK • W₁).reduction R).toAffine.Nonsingular
          (IsLocalRing.residue R x'₀) (IsLocalRing.residue R y'₀) := by
        rw [← hred, variableChange_nonsingular_iff, ← hx₀_res, ← hy₀_res]
        exact hns_red
      exact ⟨x'₀, y'₀, hx'₀, hy'₀, hns_red'⟩

/-- **Good-Reduction Evaluation on Any `R`-Minimal Model**:
If `W_loc : WeierstrassCurve K` has good reduction over `R` (`[WeierstrassCurve.HasGoodReduction R W_loc]`),
then every `K`-rational point reduces to a nonsingular point of the special fiber
(`nonsingularReductionSet R W_loc = Set.univ`), so `nonsingularReductionSubgroup R W_loc = ⊤` and
its index `(nonsingularReductionSubgroup R W_loc).index` equals `1`. -/
theorem nonsingularReductionSet_eq_univ_of_hasGoodReduction
    (W_loc : WeierstrassCurve K) [hgood : WeierstrassCurve.HasGoodReduction R W_loc] :
    nonsingularReductionSet R W_loc = Set.univ := by
  let _ : (W_loc.reduction R).IsElliptic :=
    (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
  ext P
  simp only [Set.mem_univ, iff_true]
  cases P with
  | zero => trivial
  | some x y hns =>
    by_cases hx : ∃ x₀ : R, algebraMap R K x₀ = x
    · right
      obtain ⟨y₀, hy₀⟩ := exists_integral_y_of_integral_x R hns.1 hx
      obtain ⟨x₀, hx₀⟩ := hx
      have heq_int : (W_loc.integralModel R).toAffine.Equation x₀ y₀ := by
        have heqK := hns.1
        rw [← baseChange_integralModel_eq R W_loc] at heqK
        rw [WeierstrassCurve.Affine.equation_iff] at heqK ⊢
        apply IsFractionRing.injective R K
        simpa only [WeierstrassCurve.baseChange, map_add, map_sub, map_mul, map_pow, map_ofNat,
          WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
          WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, hx₀, hy₀] using heqK
      have heq_red : (W_loc.reduction R).toAffine.Equation
          (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀) := by
        rw [WeierstrassCurve.Affine.equation_iff] at heq_int ⊢
        have hmap := congrArg (IsLocalRing.residue R) heq_int
        simpa only [WeierstrassCurve.reduction, map_add, map_sub, map_mul, map_pow, map_ofNat,
          WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
          WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] using hmap
      have hns_red : (W_loc.reduction R).toAffine.Nonsingular
          (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀) :=
        ((W_loc.reduction R).toAffine.equation_iff_nonsingular).mp heq_red
      exact ⟨x₀, y₀, hx₀, hy₀, hns_red⟩
    · exact Or.inl hx

theorem nonsingularReductionSubgroup_index_eq_one_of_hasGoodReduction
    (W_loc : WeierstrassCurve K) [WeierstrassCurve.HasGoodReduction R W_loc] :
    (nonsingularReductionSubgroup R W_loc).index = 1 := by
  have htop : nonsingularReductionSubgroup R W_loc = ⊤ := by
    apply SetLike.ext'
    rw [nonsingularReductionSubgroup_coe, nonsingularReductionSet_eq_univ_of_hasGoodReduction]
    rfl
  rw [htop, AddSubgroup.index_top]

end DVRMinimalEquivalence

section AdicCompletionResidue

noncomputable def adicCompletionResidueFieldEquiv
    (A : Type*) [CommRing A] [IsDedekindDomain A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (v : HeightOneSpectrum A) :
    (A ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) := by
  let R_v := v.adicCompletionIntegers K
  let K_v := v.adicCompletion K
  let φ : A →+* IsLocalRing.ResidueField R_v :=
    (IsLocalRing.residue R_v).comp (algebraMap A R_v)
  have hker : RingHom.ker φ = v.asIdeal := by
    ext a
    rw [RingHom.mem_ker]
    change IsLocalRing.residue R_v (algebraMap A R_v a) = 0 ↔ a ∈ v.asIdeal
    rw [residue_eq_zero_iff]
    refine (Valuation.mem_maximalIdeal_iff _ _).trans ?_
    change Valued.v ((algebraMap A K a : K) : K_v) < 1 ↔ a ∈ v.asIdeal
    rw [v.valuedAdicCompletion_eq_valuation' (algebraMap A K a), v.valuation_lt_one_iff_mem a]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hnhds : {z : K_v | Valued.v (z - (x : K_v)) < 1} ∈ 𝓝 (x : K_v) := by
      rw [Valued.mem_nhds]
      refine ⟨1, fun z hz ↦ ?_⟩
      exact (Valuation.restrict_lt_one_iff _).mp hz
    obtain ⟨k, hk⟩ := (v.denseRange_algebraMap K).mem_nhds hnhds
    change Valued.v ((k : K_v) - (x : K_v)) < 1 at hk
    have hk_le : v.valuation K k ≤ 1 := by
      rw [← v.valuedAdicCompletion_eq_valuation' k]
      have hsum : (k : K_v) = ((k : K_v) - (x : K_v)) + (x : K_v) := by ring
      rw [hsum]
      exact (Valuation.map_add _ _ _).trans (max_le hk.le x.2)
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hk_le (1 : (ℤᵐ⁰)ˣ)
    have ha_compl : Valued.v (((algebraMap A K a : K) : K_v) - (k : K_v)) < 1 := by
      have hcoe : ((algebraMap A K a : K) : K_v) - (k : K_v) =
          ((algebraMap A K a - k : K) : K_v) := by
        change algebraMap K K_v (algebraMap A K a) - algebraMap K K_v k =
          algebraMap K K_v (algebraMap A K a - k)
        exact (map_sub (algebraMap K K_v) (algebraMap A K a) k).symm
      rw [hcoe, v.valuedAdicCompletion_eq_valuation']
      simpa using ha
    have hdiff_lt : Valued.v (((algebraMap A R_v a - x : R_v) : K_v)) < 1 := by
      have hsplit : ((algebraMap A R_v a - x : R_v) : K_v) =
          (((algebraMap A K a : K) : K_v) - (k : K_v)) + ((k : K_v) - (x : K_v)) := by
        change ((algebraMap A K a : K) : K_v) - (x : K_v) = _
        ring
      rw [hsplit]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt ha_compl hk)
    have hmem : algebraMap A R_v a - x ∈ IsLocalRing.maximalIdeal R_v :=
      (Valuation.mem_maximalIdeal_iff _ _).mpr hdiff_lt
    refine ⟨a, ?_⟩
    change IsLocalRing.residue R_v (algebraMap A R_v a) = IsLocalRing.residue R_v x
    rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

@[simp]
theorem adicCompletionResidueFieldEquiv_mk
    (A : Type*) [CommRing A] [IsDedekindDomain A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (v : HeightOneSpectrum A) (a : A) :
    adicCompletionResidueFieldEquiv A K v (Ideal.Quotient.mk v.asIdeal a) =
      IsLocalRing.residue (v.adicCompletionIntegers K)
        (algebraMap A (v.adicCompletionIntegers K) a) := by
  unfold adicCompletionResidueFieldEquiv
  rfl

instance instFiniteResidueFieldAdicCompletionIntegers
    {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) := by
  have : Finite (𝓞 K ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  exact Finite.of_equiv (𝓞 K ⧸ p.asIdeal)
    (adicCompletionResidueFieldEquiv (𝓞 K) K p).toEquiv

/-- The cardinality of the residue field of `p.adicCompletionIntegers K` equals the absolute ideal
norm `p.asIdeal.absNorm`. -/
theorem card_residueField_adicCompletionIntegers_eq_absNorm
    {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) = p.asIdeal.absNorm := by
  rw [Nat.card_congr (adicCompletionResidueFieldEquiv (𝓞 K) K p).symm.toEquiv]
  rfl


end AdicCompletionResidue

/-! ## Section 3: Unramified Primes, Global Minimal Models, Non-CM `j`, and Non-Isomorphism -/

section NumberFieldMinimalModelsAndNonIsomorphism

private theorem baseChange_eq_map {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (W : WeierstrassCurve R) : W.baseChange A = W.map (algebraMap R A) := rfl

private instance {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    CharZero (v.adicCompletion K) :=
  charZero_of_injective_algebraMap (RingHom.injective (algebraMap K (v.adicCompletion K)))

private theorem adic_val_eq_valuation
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (algebraMap K (v.adicCompletion K) x) =
      v.valuation K x :=
  v.valuedAdicCompletion_eq_valuation' x

private theorem adic_val_natCast_eq
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (n : v.adicCompletion K) =
      v.valuation K (n : K) := by
  rw [← map_natCast (algebraMap K (v.adicCompletion K))]
  exact v.valuedAdicCompletion_eq_valuation' (n : K)

private theorem adic_val_two_eq
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (2 : v.adicCompletion K) =
      v.valuation K (2 : K) := by
  simpa using adic_val_natCast_eq v 2

private theorem adic_val_three_eq
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (3 : v.adicCompletion K) =
      v.valuation K (3 : K) := by
  simpa using adic_val_natCast_eq v 3

private theorem adic_residue_eq_zero_iff_val_lt_one
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (a : v.adicCompletionIntegers K) :
    IsLocalRing.residue (v.adicCompletionIntegers K) a = 0 ↔
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (a : v.adicCompletion K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  exact Valuation.mem_maximalIdeal_iff _ _

private theorem val_le_exp_neg_one_of_lt_one {z : ℤᵐ⁰} (hz0 : z ≠ 0) (hlt : z < 1) :
    z ≤ WithZero.exp (-1 : ℤ) := by
  rw [← WithZero.exp_log hz0] at hlt ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
  exact WithZero.exp_le_exp.mpr (by omega)

private theorem val_eq_exp_neg_one_of_gt_neg_two_lt_one
    {z : ℤᵐ⁰} (hgt : WithZero.exp (-2 : ℤ) < z) (hlt : z < 1) :
    z = WithZero.exp (-1 : ℤ) := by
  have hz0 : z ≠ 0 := ne_of_gt (lt_trans WithZero.exp_pos hgt)
  rw [← WithZero.exp_log hz0] at hgt hlt ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
  rw [WithZero.exp_lt_exp] at hgt
  congr 1; omega

private theorem gaussPeriodIntegralBasis_repr_natCast
    (p : ℕ) [hp : Fact p.Prime] [NeZero p] (hp3 : p % 3 = 1) (n : ℕ) (i : Fin 3) :
    (gaussPeriodIntegralBasis p hp3).repr (n : 𝓞 (CyclicCubicField p)) i = -(n : ℤ) := by
  let b := gaussPeriodIntegralBasis p hp3
  have hs : b 0 + b 1 + b 2 = (-1 : 𝓞 (CyclicCubicField p)) := by
    have h0 : b 0 = gaussPeriodInt p hp3 0 := gaussPeriodIntegralBasis_apply p hp3 0
    have h1 : b 1 = gaussPeriodInt p hp3 1 := gaussPeriodIntegralBasis_apply p hp3 1
    have h2 : b 2 = gaussPeriodInt p hp3 2 := gaussPeriodIntegralBasis_apply p hp3 2
    rw [h0, h1, h2]
    exact sum_gaussPeriodInt_eq_neg_one p hp3
  have hsum : (n : 𝓞 (CyclicCubicField p)) = (-(n : ℤ)) • (b 0 + b 1 + b 2) := by
    rw [hs]; simp [zsmul_eq_mul]
  change b.repr (n : 𝓞 (CyclicCubicField p)) i = -(n : ℤ)
  rw [hsum, LinearEquiv.map_smul, map_add, map_add, b.repr_self, b.repr_self, b.repr_self]
  fin_cases i <;> simp


/-- On `v.adicCompletion K`, the DVR valuation attached to `maximalIdeal (v.adicCompletionIntegers K)`
coincides identically with `Valued.v`. -/
theorem dvr_valuation_eq_valued_adicCompletion
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (x : v.adicCompletion K) :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
      (v.adicCompletion K) x = Valued.v x := by
  let R_v := v.adicCompletionIntegers K
  let K_v := v.adicCompletion K
  let m_v := IsDiscreteValuationRing.maximalIdeal R_v
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R_v
  have hϖ_dvr : m_v.intValuation ϖ = WithZero.exp (-1 : ℤ) :=
    m_v.intValuation_singleton hϖ.ne_zero hϖ.maximalIdeal_eq
  have hϖ_val : (Valued.v : Valuation K_v ℤᵐ⁰) (ϖ : K_v) = WithZero.exp (-1 : ℤ) := by
    obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
    have hπ_compl : (Valued.v : Valuation K_v ℤᵐ⁰) (algebraMap K K_v π) = WithZero.exp (-1 : ℤ) := by
      change Valued.v ((π : K) : K_v) = WithZero.exp (-1 : ℤ)
      rw [v.valuedAdicCompletion_eq_valuation' π, hπ]
    have hπ_le : (Valued.v : Valuation K_v ℤᵐ⁰) (algebraMap K K_v π) ≤ 1 := by
      rw [hπ_compl, ← WithZero.exp_zero]
      exact WithZero.exp_le_exp.mpr (by omega)
    let π₀ : R_v := ⟨algebraMap K K_v π, hπ_le⟩
    have hπ₀_mem : π₀ ∈ IsLocalRing.maximalIdeal R_v := by
      refine (Valuation.mem_maximalIdeal_iff _ _).mpr ?_
      change (Valued.v : Valuation K_v ℤᵐ⁰) (algebraMap K K_v π) < 1
      rw [hπ_compl, ← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.mpr (by omega)
    have hspan : IsLocalRing.maximalIdeal R_v = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
    rw [hspan, Ideal.mem_span_singleton] at hπ₀_mem
    obtain ⟨c, hc⟩ := hπ₀_mem
    have hc_val : (Valued.v : Valuation K_v ℤᵐ⁰) (c : K_v) ≤ 1 := c.2
    have hϖ_mem : ϖ ∈ IsLocalRing.maximalIdeal R_v := by
      rw [hspan]; exact Ideal.subset_span (Set.mem_singleton ϖ)
    have hϖ_lt1 : (Valued.v : Valuation K_v ℤᵐ⁰) (ϖ : K_v) < 1 :=
      (Valuation.mem_maximalIdeal_iff _ _).mp hϖ_mem
    have hϖ_ne0 : (Valued.v : Valuation K_v ℤᵐ⁰) (ϖ : K_v) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact fun h0 ↦ hϖ.ne_zero (Subtype.ext h0)
    have hϖ_le : (Valued.v : Valuation K_v ℤᵐ⁰) (ϖ : K_v) ≤ WithZero.exp (-1 : ℤ) :=
      val_le_exp_neg_one_of_lt_one hϖ_ne0 hϖ_lt1
    apply le_antisymm hϖ_le
    have hprod : WithZero.exp (-1 : ℤ) =
        (Valued.v : Valuation K_v ℤᵐ⁰) (ϖ : K_v) * (Valued.v : Valuation K_v ℤᵐ⁰) (c : K_v) := by
      rw [← hπ_compl]
      have hc' : (π₀ : K_v) = (ϖ : K_v) * (c : K_v) := congrArg Subtype.val hc
      change Valued.v (π₀ : K_v) = _
      rw [hc', Valuation.map_mul]
    calc WithZero.exp (-1 : ℤ)
        = (Valued.v : Valuation K_v ℤᵐ⁰) (ϖ : K_v) * (Valued.v : Valuation K_v ℤᵐ⁰) (c : K_v) := hprod
      _ ≤ (Valued.v : Valuation K_v ℤᵐ⁰) (ϖ : K_v) * 1 := mul_le_mul' le_rfl hc_val
      _ = (Valued.v : Valuation K_v ℤᵐ⁰) (ϖ : K_v) := mul_one _
  have hint : ∀ a : R_v, m_v.intValuation a = (Valued.v : Valuation K_v ℤᵐ⁰) (a : K_v) := by
    intro a
    by_cases ha : a = 0
    · subst ha; simp
    · obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
      have hu_dvr : m_v.intValuation (u : R_v) = 1 :=
        intValuation_eq_one_iff.mpr (IsLocalRing.notMem_maximalIdeal.mpr u.isUnit)
      have hu_val : (Valued.v : Valuation K_v ℤᵐ⁰) ((u : R_v) : K_v) = 1 := by
        apply le_antisymm (u : R_v).2
        have h1 : (Valued.v : Valuation K_v ℤᵐ⁰) ((u : R_v) : K_v) *
            (Valued.v : Valuation K_v ℤᵐ⁰) ((↑u⁻¹ : R_v) : K_v) = 1 := by
          rw [← Valuation.map_mul]
          have : ((u : R_v) : K_v) * ((↑u⁻¹ : R_v) : K_v) = 1 := by
            exact_mod_cast Units.mul_inv u
          rw [this, Valuation.map_one]
        calc (1 : ℤᵐ⁰)
            = (Valued.v : Valuation K_v ℤᵐ⁰) ((u : R_v) : K_v) *
                (Valued.v : Valuation K_v ℤᵐ⁰) ((↑u⁻¹ : R_v) : K_v) := h1.symm
          _ ≤ (Valued.v : Valuation K_v ℤᵐ⁰) ((u : R_v) : K_v) * 1 :=
                mul_le_mul' le_rfl (↑u⁻¹ : R_v).2
          _ = (Valued.v : Valuation K_v ℤᵐ⁰) ((u : R_v) : K_v) := mul_one _
      push_cast
      rw [Valuation.map_mul, map_pow, hu_dvr, hϖ_dvr, one_mul,
        Valuation.map_mul, map_pow, hu_val, hϖ_val, one_mul]
  obtain ⟨a, b, hb, hfrac⟩ := IsFractionRing.div_surjective (A := R_v) x
  rw [← hfrac, map_div₀, map_div₀, valuation_of_algebraMap, valuation_of_algebraMap, hint a, hint b]
  rfl

/-- Sufficient criterion for `WeierstrassCurve.IsMinimal R W_loc` over any discrete valuation ring:
if `W_loc` is `R`-integral and `exp (-12) < v(W_loc.Δ)`, then `W_loc` is `R`-minimal. -/
theorem dvr_isMinimal_of_exp_neg_twelve_lt_val_Δ
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {L : Type*} [Field L] [Algebra R L] [IsFractionRing R L]
    (W_loc : WeierstrassCurve L) (hInt : WeierstrassCurve.IsIntegral R W_loc)
    (hlt : WithZero.exp (-12 : ℤ) <
      (IsDiscreteValuationRing.maximalIdeal R).valuation L W_loc.Δ) :
    WeierstrassCurve.IsMinimal R W_loc := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation L
  rw [WeierstrassCurve.isMinimal_iff]
  refine ⟨by dsimp only; rwa [one_smul], ?_⟩
  intro C hIntC hle
  dsimp only at hIntC hle ⊢
  rw [one_smul] at hle ⊢
  by_contra hnot
  have hstrict : valuation_Δ_aux R W_loc < valuation_Δ_aux R (C • W_loc) := lt_of_not_ge hnot
  have hv_strict : v W_loc.Δ < v (C • W_loc).Δ := by
    rw [← Subtype.coe_lt_coe, valuation_Δ_aux_eq_of_isIntegral R W_loc,
      valuation_Δ_aux_eq_of_isIntegral R (C • W_loc)] at hstrict
    exact hstrict
  have hC_le1 : v (C • W_loc).Δ ≤ 1 := by
    obtain ⟨W_R, hWR⟩ := hIntC.integral
    rw [hWR, baseChange_eq_map, WeierstrassCurve.map_Δ]
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) W_R.Δ
  have hΔ_ne0 : v W_loc.Δ ≠ 0 := ne_of_gt (lt_trans WithZero.exp_pos hlt)
  rw [variableChange_Δ, Valuation.map_mul, Valuation.map_pow, Units.val_inv_eq_inv_val,
    map_inv₀] at hv_strict hC_le1
  have hu_ne0 : v (C.u : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr C.u.ne_zero
  set nu : ℤ := WithZero.log (v (C.u : L))
  set nΔ : ℤ := WithZero.log (v W_loc.Δ)
  have hvu : v (C.u : L) = WithZero.exp nu := (WithZero.exp_log hu_ne0).symm
  have hvΔ : v W_loc.Δ = WithZero.exp nΔ := (WithZero.exp_log hΔ_ne0).symm
  change WithZero.exp (-12 : ℤ) < v W_loc.Δ at hlt
  rw [hvΔ] at hlt
  rw [hvu, hvΔ] at hv_strict hC_le1
  have hlΔ : -12 < nΔ := WithZero.exp_lt_exp.mp hlt
  have hpow : (WithZero.exp nu)⁻¹ ^ 12 = WithZero.exp (-12 * nu) := by
    rw [← WithZero.exp_neg, ← WithZero.exp_nsmul, nsmul_eq_mul]
    congr 1; ring
  rw [hpow, ← WithZero.exp_add] at hv_strict hC_le1
  have hlt_z : nΔ < -12 * nu + nΔ := WithZero.exp_lt_exp.mp hv_strict
  have hle_z : -12 * nu + nΔ ≤ 0 := by
    rw [← WithZero.exp_zero] at hC_le1
    exact WithZero.exp_le_exp.mp hC_le1
  omega

/-- On a global minimal model `W` over `K`, `numberFieldLocalTamagawa W v` equals the index of
`nonsingularReductionSubgroup (v.adicCompletionIntegers K) (W.baseChange (v.adicCompletion K))`. -/
theorem numberFieldLocalTamagawa_eq_index_of_isGlobalMinimalModel
    {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K} [hW : W.IsElliptic]
    (_hmin : IsNumberFieldGlobalMinimalModel W) (v : HeightOneSpectrum (𝓞 K))
    [WeierstrassCurve.IsMinimal (v.adicCompletionIntegers K)
      (W.baseChange (v.adicCompletion K))] :
    numberFieldLocalTamagawa W v =
      (nonsingularReductionSubgroup (v.adicCompletionIntegers K)
        (W.baseChange (v.adicCompletion K))).index := by
  let R_v := v.adicCompletionIntegers K
  let K_v := v.adicCompletion K
  let W_v := W.baseChange K_v
  have hΔ : W_v.Δ ≠ 0 := by
    dsimp [W_v]; rw [baseChange_eq_map, WeierstrassCurve.map_Δ]
    exact (_root_.map_ne_zero (algebraMap K K_v)).mpr hW.1.ne_zero
  unfold numberFieldLocalTamagawa
  have : WeierstrassCurve.IsMinimal R_v ((W_v.exists_isMinimal R_v).choose • W_v) :=
    (W_v.exists_isMinimal R_v).choose_spec
  exact nonsingularReductionSubgroup_index_eq_of_isMinimal R_v hΔ
    (rfl : (W_v.exists_isMinimal R_v).choose • W_v = W_v.minimal R_v)

/-- At every place `v` where `v.valuation K W.Δ = 1` on a global minimal model `W`, `W` has good
reduction at `v` and `numberFieldLocalTamagawa W v = 1`. -/
theorem numberFieldLocalTamagawa_eq_one_of_val_Δ_eq_one
    {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K} [hW : W.IsElliptic]
    (hmin : IsNumberFieldGlobalMinimalModel W) (v : HeightOneSpectrum (𝓞 K))
    (hval : v.valuation K W.Δ = 1) :
    numberFieldLocalTamagawa W v = 1 := by
  let R_v := v.adicCompletionIntegers K
  let K_v := v.adicCompletion K
  let W_v := W.baseChange K_v
  have : WeierstrassCurve.IsMinimal R_v W_v := hmin.2 v
  rw [numberFieldLocalTamagawa_eq_index_of_isGlobalMinimalModel hmin v]
  have hv_compl : (IsDiscreteValuationRing.maximalIdeal R_v).valuation K_v W_v.Δ = 1 := by
    dsimp [W_v]
    rw [dvr_valuation_eq_valued_adicCompletion, baseChange_eq_map,
      WeierstrassCurve.map_Δ]
    change Valued.v ((W.Δ : K) : K_v) = 1
    rw [v.valuedAdicCompletion_eq_valuation' W.Δ, hval]
  have hgood : WeierstrassCurve.HasGoodReduction R_v W_v := by
    rw [WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction,
      WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    change (W_v.reduction R_v).Δ ≠ 0
    rw [WeierstrassCurve.reduction, WeierstrassCurve.map_Δ]
    intro h0
    have hlt := (dvr_residue_eq_zero_iff_val_lt_one R_v K_v (W_v.integralModel R_v).Δ).mp h0
    have hΔ_eq : algebraMap R_v K_v (W_v.integralModel R_v).Δ = W_v.Δ := by
      have := congrArg WeierstrassCurve.Δ (baseChange_integralModel_eq R_v W_v)
      simpa [baseChange_eq_map, WeierstrassCurve.map_Δ] using this
    rw [hΔ_eq, hv_compl] at hlt
    exact lt_irrefl 1 hlt
  have : WeierstrassCurve.HasGoodReduction R_v W_v := hgood
  exact nonsingularReductionSubgroup_index_eq_one_of_hasGoodReduction R_v W_v

/-- Every rational prime `q ≠ p` is unramified in `CyclicCubicField p` (`p % 3 = 1`): at every
`v : HeightOneSpectrum (𝓞 (CyclicCubicField p))`, `v.valuation K_p q = exp (-1)` if
`(q : 𝓞 K_p) ∈ v.asIdeal`, and `v.valuation K_p q = 1` otherwise. -/
theorem valuation_natCast_cyclicCubic_of_ne_conductor
    (p : ℕ) [hp : Fact p.Prime] [NeZero p] (hp3 : p % 3 = 1)
    {q : ℕ} (hq : q.Prime) (hqp : q ≠ p)
    (v : HeightOneSpectrum (𝓞 (CyclicCubicField p))) :
    (((q : 𝓞 (CyclicCubicField p)) ∈ v.asIdeal →
      v.valuation (CyclicCubicField p) (q : CyclicCubicField p) = WithZero.exp (-1 : ℤ)) ∧
     ((q : 𝓞 (CyclicCubicField p)) ∉ v.asIdeal →
      v.valuation (CyclicCubicField p) (q : CyclicCubicField p) = 1)) := by
  let K := CyclicCubicField p
  have hnd_discr : ¬ (q : ℤ) ∣ NumberField.discr K := by
    rw [discr_cyclicCubicField p hp3]
    intro hd
    have hnat : q ∣ p ^ 2 := Int.natCast_dvd_natCast.mp (by simpa using hd)
    exact hqp ((hp.out.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hnat)).resolve_left hq.ne_one)
  have hunram : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(q : ℤ)}) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
      (Nat.prime_iff_prime_int.mp hq)).mp hnd_discr
  have hram1 := Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp hunram
  refine ⟨fun hmem ↦ ?_, fun hnot ↦ ?_⟩
  · let v' : FinPlace K := v
    have hres : v'.resPrime.val = q := by
      have hmem_z : (q : ℤ) ∈ v.asIdeal.under ℤ := hmem
      have hle : Ideal.span {(q : ℤ)} ≤ v.asIdeal.under ℤ :=
        (Ideal.span_singleton_le_iff_mem _).mpr hmem_z
      have hmax : (Ideal.span {(q : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible
          (Nat.prime_iff_prime_int.mp hq).irreducible
      have hprime_under : (v.asIdeal.under ℤ).IsPrime := v.isPrime.under ℤ
      have heq_under : Ideal.span {(q : ℤ)} = v.asIdeal.under ℤ :=
        hmax.eq_of_le hprime_under.ne_top hle
      change Ideal.absNorm (v.asIdeal.under ℤ) = q
      rw [← heq_under, Ideal.absNorm_span_singleton]
      simp
    have hlo : v.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := by
      refine ⟨?_⟩
      have h1 := FinPlace.under_int v'
      rw [hres] at h1
      exact h1.symm
    haveI : v.asIdeal.IsPrime := v.isPrime
    have he1 : v'.e = 1 := hram1 v.asIdeal hlo
    have hval := FinPlace.valuation_resPrime v'
    rw [hres, he1] at hval
    exact hval
  · rw [← map_natCast (algebraMap (𝓞 K) K), valuation_of_algebraMap]
    exact intValuation_eq_one_iff.mpr hnot

/-- `E_p = x024Curve.baseChange (CyclicCubicField p)` is unconditionally a global minimal
Weierstrass model over `𝓞 (CyclicCubicField p)` for every prime `p ≡ 1 (mod 3)`. -/
theorem isNumberFieldGlobalMinimalModel_x024Curve_cyclicCubic
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    IsNumberFieldGlobalMinimalModel (x024Curve.baseChange (CyclicCubicField p)) := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  have hp_gt3 : 3 < p := prime_gt_three_of_mod_three_eq_one hp.out hp3
  have h2p : (2 : ℕ) ≠ p := by omega
  have h3p : (3 : ℕ) ≠ p := by omega
  have hIntK : WeierstrassCurve.IsIntegral (𝓞 K) (x024Curve.baseChange K) := by
    refine ⟨cubicTwoTorsionCurve (-2 : 𝓞 K) 1 2, ?_⟩
    ext <;> (simp [x024Curve, cubicTwoTorsionCurve, baseChange_eq_map, map_ofNat]; try ring)
  refine ⟨hIntK, fun v ↦ ?_⟩
  let R_v := v.adicCompletionIntegers K
  let K_v := v.adicCompletion K
  have hInt_v : WeierstrassCurve.IsIntegral R_v ((x024Curve.baseChange K).baseChange K_v) := by
    refine ⟨cubicTwoTorsionCurve (-2 : R_v) 1 2, ?_⟩
    ext <;> (simp [x024Curve, cubicTwoTorsionCurve, baseChange_eq_map, map_ofNat]; try ring)
  refine dvr_isMinimal_of_exp_neg_twelve_lt_val_Δ R_v _ hInt_v ?_
  rw [dvr_valuation_eq_valued_adicCompletion, baseChange_eq_map, WeierstrassCurve.map_Δ]
  change WithZero.exp (-12 : ℤ) < Valued.v (((x024Curve.baseChange K).Δ : K) : K_v)
  rw [v.valuedAdicCompletion_eq_valuation']
  have hΔ : (x024Curve.baseChange K).Δ = ((2 : ℕ) : K) ^ 8 * ((3 : ℕ) : K) ^ 2 := by
    rw [baseChange_eq_map, WeierstrassCurve.map_Δ, x024Curve_Δ]
    norm_num
  rw [hΔ, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
  have hv2 := valuation_natCast_cyclicCubic_of_ne_conductor p hp3 Nat.prime_two h2p v
  have hv3 := valuation_natCast_cyclicCubic_of_ne_conductor p hp3 Nat.prime_three h3p v
  by_cases h2m : (2 : 𝓞 K) ∈ v.asIdeal
  · have h3not : (3 : 𝓞 K) ∉ v.asIdeal := by
      intro h3m
      have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by
        have : (1 : 𝓞 K) = (3 : 𝓞 K) - (2 : 𝓞 K) := by norm_num
        rw [this]; exact v.asIdeal.sub_mem h3m h2m
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    rw [hv2.1 h2m, hv3.2 h3not, one_pow, mul_one, ← WithZero.exp_nsmul, nsmul_eq_mul]
    exact WithZero.exp_lt_exp.mpr (by omega)
  · rw [hv2.2 h2m, one_pow, one_mul]
    by_cases h3m : (3 : 𝓞 K) ∈ v.asIdeal
    · rw [hv3.1 h3m, ← WithZero.exp_nsmul, nsmul_eq_mul]
      exact WithZero.exp_lt_exp.mpr (by omega)
    · rw [hv3.2 h3m, one_pow, ← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.mpr (by omega)

/-- `E_{p, q} = (x024Twist q).baseChange (CyclicCubicField p)` is unconditionally a global minimal
Weierstrass model over `𝓞 (CyclicCubicField p)` for every prime `p ≡ 1 (mod 3)` and every prime
`q ≠ p` with `q % 24 = 5` (both when `q` is inert and when `q` splits in `K_p`). -/
theorem isNumberFieldGlobalMinimalModel_x024Twist_cyclicCubic
    (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) (hqp : q ≠ p) (hq24 : q % 24 = 5) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    IsNumberFieldGlobalMinimalModel ((x024Twist q).baseChange (CyclicCubicField p)) := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  have hp_gt3 : 3 < p := prime_gt_three_of_mod_three_eq_one hp.out hp3
  have h2p : (2 : ℕ) ≠ p := by omega
  have h3p : (3 : ℕ) ≠ p := by omega
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  have hIntK : WeierstrassCurve.IsIntegral (𝓞 K) ((x024Twist q).baseChange K) := by
    refine ⟨cubicTwoTorsionCurve (-2 * (q : 𝓞 K)) (q : 𝓞 K) (2 * (q : 𝓞 K)), ?_⟩
    ext <;> (simp [x024Twist, cubicTwoTorsionCurve, baseChange_eq_map, map_ofNat]; try ring)
  refine ⟨hIntK, fun v ↦ ?_⟩
  let R_v := v.adicCompletionIntegers K
  let K_v := v.adicCompletion K
  have hInt_v : WeierstrassCurve.IsIntegral R_v (((x024Twist q).baseChange K).baseChange K_v) := by
    refine ⟨cubicTwoTorsionCurve (-2 * (q : R_v)) (q : R_v) (2 * (q : R_v)), ?_⟩
    ext <;> (simp [x024Twist, cubicTwoTorsionCurve, baseChange_eq_map, map_ofNat]; try ring)
  refine dvr_isMinimal_of_exp_neg_twelve_lt_val_Δ R_v _ hInt_v ?_
  rw [dvr_valuation_eq_valued_adicCompletion, baseChange_eq_map, WeierstrassCurve.map_Δ]
  change WithZero.exp (-12 : ℤ) < Valued.v ((((x024Twist q).baseChange K).Δ : K) : K_v)
  rw [v.valuedAdicCompletion_eq_valuation']
  have hΔ : ((x024Twist q).baseChange K).Δ = ((2 : ℕ) : K) ^ 8 * ((3 : ℕ) : K) ^ 2 * (q : K) ^ 6 := by
    rw [baseChange_eq_map, WeierstrassCurve.map_Δ, x024Twist_Δ]
    push_cast; norm_num
  rw [hΔ, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow]
  have hv2 := valuation_natCast_cyclicCubic_of_ne_conductor p hp3 Nat.prime_two h2p v
  have hv3 := valuation_natCast_cyclicCubic_of_ne_conductor p hp3 Nat.prime_three h3p v
  have hvq := valuation_natCast_cyclicCubic_of_ne_conductor p hp3 hq.out hqp v
  have hcop_not_both : ∀ {a b : ℕ}, a.Prime → b.Prime → a ≠ b →
      (a : 𝓞 K) ∈ v.asIdeal → (b : 𝓞 K) ∉ v.asIdeal := by
    intro a b ha hb hab ham hbm
    have hcop : Nat.Coprime a b := (Nat.coprime_primes ha hb).mpr hab
    have hbez := Nat.gcd_eq_gcd_ab a b
    rw [hcop] at hbez
    have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by
      have hcast : (1 : 𝓞 K) =
          (a : 𝓞 K) * (Nat.gcdA a b : 𝓞 K) + (b : 𝓞 K) * (Nat.gcdB a b : 𝓞 K) := by
        exact_mod_cast hbez
      rw [hcast]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_right _ ham) (v.asIdeal.mul_mem_right _ hbm)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  by_cases h2m : (2 : 𝓞 K) ∈ v.asIdeal
  · rw [hv2.1 h2m, hv3.2 (hcop_not_both Nat.prime_two Nat.prime_three (by decide) h2m),
      hvq.2 (hcop_not_both Nat.prime_two hq.out hq2.symm h2m), one_pow, one_pow, mul_one, mul_one,
      ← WithZero.exp_nsmul, nsmul_eq_mul]
    exact WithZero.exp_lt_exp.mpr (by omega)
  · rw [hv2.2 h2m, one_pow, one_mul]
    by_cases h3m : (3 : 𝓞 K) ∈ v.asIdeal
    · rw [hv3.1 h3m, hvq.2 (hcop_not_both Nat.prime_three hq.out hq3.symm h3m),
        one_pow, mul_one, ← WithZero.exp_nsmul, nsmul_eq_mul]
      exact WithZero.exp_lt_exp.mpr (by omega)
    · rw [hv3.2 h3m, one_pow, one_mul]
      by_cases hqm : (q : 𝓞 K) ∈ v.asIdeal
      · rw [hvq.1 hqm, ← WithZero.exp_nsmul, nsmul_eq_mul]
        exact WithZero.exp_lt_exp.mpr (by omega)
      · rw [hvq.2 hqm, one_pow, ← WithZero.exp_zero]
        exact WithZero.exp_lt_exp.mpr (by omega)

/-- Non-integrality of `j(E_{p, q}) = 35152 / 9` in `𝓞 (CyclicCubicField p)` (`[K_p : ℚ] = 3`):
in particular `E_{p, q}` does not have potential good reduction at `(3)` and hence has no complex
multiplication. -/
theorem x024Twist_j_not_integral_cyclicCubic
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) (q : ℕ) [NeZero q] :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    ¬ ∃ r : 𝓞 (CyclicCubicField p),
      algebraMap (𝓞 (CyclicCubicField p)) (CyclicCubicField p) r =
        ((x024Twist q).baseChange (CyclicCubicField p)).j := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  rintro ⟨r, hr⟩
  have hj : ((x024Twist q).baseChange K).j = (35152 : K) / 9 := by
    change ((x024Twist q).map (algebraMap ℚ K)).j = (35152 : K) / 9
    rw [WeierstrassCurve.map_j, x024Twist_j]
    norm_num
  rw [hj] at hr
  have hmul_K : algebraMap (𝓞 K) K ((9 : 𝓞 K) * r) = algebraMap (𝓞 K) K (35152 : 𝓞 K) := by
    change (9 : K) * algebraMap (𝓞 K) K r = (35152 : K)
    rw [hr]; norm_num
  have hmul_O : (9 : 𝓞 K) * r = (35152 : 𝓞 K) :=
    NumberField.RingOfIntegers.coe_injective hmul_K
  have hmem : ((35152 : ℕ) : 𝓞 K) ∈ Ideal.span {((3 : ℕ) : 𝓞 K)} := by
    refine Ideal.mem_span_singleton.mpr ⟨(3 : 𝓞 K) * r, ?_⟩
    push_cast; linear_combination -hmul_O
  have hrepr := (mem_span_nat_ringOfIntegers_iff_repr_dvd p hp3 3 ((35152 : ℕ) : 𝓞 K)).mp hmem 0
  rw [gaussPeriodIntegralBasis_repr_natCast p hp3 35152 0] at hrepr
  omega

/-- **Pairwise `K_p`-Non-Isomorphism Across Twist Primes `q₁ ≠ q₂`**:
For distinct primes `q₁ ≠ q₂` (`qᵢ ≠ p`, `qᵢ % 24 = 5`),
`(x024Twist q₁).baseChange (CyclicCubicField p)` and
`(x024Twist q₂).baseChange (CyclicCubicField p)` are not `K_p`-isomorphic. -/
theorem x024Twist_not_isomorphic_cyclicCubic
    (p q₁ q₂ : ℕ) [hp : Fact p.Prime] [hq₁ : Fact q₁.Prime] [hq₂ : Fact q₂.Prime]
    (hp3 : p % 3 = 1) (hq₁p : q₁ ≠ p) (hq₂p : q₂ ≠ p)
    (hq₁24 : q₁ % 24 = 5) (hq₂24 : q₂ % 24 = 5) (hne : q₁ ≠ q₂) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    ¬ ∃ C : VariableChange (CyclicCubicField p),
      C • ((x024Twist q₁).baseChange (CyclicCubicField p)) =
        (x024Twist q₂).baseChange (CyclicCubicField p) := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  letI : NeZero q₁ := ⟨hq₁.out.ne_zero⟩
  letI : NeZero q₂ := ⟨hq₂.out.ne_zero⟩
  let K := CyclicCubicField p
  let E₁ := (x024Twist q₁).baseChange K
  let E₂ := (x024Twist q₂).baseChange K
  rintro ⟨C, hCE⟩
  have hmin₁ := isNumberFieldGlobalMinimalModel_x024Twist_cyclicCubic p q₁ hp3 hq₁p hq₁24
  have hmin₂ := isNumberFieldGlobalMinimalModel_x024Twist_cyclicCubic p q₂ hp3 hq₂p hq₂24
  have hspan_ne_top : Ideal.span {(q₁ : 𝓞 K)} ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    obtain ⟨u, hu⟩ := htop
    have hnorm : Algebra.norm ℤ (1 : 𝓞 K) = Algebra.norm ℤ ((q₁ : 𝓞 K) * u) :=
      congrArg (Algebra.norm ℤ) hu
    have hq_norm : Algebra.norm ℤ (q₁ : 𝓞 K) = (q₁ : ℤ) ^ 3 := by
      have : (q₁ : 𝓞 K) = algebraMap ℤ (𝓞 K) (q₁ : ℤ) := by simp
      rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank, finrank_cyclicCubicField p hp3]
    rw [map_one, map_mul, hq_norm] at hnorm
    have hdvd : (q₁ : ℤ) ∣ 1 := ⟨(q₁ : ℤ) ^ 2 * Algebra.norm ℤ u, by linear_combination hnorm⟩
    exact hq₁.out.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)
  obtain ⟨M, hM_max, hle_M⟩ := Ideal.exists_le_maximal (Ideal.span {(q₁ : 𝓞 K)}) hspan_ne_top
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot
    have hq0 : (q₁ : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) :=
      hbot ▸ hle_M (Ideal.subset_span (Set.mem_singleton _))
    rw [Ideal.mem_bot] at hq0
    have h0 : (q₁ : K) = 0 := by
      simpa using congrArg (algebraMap (𝓞 K) K) hq0
    exact (Nat.cast_ne_zero.mpr hq₁.out.ne_zero) h0
  let v : HeightOneSpectrum (𝓞 K) := ⟨M, hM_max.isPrime, hM_ne_bot⟩
  have hq₁_mem : (q₁ : 𝓞 K) ∈ v.asIdeal :=
    hle_M (Ideal.subset_span (Set.mem_singleton _))
  have hcop12 : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁.out hq₂.out).mpr hne
  have hcop12_2 : Nat.Coprime q₁ 2 := (Nat.coprime_primes hq₁.out Nat.prime_two).mpr (by omega)
  have hcop12_3 : Nat.Coprime q₁ 3 := (Nat.coprime_primes hq₁.out Nat.prime_three).mpr (by omega)
  have hnot_mem_of_cop : ∀ {b : ℕ}, Nat.Coprime q₁ b → (b : 𝓞 K) ∉ v.asIdeal := by
    intro b hcop hbm
    have hbez := Nat.gcd_eq_gcd_ab q₁ b
    rw [hcop] at hbez
    have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by
      have hcast : (1 : 𝓞 K) =
          (q₁ : 𝓞 K) * (Nat.gcdA q₁ b : 𝓞 K) + (b : 𝓞 K) * (Nat.gcdB q₁ b : 𝓞 K) := by
        exact_mod_cast hbez
      rw [hcast]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_right _ hq₁_mem) (v.asIdeal.mul_mem_right _ hbm)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  let R_v := v.adicCompletionIntegers K
  let K_v := v.adicCompletion K
  have : WeierstrassCurve.IsMinimal R_v (E₁.baseChange K_v) := hmin₁.2 v
  have : WeierstrassCurve.IsMinimal R_v (E₂.baseChange K_v) := hmin₂.2 v
  have hCK : (C.baseChange K_v) • (E₁.baseChange K_v) = E₂.baseChange K_v := by
    have h1 : (C • E₁).map (algebraMap K K_v) =
        (C.map (algebraMap K K_v)) • (E₁.map (algebraMap K K_v)) :=
      (WeierstrassCurve.map_variableChange E₁ C (algebraMap K K_v)).symm
    have h2 : (C • E₁).map (algebraMap K K_v) = E₂.map (algebraMap K K_v) :=
      congrArg (fun W ↦ W.map (algebraMap K K_v)) hCE
    exact h1.symm.trans h2
  have hΔ₁_ne : (E₁.baseChange K_v).Δ ≠ 0 := by
    have hE₁ : E₁.IsElliptic := inferInstance
    rw [baseChange_eq_map, WeierstrassCurve.map_Δ]
    exact (_root_.map_ne_zero (algebraMap K K_v)).mpr hE₁.1.ne_zero
  have hu1 := (dvr_valuation_u_eq_one_and_integral_variableChange_of_isMinimal R_v hΔ₁_ne hCK).1
  rw [dvr_valuation_eq_valued_adicCompletion] at hu1
  have hu1_K : v.valuation K (C.u : K) = 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation' (C.u : K)]
    exact hu1
  have hΔ_eq : E₂.Δ = (↑C.u⁻¹ : K) ^ 12 * E₁.Δ := by
    dsimp [E₁, E₂]; rw [← hCE, variableChange_Δ]
  have hv_Δ_eq : v.valuation K E₂.Δ = v.valuation K E₁.Δ := by
    rw [hΔ_eq, Valuation.map_mul, Valuation.map_pow, Units.val_inv_eq_inv_val, map_inv₀,
      hu1_K, inv_one, one_pow, one_mul]
  have h2p : (2 : ℕ) ≠ p := by
    have := prime_gt_three_of_mod_three_eq_one hp.out hp3; omega
  have h3p : (3 : ℕ) ≠ p := by
    have := prime_gt_three_of_mod_three_eq_one hp.out hp3; omega
  have hv2 := (valuation_natCast_cyclicCubic_of_ne_conductor p hp3 Nat.prime_two h2p v).2
    (hnot_mem_of_cop hcop12_2)
  have hv3 := (valuation_natCast_cyclicCubic_of_ne_conductor p hp3 Nat.prime_three h3p v).2
    (hnot_mem_of_cop hcop12_3)
  have hvq₁ := (valuation_natCast_cyclicCubic_of_ne_conductor p hp3 hq₁.out hq₁p v).1 hq₁_mem
  have hvq₂ := (valuation_natCast_cyclicCubic_of_ne_conductor p hp3 hq₂.out hq₂p v).2
    (hnot_mem_of_cop hcop12)
  have hE₁_Δ : E₁.Δ = ((2 : ℕ) : K) ^ 8 * ((3 : ℕ) : K) ^ 2 * (q₁ : K) ^ 6 := by
    dsimp [E₁]; rw [baseChange_eq_map, WeierstrassCurve.map_Δ, x024Twist_Δ]
    push_cast; norm_num
  have hE₂_Δ : E₂.Δ = ((2 : ℕ) : K) ^ 8 * ((3 : ℕ) : K) ^ 2 * (q₂ : K) ^ 6 := by
    dsimp [E₂]; rw [baseChange_eq_map, WeierstrassCurve.map_Δ, x024Twist_Δ]
    push_cast; norm_num
  have hv₁ : v.valuation K E₁.Δ = WithZero.exp (-6 : ℤ) := by
    rw [hE₁_Δ, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_pow, hv2, hv3, hvq₁, one_pow, one_pow, mul_one, one_mul,
      ← WithZero.exp_nsmul, nsmul_eq_mul]
    norm_num
  have hv₂ : v.valuation K E₂.Δ = WithZero.exp (0 : ℤ) := by
    rw [hE₂_Δ, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_pow, hv2, hv3, hvq₂, one_pow, one_pow, one_pow, mul_one, mul_one,
      WithZero.exp_zero]
  rw [hv₁, hv₂] at hv_Δ_eq
  have := WithZero.exp_injective hv_Δ_eq
  omega

end NumberFieldMinimalModelsAndNonIsomorphism

/-! ## Section 4: Local and Global Tamagawa Numbers of `E_p` (`8`) and `E_{p, q}` (`16`) Over `CyclicCubicField p` -/

section LocalAndGlobalTamagawaOverCyclicCubic

/-- In any inert completion `v_ℓ = inertHeightOneSpectrum K ℓ hℓ`, `(ℓ : R_ℓ)` is a uniformizer:
`Valued.v (a : K_ℓ) < 1 ↔ ∃ b : R_ℓ, a = (ℓ : R_ℓ) * b`. -/
theorem inertAdic_val_lt_one_iff_dvd
    {K : Type} [Field K] [NumberField K] {ℓ : ℕ} (hℓ : IsInertPrimeInNumberField K ℓ)
    (a : (inertHeightOneSpectrum K ℓ hℓ).adicCompletionIntegers K) :
    (Valued.v : Valuation ((inertHeightOneSpectrum K ℓ hℓ).adicCompletion K) ℤᵐ⁰)
      (a : (inertHeightOneSpectrum K ℓ hℓ).adicCompletion K) < 1 ↔
      ∃ b : (inertHeightOneSpectrum K ℓ hℓ).adicCompletionIntegers K,
        a = (ℓ : (inertHeightOneSpectrum K ℓ hℓ).adicCompletionIntegers K) * b := by
  let v := inertHeightOneSpectrum K ℓ hℓ
  let R_v := v.adicCompletionIntegers K
  let K_v := v.adicCompletion K
  have hℓ_ne0 : (ℓ : K_v) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.1.ne_zero
  have hvℓ : (Valued.v : Valuation K_v ℤᵐ⁰) (ℓ : K_v) = WithZero.exp (-1 : ℤ) := by
    rw [adic_val_natCast_eq v ℓ]
    exact valuation_inertHeightOneSpectrum_self ℓ hℓ
  constructor
  · intro hlt
    by_cases ha0 : (a : K_v) = 0
    · refine ⟨0, Subtype.ext ?_⟩
      simpa using ha0
    · have ha_le : (Valued.v : Valuation K_v ℤᵐ⁰) (a : K_v) ≤ WithZero.exp (-1 : ℤ) :=
        val_le_exp_neg_one_of_lt_one ((Valuation.ne_zero_iff _).mpr ha0) hlt
      have hdiv_le : (Valued.v : Valuation K_v ℤᵐ⁰) ((a : K_v) / (ℓ : K_v)) ≤ 1 := by
        rw [map_div₀, hvℓ]
        calc (Valued.v : Valuation K_v ℤᵐ⁰) (a : K_v) / WithZero.exp (-1 : ℤ)
            ≤ WithZero.exp (-1 : ℤ) / WithZero.exp (-1 : ℤ) :=
              div_le_div_of_nonneg_right ha_le zero_le
          _ = 1 := div_self WithZero.exp_ne_zero
      refine ⟨⟨(a : K_v) / (ℓ : K_v), hdiv_le⟩, Subtype.ext ?_⟩
      change (a : K_v) = (ℓ : K_v) * ((a : K_v) / (ℓ : K_v))
      exact (mul_div_cancel₀ (a : K_v) hℓ_ne0).symm
  · rintro ⟨b, rfl⟩
    change (Valued.v : Valuation K_v ℤᵐ⁰) ((ℓ : K_v) * (b : K_v)) < 1
    rw [Valuation.map_mul, hvℓ]
    calc WithZero.exp (-1 : ℤ) * (Valued.v : Valuation K_v ℤᵐ⁰) (b : K_v)
        ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul' le_rfl b.2
      _ = WithZero.exp (-1 : ℤ) := mul_one _
      _ < 1 := by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)

/-- **Artin–Schreier Obstruction in the Inert `2`-Adic Residue Field `𝔽_8`**:
When `p` is prime (`p % 3 = 1`) and `2` is inert in `K_p = CyclicCubicField p` (`[𝔽_{v_2} : 𝔽_2] = 3`
odd), `z ^ 2 + z ≠ 1` for every `z` in `IsLocalRing.ResidueField (v_2.adicCompletionIntegers K_p)`
(and `x ^ 2 + x - 1 ∉ Ideal.span {(2 : 𝓞 K_p)}` for every `x : 𝓞 K_p`). -/
theorem not_mem_span_two_sq_add_self_sub_one
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    ∀ x : 𝓞 (CyclicCubicField p),
      x ^ 2 + x - 1 ∉ Ideal.span {(2 : 𝓞 (CyclicCubicField p))} := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  let b := gaussPeriodIntegralBasis p hp3
  let φ : 𝓞 K →+ ZMod 2 :=
    { toFun := fun y ↦ ∑ i : Fin 3, ((b.repr y i : ℤ) : ZMod 2)
      map_zero' := by simp
      map_add' := fun y₁ y₂ ↦ by
        simp [map_add, Int.cast_add, Finset.sum_add_distrib] }
  have hφ_span2 : ∀ y : 𝓞 K, y ∈ Ideal.span {(2 : 𝓞 K)} → φ y = 0 := by
    intro y hy
    have hy' : y ∈ Ideal.span {((2 : ℕ) : 𝓞 (CyclicCubicField p))} := by simpa using hy
    rw [mem_span_nat_ringOfIntegers_iff_repr_dvd p hp3 2 y] at hy'
    have hy := hy'
    change (∑ i : Fin 3, ((b.repr y i : ℤ) : ZMod 2)) = 0
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨k, hk⟩ := hy i
    rw [hk, Nat.cast_ofNat, Int.cast_mul]
    have h20 : ((2 : ℤ) : ZMod 2) = 0 := rfl
    rw [h20, zero_mul]
  have hφ_basis : ∀ i : Fin 3, φ (b i) = 1 := by
    intro i
    change (∑ j : Fin 3, ((b.repr (b i) j : ℤ) : ZMod 2)) = 1
    simp [Module.Basis.repr_self, Finsupp.single_apply]
  have hφ_neg1 : φ (-1 : 𝓞 K) = 1 := by
    have hsum : b 0 + b 1 + b 2 = (-1 : 𝓞 K) := by
      have h0 : b 0 = gaussPeriodInt p hp3 0 := gaussPeriodIntegralBasis_apply p hp3 0
      have h1 : b 1 = gaussPeriodInt p hp3 1 := gaussPeriodIntegralBasis_apply p hp3 1
      have h2 : b 2 = gaussPeriodInt p hp3 2 := gaussPeriodIntegralBasis_apply p hp3 2
      rw [h0, h1, h2]; exact sum_gaussPeriodInt_eq_neg_one p hp3
    rw [← hsum, map_add, map_add, hφ_basis 0, hφ_basis 1, hφ_basis 2]
    decide
  have hφ_one : φ (1 : 𝓞 K) = 1 := by
    have : φ (1 : 𝓞 K) + φ (-1 : 𝓞 K) = 0 := by rw [← map_add, add_neg_cancel, map_zero]
    rw [hφ_neg1] at this
    have h2 : ∀ z : ZMod 2, z + 1 = 0 → z = 1 := by decide
    exact h2 _ this
  let σ : 𝓞 K ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv (cyclicCubicGalGen p).toRingEquiv
  have hσ_b : ∀ j : Fin 3, σ (b j) = b ⟨(j.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by
    intro j
    apply NumberField.RingOfIntegers.coe_injective
    have hbj : b j = gaussPeriodInt p hp3 j := gaussPeriodIntegralBasis_apply p hp3 j
    have hbnext : b ⟨(j.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ =
        gaussPeriodInt p hp3 ⟨(j.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ :=
      gaussPeriodIntegralBasis_apply p hp3 _
    rw [hbj, hbnext]
    exact cyclicCubicGalGen_gaussPeriod p hp3 j
  have hφ_σ : ∀ y : 𝓞 K, φ (σ y) = φ y := by
    intro y
    have hy_sum := b.sum_repr y
    conv_lhs => rw [← hy_sum]
    conv_rhs => rw [← hy_sum]
    simp only [zsmul_eq_mul, map_sum,
      map_mul, map_intCast]
    have hsum_lhs :
        (∑ i : Fin 3, φ ((b.repr y i : 𝓞 K) * σ (b i))) =
          ∑ i : Fin 3, ((b.repr y i : ℤ) : ZMod 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hσ_b i, ← zsmul_eq_mul, map_zsmul, hφ_basis]
      simp
    have hsum_rhs :
        (∑ i : Fin 3, φ ((b.repr y i : 𝓞 K) * b i)) =
          ∑ i : Fin 3, ((b.repr y i : ℤ) : ZMod 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← zsmul_eq_mul, map_zsmul, hφ_basis]
      simp
    rw [hsum_lhs, hsum_rhs]
  have hφ_bsq : ∀ i : Fin 3, φ (b i ^ 2) = 1 := by
    have hb1 : b 1 ^ 2 = σ (b 0 ^ 2) := by rw [map_pow, hσ_b 0]; rfl
    have hb2 : b 2 ^ 2 = σ (b 1 ^ 2) := by rw [map_pow, hσ_b 1]; rfl
    have h12 : φ (b 1 ^ 2) = φ (b 0 ^ 2) := by rw [hb1, hφ_σ]
    have h20 : φ (b 2 ^ 2) = φ (b 0 ^ 2) := by rw [hb2, hφ_σ, h12]
    have hsq_sum : (b 0 + b 1 + b 2) ^ 2 =
        (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) + 2 * (b 0 * b 1 + b 0 * b 2 + b 1 * b 2) := by ring
    have hsum_neg1 : b 0 + b 1 + b 2 = (-1 : 𝓞 K) := by
      have h0 : b 0 = gaussPeriodInt p hp3 0 := gaussPeriodIntegralBasis_apply p hp3 0
      have h1 : b 1 = gaussPeriodInt p hp3 1 := gaussPeriodIntegralBasis_apply p hp3 1
      have h2 : b 2 = gaussPeriodInt p hp3 2 := gaussPeriodIntegralBasis_apply p hp3 2
      rw [h0, h1, h2]; exact sum_gaussPeriodInt_eq_neg_one p hp3
    rw [hsum_neg1, neg_one_sq] at hsq_sum
    have h2_mem : 2 * (b 0 * b 1 + b 0 * b 2 + b 1 * b 2) ∈ Ideal.span {(2 : 𝓞 K)} :=
      Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    have hφ1 := congrArg φ hsq_sum
    rw [hφ_one, map_add, hφ_span2 _ h2_mem, add_zero, map_add, map_add, h12, h20] at hφ1
    have h0 : φ (b 0 ^ 2) = 1 := by
      generalize φ (b 0 ^ 2) = c at hφ1
      fin_cases c
      · cases hφ1
      · rfl
    intro i
    fin_cases i
    · exact h0
    · exact h12.trans h0
    · exact h20.trans h0
  have hφ_sq : ∀ x : 𝓞 K, φ (x ^ 2) = φ x := by
    intro x
    have hx_rep : x = (b.repr x 0) • b 0 + (b.repr x 1) • b 1 + (b.repr x 2) • b 2 := by
      have h1 := b.sum_repr x
      rw [Fin.sum_univ_three] at h1
      exact h1.symm
    set c₀ := b.repr x 0
    set c₁ := b.repr x 1
    set c₂ := b.repr x 2
    have hsq_exp :
        x ^ 2 = (c₀ ^ 2) • (b 0 ^ 2) + (c₁ ^ 2) • (b 1 ^ 2) + (c₂ ^ 2) • (b 2 ^ 2) +
          2 * ((c₀ * c₁) • (b 0 * b 1) + (c₀ * c₂) • (b 0 * b 2) + (c₁ * c₂) • (b 1 * b 2)) := by
      rw [hx_rep]; simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow]; ring
    have h2m : 2 * ((c₀ * c₁) • (b 0 * b 1) + (c₀ * c₂) • (b 0 * b 2) + (c₁ * c₂) • (b 1 * b 2)) ∈
        Ideal.span {(2 : 𝓞 K)} :=
      Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    rw [hsq_exp, map_add, hφ_span2 _ h2m, add_zero, map_add, map_add,
      map_zsmul, map_zsmul, map_zsmul, hφ_bsq 0, hφ_bsq 1, hφ_bsq 2]
    have hc_sq : ∀ c : ℤ, (c ^ 2) • (1 : ZMod 2) = c • (1 : ZMod 2) := by
      intro c
      simp only [zsmul_eq_mul, mul_one, Int.cast_pow]
      generalize (c : ZMod 2) = z
      fin_cases z <;> rfl
    rw [hc_sq c₀, hc_sq c₁, hc_sq c₂]
    conv_rhs => rw [hx_rep, map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
      hφ_basis 0, hφ_basis 1, hφ_basis 2]
  intro x hx_mem
  have h0 := hφ_span2 _ hx_mem
  rw [map_sub, map_add, hφ_sq x, hφ_one] at h0
  generalize φ x = z at h0
  fin_cases z <;> cases h0

theorem residue_two_sq_add_self_ne_one
    (p : ℕ) [hp : Fact p.Prime] [NeZero p] (hp3 : p % 3 = 1)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (z : IsLocalRing.ResidueField
      ((inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletionIntegers
        (CyclicCubicField p))) :
    z ^ 2 + z ≠ 1 := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  let v₂ := inertHeightOneSpectrum K 2 h2
  let e := adicCompletionResidueFieldEquiv (𝓞 K) K v₂
  intro hz
  obtain ⟨q_x, rfl⟩ := e.surjective z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q_x
  have h1 : e (Ideal.Quotient.mk v₂.asIdeal (x ^ 2 + x - 1)) = 0 := by
    rw [map_sub, map_add, map_pow, map_one, map_sub, map_add, map_pow, map_one, hz, sub_self]
  have h2_eq : Ideal.Quotient.mk v₂.asIdeal (x ^ 2 + x - 1) = 0 :=
    e.injective (h1.trans (map_zero e).symm)
  have hmem : x ^ 2 + x - 1 ∈ v₂.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp h2_eq
  rw [inertHeightOneSpectrum_asIdeal] at hmem
  exact not_mem_span_two_sq_add_self_sub_one p hp3 x hmem

/-- **Mod-`4` Unit Forcing Lemma at `v_2 = (2)`**:
In `R₂ = v₂.adicCompletionIntegers (CyclicCubicField p)` (`2` inert in `K_p`), if `d : R₂` satisfies
`d = 1 + 4 * k` and `y₁ ^ 2 = (u ^ 2 - d ^ 2) * (2 * u - d)` for a unit `u : R₂` (`Valued.v u = 1`),
then `u - 1` is divisible by `2` (`∃ t : R₂, u = 1 + 2 * t`). -/
theorem inertTwo_unit_eq_one_add_two_mul_of_weierstrass_half
    (p : ℕ) [_hp : Fact p.Prime] [NeZero p] (_hp3 : p % 3 = 1)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    {u y₁ d k :
      (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletionIntegers
        (CyclicCubicField p)}
    (hu_val :
      (Valued.v : Valuation
        ((inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
          (CyclicCubicField p)) ℤᵐ⁰)
        (u : (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
          (CyclicCubicField p)) = 1)
    (hd : d = 1 + 4 * k)
    (hy₁ : y₁ ^ 2 = (u ^ 2 - d ^ 2) * (2 * u - d)) :
    ∃ t : (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletionIntegers
      (CyclicCubicField p), u = 1 + 2 * t := by
  let K := CyclicCubicField p
  let v₂ := inertHeightOneSpectrum K 2 h2
  let R₂ := v₂.adicCompletionIntegers K
  let K₂ := v₂.adicCompletion K
  have hchar2 : IsLocalRing.residue R₂ (2 : R₂) = 0 :=
    (adic_residue_eq_zero_iff_val_lt_one v₂ (2 : R₂)).mpr
      ((inertAdic_val_lt_one_iff_dvd h2 (2 : R₂)).mpr ⟨1, by ring⟩)
  have hy_res : (IsLocalRing.residue R₂ (y₁ - (u + 1))) ^ 2 = 0 := by
    have hmap := congrArg (IsLocalRing.residue R₂) hy₁
    have hd_res : IsLocalRing.residue R₂ d = 1 := by
      rw [hd, show (4 : R₂) = 2 * 2 by norm_num, map_add, map_one, map_mul, map_mul, hchar2]
      ring
    have h20 : (2 : IsLocalRing.ResidueField R₂) = 0 := by
      rw [← map_ofNat (IsLocalRing.residue R₂) 2]; exact hchar2
    have hmap' : (IsLocalRing.residue R₂ y₁) ^ 2 = 1 - (IsLocalRing.residue R₂ u) ^ 2 := by
      simp only [map_pow, map_mul, map_sub, map_ofNat, hd_res, h20] at hmap
      linear_combination hmap
    rw [map_sub, map_add, map_one]
    calc (IsLocalRing.residue R₂ y₁ - (IsLocalRing.residue R₂ u + 1)) ^ 2
        = (IsLocalRing.residue R₂ y₁) ^ 2 + (IsLocalRing.residue R₂ u) ^ 2 - 1 -
            (2 : IsLocalRing.ResidueField R₂) *
              (IsLocalRing.residue R₂ y₁ * (IsLocalRing.residue R₂ u + 1) -
                IsLocalRing.residue R₂ u - 1) := by ring
      _ = (1 - (IsLocalRing.residue R₂ u) ^ 2) + (IsLocalRing.residue R₂ u) ^ 2 - 1 -
            0 * (IsLocalRing.residue R₂ y₁ * (IsLocalRing.residue R₂ u + 1) -
              IsLocalRing.residue R₂ u - 1) := by rw [hmap', h20]
      _ = 0 := by ring
  have hy_mod2 : IsLocalRing.residue R₂ (y₁ - (u + 1)) = 0 := sq_eq_zero_iff.mp hy_res
  have hy_lt1 : (Valued.v : Valuation K₂ ℤᵐ⁰) ((y₁ - (u + 1) : R₂) : K₂) < 1 :=
    (adic_residue_eq_zero_iff_val_lt_one v₂ _).mp hy_mod2
  obtain ⟨z, hz⟩ := (inertAdic_val_lt_one_iff_dvd h2 (y₁ - (u + 1))).mp hy_lt1
  have hy₁_z : y₁ = u + 1 + 2 * z := by linear_combination hz
  let poly_u : R₂ :=
    -16 * k ^ 3 + 8 * k ^ 2 * u - 12 * k ^ 2 + k * u ^ 2 + 4 * k * u - 3 * k +
      u * z + u + z ^ 2 + z
  have hdiv2 : 2 * (u ^ 2 * (u - 1)) = 4 * poly_u := by
    have hzero : (u + 1 + 2 * z) ^ 2 - (u ^ 2 - (1 + 4 * k) ^ 2) * (2 * u - (1 + 4 * k)) = 0 := by
      rw [← hy₁_z, ← hd, hy₁, sub_self]
    have hid :
        (u + 1 + 2 * z) ^ 2 - (u ^ 2 - (1 + 4 * k) ^ 2) * (2 * u - (1 + 4 * k)) =
          -2 * (u ^ 2 * (u - 1)) + 4 * poly_u := by
      dsimp [poly_u]; ring
    linear_combination hid - hzero
  have h2_ne0 : (2 : R₂) ≠ 0 := by
    intro h0
    have : (2 : K₂) = 0 := congrArg Subtype.val h0
    exact two_ne_zero this
  have hu_sub : u ^ 2 * (u - 1) = (2 : R₂) * poly_u :=
    mul_left_cancel₀ h2_ne0 (by linear_combination hdiv2)
  have hval_lt : (Valued.v : Valuation K₂ ℤᵐ⁰) (((u ^ 2 * (u - 1) : R₂) : K₂)) < 1 :=
    (inertAdic_val_lt_one_iff_dvd h2 (u ^ 2 * (u - 1))).mpr ⟨_, hu_sub⟩
  have hval_u1 : (Valued.v : Valuation K₂ ℤᵐ⁰) ((u - 1 : R₂) : K₂) < 1 := by
    push_cast at hval_lt
    rw [Valuation.map_mul, Valuation.map_pow, hu_val, one_pow, one_mul] at hval_lt
    exact hval_lt
  obtain ⟨t, ht⟩ := (inertAdic_val_lt_one_iff_dvd h2 (u - 1)).mp hval_u1
  exact ⟨t, by linear_combination ht⟩

/-- On `(x024Twist q).baseChange K_p` (`q % 8 = 5`, `2` inert in `K_p`), no point in `K_{p, (2)}` has
`Valued.v x ≤ exp (-2)` (`4 ∣ x` is impossible): every point has `exp (-1) ≤ Valued.v x`. -/
theorem x024Twist_inertTwo_val_gt_exp_neg_two
    (p q : ℕ) [hp : Fact p.Prime] [NeZero p] (hp3 : p % 3 = 1) (hq8 : q % 8 = 5)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    {x y : (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
      (CyclicCubicField p)}
    (hns : (((x024Twist q).baseChange (CyclicCubicField p)).baseChange
      ((inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
        (CyclicCubicField p))).toAffine.Nonsingular x y) :
    WithZero.exp (-2 : ℤ) <
      (Valued.v : Valuation
        ((inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
          (CyclicCubicField p)) ℤᵐ⁰) x := by
  let K := CyclicCubicField p
  let v₂ := inertHeightOneSpectrum K 2 h2
  let R₂ := v₂.adicCompletionIntegers K
  let K₂ := v₂.adicCompletion K
  have hv2 : (Valued.v : Valuation K₂ ℤᵐ⁰) (2 : K₂) = WithZero.exp (-1 : ℤ) := by
    rw [adic_val_two_eq v₂]
    exact valuation_inertHeightOneSpectrum_self 2 h2
  have hchar2 : IsLocalRing.residue R₂ (2 : R₂) = 0 :=
    (adic_residue_eq_zero_iff_val_lt_one v₂ (2 : R₂)).mpr
      ((inertAdic_val_lt_one_iff_dvd h2 (2 : R₂)).mpr ⟨1, by ring⟩)
  by_contra hnot
  have hx_le : (Valued.v : Valuation K₂ ℤᵐ⁰) x ≤ WithZero.exp (-2 : ℤ) := not_lt.mp hnot
  have h4_ne : (4 : K₂) ≠ 0 := by norm_num
  have hv4 : (Valued.v : Valuation K₂ ℤᵐ⁰) (4 : K₂) = WithZero.exp (-2 : ℤ) := by
    have : (4 : K₂) = (2 : K₂) ^ 2 := by norm_num
    rw [this, Valuation.map_pow, hv2, ← WithZero.exp_nsmul]; norm_num
  have ht_le1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (x / 4) ≤ 1 := by
    rw [map_div₀, hv4]
    calc (Valued.v : Valuation K₂ ℤᵐ⁰) x / WithZero.exp (-2 : ℤ)
        ≤ WithZero.exp (-2 : ℤ) / WithZero.exp (-2 : ℤ) :=
          div_le_div_of_nonneg_right hx_le zero_le
      _ = 1 := div_self WithZero.exp_ne_zero
  let t : R₂ := ⟨x / 4, ht_le1⟩
  have hx_4t : x = 4 * (t : K₂) := by
    change x = 4 * (x / 4); exact (mul_div_cancel₀ x h4_ne).symm
  have heq := (((x024Twist q).baseChange K).baseChange K₂).toAffine.equation_iff x y |>.mp hns.1
  have heq_cubic : y ^ 2 = (x + 2 * (q : K₂)) * (x - (q : K₂)) * (x - 2 * (q : K₂)) := by
    simp only [x024Twist, cubicTwoTorsionCurve, baseChange_eq_map,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add, map_mul,
      map_ofNat, map_natCast] at heq
    linear_combination heq
  let rhs_R : R₂ := (4 * t ^ 2 - (q : R₂) ^ 2) * (4 * t - (q : R₂))
  have hy2_eq : (y / 2) ^ 2 = (rhs_R : K₂) := by
    have h2_ne : (2 : K₂) ≠ 0 := two_ne_zero
    have h4_coe : ((4 : R₂) : K₂) = 4 := rfl
    dsimp [rhs_R]
    rw [div_pow, heq_cubic, hx_4t]
    push_cast; simp only [h4_coe]
    rw [div_eq_iff (pow_ne_zero 2 h2_ne)]; ring
  have hy_div2_le1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (y / 2) ≤ 1 := by
    have hsq_le1 : (Valued.v : Valuation K₂ ℤᵐ⁰) ((y / 2) ^ 2) ≤ 1 := by
      rw [hy2_eq]; exact rhs_R.2
    rw [Valuation.map_pow] at hsq_le1
    by_contra hgt
    have hgt1 : 1 < (Valued.v : Valuation K₂ ℤᵐ⁰) (y / 2) := not_le.mp hgt
    have hgt2 : 1 < (Valued.v : Valuation K₂ ℤᵐ⁰) (y / 2) ^ 2 := one_lt_pow' hgt1 two_ne_zero
    exact not_lt_of_ge hsq_le1 hgt2
  let y₁ : R₂ := ⟨y / 2, hy_div2_le1⟩
  have hy₁_eq : y₁ ^ 2 = (4 * t ^ 2 - (q : R₂) ^ 2) * (4 * t - (q : R₂)) :=
    Subtype.ext hy2_eq
  have hkq : ∃ m : ℕ, q = 8 * m + 5 := ⟨q / 8, by omega⟩
  obtain ⟨mq, hmq⟩ := hkq
  have hq_res1 : IsLocalRing.residue R₂ (q : R₂) = 1 := by
    rw [hmq]; push_cast
    have h80 : IsLocalRing.residue R₂ (8 : R₂) = 0 := by
      rw [show (8 : R₂) = 2 * 4 by norm_num, map_mul, hchar2, zero_mul]
    have h51 : IsLocalRing.residue R₂ (5 : R₂) = 1 := by
      rw [show (5 : R₂) = 2 * 2 + 1 by norm_num, map_add, map_mul, hchar2, mul_zero, zero_add,
        map_one]
    rw [map_add, map_mul, h80, zero_mul, zero_add, h51]
  have hy₁_res1 : IsLocalRing.residue R₂ (y₁ - 1) = 0 := by
    have hmap := congrArg (IsLocalRing.residue R₂) hy₁_eq
    have h40 : IsLocalRing.residue R₂ (4 : R₂) = 0 := by
      rw [show (4 : R₂) = 2 * 2 by norm_num, map_mul, hchar2, zero_mul]
    have hsq0 : (IsLocalRing.residue R₂ (y₁ - 1)) ^ 2 = 0 := by
      have h20 : (2 : IsLocalRing.ResidueField R₂) = 0 := by
        rw [← map_ofNat (IsLocalRing.residue R₂) 2]; exact hchar2
      have h40' : (4 : IsLocalRing.ResidueField R₂) = 0 := by
        rw [show (4 : IsLocalRing.ResidueField R₂) = 2 * 2 by norm_num, h20, zero_mul]
      have h1 : (IsLocalRing.residue R₂ y₁) ^ 2 = 1 := by
        simp only [map_pow, map_mul, map_sub, map_ofNat, h40', hq_res1] at hmap
        linear_combination hmap
      calc (IsLocalRing.residue R₂ (y₁ - 1)) ^ 2
          = (IsLocalRing.residue R₂ y₁) ^ 2 - 2 * IsLocalRing.residue R₂ y₁ + 1 := by
              rw [map_sub, map_one]; ring
        _ = 1 - 0 * IsLocalRing.residue R₂ y₁ + 1 := by rw [h1, h20]
        _ = 2 := by ring
        _ = 0 := h20
    exact sq_eq_zero_iff.mp hsq0
  obtain ⟨c, hc⟩ := (inertAdic_val_lt_one_iff_dvd h2 (y₁ - 1)).mp
    ((adic_residue_eq_zero_iff_val_lt_one v₂ _).mp hy₁_res1)
  have hy₁_c : y₁ = 1 + 2 * c := by linear_combination hc
  let poly_q : R₂ :=
    t * c - (4 * (mq : R₂) + 2) * t ^ 2 - (32 * (mq : R₂) ^ 2 + 40 * (mq : R₂) + 12) * t +
      2 * t ^ 3 + 15 + 75 * (mq : R₂) + 120 * (mq : R₂) ^ 2 + 64 * (mq : R₂) ^ 3
  have hdiv4 : 4 * ((c + t) ^ 2 + (c + t) - 1) = 8 * poly_q := by
    have hq_cast : (q : R₂) = 8 * (mq : R₂) + 5 := by rw [hmq]; push_cast; rfl
    have hzero : y₁ ^ 2 - (4 * t ^ 2 - (q : R₂) ^ 2) * (4 * t - (q : R₂)) = 0 := by
      rw [hy₁_eq, sub_self]
    rw [hy₁_c, hq_cast] at hzero
    dsimp [poly_q]
    linear_combination hzero
  have h4_ne_R : (4 : R₂) ≠ 0 := fun h0 ↦ h4_ne (congrArg Subtype.val h0)
  have hmod2_eq : (c + t) ^ 2 + (c + t) - 1 = (2 : R₂) * poly_q :=
    mul_left_cancel₀ h4_ne_R (by linear_combination hdiv4)
  have hres0 : IsLocalRing.residue R₂ ((c + t) ^ 2 + (c + t) - 1) = 0 := by
    rw [hmod2_eq, map_mul, hchar2, zero_mul]
  rw [map_sub, map_add, map_pow, map_one, sub_eq_zero] at hres0
  exact residue_two_sq_add_self_ne_one p hp3 h2 (IsLocalRing.residue R₂ (c + t)) hres0

theorem x024Twist_one_eq_x024Curve : x024Twist 1 = x024Curve := by
  ext <;> simp [x024Twist, x024Curve, cubicTwoTorsionCurve]

/-- Helper identifying the `v.adicCompletionIntegers K`-integral model and reduction of
`((x024Twist d).baseChange K).baseChange (v.adicCompletion K)` for any `d : ℕ` (`d ≠ 0`). -/
private theorem x024Twist_adic_integralModel_and_reduction
    {K : Type} [Field K] [NumberField K] (d : ℕ) [NeZero d]
    (v : HeightOneSpectrum (𝓞 K))
    [WeierstrassCurve.IsIntegral (v.adicCompletionIntegers K)
      (((x024Twist d).baseChange K).baseChange (v.adicCompletion K))]
    [WeierstrassCurve.IsMinimal (v.adicCompletionIntegers K)
      (((x024Twist d).baseChange K).baseChange (v.adicCompletion K))] :
    (((x024Twist d).baseChange K).baseChange (v.adicCompletion K)).integralModel
        (v.adicCompletionIntegers K) =
      cubicTwoTorsionCurve (-2 * (d : v.adicCompletionIntegers K))
        (d : v.adicCompletionIntegers K) (2 * (d : v.adicCompletionIntegers K)) ∧
    (((x024Twist d).baseChange K).baseChange (v.adicCompletion K)).reduction
        (v.adicCompletionIntegers K) =
      cubicTwoTorsionCurve
        (-2 * IsLocalRing.residue (v.adicCompletionIntegers K) (d : v.adicCompletionIntegers K))
        (IsLocalRing.residue (v.adicCompletionIntegers K) (d : v.adicCompletionIntegers K))
        (2 * IsLocalRing.residue (v.adicCompletionIntegers K) (d : v.adicCompletionIntegers K)) := by
  let R_v := v.adicCompletionIntegers K
  let K_v := v.adicCompletion K
  let W_v : WeierstrassCurve K_v := ((x024Twist d).baseChange K).baseChange K_v
  let W_R : WeierstrassCurve R_v :=
    cubicTwoTorsionCurve (-2 * (d : R_v)) (d : R_v) (2 * (d : R_v))
  have hbase : W_R.baseChange K_v = W_v := by
    ext <;> (simp [W_v, W_R, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map, map_ofNat]; try ring)
  have hIM : W_v.integralModel R_v = W_R :=
    WeierstrassCurve.map_injective (IsFractionRing.injective R_v K_v)
      ((baseChange_integralModel_eq R_v W_v).trans hbase.symm)
  refine ⟨hIM, ?_⟩
  unfold WeierstrassCurve.reduction
  rw [hIM]
  ext <;> (simp [W_R, cubicTwoTorsionCurve, map_ofNat]; try ring)

/-- Sufficient criterion for `Point.some x y h ∈ nonsingularReductionSubgroup R_v W_v` on
`W_v = ((x024Twist d).baseChange K).baseChange K_v`: either `1 < Valued.v x`, or `Valued.v x ≤ 1`
and `3 * x_bar ^ 2 - 2 * d_bar * x_bar - 4 * d_bar ^ 2 ≠ 0` in `ResidueField R_v`. -/
private theorem x024Twist_mem_nonsingularReduction_of_val_or_residue_dx
    {K : Type} [Field K] [NumberField K] (d : ℕ) [NeZero d]
    (v : HeightOneSpectrum (𝓞 K))
    [WeierstrassCurve.IsMinimal (v.adicCompletionIntegers K)
      (((x024Twist d).baseChange K).baseChange (v.adicCompletion K))]
    {x y : v.adicCompletion K}
    (h : (((x024Twist d).baseChange K).baseChange (v.adicCompletion K)).toAffine.Nonsingular x y)
    (hcrit : 1 < (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) x ∨
      ∃ (hx : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) x ≤ 1),
        3 * (IsLocalRing.residue (v.adicCompletionIntegers K) ⟨x, hx⟩) ^ 2 -
          2 * IsLocalRing.residue (v.adicCompletionIntegers K) (d : v.adicCompletionIntegers K) *
            IsLocalRing.residue (v.adicCompletionIntegers K) ⟨x, hx⟩ -
          4 * (IsLocalRing.residue (v.adicCompletionIntegers K) (d : v.adicCompletionIntegers K)) ^ 2 ≠ 0) :
    Point.some x y h ∈
      nonsingularReductionSubgroup (v.adicCompletionIntegers K)
        (((x024Twist d).baseChange K).baseChange (v.adicCompletion K)) := by
  let R_v := v.adicCompletionIntegers K
  let K_v := v.adicCompletion K
  let W_v := ((x024Twist d).baseChange K).baseChange K_v
  rw [mem_nonsingularReductionSubgroup_iff]
  rcases hcrit with hgt1 | ⟨hx_le1, hdx_ne⟩
  · left
    rintro ⟨x₀, rfl⟩
    exact not_lt_of_ge x₀.2 hgt1
  · right
    let x₀ : R_v := ⟨x, hx_le1⟩
    obtain ⟨y₀, hy₀⟩ := exists_integral_y_of_integral_x R_v h.1 ⟨x₀, rfl⟩
    refine ⟨x₀, y₀, rfl, hy₀, ?_⟩
    have : WeierstrassCurve.IsIntegral R_v W_v :=
      ⟨cubicTwoTorsionCurve (-2 * (d : R_v)) (d : R_v) (2 * (d : R_v)),
       by ext <;> (simp [W_v, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map, map_ofNat]; try ring)⟩
    obtain ⟨hIM, hred⟩ := x024Twist_adic_integralModel_and_reduction (K := K) d v
    rw [WeierstrassCurve.Affine.nonsingular_iff']
    refine ⟨?_, Or.inl ?_⟩
    · have heqK : ((W_v.integralModel R_v).baseChange K_v).toAffine.Equation x y := by
        have hEqW : (W_v.integralModel R_v).baseChange K_v =
            ((x024Twist d).baseChange K).baseChange K_v :=
          baseChange_integralModel_eq R_v W_v
        exact hEqW.symm ▸ h.1
      rw [WeierstrassCurve.Affine.equation_iff] at heqK ⊢
      have heqR :
          y₀ ^ 2 + (W_v.integralModel R_v).a₁ * x₀ * y₀ + (W_v.integralModel R_v).a₃ * y₀ =
            x₀ ^ 3 + (W_v.integralModel R_v).a₂ * x₀ ^ 2 +
              (W_v.integralModel R_v).a₄ * x₀ + (W_v.integralModel R_v).a₆ := by
        apply IsFractionRing.injective R_v K_v
        have hx₀ : algebraMap R_v K_v x₀ = x := rfl
        have hy₀' : algebraMap R_v K_v y₀ = y := hy₀
        simpa only [baseChange_eq_map, map_add, map_sub, map_mul, map_pow, map_ofNat,
          WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
          WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, hx₀, hy₀'] using heqK
      have hmap := congrArg (IsLocalRing.residue R_v) heqR
      simpa only [WeierstrassCurve.reduction, map_add, map_sub, map_mul, map_pow, map_ofNat,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] using hmap
    · change (W_v.reduction R_v).a₁ * IsLocalRing.residue R_v y₀ -
        (3 * (IsLocalRing.residue R_v x₀) ^ 2 +
          2 * (W_v.reduction R_v).a₂ * IsLocalRing.residue R_v x₀ +
          (W_v.reduction R_v).a₄) ≠ 0
      rw [hred]
      simp only [cubicTwoTorsionCurve]
      intro h0
      apply hdx_ne
      linear_combination -h0

/-- Necessary criterion for an integral `2`-torsion point `(e₀, 0)` (`e₀ : R_v`) on
`((x024Twist d).baseChange K).baseChange K_v` to lie outside `nonsingularReductionSubgroup R_v W_v`. -/
private theorem x024Twist_torsion_not_mem_nonsingularReduction_adic
    {K : Type} [Field K] [NumberField K] (d : ℕ) [NeZero d]
    (v : HeightOneSpectrum (𝓞 K))
    [WeierstrassCurve.IsMinimal (v.adicCompletionIntegers K)
      (((x024Twist d).baseChange K).baseChange (v.adicCompletion K))]
    (e₀ : v.adicCompletionIntegers K)
    (h : (((x024Twist d).baseChange K).baseChange (v.adicCompletion K)).toAffine.Nonsingular
      (e₀ : v.adicCompletion K) 0)
    (hdx0 :
      3 * (IsLocalRing.residue (v.adicCompletionIntegers K) e₀) ^ 2 -
        2 * IsLocalRing.residue (v.adicCompletionIntegers K) (d : v.adicCompletionIntegers K) *
          IsLocalRing.residue (v.adicCompletionIntegers K) e₀ -
        4 * (IsLocalRing.residue (v.adicCompletionIntegers K) (d : v.adicCompletionIntegers K)) ^ 2 = 0) :
    Point.some (e₀ : v.adicCompletion K) 0 h ∉
      nonsingularReductionSubgroup (v.adicCompletionIntegers K)
        (((x024Twist d).baseChange K).baseChange (v.adicCompletion K)) := by
  let R_v := v.adicCompletionIntegers K
  let K_v := v.adicCompletion K
  let W_v := ((x024Twist d).baseChange K).baseChange K_v
  intro hmem
  rw [mem_nonsingularReductionSubgroup_iff] at hmem
  rcases hmem with hnot_int | ⟨x₀, y₀, hx₀, hy₀, hns_bar⟩
  · exact hnot_int ⟨e₀, rfl⟩
  · have hx₀_eq : x₀ = e₀ := Subtype.ext hx₀
    have hy₀_eq : y₀ = 0 := Subtype.ext hy₀
    have : WeierstrassCurve.IsIntegral R_v W_v :=
      ⟨cubicTwoTorsionCurve (-2 * (d : R_v)) (d : R_v) (2 * (d : R_v)),
       by ext <;> (simp [W_v, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map, map_ofNat]; try ring)⟩
    obtain ⟨_, hred⟩ := x024Twist_adic_integralModel_and_reduction (K := K) d v
    rw [hx₀_eq, hy₀_eq, WeierstrassCurve.Affine.nonsingular_iff'] at hns_bar
    rcases hns_bar.2 with hdx | hdy
    · apply hdx
      change (W_v.reduction R_v).a₁ * IsLocalRing.residue R_v 0 -
        (3 * (IsLocalRing.residue R_v e₀) ^ 2 +
          2 * (W_v.reduction R_v).a₂ * IsLocalRing.residue R_v e₀ +
          (W_v.reduction R_v).a₄) = 0
      rw [hred, map_zero]
      simp only [cubicTwoTorsionCurve]
      linear_combination -hdx0
    · apply hdy
      change 2 * IsLocalRing.residue R_v 0 +
        (W_v.reduction R_v).a₁ * IsLocalRing.residue R_v e₀ +
        (W_v.reduction R_v).a₃ = 0
      rw [hred, map_zero]
      simp only [cubicTwoTorsionCurve]
      ring

/-- Unified `c_{(3)}((x024Twist d).baseChange K_p) = 2` for every `d > 0` with `¬ (3 ∣ d)`
(covering both `d = 1` for `x024Curve` and `d = q` for `x024Twist q` with `q % 24 = 5`). -/
theorem numberFieldLocalTamagawa_x024Twist_inertThree
    (p d : ℕ) [hp : Fact p.Prime] [NeZero d]
    (hp3 : p % 3 = 1) (hd3 : ¬ (3 ∣ d))
    (h3 : IsInertPrimeInNumberField (CyclicCubicField p) 3)
    (hmin : IsNumberFieldGlobalMinimalModel ((x024Twist d).baseChange (CyclicCubicField p))) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    numberFieldLocalTamagawa ((x024Twist d).baseChange (CyclicCubicField p))
      (inertHeightOneSpectrum (CyclicCubicField p) 3 h3) = 2 := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  let v₃ := inertHeightOneSpectrum K 3 h3
  let R₃ := v₃.adicCompletionIntegers K
  let K₃ := v₃.adicCompletion K
  let W_K := (x024Twist d).baseChange K
  let W₃ := W_K.baseChange K₃
  have : WeierstrassCurve.IsMinimal R₃ W₃ := hmin.2 v₃
  rw [numberFieldLocalTamagawa_eq_index_of_isGlobalMinimalModel hmin v₃]
  unfold AddSubgroup.index
  let H₃ := nonsingularReductionSubgroup R₃ W₃
  have hv3 : (Valued.v : Valuation K₃ ℤᵐ⁰) (3 : K₃) = WithZero.exp (-1 : ℤ) := by
    rw [adic_val_three_eq v₃]
    exact valuation_inertHeightOneSpectrum_self 3 h3
  have hvd : (Valued.v : Valuation K₃ ℤᵐ⁰) (d : K₃) = 1 := by
    rw [adic_val_natCast_eq v₃ d, ← map_natCast (algebraMap (𝓞 K) K),
      valuation_of_algebraMap]
    refine intValuation_eq_one_iff.mpr ?_
    rw [inertHeightOneSpectrum_asIdeal]
    intro hmem
    have hrepr := (mem_span_nat_ringOfIntegers_iff_repr_dvd p hp3 3 (d : 𝓞 K)).mp hmem 0
    rw [gaussPeriodIntegralBasis_repr_natCast p hp3 d 0] at hrepr
    have hd_z : (3 : ℤ) ∣ -(d : ℤ) := hrepr
    exact hd3 (Int.natCast_dvd_natCast.mp (dvd_neg.mp hd_z))
  have hchar3 : (3 : IsLocalRing.ResidueField R₃) = 0 := by
    change IsLocalRing.residue R₃ (3 : R₃) = 0
    exact (adic_residue_eq_zero_iff_val_lt_one v₃ (3 : R₃)).mpr
      ((inertAdic_val_lt_one_iff_dvd h3 (3 : R₃)).mpr ⟨1, by ring⟩)
  have hmem_of_sub_ge1 : ∀ {x y : K₃} (h : W₃.toAffine.Nonsingular x y),
      1 ≤ (Valued.v : Valuation K₃ ℤᵐ⁰) (x - (d : K₃)) → Point.some x y h ∈ H₃ := by
    intro x y h hsub_ge1
    by_cases hx_gt1 : 1 < (Valued.v : Valuation K₃ ℤᵐ⁰) x
    · exact x024Twist_mem_nonsingularReduction_of_val_or_residue_dx d v₃ h (Or.inl hx_gt1)
    · have hx_le1 : (Valued.v : Valuation K₃ ℤᵐ⁰) x ≤ 1 := not_lt.mp hx_gt1
      refine x024Twist_mem_nonsingularReduction_of_val_or_residue_dx d v₃ h
        (Or.inr ⟨hx_le1, ?_⟩)
      set x₀ : R₃ := ⟨x, hx_le1⟩
      set x_bar := IsLocalRing.residue R₃ x₀
      set d_bar := IsLocalRing.residue R₃ (d : R₃)
      have hrew : 3 * x_bar ^ 2 - 2 * d_bar * x_bar - 4 * d_bar ^ 2 = d_bar * (x_bar - d_bar) := by
        calc 3 * x_bar ^ 2 - 2 * d_bar * x_bar - 4 * d_bar ^ 2
            = (3 : IsLocalRing.ResidueField R₃) * (x_bar ^ 2 - d_bar * x_bar - d_bar ^ 2) + d_bar * (x_bar - d_bar) := by ring
          _ = d_bar * (x_bar - d_bar) := by rw [hchar3, zero_mul, zero_add]
      rw [hrew]
      have hd_ne : d_bar ≠ 0 := by
        intro h0
        have hlt : (Valued.v : Valuation K₃ ℤᵐ⁰) (d : K₃) < 1 :=
          (adic_residue_eq_zero_iff_val_lt_one v₃ (d : R₃)).mp h0
        rw [hvd] at hlt; exact lt_irrefl 1 hlt
      have hsub_ne : x_bar - d_bar ≠ 0 := by
        intro h0
        have hres0 : IsLocalRing.residue R₃ (x₀ - (d : R₃)) = 0 := by
          rw [map_sub]; exact h0
        have hlt : (Valued.v : Valuation K₃ ℤᵐ⁰) (x - (d : K₃)) < 1 :=
          (adic_residue_eq_zero_iff_val_lt_one v₃ (x₀ - (d : R₃))).mp hres0
        exact not_lt_of_ge hsub_ge1 hlt
      exact mul_ne_zero hd_ne hsub_ne
  have hT₂_eq : W₃.toAffine.Equation ((d : R₃) : K₃) 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [W₃, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
    ring
  have hT₂_ns : W₃.toAffine.Nonsingular ((d : R₃) : K₃) 0 :=
    (W₃.toAffine.equation_iff_nonsingular).mp hT₂_eq
  let T₂ : W₃.toAffine.Point := Point.some ((d : R₃) : K₃) 0 hT₂_ns
  have hT₂_not : T₂ ∉ H₃ := by
    refine x024Twist_torsion_not_mem_nonsingularReduction_adic d v₃ (d : R₃) hT₂_ns ?_
    set d_bar := IsLocalRing.residue R₃ (d : R₃)
    calc 3 * d_bar ^ 2 - 2 * d_bar * d_bar - 4 * d_bar ^ 2
        = -(3 : IsLocalRing.ResidueField R₃) * d_bar ^ 2 := by ring
      _ = 0 := by rw [hchar3, neg_zero, zero_mul]
  have hcoset_cover : ∀ P : W₃.toAffine.Point, P ∈ H₃ ∨ P - T₂ ∈ H₃ := by
    intro P
    by_cases hP : P ∈ H₃
    · exact Or.inl hP
    · right
      rcases P with _ | ⟨x, y, h⟩
      · exact (hP H₃.zero_mem).elim
      · have hsub_lt1 : (Valued.v : Valuation K₃ ℤᵐ⁰) (x - (d : K₃)) < 1 :=
          not_le.mp fun hge ↦ hP (hmem_of_sub_ge1 h hge)
        by_cases hx_eq : x = ((d : R₃) : K₃)
        · have hy0 : y = 0 := by
            have heq := (W₃.toAffine.equation_iff x y).mp h.1
            rw [hx_eq] at heq
            have hy2 : y ^ 2 = 0 := by
              simp only [W₃, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map,
                WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
                WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add,
                map_mul, map_ofNat, map_natCast] at heq
              linear_combination heq
            exact sq_eq_zero_iff.mp hy2
          have hP_eq : Point.some x y h = T₂ := by subst hx_eq; subst hy0; rfl
          rw [hP_eq, sub_self]; exact H₃.zero_mem
        · have hsub_ne : x - (d : K₃) ≠ 0 := sub_ne_zero.mpr hx_eq
          have hsub_le_inv3 :
              (Valued.v : Valuation K₃ ℤᵐ⁰) (x - (d : K₃)) ≤ WithZero.exp (-1 : ℤ) :=
            val_le_exp_neg_one_of_lt_one ((Valuation.ne_zero_iff _).mpr hsub_ne) hsub_lt1
          have hnegY : W₃.toAffine.negY ((d : R₃) : K₃) 0 = 0 := by
            unfold WeierstrassCurve.Affine.negY
            simp [W₃, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
          rw [sub_eq_add_neg]
          change Point.some x y h + (-Point.some ((d : R₃) : K₃) 0 hT₂_ns) ∈ H₃
          rw [Point.neg_some, Point.add_of_X_ne hx_eq]
          set L_val := W₃.toAffine.slope x ((d : R₃) : K₃) y (W₃.toAffine.negY ((d : R₃) : K₃) 0)
          have hL_eq : L_val = y / (x - (d : K₃)) := by
            change W₃.toAffine.slope x ((d : R₃) : K₃) y _ = _
            rw [hnegY, WeierstrassCurve.Affine.slope_of_X_ne hx_eq, sub_zero]
            rfl
          have haddX_sub :
              W₃.toAffine.addX x ((d : R₃) : K₃) L_val - (d : K₃) =
                -(3 : K₃) * (d : K₃) ^ 2 / (x - (d : K₃)) := by
            have heq := (W₃.toAffine.equation_iff x y).mp h.1
            have heq' : y ^ 2 = (x + 2 * (d : K₃)) * (x - (d : K₃)) * (x - 2 * (d : K₃)) := by
              simp only [W₃, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map,
                WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
                WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add,
                map_mul, map_ofNat, map_natCast] at heq
              linear_combination heq
            have ha₁ : W₃.toAffine.a₁ = 0 := by simp [W₃, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
            have ha₂ : W₃.toAffine.a₂ = -(d : K₃) := by simp [W₃, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
            change L_val ^ 2 + W₃.toAffine.a₁ * L_val - W₃.toAffine.a₂ - x - ((d : R₃) : K₃) - (d : K₃) = _
            rw [hL_eq, ha₁, ha₂]; push_cast
            have hy_div : (y / (x - (d : K₃))) ^ 2 = (x + 2 * (d : K₃)) * (x - 2 * (d : K₃)) / (x - (d : K₃)) := by
              rw [div_pow, heq', div_eq_div_iff (pow_ne_zero 2 hsub_ne) hsub_ne]; ring
            rw [hy_div, zero_mul, add_zero, eq_div_iff hsub_ne]
            have hmul : ((x + 2 * (d : K₃)) * (x - 2 * (d : K₃)) / (x - (d : K₃))) * (x - (d : K₃)) =
                (x + 2 * (d : K₃)) * (x - 2 * (d : K₃)) :=
              div_mul_cancel₀ _ hsub_ne
            linear_combination hmul
          apply hmem_of_sub_ge1
          rw [haddX_sub, map_div₀, Valuation.map_mul, Valuation.map_neg, hv3,
            Valuation.map_pow, hvd, one_pow, mul_one]
          have hvs_pos : (0 : ℤᵐ⁰) < (Valued.v : Valuation K₃ ℤᵐ⁰) (x - (d : K₃)) :=
            zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hsub_ne)
          exact (one_le_div₀ hvs_pos).mpr hsub_le_inv3
  let f_bool : Bool → (W₃.toAffine.Point ⧸ H₃) :=
    fun b ↦ if b then QuotientAddGroup.mk T₂ else 0
  have hf_bij : Function.Bijective f_bool := by
    refine ⟨?_, ?_⟩
    · intro b₁ b₂ h12
      cases b₁ <;> cases b₂
      · rfl
      · exact (hT₂_not ((QuotientAddGroup.eq_zero_iff T₂).mp h12.symm)).elim
      · exact (hT₂_not ((QuotientAddGroup.eq_zero_iff T₂).mp h12)).elim
      · rfl
    · intro c
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective c
      rcases hcoset_cover P with hP0 | hPT
      · exact ⟨false, ((QuotientAddGroup.eq_zero_iff P).mpr hP0).symm⟩
      · refine ⟨true, ?_⟩
        dsimp [f_bool]
        symm
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
        exact hPT
  rw [← Nat.card_congr (Equiv.ofBijective f_bool hf_bij)]
  simp

/-- Exact `2`-adic local Tamagawa number `c_{(2)}((x024Twist q).baseChange K_p) = 2` when `2` is
inert in `K_p` and `q ≠ p` is prime with `q % 24 = 5`. -/
theorem numberFieldLocalTamagawa_x024Twist_inertTwo
    (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) (hqp : q ≠ p) (hq24 : q % 24 = 5)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    letI : NeZero q := ⟨hq.out.ne_zero⟩
    numberFieldLocalTamagawa ((x024Twist q).baseChange (CyclicCubicField p))
      (inertHeightOneSpectrum (CyclicCubicField p) 2 h2) = 2 := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  letI : NeZero q := ⟨hq.out.ne_zero⟩
  let K := CyclicCubicField p
  let v₂ := inertHeightOneSpectrum K 2 h2
  let R₂ := v₂.adicCompletionIntegers K
  let K₂ := v₂.adicCompletion K
  let W_K := (x024Twist q).baseChange K
  let W₂ := W_K.baseChange K₂
  have hmin := isNumberFieldGlobalMinimalModel_x024Twist_cyclicCubic p q hp3 hqp hq24
  have : WeierstrassCurve.IsMinimal R₂ W₂ := hmin.2 v₂
  rw [numberFieldLocalTamagawa_eq_index_of_isGlobalMinimalModel hmin v₂]
  unfold AddSubgroup.index
  let H₂ := nonsingularReductionSubgroup R₂ W₂
  have hv2 : (Valued.v : Valuation K₂ ℤᵐ⁰) (2 : K₂) = WithZero.exp (-1 : ℤ) := by
    rw [adic_val_two_eq v₂]
    exact valuation_inertHeightOneSpectrum_self 2 h2
  have hv4 : (Valued.v : Valuation K₂ ℤᵐ⁰) (4 : K₂) = WithZero.exp (-2 : ℤ) := by
    have : (4 : K₂) = (2 : K₂) ^ 2 := by norm_num
    rw [this, Valuation.map_pow, hv2, ← WithZero.exp_nsmul]; norm_num
  have hvq : (Valued.v : Valuation K₂ ℤᵐ⁰) (q : K₂) = 1 := by
    rw [adic_val_natCast_eq v₂ q, ← map_natCast (algebraMap (𝓞 K) K), valuation_of_algebraMap]
    refine intValuation_eq_one_iff.mpr ?_
    rw [inertHeightOneSpectrum_asIdeal]
    intro hmem
    have hrepr := (mem_span_nat_ringOfIntegers_iff_repr_dvd p hp3 2 (q : 𝓞 K)).mp hmem 0
    rw [gaussPeriodIntegralBasis_repr_natCast p hp3 q 0] at hrepr
    have : 2 ∣ q := Int.natCast_dvd_natCast.mp (dvd_neg.mp hrepr)
    omega
  have hchar2 : (2 : IsLocalRing.ResidueField R₂) = 0 := by
    change IsLocalRing.residue R₂ (2 : R₂) = 0
    exact (adic_residue_eq_zero_iff_val_lt_one v₂ (2 : R₂)).mpr
      ((inertAdic_val_lt_one_iff_dvd h2 (2 : R₂)).mpr ⟨1, by ring⟩)
  have hmem_of_ge1 : ∀ {x y : K₂} (h : W₂.toAffine.Nonsingular x y),
      1 ≤ (Valued.v : Valuation K₂ ℤᵐ⁰) x → Point.some x y h ∈ H₂ := by
    intro x y h hx_ge1
    rcases lt_or_eq_of_le hx_ge1 with hx_gt1 | hx_eq1
    · exact x024Twist_mem_nonsingularReduction_of_val_or_residue_dx q v₂ h (Or.inl hx_gt1)
    · refine x024Twist_mem_nonsingularReduction_of_val_or_residue_dx q v₂ h
        (Or.inr ⟨hx_eq1.symm.le, ?_⟩)
      set x₀ : R₂ := ⟨x, hx_eq1.symm.le⟩
      set x_bar := IsLocalRing.residue R₂ x₀
      set q_bar := IsLocalRing.residue R₂ (q : R₂)
      have hrew : 3 * x_bar ^ 2 - 2 * q_bar * x_bar - 4 * q_bar ^ 2 = x_bar ^ 2 := by
        calc 3 * x_bar ^ 2 - 2 * q_bar * x_bar - 4 * q_bar ^ 2
            = (2 : IsLocalRing.ResidueField R₂) * (x_bar ^ 2 - q_bar * x_bar - 2 * q_bar ^ 2) + x_bar ^ 2 := by ring
          _ = x_bar ^ 2 := by rw [hchar2, zero_mul, zero_add]
      rw [hrew]
      have hx_ne : x_bar ≠ 0 := by
        intro h0
        have hlt : (Valued.v : Valuation K₂ ℤᵐ⁰) x < 1 :=
          (adic_residue_eq_zero_iff_val_lt_one v₂ x₀).mp h0
        exact not_lt_of_ge hx_ge1 hlt
      exact pow_ne_zero 2 hx_ne
  have h2_coe_R₂ : ((2 : R₂) : K₂) = 2 := rfl
  have hT₃_eq : W₂.toAffine.Equation (((2 * (q : R₂) : R₂) : K₂)) 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add,
      map_mul, map_ofNat, map_natCast]
    push_cast; simp only [h2_coe_R₂]; ring
  have hT₃_ns : W₂.toAffine.Nonsingular (((2 * (q : R₂) : R₂) : K₂)) 0 :=
    (W₂.toAffine.equation_iff_nonsingular).mp hT₃_eq
  let T₃ : W₂.toAffine.Point := Point.some (((2 * (q : R₂) : R₂) : K₂)) 0 hT₃_ns
  have hT₃_not : T₃ ∉ H₂ := by
    refine x024Twist_torsion_not_mem_nonsingularReduction_adic q v₂ (2 * (q : R₂)) hT₃_ns ?_
    set q_bar := IsLocalRing.residue R₂ (q : R₂)
    have h2q : IsLocalRing.residue R₂ (2 * (q : R₂)) = 0 := by
      rw [map_mul, map_ofNat, hchar2, zero_mul]
    rw [h2q]
    calc (3 : IsLocalRing.ResidueField R₂) * 0 ^ 2 - 2 * q_bar * 0 - 4 * q_bar ^ 2
        = -(2 : IsLocalRing.ResidueField R₂) * (2 * q_bar ^ 2) := by ring
      _ = 0 := by rw [hchar2, neg_zero, zero_mul]
  have hcoset_cover : ∀ P : W₂.toAffine.Point, P ∈ H₂ ∨ P - T₃ ∈ H₂ := by
    intro P
    by_cases hP : P ∈ H₂
    · exact Or.inl hP
    · right
      rcases P with _ | ⟨x, y, h⟩
      · exact (hP H₂.zero_mem).elim
      · have hx_lt1 : (Valued.v : Valuation K₂ ℤᵐ⁰) x < 1 :=
          not_le.mp fun hge ↦ hP (hmem_of_ge1 h hge)
        have hx_gt2 : WithZero.exp (-2 : ℤ) < (Valued.v : Valuation K₂ ℤᵐ⁰) x :=
          x024Twist_inertTwo_val_gt_exp_neg_two p q hp3 (by omega) h2 h
        have hx_eq_inv2 : (Valued.v : Valuation K₂ ℤᵐ⁰) x = WithZero.exp (-1 : ℤ) :=
          val_eq_exp_neg_one_of_gt_neg_two_lt_one hx_gt2 hx_lt1
        have hu_val : (Valued.v : Valuation K₂ ℤᵐ⁰) (x / 2) = 1 := by
          rw [map_div₀, hx_eq_inv2, hv2, div_self WithZero.exp_ne_zero]
        let u : R₂ := ⟨x / 2, hu_val.le⟩
        have hx_u : x = 2 * (u : K₂) := by
          change x = 2 * (x / 2); exact (mul_div_cancel₀ x two_ne_zero).symm
        by_cases hx_eq : x = (((2 * (q : R₂) : R₂) : K₂))
        · have hy0 : y = 0 := by
            have heq := (W₂.toAffine.equation_iff x y).mp h.1
            have hx_2q : x = 2 * (q : K₂) := by rw [hx_eq]; push_cast; simp only [h2_coe_R₂]
            have hy2 : y ^ 2 = 0 := by
              simp only [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map,
                WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
                WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add,
                map_mul, map_ofNat, map_natCast, hx_2q] at heq
              linear_combination heq
            exact sq_eq_zero_iff.mp hy2
          have hP_eq : Point.some x y h = T₃ := by subst hx_eq; subst hy0; rfl
          rw [hP_eq, sub_self]; exact H₂.zero_mem
        · have heq := (W₂.toAffine.equation_iff x y).mp h.1
          have heq' : y ^ 2 = (x + 2 * (q : K₂)) * (x - (q : K₂)) * (x - 2 * (q : K₂)) := by
            simp only [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map,
              WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
              WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add,
              map_mul, map_ofNat, map_natCast] at heq
            linear_combination heq
          let rhs_uq : R₂ := (u ^ 2 - (q : R₂) ^ 2) * (2 * u - (q : R₂))
          have hy2_uq : (y / 2) ^ 2 = (rhs_uq : K₂) := by
            have h2_coe : ((2 : R₂) : K₂) = 2 := rfl
            dsimp [rhs_uq]; rw [div_pow, heq', hx_u]; push_cast; simp only [h2_coe]
            rw [div_eq_iff (pow_ne_zero 2 (two_ne_zero (α := K₂)))]; ring
          have hy1_le : (Valued.v : Valuation K₂ ℤᵐ⁰) (y / 2) ≤ 1 := by
            have hle : (Valued.v : Valuation K₂ ℤᵐ⁰) ((y / 2) ^ 2) ≤ 1 := by
              rw [hy2_uq]; exact rhs_uq.2
            rw [Valuation.map_pow] at hle
            by_contra hgt
            exact not_lt_of_ge hle (one_lt_pow' (not_le.mp hgt) two_ne_zero)
          let y₁ : R₂ := ⟨y / 2, hy1_le⟩
          have hy₁_eq : y₁ ^ 2 = (u ^ 2 - (q : R₂) ^ 2) * (2 * u - (q : R₂)) :=
            Subtype.ext hy2_uq
          have hq4 : (q : R₂) = 1 + 4 * ((q / 4 : ℕ) : R₂) := by
            have hnat : q = 1 + 4 * (q / 4) := by omega
            conv_lhs => rw [hnat]
            push_cast; ring
          obtain ⟨tu, htu⟩ := inertTwo_unit_eq_one_add_two_mul_of_weierstrass_half p hp3 h2
            hu_val hq4 hy₁_eq
          have hnegY : W₂.toAffine.negY (((2 * (q : R₂) : R₂) : K₂)) 0 = 0 := by
            unfold WeierstrassCurve.Affine.negY
            simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
          rw [sub_eq_add_neg]
          change Point.some x y h + (-Point.some (((2 * (q : R₂) : R₂) : K₂)) 0 hT₃_ns) ∈ H₂
          rw [Point.neg_some, Point.add_of_X_ne hx_eq]
          set e₃ : K₂ := ((2 * (q : R₂) : R₂) : K₂)
          have he₃_val : e₃ = 2 * (q : K₂) := by dsimp [e₃]; push_cast; simp only [h2_coe_R₂]
          have hx_sub_ne : x - 2 * (q : K₂) ≠ 0 := by
            rw [← he₃_val]; exact sub_ne_zero.mpr hx_eq
          set L_val := W₂.toAffine.slope x e₃ y (W₂.toAffine.negY e₃ 0)
          have hL_eq : L_val = y / (x - 2 * (q : K₂)) := by
            change W₂.toAffine.slope x e₃ y _ = _
            rw [hnegY, WeierstrassCurve.Affine.slope_of_X_ne hx_eq, sub_zero, he₃_val]
          have haddX_eq : W₂.toAffine.addX x e₃ L_val = 2 * (q : K₂) * x / (x - 2 * (q : K₂)) := by
            have ha₁ : W₂.toAffine.a₁ = 0 := by simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
            have ha₂ : W₂.toAffine.a₂ = -(q : K₂) := by simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
            change L_val ^ 2 + W₂.toAffine.a₁ * L_val - W₂.toAffine.a₂ - x - e₃ = _
            rw [hL_eq, ha₁, ha₂, he₃_val]
            have hy_div : (y / (x - 2 * (q : K₂))) ^ 2 = (x + 2 * (q : K₂)) * (x - (q : K₂)) / (x - 2 * (q : K₂)) := by
              rw [div_pow, heq', div_eq_div_iff (pow_ne_zero 2 hx_sub_ne) hx_sub_ne]; ring
            rw [hy_div, zero_mul, add_zero, eq_div_iff hx_sub_ne]
            have hmul : ((x + 2 * (q : K₂)) * (x - (q : K₂)) / (x - 2 * (q : K₂))) * (x - 2 * (q : K₂)) =
                (x + 2 * (q : K₂)) * (x - (q : K₂)) :=
              div_mul_cancel₀ _ hx_sub_ne
            linear_combination hmul
          apply hmem_of_ge1
          rw [haddX_eq, map_div₀]
          have hnum_val : (Valued.v : Valuation K₂ ℤᵐ⁰) (2 * (q : K₂) * x) = WithZero.exp (-2 : ℤ) := by
            rw [Valuation.map_mul, Valuation.map_mul, hv2, hvq, hx_eq_inv2, mul_one,
              ← WithZero.exp_add]
            norm_num
          have hden_le :
              (Valued.v : Valuation K₂ ℤᵐ⁰) (x - 2 * (q : K₂)) ≤ WithZero.exp (-2 : ℤ) := by
            have hu_K : (u : K₂) = 1 + 2 * (tu : K₂) := congrArg Subtype.val htu
            have hq_K : (q : K₂) = 1 + 2 * ((q / 2 : ℕ) : K₂) := by
              have hnat : (q : K₂) = ((1 + 2 * (q / 2) : ℕ) : K₂) := congrArg Nat.cast (by omega)
              rw [hnat, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
            have hrew : x - 2 * (q : K₂) = 4 * ((tu : K₂) - ((q / 2 : ℕ) : K₂)) := by
              rw [hx_u, hu_K, hq_K]; ring
            rw [hrew, Valuation.map_mul, hv4]
            let sub_R : R₂ := tu - ((q / 2 : ℕ) : R₂)
            have hsub_le1 : (Valued.v : Valuation K₂ ℤᵐ⁰) ((tu : K₂) - ((q / 2 : ℕ) : K₂)) ≤ 1 := by
              have : (tu : K₂) - ((q / 2 : ℕ) : K₂) = (sub_R : K₂) := rfl
              rw [this]; exact sub_R.2
            calc WithZero.exp (-2 : ℤ) * Valued.v ((tu : K₂) - ((q / 2 : ℕ) : K₂))
                ≤ WithZero.exp (-2 : ℤ) * 1 := mul_le_mul' le_rfl hsub_le1
              _ = WithZero.exp (-2 : ℤ) := mul_one _
          have hden_pos : (0 : ℤᵐ⁰) < (Valued.v : Valuation K₂ ℤᵐ⁰) (x - 2 * (q : K₂)) :=
            zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx_sub_ne)
          rw [hnum_val]
          exact (one_le_div₀ hden_pos).mpr hden_le
  let f_bool : Bool → (W₂.toAffine.Point ⧸ H₂) :=
    fun b ↦ if b then QuotientAddGroup.mk T₃ else 0
  have hf_bij : Function.Bijective f_bool := by
    refine ⟨?_, ?_⟩
    · intro b₁ b₂ h12
      cases b₁ <;> cases b₂
      · rfl
      · exact (hT₃_not ((QuotientAddGroup.eq_zero_iff T₃).mp h12.symm)).elim
      · exact (hT₃_not ((QuotientAddGroup.eq_zero_iff T₃).mp h12)).elim
      · rfl
    · intro c
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective c
      rcases hcoset_cover P with hP0 | hPT
      · exact ⟨false, ((QuotientAddGroup.eq_zero_iff P).mpr hP0).symm⟩
      · refine ⟨true, ?_⟩
        dsimp [f_bool]
        symm
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
        exact hPT
  rw [← Nat.card_congr (Equiv.ofBijective f_bool hf_bij)]
  simp

/-- Exact `q`-adic local Tamagawa number `c_{(q)}((x024Twist q).baseChange K_p) = 4` when `q ≠ p`
is prime with `q % 24 = 5` and `q` is inert in `K_p` (split Kodaira Type `I_0^*`). -/
theorem numberFieldLocalTamagawa_x024Twist_inertSelf
    (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) (hqp : q ≠ p) (hq24 : q % 24 = 5)
    (hq_in : IsInertPrimeInNumberField (CyclicCubicField p) q) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    letI : NeZero q := ⟨hq.out.ne_zero⟩
    numberFieldLocalTamagawa ((x024Twist q).baseChange (CyclicCubicField p))
      (inertHeightOneSpectrum (CyclicCubicField p) q hq_in) = 4 := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  letI : NeZero q := ⟨hq.out.ne_zero⟩
  let K := CyclicCubicField p
  let v_q := inertHeightOneSpectrum K q hq_in
  let R_q := v_q.adicCompletionIntegers K
  let K_q := v_q.adicCompletion K
  let W_K := (x024Twist q).baseChange K
  let W_q := W_K.baseChange K_q
  have hmin := isNumberFieldGlobalMinimalModel_x024Twist_cyclicCubic p q hp3 hqp hq24
  have : WeierstrassCurve.IsMinimal R_q W_q := hmin.2 v_q
  rw [numberFieldLocalTamagawa_eq_index_of_isGlobalMinimalModel hmin v_q]
  unfold AddSubgroup.index
  let H_q := nonsingularReductionSubgroup R_q W_q
  have hvq : (Valued.v : Valuation K_q ℤᵐ⁰) (q : K_q) = WithZero.exp (-1 : ℤ) := by
    rw [adic_val_natCast_eq v_q q]
    exact valuation_inertHeightOneSpectrum_self q hq_in
  have hnot_mem_q : ∀ {b : ℕ}, b.Prime → b ≠ q → (b : 𝓞 K) ∉ v_q.asIdeal := by
    intro b hb hbq hbm
    have hqm : (q : 𝓞 K) ∈ v_q.asIdeal := by
      rw [inertHeightOneSpectrum_asIdeal]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hcop : Nat.Coprime b q := (Nat.coprime_primes hb hq.out).mpr hbq
    have hbez := Nat.gcd_eq_gcd_ab b q
    rw [hcop] at hbez
    have h1 : (1 : 𝓞 K) ∈ v_q.asIdeal := by
      have hcast : (1 : 𝓞 K) =
          (b : 𝓞 K) * (Nat.gcdA b q : 𝓞 K) + (q : 𝓞 K) * (Nat.gcdB b q : 𝓞 K) := by
        exact_mod_cast hbez
      rw [hcast]
      exact v_q.asIdeal.add_mem (v_q.asIdeal.mul_mem_right _ hbm) (v_q.asIdeal.mul_mem_right _ hqm)
    exact v_q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hv2 : (Valued.v : Valuation K_q ℤᵐ⁰) (2 : K_q) = 1 := by
    rw [adic_val_two_eq v_q, show (2 : K) = algebraMap (𝓞 K) K ((2 : ℕ) : 𝓞 K) by simp [map_ofNat],
      valuation_of_algebraMap]
    exact intValuation_eq_one_iff.mpr (hnot_mem_q Nat.prime_two (by omega))
  have hv3 : (Valued.v : Valuation K_q ℤᵐ⁰) (3 : K_q) = 1 := by
    rw [adic_val_three_eq v_q, show (3 : K) = algebraMap (𝓞 K) K ((3 : ℕ) : 𝓞 K) by simp [map_ofNat],
      valuation_of_algebraMap]
    exact intValuation_eq_one_iff.mpr (hnot_mem_q Nat.prime_three (by omega))
  have hchar_q : IsLocalRing.residue R_q (q : R_q) = 0 :=
    (adic_residue_eq_zero_iff_val_lt_one v_q (q : R_q)).mpr
      ((inertAdic_val_lt_one_iff_dvd hq_in (q : R_q)).mpr ⟨1, by ring⟩)
  have h3_res_ne : (3 : IsLocalRing.ResidueField R_q) ≠ 0 := by
    intro h0
    change IsLocalRing.residue R_q (3 : R_q) = 0 at h0
    have hlt : (Valued.v : Valuation K_q ℤᵐ⁰) (3 : K_q) < 1 :=
      (adic_residue_eq_zero_iff_val_lt_one v_q (3 : R_q)).mp h0
    rw [hv3] at hlt; exact lt_irrefl 1 hlt
  have hmem_of_ge1 : ∀ {x y : K_q} (h : W_q.toAffine.Nonsingular x y),
      1 ≤ (Valued.v : Valuation K_q ℤᵐ⁰) x → Point.some x y h ∈ H_q := by
    intro x y h hx_ge1
    rcases lt_or_eq_of_le hx_ge1 with hx_gt1 | hx_eq1
    · exact x024Twist_mem_nonsingularReduction_of_val_or_residue_dx q v_q h (Or.inl hx_gt1)
    · refine x024Twist_mem_nonsingularReduction_of_val_or_residue_dx q v_q h
        (Or.inr ⟨hx_eq1.symm.le, ?_⟩)
      rw [hchar_q]
      set x_bar := IsLocalRing.residue R_q ⟨x, hx_eq1.symm.le⟩
      have hrew : 3 * x_bar ^ 2 - 2 * 0 * x_bar - 4 * 0 ^ 2 = (3 : IsLocalRing.ResidueField R_q) * x_bar ^ 2 := by ring
      rw [hrew]
      have hx_ne : x_bar ≠ 0 := by
        intro h0
        have hlt : (Valued.v : Valuation K_q ℤᵐ⁰) x < 1 :=
          (adic_residue_eq_zero_iff_val_lt_one v_q ⟨x, hx_eq1.symm.le⟩).mp h0
        exact not_lt_of_ge hx_ge1 hlt
      exact mul_ne_zero h3_res_ne (pow_ne_zero 2 hx_ne)
  have hns_root : ∀ (e₀ : R_q),
      ((e₀ : K_q) = -2 * (q : K_q) ∨ (e₀ : K_q) = (q : K_q) ∨ (e₀ : K_q) = 2 * (q : K_q)) →
      W_q.toAffine.Nonsingular (e₀ : K_q) 0 := by
    intro e₀ he₀
    refine (W_q.toAffine.equation_iff_nonsingular).mp ?_
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [W_q, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add,
      map_mul, map_ofNat, map_natCast]
    rcases he₀ with h1 | h2 | h3
    · rw [h1]; ring
    · rw [h2]; ring
    · rw [h3]; ring
  have hns1 : W_q.toAffine.Nonsingular ((-2 * (q : R_q) : R_q) : K_q) 0 :=
    hns_root _ (Or.inl (by push_cast; rfl))
  have hns2 : W_q.toAffine.Nonsingular ((q : R_q) : K_q) 0 :=
    hns_root _ (Or.inr (Or.inl rfl))
  have hns3 : W_q.toAffine.Nonsingular ((2 * (q : R_q) : R_q) : K_q) 0 :=
    hns_root _ (Or.inr (Or.inr (by push_cast; rfl)))
  let T₁ : W_q.toAffine.Point := Point.some ((-2 * (q : R_q) : R_q) : K_q) 0 hns1
  let T₂ : W_q.toAffine.Point := Point.some ((q : R_q) : K_q) 0 hns2
  let T₃ : W_q.toAffine.Point := Point.some ((2 * (q : R_q) : R_q) : K_q) 0 hns3
  have hT₁_not : T₁ ∉ H_q := by
    refine x024Twist_torsion_not_mem_nonsingularReduction_adic q v_q (-2 * (q : R_q)) hns1 ?_
    rw [map_mul, hchar_q, mul_zero]; ring
  have hT₂_not : T₂ ∉ H_q := by
    refine x024Twist_torsion_not_mem_nonsingularReduction_adic q v_q (q : R_q) hns2 ?_
    rw [hchar_q]; ring
  have hT₃_not : T₃ ∉ H_q := by
    refine x024Twist_torsion_not_mem_nonsingularReduction_adic q v_q (2 * (q : R_q)) hns3 ?_
    rw [map_mul, hchar_q, mul_zero]; ring
  have hq_ne0 : (q : K_q) ≠ 0 := Nat.cast_ne_zero.mpr hq.out.ne_zero
  have hnegY0 : ∀ z : K_q, W_q.toAffine.negY z 0 = 0 := by
    intro z; unfold WeierstrassCurve.Affine.negY
    simp [W_q, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
  have h2T : ∀ (e₀ : R_q) (hns : W_q.toAffine.Nonsingular (e₀ : K_q) 0),
      -Point.some (e₀ : K_q) 0 hns = Point.some (e₀ : K_q) 0 hns := by
    intro e₀ hns
    rw [Point.neg_some]
    exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨rfl, hnegY0 _⟩
  have h2_coe_Rq : ((2 : R_q) : K_q) = 2 := rfl
  have he₁_coe : ((-2 * (q : R_q) : R_q) : K_q) = -2 * (q : K_q) := by
    push_cast; simp only [h2_coe_Rq]
  have he₃_coe : ((2 * (q : R_q) : R_q) : K_q) = 2 * (q : K_q) := by
    push_cast; simp only [h2_coe_Rq]
  have hT₂_sub_T₁ : T₂ - T₁ = T₃ := by
    rw [sub_eq_add_neg, h2T]
    have hx_ne : ((q : R_q) : K_q) ≠ ((-2 * (q : R_q) : R_q) : K_q) := by
      rw [he₁_coe]; intro h0
      exact hq_ne0 (by linear_combination (1 / 3 : K_q) * h0)
    rw [Point.add_of_X_ne hx_ne]
    refine (Point.some.injEq _ _ _ _ _ _).mpr ⟨?_, ?_⟩
    · rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne, sub_self, zero_div]
      have ha₁ : W_q.toAffine.a₁ = 0 := by simp [W_q, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
      have ha₂ : W_q.toAffine.a₂ = -(q : K_q) := by simp [W_q, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
      change (0 : K_q) ^ 2 + W_q.toAffine.a₁ * 0 - W_q.toAffine.a₂ - ((q : R_q) : K_q) - ((-2 * (q : R_q) : R_q) : K_q) = ((2 * (q : R_q) : R_q) : K_q)
      rw [ha₁, ha₂, he₁_coe, he₃_coe]; push_cast; ring
    · rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne, sub_self, zero_div]
      have ha₁ : W_q.toAffine.a₁ = 0 := by simp [W_q, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
      have ha₃ : W_q.toAffine.a₃ = 0 := by simp [W_q, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
      change -(0 * _ + 0) - W_q.toAffine.a₁ * _ - W_q.toAffine.a₃ = 0
      rw [ha₁, ha₃]; ring
  have hT₃_sub_T₁ : T₃ - T₁ = T₂ := by
    rw [← hT₂_sub_T₁, sub_eq_add_neg, sub_eq_add_neg, h2T, add_assoc]
    have hself : T₁ + T₁ = 0 := by
      dsimp [T₁]; exact Point.add_self_of_Y_eq (hnegY0 _).symm
    rw [hself, add_zero]
  have hT₃_sub_T₂ : T₃ - T₂ = T₁ := by
    have : T₃ - T₂ = (T₂ - T₁) - T₂ := by rw [hT₂_sub_T₁]
    rw [this, sub_eq_add_neg, sub_eq_add_neg, h2T (-2 * (q : R_q)) hns1, add_comm T₂ T₁,
      add_assoc, add_neg_cancel, add_zero]
  have hcoset_cover : ∀ P : W_q.toAffine.Point,
      P ∈ H_q ∨ P - T₁ ∈ H_q ∨ P - T₂ ∈ H_q ∨ P - T₃ ∈ H_q := by
    intro P
    by_cases hP : P ∈ H_q
    · exact Or.inl hP
    · right
      rcases P with _ | ⟨x, y, h⟩
      · exact (hP H_q.zero_mem).elim
      · have hx_lt1 : (Valued.v : Valuation K_q ℤᵐ⁰) x < 1 :=
          not_le.mp fun hge ↦ hP (hmem_of_ge1 h hge)
        have heq := (W_q.toAffine.equation_iff x y).mp h.1
        have heq' : y ^ 2 = (x + 2 * (q : K_q)) * (x - (q : K_q)) * (x - 2 * (q : K_q)) := by
          simp only [W_q, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
            WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add,
            map_mul, map_ofNat, map_natCast] at heq
          linear_combination heq
        by_cases hx1 : x = ((-2 * (q : R_q) : R_q) : K_q)
        · left
          have hx1' : x = -2 * (q : K_q) := hx1.trans he₁_coe
          have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [heq', hx1']; ring)
          have hP_eq : Point.some x y h = T₁ := by subst hx1; subst hy0; rfl
          rw [hP_eq, sub_self]; exact H_q.zero_mem
        · by_cases hx2 : x = ((q : R_q) : K_q)
          · right; left
            have hx2' : x = (q : K_q) := hx2
            have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [heq', hx2']; ring)
            have hP_eq : Point.some x y h = T₂ := by subst hx2; subst hy0; rfl
            rw [hP_eq, sub_self]; exact H_q.zero_mem
          · by_cases hx3 : x = ((2 * (q : R_q) : R_q) : K_q)
            · right; right
              have hx3' : x = 2 * (q : K_q) := hx3.trans he₃_coe
              have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [heq', hx3']; ring)
              have hP_eq : Point.some x y h = T₃ := by subst hx3; subst hy0; rfl
              rw [hP_eq, sub_self]; exact H_q.zero_mem
            · have ht_le1 : (Valued.v : Valuation K_q ℤᵐ⁰) (x / (q : K_q)) ≤ 1 := by
                by_cases hx0 : x = 0
                · simp [hx0]
                · have hx_le : (Valued.v : Valuation K_q ℤᵐ⁰) x ≤ WithZero.exp (-1 : ℤ) :=
                    val_le_exp_neg_one_of_lt_one ((Valuation.ne_zero_iff _).mpr hx0) hx_lt1
                  rw [map_div₀, hvq]
                  calc Valued.v x / WithZero.exp (-1 : ℤ)
                      ≤ WithZero.exp (-1 : ℤ) / WithZero.exp (-1 : ℤ) :=
                        div_le_div_of_nonneg_right hx_le zero_le
                    _ = 1 := div_self WithZero.exp_ne_zero
              let t₀ : R_q := ⟨x / (q : K_q), ht_le1⟩
              have hx_qt : x = (q : K_q) * (t₀ : K_q) := by
                change x = (q : K_q) * (x / (q : K_q))
                exact (mul_div_cancel₀ x hq_ne0).symm
              -- Notice `(t₀ + 2) - (t₀ - 1) = 3` (`v_q(3) = 1`) and `(t₀ + 2) - (t₀ - 2) = 4` (`v_q(4) = 1`),
              -- and `(t₀ - 1) - (t₀ - 2) = 1`, so at most ONE of `t₀ + 2, t₀ - 1, t₀ - 2` has `Valued.v < 1`!
              -- Since `y^2 / q^3` were impossible if all three had `Valued.v = 1` (`v_q(y^2) = -3` odd!),
              -- EXACTLY ONE of `t₀ + 2, t₀ - 1, t₀ - 2` has `Valued.v ≤ exp (-2)`!
              have hnot_all_one :
                  ¬ (1 ≤ (Valued.v : Valuation K_q ℤᵐ⁰) ((t₀ : K_q) + 2) ∧
                     1 ≤ (Valued.v : Valuation K_q ℤᵐ⁰) ((t₀ : K_q) - 1) ∧
                     1 ≤ (Valued.v : Valuation K_q ℤᵐ⁰) ((t₀ : K_q) - 2)) := by
                rintro ⟨h1, h2, h3⟩
                have he1 : (Valued.v : Valuation K_q ℤᵐ⁰) ((t₀ : K_q) + 2) = 1 :=
                  le_antisymm (Subtype.property (t₀ + 2)) h1
                have he2 : (Valued.v : Valuation K_q ℤᵐ⁰) ((t₀ : K_q) - 1) = 1 :=
                  le_antisymm (Subtype.property (t₀ - 1)) h2
                have he3 : (Valued.v : Valuation K_q ℤᵐ⁰) ((t₀ : K_q) - 2) = 1 :=
                  le_antisymm (Subtype.property (t₀ - 2)) h3
                have hy2_val : (Valued.v : Valuation K_q ℤᵐ⁰) (y ^ 2) = WithZero.exp (-3 : ℤ) := by
                  have hrew : (x + 2 * (q : K_q)) * (x - (q : K_q)) * (x - 2 * (q : K_q)) =
                      (q : K_q) ^ 3 * ((t₀ : K_q) + 2) * ((t₀ : K_q) - 1) * ((t₀ : K_q) - 2) := by
                    rw [hx_qt]; ring
                  rw [heq', hrew, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
                    Valuation.map_pow, hvq, he1, he2, he3, mul_one, mul_one, mul_one,
                    ← WithZero.exp_nsmul, nsmul_eq_mul]
                  norm_num
                rw [Valuation.map_pow] at hy2_val
                have hvy_ne0 : (Valued.v : Valuation K_q ℤᵐ⁰) y ≠ 0 := by
                  intro h0; rw [h0, zero_pow two_ne_zero] at hy2_val
                  exact WithZero.exp_ne_zero hy2_val.symm
                rw [← WithZero.exp_log hvy_ne0, ← WithZero.exp_nsmul, nsmul_eq_mul] at hy2_val
                have := WithZero.exp_injective hy2_val
                omega
              have hone_lt1 :
                  (Valued.v : Valuation K_q ℤᵐ⁰) ((t₀ : K_q) + 2) < 1 ∨
                  (Valued.v : Valuation K_q ℤᵐ⁰) ((t₀ : K_q) - 1) < 1 ∨
                  (Valued.v : Valuation K_q ℤᵐ⁰) ((t₀ : K_q) - 2) < 1 := by
                by_contra hnone
                push Not at hnone
                exact hnot_all_one hnone
              have hv6 : (Valued.v : Valuation K_q ℤᵐ⁰) (6 : K_q) = 1 := by
                have : (6 : K_q) = 2 * 3 := by norm_num
                rw [this, Valuation.map_mul, hv2, hv3, mul_one]
              rcases hone_lt1 with ht1_lt | ht2_lt | ht3_lt
              · left
                rw [sub_eq_add_neg, h2T, Point.add_of_X_ne hx1]
                apply hmem_of_ge1
                have hx_add_ne : x + 2 * (q : K_q) ≠ 0 := by
                  intro h0; apply hx1; rw [he₁_coe]; linear_combination h0
                have ht2_ne : (t₀ : K_q) + 2 ≠ 0 := fun h0 ↦
                  hx_add_ne (by rw [hx_qt]; linear_combination (q : K_q) * h0)
                have haddX :
                    W_q.toAffine.addX x ((-2 * (q : R_q) : R_q) : K_q)
                      (W_q.toAffine.slope x ((-2 * (q : R_q) : R_q) : K_q) y 0) =
                      2 * (q : K_q) * (4 - (t₀ : K_q)) / ((t₀ : K_q) + 2) := by
                  rw [WeierstrassCurve.Affine.slope_of_X_ne hx1, sub_zero]
                  have ha₁ : W_q.toAffine.a₁ = 0 := by simp [W_q, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
                  have ha₂ : W_q.toAffine.a₂ = -(q : K_q) := by simp [W_q, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
                  change (y / (x - ((-2 * (q : R_q) : R_q) : K_q))) ^ 2 + W_q.toAffine.a₁ * _ - W_q.toAffine.a₂ - x -
                    ((-2 * (q : R_q) : R_q) : K_q) = _
                  rw [ha₁, ha₂, zero_mul, add_zero, he₁_coe,
                    show x - (-2 * (q : K_q)) = x + 2 * (q : K_q) by ring]
                  have hy_div : (y / (x + 2 * (q : K_q))) ^ 2 =
                      (q : K_q) ^ 2 * ((t₀ : K_q) - 1) * ((t₀ : K_q) - 2) / ((q : K_q) * ((t₀ : K_q) + 2)) := by
                    rw [div_pow, heq', hx_qt,
                      div_eq_div_iff (pow_ne_zero 2 (by rw [← hx_qt]; exact hx_add_ne)) (mul_ne_zero hq_ne0 ht2_ne)]
                    ring
                  rw [hy_div, hx_qt, eq_div_iff ht2_ne]
                  have hqt_ne : (q : K_q) * ((t₀ : K_q) + 2) ≠ 0 := mul_ne_zero hq_ne0 ht2_ne
                  apply mul_left_cancel₀ hq_ne0
                  have hlhs : (q : K_q) * (((q : K_q) ^ 2 * ((t₀ : K_q) - 1) * ((t₀ : K_q) - 2) /
                      ((q : K_q) * ((t₀ : K_q) + 2)) - -(q : K_q) - (q : K_q) * (t₀ : K_q) - (-2 * (q : K_q))) *
                      ((t₀ : K_q) + 2)) =
                    (q : K_q) ^ 2 * ((t₀ : K_q) - 1) * ((t₀ : K_q) - 2) +
                      (q : K_q) ^ 2 * (3 - (t₀ : K_q)) * ((t₀ : K_q) + 2) := by
                    have hmul : ((q : K_q) ^ 2 * ((t₀ : K_q) - 1) * ((t₀ : K_q) - 2) / ((q : K_q) * ((t₀ : K_q) + 2))) *
                        ((q : K_q) * ((t₀ : K_q) + 2)) =
                      (q : K_q) ^ 2 * ((t₀ : K_q) - 1) * ((t₀ : K_q) - 2) :=
                      div_mul_cancel₀ _ hqt_ne
                    linear_combination hmul
                  rw [hlhs]; ring
                rw [haddX, map_div₀, Valuation.map_mul, Valuation.map_mul, hv2, hvq, one_mul]
                have hv_4t : (Valued.v : Valuation K_q ℤᵐ⁰) (4 - (t₀ : K_q)) = 1 := by
                  have hrew : (4 : K_q) - (t₀ : K_q) = 6 - ((t₀ : K_q) + 2) := by ring
                  rw [hrew, val_sub_eq_left_of_lt _ (by rwa [hv6]), hv6]
                rw [hv_4t, mul_one]
                have ht1_le : (Valued.v : Valuation K_q ℤᵐ⁰) ((t₀ : K_q) + 2) ≤ WithZero.exp (-1 : ℤ) :=
                  val_le_exp_neg_one_of_lt_one ((Valuation.ne_zero_iff _).mpr ht2_ne) ht1_lt
                exact (one_le_div₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ht2_ne))).mpr ht1_le
              · right; left
                rw [sub_eq_add_neg, h2T, Point.add_of_X_ne hx2]
                apply hmem_of_ge1
                have hx_sub_ne : x - (q : K_q) ≠ 0 := sub_ne_zero.mpr hx2
                have ht1_ne : (t₀ : K_q) - 1 ≠ 0 := fun h0 ↦
                  hx_sub_ne (by rw [hx_qt]; linear_combination (q : K_q) * h0)
                have haddX :
                    W_q.toAffine.addX x ((q : R_q) : K_q)
                      (W_q.toAffine.slope x ((q : R_q) : K_q) y 0) =
                      (q : K_q) * ((t₀ : K_q) - 4) / ((t₀ : K_q) - 1) := by
                  rw [WeierstrassCurve.Affine.slope_of_X_ne hx2, sub_zero]
                  have ha₁ : W_q.toAffine.a₁ = 0 := by simp [W_q, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
                  have ha₂ : W_q.toAffine.a₂ = -(q : K_q) := by simp [W_q, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
                  change (y / (x - ((q : R_q) : K_q))) ^ 2 + W_q.toAffine.a₁ * _ - W_q.toAffine.a₂ - x - ((q : R_q) : K_q) = _
                  rw [ha₁, ha₂, zero_mul, add_zero]; push_cast
                  have hy_div : (y / (x - (q : K_q))) ^ 2 =
                      (q : K_q) * ((t₀ : K_q) + 2) * ((t₀ : K_q) - 2) / ((t₀ : K_q) - 1) := by
                    rw [div_pow, heq', hx_qt,
                      div_eq_div_iff (pow_ne_zero 2 (by rw [← hx_qt]; exact hx_sub_ne)) ht1_ne]
                    ring
                  rw [hy_div, hx_qt, eq_div_iff ht1_ne]
                  have hmul : ((q : K_q) * ((t₀ : K_q) + 2) * ((t₀ : K_q) - 2) / ((t₀ : K_q) - 1)) * ((t₀ : K_q) - 1) =
                      (q : K_q) * ((t₀ : K_q) + 2) * ((t₀ : K_q) - 2) :=
                    div_mul_cancel₀ _ ht1_ne
                  linear_combination hmul
                rw [haddX, map_div₀, Valuation.map_mul, hvq]
                have hv_t4 : (Valued.v : Valuation K_q ℤᵐ⁰) ((t₀ : K_q) - 4) = 1 := by
                  have hrew : (t₀ : K_q) - 4 = -(3 : K_q) + ((t₀ : K_q) - 1) := by ring
                  rw [hrew, val_add_eq_left_of_lt _ (by rwa [Valuation.map_neg, hv3]),
                    Valuation.map_neg, hv3]
                rw [hv_t4, mul_one]
                have ht2_le : (Valued.v : Valuation K_q ℤᵐ⁰) ((t₀ : K_q) - 1) ≤ WithZero.exp (-1 : ℤ) :=
                  val_le_exp_neg_one_of_lt_one ((Valuation.ne_zero_iff _).mpr ht1_ne) ht2_lt
                exact (one_le_div₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ht1_ne))).mpr ht2_le
              · right; right
                rw [sub_eq_add_neg, h2T, Point.add_of_X_ne hx3]
                apply hmem_of_ge1
                have hx_sub_ne : x - 2 * (q : K_q) ≠ 0 := by
                  intro h0; apply hx3; rw [he₃_coe]; exact sub_eq_zero.mp h0
                have ht2_ne : (t₀ : K_q) - 2 ≠ 0 := fun h0 ↦
                  hx_sub_ne (by rw [hx_qt]; linear_combination (q : K_q) * h0)
                have haddX :
                    W_q.toAffine.addX x ((2 * (q : R_q) : R_q) : K_q)
                      (W_q.toAffine.slope x ((2 * (q : R_q) : R_q) : K_q) y 0) =
                      2 * (q : K_q) * (t₀ : K_q) / ((t₀ : K_q) - 2) := by
                  rw [WeierstrassCurve.Affine.slope_of_X_ne hx3, sub_zero]
                  have ha₁ : W_q.toAffine.a₁ = 0 := by simp [W_q, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
                  have ha₂ : W_q.toAffine.a₂ = -(q : K_q) := by simp [W_q, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
                  change (y / (x - ((2 * (q : R_q) : R_q) : K_q))) ^ 2 + W_q.toAffine.a₁ * _ - W_q.toAffine.a₂ - x -
                    ((2 * (q : R_q) : R_q) : K_q) = _
                  rw [ha₁, ha₂, zero_mul, add_zero, he₃_coe]
                  have hy_div : (y / (x - 2 * (q : K_q))) ^ 2 =
                      (q : K_q) * ((t₀ : K_q) + 2) * ((t₀ : K_q) - 1) / ((t₀ : K_q) - 2) := by
                    rw [div_pow, heq', hx_qt,
                      div_eq_div_iff (pow_ne_zero 2 (by rw [← hx_qt]; exact hx_sub_ne)) ht2_ne]
                    ring
                  rw [hy_div, hx_qt, eq_div_iff ht2_ne]
                  have hmul : ((q : K_q) * ((t₀ : K_q) + 2) * ((t₀ : K_q) - 1) / ((t₀ : K_q) - 2)) * ((t₀ : K_q) - 2) =
                      (q : K_q) * ((t₀ : K_q) + 2) * ((t₀ : K_q) - 1) :=
                    div_mul_cancel₀ _ ht2_ne
                  linear_combination hmul
                rw [haddX, map_div₀, Valuation.map_mul, Valuation.map_mul, hv2, hvq, one_mul]
                have hv_t0 : (Valued.v : Valuation K_q ℤᵐ⁰) (t₀ : K_q) = 1 := by
                  have hrew : (t₀ : K_q) = 2 + ((t₀ : K_q) - 2) := by ring
                  rw [hrew, val_add_eq_left_of_lt _ (by rwa [hv2]), hv2]
                rw [hv_t0, mul_one]
                have ht3_le : (Valued.v : Valuation K_q ℤᵐ⁰) ((t₀ : K_q) - 2) ≤ WithZero.exp (-1 : ℤ) :=
                  val_le_exp_neg_one_of_lt_one ((Valuation.ne_zero_iff _).mpr ht2_ne) ht3_lt
                exact (one_le_div₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ht2_ne))).mpr ht3_le
  let f_fin4 : Fin 4 → (W_q.toAffine.Point ⧸ H_q)
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => QuotientAddGroup.mk T₁
    | ⟨2, _⟩ => QuotientAddGroup.mk T₂
    | ⟨3, _⟩ => QuotientAddGroup.mk T₃
  have hf_bij : Function.Bijective f_fin4 := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [f_fin4] at hij
      · rfl
      · exact False.elim (hT₁_not ((QuotientAddGroup.eq_zero_iff T₁).mp hij.symm))
      · exact False.elim (hT₂_not ((QuotientAddGroup.eq_zero_iff T₂).mp hij.symm))
      · exact False.elim (hT₃_not ((QuotientAddGroup.eq_zero_iff T₃).mp hij.symm))
      · exact False.elim (hT₁_not ((QuotientAddGroup.eq_zero_iff T₁).mp hij))
      · rfl
      · exfalso
        have hsub : T₂ - T₁ ∈ H_q :=
          (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.mk_sub, hij, sub_self])
        rw [hT₂_sub_T₁] at hsub; exact hT₃_not hsub
      · exfalso
        have hsub : T₃ - T₁ ∈ H_q :=
          (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.mk_sub, hij, sub_self])
        rw [hT₃_sub_T₁] at hsub; exact hT₂_not hsub
      · exact False.elim (hT₂_not ((QuotientAddGroup.eq_zero_iff T₂).mp hij))
      · exfalso
        have hsub : T₂ - T₁ ∈ H_q :=
          (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.mk_sub, hij, sub_self])
        rw [hT₂_sub_T₁] at hsub; exact hT₃_not hsub
      · rfl
      · exfalso
        have hsub : T₃ - T₂ ∈ H_q :=
          (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.mk_sub, hij, sub_self])
        rw [hT₃_sub_T₂] at hsub; exact hT₁_not hsub
      · exact False.elim (hT₃_not ((QuotientAddGroup.eq_zero_iff T₃).mp hij))
      · exfalso
        have hsub : T₃ - T₁ ∈ H_q :=
          (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.mk_sub, hij, sub_self])
        rw [hT₃_sub_T₁] at hsub; exact hT₂_not hsub
      · exfalso
        have hsub : T₃ - T₂ ∈ H_q :=
          (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.mk_sub, hij, sub_self])
        rw [hT₃_sub_T₂] at hsub; exact hT₁_not hsub
      · rfl
    · intro c
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective c
      rcases hcoset_cover P with h0 | h1 | h2 | h3
      · exact ⟨0, ((QuotientAddGroup.eq_zero_iff P).mpr h0).symm⟩
      · refine ⟨1, ?_⟩; dsimp [f_fin4]; symm
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]; exact h1
      · refine ⟨2, ?_⟩; dsimp [f_fin4]; symm
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]; exact h2
      · refine ⟨3, ?_⟩; dsimp [f_fin4]; symm
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]; exact h3
  rw [← Nat.card_congr (Equiv.ofBijective f_fin4 hf_bij)]
  simp

/-- Exact `2`-adic local Tamagawa number `c_{(2)}(x024Curve.baseChange K_p) = 4` when `2` is inert
in `K_p` (`E(K_{p, (2)}) / E_0(K_{p, (2)}) ≅ ℤ/4ℤ` generated by `(0, 2)`). -/
theorem numberFieldLocalTamagawa_x024Curve_inertTwo
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    numberFieldLocalTamagawa (x024Curve.baseChange (CyclicCubicField p))
      (inertHeightOneSpectrum (CyclicCubicField p) 2 h2) = 4 := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  let v₂ := inertHeightOneSpectrum K 2 h2
  let R₂ := v₂.adicCompletionIntegers K
  let K₂ := v₂.adicCompletion K
  rw [← x024Twist_one_eq_x024Curve]
  let W_K := (x024Twist 1).baseChange K
  let W₂ := W_K.baseChange K₂
  have hmin : IsNumberFieldGlobalMinimalModel W_K := by
    dsimp [W_K]; rw [x024Twist_one_eq_x024Curve]
    exact isNumberFieldGlobalMinimalModel_x024Curve_cyclicCubic p hp3
  have : WeierstrassCurve.IsMinimal R₂ W₂ := hmin.2 v₂
  rw [numberFieldLocalTamagawa_eq_index_of_isGlobalMinimalModel hmin v₂]
  unfold AddSubgroup.index
  let H₂ := nonsingularReductionSubgroup R₂ W₂
  have hv2 : (Valued.v : Valuation K₂ ℤᵐ⁰) (2 : K₂) = WithZero.exp (-1 : ℤ) := by
    rw [adic_val_two_eq v₂]
    exact valuation_inertHeightOneSpectrum_self 2 h2
  have hv4 : (Valued.v : Valuation K₂ ℤᵐ⁰) (4 : K₂) = WithZero.exp (-2 : ℤ) := by
    have : (4 : K₂) = (2 : K₂) ^ 2 := by norm_num
    rw [this, Valuation.map_pow, hv2, ← WithZero.exp_nsmul]; norm_num
  have hchar2 : (2 : IsLocalRing.ResidueField R₂) = 0 := by
    change IsLocalRing.residue R₂ (2 : R₂) = 0
    exact (adic_residue_eq_zero_iff_val_lt_one v₂ (2 : R₂)).mpr
      ((inertAdic_val_lt_one_iff_dvd h2 (2 : R₂)).mpr ⟨1, by ring⟩)
  have hmem_of_ge1 : ∀ {x y : K₂} (h : W₂.toAffine.Nonsingular x y),
      1 ≤ (Valued.v : Valuation K₂ ℤᵐ⁰) x → Point.some x y h ∈ H₂ := by
    intro x y h hx_ge1
    rcases lt_or_eq_of_le hx_ge1 with hx_gt1 | hx_eq1
    · exact x024Twist_mem_nonsingularReduction_of_val_or_residue_dx 1 v₂ h (Or.inl hx_gt1)
    · refine x024Twist_mem_nonsingularReduction_of_val_or_residue_dx 1 v₂ h
        (Or.inr ⟨hx_eq1.symm.le, ?_⟩)
      set x₀ : R₂ := ⟨x, hx_eq1.symm.le⟩
      set x_bar := IsLocalRing.residue R₂ x₀
      set d_bar := IsLocalRing.residue R₂ ((1 : ℕ) : R₂)
      have hrew : 3 * x_bar ^ 2 - 2 * d_bar * x_bar - 4 * d_bar ^ 2 = x_bar ^ 2 := by
        calc 3 * x_bar ^ 2 - 2 * d_bar * x_bar - 4 * d_bar ^ 2
            = (2 : IsLocalRing.ResidueField R₂) * (x_bar ^ 2 - d_bar * x_bar - 2 * d_bar ^ 2) + x_bar ^ 2 := by ring
          _ = x_bar ^ 2 := by rw [hchar2, zero_mul, zero_add]
      rw [hrew]
      have hx_ne : x_bar ≠ 0 := by
        intro h0
        have hlt : (Valued.v : Valuation K₂ ℤᵐ⁰) x < 1 :=
          (adic_residue_eq_zero_iff_val_lt_one v₂ x₀).mp h0
        exact not_lt_of_ge hx_ge1 hlt
      exact pow_ne_zero 2 hx_ne
  -- Generator `G₁ = (0, 2)`, `G₂ = (2, 0) = 2 • G₁`, `G₃ = (0, -2) = -G₁`:
  have hG₁_ns : W₂.toAffine.Nonsingular (0 : K₂) (2 : K₂) := by
    refine (W₂.toAffine.equation_iff_nonsingular).mp ?_
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map, map_one, map_ofNat]; norm_num
  have hG₂_ns : W₂.toAffine.Nonsingular (2 : K₂) (0 : K₂) := by
    refine (W₂.toAffine.equation_iff_nonsingular).mp ?_
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map, map_one, map_ofNat]; norm_num
  have hG₃_ns : W₂.toAffine.Nonsingular (0 : K₂) (-2 : K₂) := by
    refine (W₂.toAffine.equation_iff_nonsingular).mp ?_
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map, map_one, map_ofNat]; norm_num
  let G₁ : W₂.toAffine.Point := Point.some 0 2 hG₁_ns
  let G₂ : W₂.toAffine.Point := Point.some 2 0 hG₂_ns
  let G₃ : W₂.toAffine.Point := Point.some 0 (-2) hG₃_ns
  have hG₂_not : G₂ ∉ H₂ := by
    refine x024Twist_torsion_not_mem_nonsingularReduction_adic 1 v₂ (2 : R₂) hG₂_ns ?_
    have h1_res : IsLocalRing.residue R₂ ((1 : ℕ) : R₂) = 1 := by simp
    have h2_res : IsLocalRing.residue R₂ (2 : R₂) = 0 := by
      rw [← map_ofNat (IsLocalRing.residue R₂) 2] at hchar2
      exact hchar2
    rw [h1_res, h2_res]
    calc (3 : IsLocalRing.ResidueField R₂) * 0 ^ 2 - 2 * 1 * 0 - 4 * 1 ^ 2
        = -(2 : IsLocalRing.ResidueField R₂) * 2 := by ring
      _ = 0 := by rw [hchar2, neg_zero, zero_mul]
  have hnegG₁ : -G₁ = G₃ := by
    change -Point.some (0 : K₂) 2 hG₁_ns = Point.some 0 (-2) hG₃_ns
    rw [Point.neg_some]
    refine (Point.some.injEq _ _ _ _ _ _).mpr ⟨rfl, ?_⟩
    unfold WeierstrassCurve.Affine.negY
    simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
  have hnegG₃ : -G₃ = G₁ := by
    rw [← hnegG₁, neg_neg]
  have hnegG₂ : -G₂ = G₂ := by
    change -Point.some (2 : K₂) 0 hG₂_ns = Point.some 2 0 hG₂_ns
    rw [Point.neg_some]
    refine (Point.some.injEq _ _ _ _ _ _).mpr ⟨rfl, ?_⟩
    unfold WeierstrassCurve.Affine.negY
    simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
  have h2G₁ : G₁ + G₁ = G₂ := by
    change Point.some (0 : K₂) 2 hG₁_ns + Point.some 0 2 hG₁_ns = Point.some 2 0 hG₂_ns
    have hy_ne : (2 : K₂) ≠ W₂.toAffine.negY 0 2 := by
      unfold WeierstrassCurve.Affine.negY
      simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
      norm_num
    rw [Point.add_self_of_Y_ne hy_ne]
    refine (Point.some.injEq _ _ _ _ _ _).mpr ⟨?_, ?_⟩
    · rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
      simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
        W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map, map_ofNat]
      norm_num
    · rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
      simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
        W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map, map_ofNat]
      norm_num
  have hG₁_not : G₁ ∉ H₂ := fun h ↦ hG₂_not (h2G₁ ▸ H₂.add_mem h h)
  have hG₃_not : G₃ ∉ H₂ := fun h ↦ hG₁_not (hnegG₃ ▸ H₂.neg_mem h)
  have hG₂_sub_G₁ : G₂ - G₁ = G₁ := by rw [← h2G₁, add_sub_cancel_right]
  have hG₃_sub_G₁ : G₃ - G₁ = G₂ := by
    have h4G₁ : G₂ + G₂ = 0 := by
      dsimp [G₂]
      refine Point.add_self_of_Y_eq ?_
      unfold WeierstrassCurve.Affine.negY
      simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
    rw [← hnegG₁, sub_eq_add_neg, ← neg_add, h2G₁]
    rw [hnegG₂]
  have hG₃_sub_G₂ : G₃ - G₂ = G₁ := by
    rw [← hG₃_sub_G₁, sub_sub_cancel]
  have hcoset_cover : ∀ P : W₂.toAffine.Point,
      P ∈ H₂ ∨ P - G₁ ∈ H₂ ∨ P - G₂ ∈ H₂ ∨ P - G₃ ∈ H₂ := by
    intro P
    by_cases hP : P ∈ H₂
    · exact Or.inl hP
    · right
      rcases P with _ | ⟨x, y, h⟩
      · exact (hP H₂.zero_mem).elim
      · have hx_lt1 : (Valued.v : Valuation K₂ ℤᵐ⁰) x < 1 :=
          not_le.mp fun hge ↦ hP (hmem_of_ge1 h hge)
        have heq := (W₂.toAffine.equation_iff x y).mp h.1
        have heq' : y ^ 2 = (x + 2) * (x - 1) * (x - 2) := by
          simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map, map_ofNat] at heq
          linear_combination heq
        by_cases hx_gt2 : WithZero.exp (-2 : ℤ) < (Valued.v : Valuation K₂ ℤᵐ⁰) x
        · -- `Valued.v x = exp (-1)`: `P - G₂ ∈ H₂`!
          right; left
          have hx_eq_inv2 : (Valued.v : Valuation K₂ ℤᵐ⁰) x = WithZero.exp (-1 : ℤ) :=
            val_eq_exp_neg_one_of_gt_neg_two_lt_one hx_gt2 hx_lt1
          by_cases hx2 : x = 2
          · have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [heq', hx2]; ring)
            have hP_eq : Point.some x y h = G₂ := by subst hx2; subst hy0; rfl
            rw [hP_eq, sub_self]; exact H₂.zero_mem
          · have hu_val : (Valued.v : Valuation K₂ ℤᵐ⁰) (x / 2) = 1 := by
              rw [map_div₀, hx_eq_inv2, hv2, div_self WithZero.exp_ne_zero]
            let u : R₂ := ⟨x / 2, hu_val.le⟩
            have hx_u : x = 2 * (u : K₂) := by
              change x = 2 * (x / 2); exact (mul_div_cancel₀ x two_ne_zero).symm
            let rhs_u1 : R₂ := (u ^ 2 - (1 : R₂) ^ 2) * (2 * u - 1)
            have hy2_u1 : (y / 2) ^ 2 = (rhs_u1 : K₂) := by
              have h2_coe : ((2 : R₂) : K₂) = 2 := rfl
              dsimp [rhs_u1]; rw [div_pow, heq', hx_u]; push_cast; simp only [h2_coe]
              rw [div_eq_iff (pow_ne_zero 2 (two_ne_zero (α := K₂)))]; ring
            have hy1_le : (Valued.v : Valuation K₂ ℤᵐ⁰) (y / 2) ≤ 1 := by
              have hle : (Valued.v : Valuation K₂ ℤᵐ⁰) ((y / 2) ^ 2) ≤ 1 := by
                rw [hy2_u1]; exact rhs_u1.2
              rw [Valuation.map_pow] at hle
              by_contra hgt
              exact not_lt_of_ge hle (one_lt_pow' (not_le.mp hgt) two_ne_zero)
            let y₁ : R₂ := ⟨y / 2, hy1_le⟩
            have hy₁_eq : y₁ ^ 2 = (u ^ 2 - (1 : R₂) ^ 2) * (2 * u - 1) :=
              Subtype.ext hy2_u1
            obtain ⟨tu, htu⟩ := inertTwo_unit_eq_one_add_two_mul_of_weierstrass_half p hp3 h2
              hu_val (k := 0) (by ring) hy₁_eq
            rw [sub_eq_add_neg, hnegG₂]
            dsimp [G₂]
            rw [Point.add_of_X_ne hx2]
            have hx_sub_ne : x - 2 ≠ 0 := sub_ne_zero.mpr hx2
            have haddX_eq :
                W₂.toAffine.addX x 2 (W₂.toAffine.slope x 2 y 0) = 2 * x / (x - 2) := by
              rw [WeierstrassCurve.Affine.slope_of_X_ne hx2, sub_zero]
              have ha₁ : W₂.toAffine.a₁ = 0 := by simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
              have ha₂ : W₂.toAffine.a₂ = -1 := by simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
              change (y / (x - 2)) ^ 2 + W₂.toAffine.a₁ * _ - W₂.toAffine.a₂ - x - 2 = _
              rw [ha₁, ha₂, zero_mul, add_zero]
              have hy_div : (y / (x - 2)) ^ 2 = (x + 2) * (x - 1) / (x - 2) := by
                rw [div_pow, heq', div_eq_div_iff (pow_ne_zero 2 hx_sub_ne) hx_sub_ne]; ring
              rw [hy_div, eq_div_iff hx_sub_ne]
              have hmul : ((x + 2) * (x - 1) / (x - 2)) * (x - 2) = (x + 2) * (x - 1) :=
                div_mul_cancel₀ _ hx_sub_ne
              linear_combination hmul
            apply hmem_of_ge1
            rw [haddX_eq, map_div₀, Valuation.map_mul, hv2, hx_eq_inv2, ← WithZero.exp_add]
            have hu_K : (u : K₂) = 1 + 2 * (tu : K₂) := congrArg Subtype.val htu
            have hden_le : (Valued.v : Valuation K₂ ℤᵐ⁰) (x - 2) ≤ WithZero.exp (-2 : ℤ) := by
              have hrew : x - 2 = 4 * (tu : K₂) := by rw [hx_u, hu_K]; ring
              rw [hrew, Valuation.map_mul, hv4]
              calc WithZero.exp (-2 : ℤ) * Valued.v (tu : K₂)
                  ≤ WithZero.exp (-2 : ℤ) * 1 := mul_le_mul' le_rfl tu.2
                _ = WithZero.exp (-2 : ℤ) := mul_one _
            have h22 : (-1 : ℤ) + -1 = -2 := by norm_num
            rw [h22]
            exact (one_le_div₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx_sub_ne))).mpr hden_le
        · -- `Valued.v x ≤ exp (-2)`: either `x = 0` (`G₁` or `G₃`), or `P - G₁ ∈ H₂` or `P - G₃ ∈ H₂`!
          have hx_le2 : (Valued.v : Valuation K₂ ℤᵐ⁰) x ≤ WithZero.exp (-2 : ℤ) := not_lt.mp hx_gt2
          by_cases hx0 : x = 0
          · have hy4 : y ^ 2 = 2 ^ 2 := by rw [heq', hx0]; ring
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy4 with hy2 | hym2
            · left
              have hP_eq : Point.some x y h = G₁ := by subst hx0; subst hy2; rfl
              rw [hP_eq, sub_self]; exact H₂.zero_mem
            · right; right
              have hP_eq : Point.some x y h = G₃ := by subst hx0; subst hym2; rfl
              rw [hP_eq, sub_self]; exact H₂.zero_mem
          · -- `x ≠ 0` and `Valued.v x ≤ exp (-2)`: examine `L_+ = (y + 2) / x` and `L_- = (y - 2) / x`!
            -- Notice `L_+ - L_- = 4 / x`.
            -- - If `Valued.v x < exp (-2)`, then `1 < Valued.v (4 / x) = Valued.v (L_+ - L_-)`, so at least one
            --   of `L_+`, `L_-` has `1 < Valued.v L_±`, giving `1 < Valued.v (L_±^2 + 1 - x)`!
            -- - If `Valued.v x = exp (-2)`, then `Valued.v (L_+ - L_-) = 1`, so `L_+` and `L_-` cannot both have
            --   `Valued.v (L^2 + 1 - x) < 1` (since `(L_+^2 + 1) - (L_-^2 + 1) = (L_+ - L_-)(L_+ + L_-)` and in
            --   char 2 residue field `(L_bar_+ - L_bar_-)^2 ≠ 0`!).
            set L₁ := (y + 2) / x
            set L₃ := (y - 2) / x
            have hdiff_L : L₁ - L₃ = 4 / x := by
              dsimp [L₁, L₃]; rw [div_sub_div_same]; congr 1; ring
            have hone_ge1 :
                1 ≤ (Valued.v : Valuation K₂ ℤᵐ⁰) (L₁ ^ 2 + 1 - x) ∨
                1 ≤ (Valued.v : Valuation K₂ ℤᵐ⁰) (L₃ ^ 2 + 1 - x) := by
              by_contra hboth
              push Not at hboth
              rcases hboth with ⟨hb₁, hb₃⟩
              have hl₁_le1 : (Valued.v : Valuation K₂ ℤᵐ⁰) L₁ ≤ 1 := by
                by_contra hgt
                have hgt1 : 1 < (Valued.v : Valuation K₂ ℤᵐ⁰) L₁ := not_le.mp hgt
                have hgt2 : 1 < (Valued.v : Valuation K₂ ℤᵐ⁰) (L₁ ^ 2) := by
                  rw [Valuation.map_pow]; exact one_lt_pow' hgt1 two_ne_zero
                have h1x_le1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (1 - x) ≤ 1 :=
                  (Valuation.map_sub _ 1 x).trans (max_le (by simp) (hx_lt1.le))
                have heq_v : (Valued.v : Valuation K₂ ℤᵐ⁰) (L₁ ^ 2 + 1 - x) = Valued.v (L₁ ^ 2) := by
                  have : L₁ ^ 2 + 1 - x = L₁ ^ 2 + (1 - x) := by ring
                  rw [this]
                  exact val_add_eq_left_of_lt _ (lt_of_le_of_lt h1x_le1 hgt2)
                rw [heq_v] at hb₁
                exact not_lt_of_ge hb₁.le hgt2
              have hl₃_le1 : (Valued.v : Valuation K₂ ℤᵐ⁰) L₃ ≤ 1 := by
                by_contra hgt
                have hgt1 : 1 < (Valued.v : Valuation K₂ ℤᵐ⁰) L₃ := not_le.mp hgt
                have hgt2 : 1 < (Valued.v : Valuation K₂ ℤᵐ⁰) (L₃ ^ 2) := by
                  rw [Valuation.map_pow]; exact one_lt_pow' hgt1 two_ne_zero
                have h1x_le1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (1 - x) ≤ 1 :=
                  (Valuation.map_sub _ 1 x).trans (max_le (by simp) (hx_lt1.le))
                have heq_v : (Valued.v : Valuation K₂ ℤᵐ⁰) (L₃ ^ 2 + 1 - x) = Valued.v (L₃ ^ 2) := by
                  have : L₃ ^ 2 + 1 - x = L₃ ^ 2 + (1 - x) := by ring
                  rw [this]
                  exact val_add_eq_left_of_lt _ (lt_of_le_of_lt h1x_le1 hgt2)
                rw [heq_v] at hb₃
                exact not_lt_of_ge hb₃.le hgt2
              -- Yet `(L₁ - L₃)^2 = (L₁^2 + 1 - x) + (L₃^2 + 1 - x) - 2*(L₁*L₃ + 1 - x)` has `Valued.v < 1`,
              -- whereas `Valued.v (L₁ - L₃) = Valued.v (4 / x) ≥ exp (-2) / exp (-2) = 1`!
              have hdiff_ge1 : 1 ≤ (Valued.v : Valuation K₂ ℤᵐ⁰) (L₁ - L₃) := by
                rw [hdiff_L, map_div₀, hv4]
                exact (one_le_div₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx0))).mpr hx_le2
              have hsq_ge1 : 1 ≤ (Valued.v : Valuation K₂ ℤᵐ⁰) ((L₁ - L₃) ^ 2) := by
                rw [Valuation.map_pow]; exact one_le_pow₀ hdiff_ge1
              have hmid_lt1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (2 * (L₁ * L₃ + 1 - x)) < 1 := by
                rw [Valuation.map_mul, hv2]
                have hle1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (L₁ * L₃ + 1 - x) ≤ 1 := by
                  have hmul : (Valued.v : Valuation K₂ ℤᵐ⁰) (L₁ * L₃) ≤ 1 := by
                    rw [Valuation.map_mul]; exact mul_le_one' hl₁_le1 hl₃_le1
                  exact (Valuation.map_sub _ _ _).trans
                    (max_le ((Valuation.map_add _ _ _).trans (max_le hmul (by simp))) hx_lt1.le)
                calc WithZero.exp (-1 : ℤ) * Valued.v (L₁ * L₃ + 1 - x)
                    ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul' le_rfl hle1
                  _ = WithZero.exp (-1 : ℤ) := mul_one _
                  _ < 1 := by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
              have hsq_lt1 : (Valued.v : Valuation K₂ ℤᵐ⁰) ((L₁ - L₃) ^ 2) < 1 := by
                have hid : (L₁ - L₃) ^ 2 = (L₁ ^ 2 + 1 - x) + (L₃ ^ 2 + 1 - x) - 2 * (L₁ * L₃ + 1 - x) := by
                  ring
                rw [hid]
                exact (Valuation.map_sub _ _ _).trans_lt
                  (max_lt ((Valuation.map_add _ _ _).trans_lt (max_lt hb₁ hb₃)) hmid_lt1)
              exact not_lt_of_ge hsq_ge1 hsq_lt1
            rcases hone_ge1 with hge₁ | hge₃
            · left
              rw [sub_eq_add_neg, hnegG₁]
              change Point.some x y h + Point.some 0 (-2) hG₃_ns ∈ H₂
              rw [Point.add_of_X_ne hx0]
              apply hmem_of_ge1
              have hX1 : W₂.toAffine.addX x 0 (W₂.toAffine.slope x 0 y (-2)) = L₁ ^ 2 + 1 - x := by
                rw [WeierstrassCurve.Affine.slope_of_X_ne hx0]
                have ha₁ : W₂.toAffine.a₁ = 0 := by simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
                have ha₂ : W₂.toAffine.a₂ = -1 := by simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
                dsimp [WeierstrassCurve.Affine.addX, L₁]
                rw [ha₁, ha₂, sub_zero, sub_neg_eq_add]; ring
              rwa [hX1]
            · right; right
              rw [sub_eq_add_neg, hnegG₃]
              change Point.some x y h + Point.some 0 2 hG₁_ns ∈ H₂
              rw [Point.add_of_X_ne hx0]
              apply hmem_of_ge1
              have hX3 : W₂.toAffine.addX x 0 (W₂.toAffine.slope x 0 y 2) = L₃ ^ 2 + 1 - x := by
                rw [WeierstrassCurve.Affine.slope_of_X_ne hx0]
                have ha₁ : W₂.toAffine.a₁ = 0 := by simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
                have ha₂ : W₂.toAffine.a₂ = -1 := by simp [W₂, W_K, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
                dsimp [WeierstrassCurve.Affine.addX, L₃]
                rw [ha₁, ha₂, sub_zero]; ring
              rwa [hX3]
  let f_fin4 : Fin 4 → (W₂.toAffine.Point ⧸ H₂)
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => QuotientAddGroup.mk G₁
    | ⟨2, _⟩ => QuotientAddGroup.mk G₂
    | ⟨3, _⟩ => QuotientAddGroup.mk G₃
  have hf_bij : Function.Bijective f_fin4 := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [f_fin4] at hij
      · rfl
      · exact False.elim (hG₁_not ((QuotientAddGroup.eq_zero_iff G₁).mp hij.symm))
      · exact False.elim (hG₂_not ((QuotientAddGroup.eq_zero_iff G₂).mp hij.symm))
      · exact False.elim (hG₃_not ((QuotientAddGroup.eq_zero_iff G₃).mp hij.symm))
      · exact False.elim (hG₁_not ((QuotientAddGroup.eq_zero_iff G₁).mp hij))
      · rfl
      · exfalso
        have hsub : G₂ - G₁ ∈ H₂ :=
          (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.mk_sub, hij, sub_self])
        rw [hG₂_sub_G₁] at hsub; exact hG₁_not hsub
      · exfalso
        have hsub : G₃ - G₁ ∈ H₂ :=
          (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.mk_sub, hij, sub_self])
        rw [hG₃_sub_G₁] at hsub; exact hG₂_not hsub
      · exact False.elim (hG₂_not ((QuotientAddGroup.eq_zero_iff G₂).mp hij))
      · exfalso
        have hsub : G₂ - G₁ ∈ H₂ :=
          (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.mk_sub, hij, sub_self])
        rw [hG₂_sub_G₁] at hsub; exact hG₁_not hsub
      · rfl
      · exfalso
        have hsub : G₃ - G₂ ∈ H₂ :=
          (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.mk_sub, hij, sub_self])
        rw [hG₃_sub_G₂] at hsub; exact hG₁_not hsub
      · exact False.elim (hG₃_not ((QuotientAddGroup.eq_zero_iff G₃).mp hij))
      · exfalso
        have hsub : G₃ - G₁ ∈ H₂ :=
          (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.mk_sub, hij, sub_self])
        rw [hG₃_sub_G₁] at hsub; exact hG₂_not hsub
      · exfalso
        have hsub : G₃ - G₂ ∈ H₂ :=
          (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.mk_sub, hij, sub_self])
        rw [hG₃_sub_G₂] at hsub; exact hG₁_not hsub
      · rfl
    · intro c
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective c
      rcases hcoset_cover P with h0 | h1 | h2 | h3
      · exact ⟨0, ((QuotientAddGroup.eq_zero_iff P).mpr h0).symm⟩
      · refine ⟨1, ?_⟩; dsimp [f_fin4]; symm
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]; exact h1
      · refine ⟨2, ?_⟩; dsimp [f_fin4]; symm
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]; exact h2
      · refine ⟨3, ?_⟩; dsimp [f_fin4]; symm
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]; exact h3
  rw [← Nat.card_congr (Equiv.ofBijective f_fin4 hf_bij)]
  simp

/-- **Global Tamagawa Product `numberFieldGlobalTamagawa (x024Curve.baseChange K_p) = 8`** (`c_2 = 4`,
`c_3 = 2`) when `2` and `3` are inert in `CyclicCubicField p`. -/
theorem numberFieldGlobalTamagawa_x024Curve_cyclicCubic
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (h3 : IsInertPrimeInNumberField (CyclicCubicField p) 3) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let E_p := x024Curve.baseChange (CyclicCubicField p)
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 (CyclicCubicField p)) ↦
      numberFieldLocalTamagawa E_p v).Finite ∧
    numberFieldGlobalTamagawa E_p = 8 := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  let E_p := x024Curve.baseChange K
  let v₂ := inertHeightOneSpectrum K 2 h2
  let v₃ := inertHeightOneSpectrum K 3 h3
  have hv₂_ne_v₃ : v₂ ≠ v₃ := by
    intro h23
    have hr2 : (FinPlace.resPrime v₂).val = 2 := resPrime_inertHeightOneSpectrum (K := K) 2 h2
    have hr3 : (FinPlace.resPrime v₃).val = 3 := resPrime_inertHeightOneSpectrum (K := K) 3 h3
    rw [h23] at hr2; omega
  have hmin := isNumberFieldGlobalMinimalModel_x024Curve_cyclicCubic p hp3
  have hout : ∀ v : HeightOneSpectrum (𝓞 K), v ≠ v₂ → v ≠ v₃ →
      numberFieldLocalTamagawa E_p v = 1 := by
    intro v hne2 hne3
    refine numberFieldLocalTamagawa_eq_one_of_val_Δ_eq_one hmin v ?_
    have hΔ : E_p.Δ = ((2 : ℕ) : K) ^ 8 * ((3 : ℕ) : K) ^ 2 := by
      dsimp [E_p]; rw [baseChange_eq_map, WeierstrassCurve.map_Δ, x024Curve_Δ]; norm_num
    rw [hΔ, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      valuation_natCast_eq_one_of_ne_inertHeightOneSpectrum h2 hne2,
      valuation_natCast_eq_one_of_ne_inertHeightOneSpectrum h3 hne3, one_pow, one_pow, mul_one]
  let S : Finset (HeightOneSpectrum (𝓞 K)) := {v₂, v₃}
  have hsupp_sub :
      (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦ numberFieldLocalTamagawa E_p v) ⊆
        (S : Set (HeightOneSpectrum (𝓞 K))) := by
    intro v hv
    rw [Function.mem_mulSupport] at hv
    by_contra hnot
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hnot
    exact hv (hout v hnot.1 hnot.2)
  refine ⟨S.finite_toSet.subset hsupp_sub, ?_⟩
  unfold numberFieldGlobalTamagawa
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp_sub, Finset.prod_pair hv₂_ne_v₃,
    numberFieldLocalTamagawa_x024Curve_inertTwo p hp3 h2]
  have hc3 : numberFieldLocalTamagawa E_p v₃ = 2 := by
    dsimp [E_p]; rw [← x024Twist_one_eq_x024Curve]
    exact numberFieldLocalTamagawa_x024Twist_inertThree p 1 hp3 (by decide) h3
      (by rw [x024Twist_one_eq_x024Curve]; exact hmin)
  rw [hc3]; norm_num

/-- **Global Tamagawa Product `numberFieldGlobalTamagawa ((x024Twist q).baseChange K_p) = 16`**
(`c_2 = 2`, `c_3 = 2`, `c_q = 4`) when `2, 3, q` are inert in `CyclicCubicField p` (`q ≠ p`,
`q % 24 = 5`). -/
theorem numberFieldGlobalTamagawa_x024Twist_cyclicCubic
    (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) (hqp : q ≠ p) (hq24 : q % 24 = 5)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (h3 : IsInertPrimeInNumberField (CyclicCubicField p) 3)
    (hq_in : IsInertPrimeInNumberField (CyclicCubicField p) q) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    letI : NeZero q := ⟨hq.out.ne_zero⟩
    let E_pq := (x024Twist q).baseChange (CyclicCubicField p)
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 (CyclicCubicField p)) ↦
      numberFieldLocalTamagawa E_pq v).Finite ∧
    numberFieldGlobalTamagawa E_pq = 16 := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  letI : NeZero q := ⟨hq.out.ne_zero⟩
  let K := CyclicCubicField p
  let E_pq := (x024Twist q).baseChange K
  let v₂ := inertHeightOneSpectrum K 2 h2
  let v₃ := inertHeightOneSpectrum K 3 h3
  let v_q := inertHeightOneSpectrum K q hq_in
  have h23 : v₂ ≠ v₃ := fun h ↦ by
    have hr2 : (FinPlace.resPrime v₂).val = 2 := resPrime_inertHeightOneSpectrum (K := K) 2 h2
    have hr3 : (FinPlace.resPrime v₃).val = 3 := resPrime_inertHeightOneSpectrum (K := K) 3 h3
    rw [h] at hr2; omega
  have h2q : v₂ ≠ v_q := fun h ↦ by
    have hr2 : (FinPlace.resPrime v₂).val = 2 := resPrime_inertHeightOneSpectrum (K := K) 2 h2
    have hrq : (FinPlace.resPrime v_q).val = q := resPrime_inertHeightOneSpectrum (K := K) q hq_in
    rw [h] at hr2; omega
  have h3q : v₃ ≠ v_q := fun h ↦ by
    have hr3 : (FinPlace.resPrime v₃).val = 3 := resPrime_inertHeightOneSpectrum (K := K) 3 h3
    have hrq : (FinPlace.resPrime v_q).val = q := resPrime_inertHeightOneSpectrum (K := K) q hq_in
    rw [h] at hr3; omega
  have hmin := isNumberFieldGlobalMinimalModel_x024Twist_cyclicCubic p q hp3 hqp hq24
  have hout : ∀ v : HeightOneSpectrum (𝓞 K), v ≠ v₂ → v ≠ v₃ → v ≠ v_q →
      numberFieldLocalTamagawa E_pq v = 1 := by
    intro v hne2 hne3 hneq
    refine numberFieldLocalTamagawa_eq_one_of_val_Δ_eq_one hmin v ?_
    have hΔ : E_pq.Δ = ((2 : ℕ) : K) ^ 8 * ((3 : ℕ) : K) ^ 2 * (q : K) ^ 6 := by
      dsimp [E_pq]; rw [baseChange_eq_map, WeierstrassCurve.map_Δ, x024Twist_Δ]
      push_cast; norm_num
    rw [hΔ, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_pow, valuation_natCast_eq_one_of_ne_inertHeightOneSpectrum h2 hne2,
      valuation_natCast_eq_one_of_ne_inertHeightOneSpectrum h3 hne3,
      valuation_natCast_eq_one_of_ne_inertHeightOneSpectrum hq_in hneq,
      one_pow, one_pow, one_pow, mul_one, mul_one]
  let S : Finset (HeightOneSpectrum (𝓞 K)) := {v₂, v₃, v_q}
  have hsupp_sub :
      (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦ numberFieldLocalTamagawa E_pq v) ⊆
        (S : Set (HeightOneSpectrum (𝓞 K))) := by
    intro v hv
    rw [Function.mem_mulSupport] at hv
    by_contra hnot
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hnot
    exact hv (hout v hnot.1 hnot.2.1 hnot.2.2)
  refine ⟨S.finite_toSet.subset hsupp_sub, ?_⟩
  unfold numberFieldGlobalTamagawa
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp_sub]
  have hnot2 : v₂ ∉ ({v₃, v_q} : Finset (HeightOneSpectrum (𝓞 K))) := by
    simp [h23, h2q]
  rw [Finset.prod_insert hnot2, Finset.prod_pair h3q,
    numberFieldLocalTamagawa_x024Twist_inertTwo p q hp3 hqp hq24 h2,
    numberFieldLocalTamagawa_x024Twist_inertThree p q hp3 (by omega) h3 hmin,
    numberFieldLocalTamagawa_x024Twist_inertSelf p q hp3 hqp hq24 hq_in]
  norm_num

end LocalAndGlobalTamagawaOverCyclicCubic

/-! ## Section 5: `2`-Adic Formal-Group Pole Growth and Exact Torsion Subgroups Over `CyclicCubicField p` -/

section TwoAdicDuplicationAndTorsion

private theorem numberFieldTorsionCard_eq_natCard
    {K : Type} [Field K] [NumberField K] [d : DecidableEq K] (W : WeierstrassCurve K) :
    numberFieldTorsionCard W =
      Nat.card {Q : W.toAffine.Point //
        @IsOfFinAddOrder W.toAffine.Point
          (@WeierstrassCurve.Affine.Point.instAddCommGroup K _ W.toAffine d).toAddMonoid Q} := by
  unfold numberFieldTorsionCard
  have hd : Classical.typeDecidableEq K = d :=
    funext fun a ↦ funext fun b ↦ Subsingleton.elim _ _
  exact congrArg (fun dec : DecidableEq K ↦
    Nat.card {Q : W.toAffine.Point //
      @IsOfFinAddOrder W.toAffine.Point
        (@WeierstrassCurve.Affine.Point.instAddCommGroup K _ W.toAffine dec).toAddMonoid Q}) hd

/-- Unified `2`-adic duplication pole-growth theorem on `(x024Twist d).baseChange K_p` (`d % 4 = 1`,
`2` inert in `K_p`, covering both `d = 1` and `d = q` with `q % 24 = 5`):
for any point `P = Point.some x y h` with `y ≠ 0` and `exp (-2) < v₂.valuation K_p x`,
`2 • P = Point.some x₂ y₂ h₂` has `y₂ ≠ 0`, `1 < v₂.valuation K_p x₂`, and if
`1 < v₂.valuation K_p x` then `v₂.valuation K_p x₂ = exp 2 * v₂.valuation K_p x`. -/
theorem x024Twist_duplication_inertTwo_growth
    (p d : ℕ) [hp : Fact p.Prime] [NeZero p] [NeZero d] (hp3 : p % 3 = 1) (hd4 : d % 4 = 1)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    {x y : CyclicCubicField p}
    (h : ((x024Twist d).baseChange (CyclicCubicField p)).toAffine.Nonsingular x y)
    (hy : y ≠ 0)
    (hx_gt2 : WithZero.exp (-2 : ℤ) <
      (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).valuation (CyclicCubicField p) x) :
    ∃ (x₂ y₂ : CyclicCubicField p)
      (h₂ : ((x024Twist d).baseChange (CyclicCubicField p)).toAffine.Nonsingular x₂ y₂),
      (2 : ℕ) • Point.some x y h = Point.some x₂ y₂ h₂ ∧
      y₂ ≠ 0 ∧
      1 < (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).valuation (CyclicCubicField p) x₂ ∧
      (1 < (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).valuation (CyclicCubicField p) x →
        (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).valuation (CyclicCubicField p) x₂ =
          WithZero.exp (2 : ℤ) *
            (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).valuation (CyclicCubicField p) x) := by
  let K := CyclicCubicField p
  let v₂ := inertHeightOneSpectrum K 2 h2
  let R₂ := v₂.adicCompletionIntegers K
  let K₂ := v₂.adicCompletion K
  let W := (x024Twist d).baseChange K
  have hv2_K : v₂.valuation K (2 : K) = WithZero.exp (-1 : ℤ) :=
    valuation_inertHeightOneSpectrum_self 2 h2
  have hv4_K : v₂.valuation K (4 : K) = WithZero.exp (-2 : ℤ) := by
    have : (4 : K) = (2 : K) ^ 2 := by ring
    rw [this, Valuation.map_pow, hv2_K, ← WithZero.exp_nsmul]; norm_num
  have hv8_K : v₂.valuation K (8 : K) = WithZero.exp (-3 : ℤ) := by
    have : (8 : K) = (2 : K) ^ 3 := by ring
    rw [this, Valuation.map_pow, hv2_K, ← WithZero.exp_nsmul]; norm_num
  have hv16_K : v₂.valuation K (16 : K) = WithZero.exp (-4 : ℤ) := by
    have : (16 : K) = (2 : K) ^ 4 := by ring
    rw [this, Valuation.map_pow, hv2_K, ← WithZero.exp_nsmul]; norm_num
  have hv32_K : v₂.valuation K (32 : K) = WithZero.exp (-5 : ℤ) := by
    have : (32 : K) = (2 : K) ^ 5 := by ring
    rw [this, Valuation.map_pow, hv2_K, ← WithZero.exp_nsmul]; norm_num
  have hvd_K : v₂.valuation K (d : K) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 K) K), valuation_of_algebraMap]
    refine intValuation_eq_one_iff.mpr ?_
    rw [inertHeightOneSpectrum_asIdeal]
    intro hmem
    have hrepr := (mem_span_nat_ringOfIntegers_iff_repr_dvd p hp3 2 (d : 𝓞 K)).mp hmem 0
    rw [gaussPeriodIntegralBasis_repr_natCast p hp3 d 0] at hrepr
    have hd_z : (2 : ℤ) ∣ (d : ℤ) := dvd_neg.mp hrepr
    have : 2 ∣ d := Int.natCast_dvd_natCast.mp hd_z
    omega
  have hy_ne_negY : y ≠ W.toAffine.negY x y := by
    unfold WeierstrassCurve.Affine.negY
    simp only [W, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, map_zero, zero_mul, sub_zero]
    intro heq
    exact hy (by linear_combination (1 / 2 : K) * heq)
  set L_val := W.toAffine.slope x x y y
  let x₂ : K := W.toAffine.addX x x L_val
  let y₂ : K := W.toAffine.addY x x y L_val
  have h₂ : W.toAffine.Nonsingular x₂ y₂ :=
    W.toAffine.nonsingular_add h h (fun hxy ↦ hy_ne_negY hxy.2)
  have h2P : (2 : ℕ) • Point.some x y h = Point.some x₂ y₂ h₂ := by
    rw [two_nsmul]; exact Point.add_self_of_Y_ne hy_ne_negY
  have heq : y ^ 2 = (x + 2 * (d : K)) * (x - (d : K)) * (x - 2 * (d : K)) := by
    have h1 := (W.toAffine.equation_iff x y).mp h.1
    simp only [W, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add,
      map_mul, map_ofNat, map_natCast] at h1
    linear_combination h1
  have hx₂_formula :
      x₂ = (x ^ 4 + 8 * (d : K) ^ 2 * x ^ 2 - 32 * (d : K) ^ 3 * x + 32 * (d : K) ^ 4) /
        (4 * y ^ 2) := by
    dsimp [x₂, L_val]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_negY]
    have ha₁ : W.toAffine.a₁ = 0 := by simp [W, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
    have ha₂ : W.toAffine.a₂ = -(d : K) := by simp [W, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
    have ha₃ : W.toAffine.a₃ = 0 := by simp [W, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
    have ha₄ : W.toAffine.a₄ = -4 * (d : K) ^ 2 := by
      simp [W, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]; ring
    have hny : W.toAffine.negY x y = -y := by
      unfold WeierstrassCurve.Affine.negY; rw [ha₁, ha₃]; ring
    change ((3 * x ^ 2 + 2 * W.toAffine.a₂ * x + W.toAffine.a₄ - W.toAffine.a₁ * y) /
        (y - W.toAffine.negY x y)) ^ 2 + W.toAffine.a₁ * _ - W.toAffine.a₂ - x - x = _
    rw [hny, ha₁, ha₂, ha₄]; simp only [zero_mul, add_zero, sub_zero]; rw [show y - -y = 2 * y by ring, div_pow]
    have h4_ne : (4 : K) ≠ 0 := by
      simpa using (Nat.cast_ne_zero (R := K)).mpr (by decide : (4 : ℕ) ≠ 0)
    have h4y2 : (4 : K) * y ^ 2 ≠ 0 := mul_ne_zero h4_ne (pow_ne_zero 2 hy)
    have h2y_sq : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
    rw [h2y_sq, eq_div_iff h4y2]
    have hmul : ((3 * x ^ 2 + 2 * -(d : K) * x + -4 * (d : K) ^ 2) ^ 2 / (4 * y ^ 2)) * (4 * y ^ 2) =
        (3 * x ^ 2 + 2 * -(d : K) * x + -4 * (d : K) ^ 2) ^ 2 :=
      div_mul_cancel₀ _ h4y2
    linear_combination hmul - 4 * (2 * x - (d : K)) * heq
  have hgrow : 1 < v₂.valuation K x → v₂.valuation K x₂ = WithZero.exp (2 : ℤ) * v₂.valuation K x := by
    intro hgt1
    have hx_ne0 : v₂.valuation K x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hgt1)
    set nx : ℤ := WithZero.log (v₂.valuation K x)
    have hvx : v₂.valuation K x = WithZero.exp nx := (WithZero.exp_log hx_ne0).symm
    have hlx : 0 < nx := by
      rw [hvx, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hgt1; exact hgt1
    have hnum_val :
        v₂.valuation K (x ^ 4 + 8 * (d : K) ^ 2 * x ^ 2 - 32 * (d : K) ^ 3 * x + 32 * (d : K) ^ 4) =
          WithZero.exp (4 * nx) := by
      have ht1 : v₂.valuation K (8 * (d : K) ^ 2 * x ^ 2) < v₂.valuation K (x ^ 4) := by
        rw [Valuation.map_mul, Valuation.map_mul, hv8_K, Valuation.map_pow, hvd_K, one_pow,
          mul_one, Valuation.map_pow, Valuation.map_pow, hvx, ← WithZero.exp_nsmul,
          ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, nsmul_eq_mul]
        exact WithZero.exp_lt_exp.mpr (by omega)
      have ht2 : v₂.valuation K (-(32 * (d : K) ^ 3 * x)) < v₂.valuation K (x ^ 4) := by
        rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, hv32_K, Valuation.map_pow,
          hvd_K, one_pow, mul_one, Valuation.map_pow, hvx, ← WithZero.exp_nsmul,
          ← WithZero.exp_add, nsmul_eq_mul]
        exact WithZero.exp_lt_exp.mpr (by omega)
      have ht3 : v₂.valuation K (32 * (d : K) ^ 4) < v₂.valuation K (x ^ 4) := by
        rw [Valuation.map_mul, hv32_K, Valuation.map_pow, hvd_K, one_pow, mul_one,
          Valuation.map_pow, hvx, ← WithZero.exp_nsmul, nsmul_eq_mul]
        exact WithZero.exp_lt_exp.mpr (by omega)
      have hrest :
          v₂.valuation K (8 * (d : K) ^ 2 * x ^ 2 - 32 * (d : K) ^ 3 * x + 32 * (d : K) ^ 4) <
            v₂.valuation K (x ^ 4) := by
        rw [sub_eq_add_neg]
        exact (Valuation.map_add _ _ _).trans_lt
          (max_lt ((Valuation.map_add _ _ _).trans_lt (max_lt ht1 ht2)) ht3)
      have hrew :
          x ^ 4 + 8 * (d : K) ^ 2 * x ^ 2 - 32 * (d : K) ^ 3 * x + 32 * (d : K) ^ 4 =
            x ^ 4 + (8 * (d : K) ^ 2 * x ^ 2 - 32 * (d : K) ^ 3 * x + 32 * (d : K) ^ 4) := by ring
      rw [hrew, val_add_eq_left_of_lt _ hrest, Valuation.map_pow, hvx, ← WithZero.exp_nsmul,
        nsmul_eq_mul]
      congr 1
    have hvy2 : v₂.valuation K (y ^ 2) = WithZero.exp (3 * nx) := by
      have hf1 : v₂.valuation K (x + 2 * (d : K)) = v₂.valuation K x :=
        val_add_eq_left_of_lt _ (by
          rw [Valuation.map_mul, hv2_K, hvd_K, mul_one, hvx]
          exact WithZero.exp_lt_exp.mpr (by omega))
      have hf2 : v₂.valuation K (x - (d : K)) = v₂.valuation K x :=
        val_sub_eq_left_of_lt _ (by
          rw [hvd_K, hvx, ← WithZero.exp_zero]
          exact WithZero.exp_lt_exp.mpr (by omega))
      have hf3 : v₂.valuation K (x - 2 * (d : K)) = v₂.valuation K x :=
        val_sub_eq_left_of_lt _ (by
          rw [Valuation.map_mul, hv2_K, hvd_K, mul_one, hvx]
          exact WithZero.exp_lt_exp.mpr (by omega))
      rw [heq, Valuation.map_mul, Valuation.map_mul, hf1, hf2, hf3, hvx,
        ← WithZero.exp_add, ← WithZero.exp_add]
      congr 1; omega
    rw [hx₂_formula, map_div₀, hnum_val, Valuation.map_mul, hv4_K, hvy2, hvx,
      ← WithZero.exp_add, ← WithZero.exp_sub, ← WithZero.exp_add]
    congr 1; omega
  have hx₂_gt1 : 1 < v₂.valuation K x₂ := by
    by_cases hgt1 : 1 < v₂.valuation K x
    · rw [hgrow hgt1]
      calc (1 : ℤᵐ⁰) < WithZero.exp (2 : ℤ) * 1 := by
            rw [mul_one, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
        _ ≤ WithZero.exp (2 : ℤ) * v₂.valuation K x := mul_le_mul' le_rfl hgt1.le
    · have hx_le1 : v₂.valuation K x ≤ 1 := not_lt.mp hgt1
      rcases lt_or_eq_of_le hx_le1 with hx_lt1 | hx_eq1
      · -- `v₂.valuation K x = exp (-1)`:
        have hx_inv2 : v₂.valuation K x = WithZero.exp (-1 : ℤ) :=
          val_eq_exp_neg_one_of_gt_neg_two_lt_one hx_gt2 hx_lt1
        have hu_val_K : v₂.valuation K (x / 2) = 1 := by
          rw [map_div₀, hx_inv2, hv2_K, div_self WithZero.exp_ne_zero]
        have hu_val : (Valued.v : Valuation K₂ ℤᵐ⁰) (algebraMap K K₂ (x / 2)) = 1 := by
          change Valued.v (((x / 2 : K) : K₂)) = 1
          rw [v₂.valuedAdicCompletion_eq_valuation' (x / 2), hu_val_K]
        let u : R₂ := ⟨algebraMap K K₂ (x / 2), hu_val.le⟩
        have hx_u_K : x = 2 * (x / 2) := (mul_div_cancel₀ x two_ne_zero).symm
        have hnum_16 :
            v₂.valuation K (x ^ 4 + 8 * (d : K) ^ 2 * x ^ 2 - 32 * (d : K) ^ 3 * x + 32 * (d : K) ^ 4) =
              WithZero.exp (-4 : ℤ) := by
          have hfac :
              x ^ 4 + 8 * (d : K) ^ 2 * x ^ 2 - 32 * (d : K) ^ 3 * x + 32 * (d : K) ^ 4 =
                16 * ((x / 2) ^ 4 +
                  2 * ((d : K) ^ 2 * (x / 2) ^ 2 - 2 * (d : K) ^ 3 * (x / 2) + (d : K) ^ 4)) := by
            conv_lhs => rw [hx_u_K]
            ring
          rw [hfac, Valuation.map_mul, hv16_K]
          have hinner_le1 :
              v₂.valuation K ((d : K) ^ 2 * (x / 2) ^ 2 - 2 * (d : K) ^ 3 * (x / 2) + (d : K) ^ 4) ≤ 1 := by
            have hd_le1 : v₂.valuation K (d : K) ≤ 1 := hvd_K.le
            have hu_le1 : v₂.valuation K (x / 2) ≤ 1 := hu_val_K.le
            have h2_le1 : v₂.valuation K (2 : K) ≤ 1 := by
              rw [hv2_K, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega)
            have ht1 : v₂.valuation K ((d : K) ^ 2 * (x / 2) ^ 2) ≤ 1 := by
              rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hvd_K, hu_val_K]; simp
            have ht2 : v₂.valuation K (2 * (d : K) ^ 3 * (x / 2)) ≤ 1 := by
              rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hvd_K, hu_val_K]; simpa using h2_le1
            have ht3 : v₂.valuation K ((d : K) ^ 4) ≤ 1 := by
              rw [Valuation.map_pow, hvd_K]; simp
            exact (Valuation.map_add _ _ _).trans
              (max_le ((Valuation.map_sub _ _ _).trans (max_le ht1 ht2)) ht3)
          have hlt_u4 :
              v₂.valuation K (2 * ((d : K) ^ 2 * (x / 2) ^ 2 - 2 * (d : K) ^ 3 * (x / 2) + (d : K) ^ 4)) <
                v₂.valuation K ((x / 2) ^ 4) := by
            rw [Valuation.map_mul, hv2_K, Valuation.map_pow, hu_val_K, one_pow]
            calc WithZero.exp (-1 : ℤ) * v₂.valuation K _
                ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul' le_rfl hinner_le1
              _ = WithZero.exp (-1 : ℤ) := mul_one _
              _ < 1 := by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
          rw [val_add_eq_left_of_lt _ hlt_u4, Valuation.map_pow, hu_val_K, one_pow, mul_one]
        -- In `R₂`, `u = 1 + 2 * t`, so `4 ∣ (u^2 - d^2)` and `v₂(4 * y^2) ≤ exp (-6) < exp (-4)`!
        let rhs_ud : R₂ := (u ^ 2 - (d : R₂) ^ 2) * (2 * u - (d : R₂))
        have hy2_ud : (algebraMap K K₂ (y / 2)) ^ 2 = (rhs_ud : K₂) := by
          have hy2_K : (y / 2) ^ 2 = ((x / 2) ^ 2 - (d : K) ^ 2) * (2 * (x / 2) - (d : K)) := by
            rw [div_pow, heq]
            conv_rhs => rw [← hx_u_K]
            rw [div_eq_iff (pow_ne_zero 2 (two_ne_zero (α := K)))]; ring
          have hmap_y := congrArg (algebraMap K K₂) hy2_K
          simp only [map_pow, map_mul, map_sub, map_ofNat, map_natCast] at hmap_y
          dsimp [rhs_ud]
          push_cast
          exact hmap_y
        have hy_div2_le1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (algebraMap K K₂ (y / 2)) ≤ 1 := by
          have hle : (Valued.v : Valuation K₂ ℤᵐ⁰) ((algebraMap K K₂ (y / 2)) ^ 2) ≤ 1 := by
            rw [hy2_ud]; exact rhs_ud.2
          rw [Valuation.map_pow] at hle
          by_contra hgt
          exact not_lt_of_ge hle (one_lt_pow' (not_le.mp hgt) two_ne_zero)
        let y₁ : R₂ := ⟨algebraMap K K₂ (y / 2), hy_div2_le1⟩
        have hy₁_eq : y₁ ^ 2 = (u ^ 2 - (d : R₂) ^ 2) * (2 * u - (d : R₂)) :=
          Subtype.ext hy2_ud
        have hd_mod4 : (d : R₂) = 1 + 4 * ((d / 4 : ℕ) : R₂) := by
          have hnat : (d : R₂) = ((1 + 4 * (d / 4) : ℕ) : R₂) := congrArg Nat.cast (by omega)
          rw [hnat, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
        obtain ⟨tu, htu⟩ := inertTwo_unit_eq_one_add_two_mul_of_weierstrass_half p hp3 h2
          hu_val hd_mod4 hy₁_eq
        have hden_le6 : v₂.valuation K (4 * y ^ 2) ≤ WithZero.exp (-6 : ℤ) := by
          rw [← v₂.valuedAdicCompletion_eq_valuation' (4 * y ^ 2)]
          have h4y2_K : 4 * y ^ 2 = 16 * ((x / 2) ^ 2 - (d : K) ^ 2) * (2 * (x / 2) - (d : K)) := by
            set xh : K := x / 2
            have hxh : x = 2 * xh := hx_u_K
            rw [heq, hxh]; ring
          have hd2_R : (d : R₂) = 1 + 2 * ((d / 2 : ℕ) : R₂) := by
            have hnat : (d : R₂) = ((1 + 2 * (d / 2) : ℕ) : R₂) := congrArg Nat.cast (by omega)
            rw [hnat, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
          have hu_K2 : (u : K₂) = 1 + 2 * (tu : K₂) := congrArg Subtype.val htu
          have hd_K2 : (d : K₂) = 1 + 2 * ((d / 2 : ℕ) : K₂) := congrArg Subtype.val hd2_R
          have hmap := congrArg (algebraMap K K₂) h4y2_K
          let prod_R : R₂ :=
            (tu + ((d / 2 : ℕ) : R₂) + 1) * (tu - ((d / 2 : ℕ) : R₂)) * (2 * u - (d : R₂))
          have hrew : ((4 * y ^ 2 : K) : K₂) = (2 : K₂) ^ 6 * (prod_R : K₂) := by
            change algebraMap K K₂ (4 * y ^ 2) = _
            rw [hmap]
            simp only [map_mul, map_sub, map_pow, map_ofNat, map_natCast]
            change (16 : K₂) * ((u : K₂) ^ 2 - (d : K₂) ^ 2) * (2 * (u : K₂) - (d : K₂)) = _
            have h2_c : ((2 : R₂) : K₂) = 2 := rfl
            have h1_c : ((1 : R₂) : K₂) = 1 := rfl
            dsimp [prod_R]; push_cast; simp only [h2_c, h1_c]
            rw [hu_K2, hd_K2]; ring
          rw [hrew, Valuation.map_mul, Valuation.map_pow, adic_val_two_eq v₂, hv2_K,
            ← WithZero.exp_nsmul, nsmul_eq_mul]
          have h6m1 : ((6 : ℕ) : ℤ) * (-1 : ℤ) = -6 := by norm_num
          rw [h6m1]
          calc WithZero.exp (-6 : ℤ) * Valued.v (prod_R : K₂)
              ≤ WithZero.exp (-6 : ℤ) * 1 := mul_le_mul' le_rfl prod_R.2
            _ = WithZero.exp (-6 : ℤ) := mul_one _
        have hden_pos : (0 : ℤᵐ⁰) < v₂.valuation K (4 * y ^ 2) :=
          zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero (show (4 : K) ≠ 0 from by simpa using (Nat.cast_ne_zero (R := K)).mpr (by decide : (4 : ℕ) ≠ 0)) (pow_ne_zero 2 hy)))
        rw [hx₂_formula, map_div₀, hnum_16, one_lt_div₀ hden_pos]
        exact lt_of_le_of_lt hden_le6 (WithZero.exp_lt_exp.mpr (by omega))
      · -- `v₂.valuation K x = 1`:
        have hnum_1 :
            v₂.valuation K (x ^ 4 + 8 * (d : K) ^ 2 * x ^ 2 - 32 * (d : K) ^ 3 * x + 32 * (d : K) ^ 4) = 1 := by
          have ht1 : v₂.valuation K (8 * (d : K) ^ 2 * x ^ 2) < 1 := by
            rw [Valuation.map_mul, Valuation.map_mul, hv8_K, Valuation.map_pow, hvd_K,
              Valuation.map_pow, hx_eq1, one_pow, mul_one, mul_one, ← WithZero.exp_zero]
            exact WithZero.exp_lt_exp.mpr (by omega)
          have ht2 : v₂.valuation K (-(32 * (d : K) ^ 3 * x)) < 1 := by
            rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, hv32_K, Valuation.map_pow,
              hvd_K, hx_eq1, one_pow, mul_one, mul_one, ← WithZero.exp_zero]
            exact WithZero.exp_lt_exp.mpr (by omega)
          have ht3 : v₂.valuation K (32 * (d : K) ^ 4) < 1 := by
            rw [Valuation.map_mul, hv32_K, Valuation.map_pow, hvd_K, one_pow, mul_one,
              ← WithZero.exp_zero]
            exact WithZero.exp_lt_exp.mpr (by omega)
          have hx4_1 : v₂.valuation K (x ^ 4) = 1 := by
            rw [Valuation.map_pow, hx_eq1, one_pow]
          have hrest :
              v₂.valuation K (8 * (d : K) ^ 2 * x ^ 2 - 32 * (d : K) ^ 3 * x + 32 * (d : K) ^ 4) <
                v₂.valuation K (x ^ 4) := by
            rw [hx4_1, sub_eq_add_neg]
            exact (Valuation.map_add _ _ _).trans_lt
              (max_lt ((Valuation.map_add _ _ _).trans_lt (max_lt ht1 ht2)) ht3)
          have hrew :
              x ^ 4 + 8 * (d : K) ^ 2 * x ^ 2 - 32 * (d : K) ^ 3 * x + 32 * (d : K) ^ 4 =
                x ^ 4 + (8 * (d : K) ^ 2 * x ^ 2 - 32 * (d : K) ^ 3 * x + 32 * (d : K) ^ 4) := by ring
          rw [hrew, val_add_eq_left_of_lt _ hrest, hx4_1]
        have hy2_le1 : v₂.valuation K (y ^ 2) ≤ 1 := by
          have h2d_le1 : v₂.valuation K (2 * (d : K)) ≤ 1 := by
            rw [Valuation.map_mul, hv2_K, hvd_K, mul_one, ← WithZero.exp_zero]
            exact WithZero.exp_le_exp.mpr (by omega)
          have hf1 : v₂.valuation K (x + 2 * (d : K)) ≤ 1 :=
            (Valuation.map_add _ _ _).trans (max_le hx_le1 h2d_le1)
          have hf2 : v₂.valuation K (x - (d : K)) ≤ 1 :=
            (Valuation.map_sub _ _ _).trans (max_le hx_le1 hvd_K.le)
          have hf3 : v₂.valuation K (x - 2 * (d : K)) ≤ 1 :=
            (Valuation.map_sub _ _ _).trans (max_le hx_le1 h2d_le1)
          rw [heq, Valuation.map_mul, Valuation.map_mul]
          exact mul_le_one' (mul_le_one' hf1 hf2) hf3
        have hden_lt1 : v₂.valuation K (4 * y ^ 2) < 1 := by
          rw [Valuation.map_mul, hv4_K]
          calc WithZero.exp (-2 : ℤ) * v₂.valuation K (y ^ 2)
              ≤ WithZero.exp (-2 : ℤ) * 1 := mul_le_mul' le_rfl hy2_le1
            _ = WithZero.exp (-2 : ℤ) := mul_one _
            _ < 1 := by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
        have hden_pos : (0 : ℤᵐ⁰) < v₂.valuation K (4 * y ^ 2) :=
          zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero (show (4 : K) ≠ 0 from by simpa using (Nat.cast_ne_zero (R := K)).mpr (by decide : (4 : ℕ) ≠ 0)) (pow_ne_zero 2 hy)))
        rw [hx₂_formula, map_div₀, hnum_1, one_lt_div₀ hden_pos]
        exact hden_lt1
  have hy₂_ne : y₂ ≠ 0 := by
    intro hy₂0
    have heq₂ : y₂ ^ 2 = (x₂ + 2 * (d : K)) * (x₂ - (d : K)) * (x₂ - 2 * (d : K)) := by
      have h1 := (W.toAffine.equation_iff x₂ y₂).mp h₂.1
      simp only [W, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add,
        map_mul, map_ofNat, map_natCast] at h1
      linear_combination h1
    rw [hy₂0, zero_pow two_ne_zero] at heq₂
    rcases mul_eq_zero.mp heq₂.symm with h12_0 | h3_0
    · rcases mul_eq_zero.mp h12_0 with h1_0 | h2_0
      · have hx₂_v : x₂ = -2 * (d : K) := by linear_combination h1_0
        rw [hx₂_v, Valuation.map_mul, Valuation.map_neg, hv2_K, hvd_K, mul_one,
          ← WithZero.exp_zero] at hx₂_gt1
        have := WithZero.exp_lt_exp.mp hx₂_gt1; omega
      · have hx₂_v : x₂ = (d : K) := sub_eq_zero.mp h2_0
        rw [hx₂_v, hvd_K] at hx₂_gt1; exact lt_irrefl 1 hx₂_gt1
    · have hx₂_v : x₂ = 2 * (d : K) := sub_eq_zero.mp h3_0
      rw [hx₂_v, Valuation.map_mul, hv2_K, hvd_K, mul_one, ← WithZero.exp_zero] at hx₂_gt1
      have := WithZero.exp_lt_exp.mp hx₂_gt1; omega
  exact ⟨x₂, y₂, h₂, h2P, hy₂_ne, hx₂_gt1, hgrow⟩

/-- Any point `P = Point.some x y h` on `(x024Twist d).baseChange K_p` (`d % 4 = 1`, `2` inert in
`K_p`) with `1 < v₂.valuation K_p x` has infinite additive order (`¬ IsOfFinAddOrder P`). -/
private theorem not_isOfFinAddOrder_of_one_lt_val_inertTwo
    (p d : ℕ) [hp : Fact p.Prime] [NeZero p] [NeZero d] (hp3 : p % 3 = 1) (hd4 : d % 4 = 1)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    {x₁ y₁ : CyclicCubicField p}
    (h₁ : ((x024Twist d).baseChange (CyclicCubicField p)).toAffine.Nonsingular x₁ y₁)
    (hx₁_gt1 : 1 <
      (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).valuation (CyclicCubicField p) x₁) :
    ¬ IsOfFinAddOrder (Point.some x₁ y₁ h₁) := by
  let K := CyclicCubicField p
  let v₂ := inertHeightOneSpectrum K 2 h2
  let W := (x024Twist d).baseChange K
  have hv2_K : v₂.valuation K (2 : K) = WithZero.exp (-1 : ℤ) :=
    valuation_inertHeightOneSpectrum_self 2 h2
  have hvd_K : v₂.valuation K (d : K) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 K) K), valuation_of_algebraMap]
    refine intValuation_eq_one_iff.mpr ?_
    rw [inertHeightOneSpectrum_asIdeal]
    intro hmem
    have hrepr := (mem_span_nat_ringOfIntegers_iff_repr_dvd p hp3 2 (d : 𝓞 K)).mp hmem 0
    rw [gaussPeriodIntegralBasis_repr_natCast p hp3 d 0] at hrepr
    have : 2 ∣ d := Int.natCast_dvd_natCast.mp (dvd_neg.mp hrepr)
    omega
  intro hfin
  have hy₁_ne : y₁ ≠ 0 := by
    intro hy0
    have heq : y₁ ^ 2 = (x₁ + 2 * (d : K)) * (x₁ - (d : K)) * (x₁ - 2 * (d : K)) := by
      have h' := (W.toAffine.equation_iff x₁ y₁).mp h₁.1
      simp only [W, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add,
        map_mul, map_ofNat, map_natCast] at h'
      linear_combination h'
    rw [hy0, zero_pow two_ne_zero] at heq
    rcases mul_eq_zero.mp heq.symm with h12_0 | h3_0
    · rcases mul_eq_zero.mp h12_0 with h1_0 | h2_0
      · have hx_v : x₁ = -2 * (d : K) := by linear_combination h1_0
        rw [hx_v, Valuation.map_mul, Valuation.map_neg, hv2_K, hvd_K, mul_one,
          ← WithZero.exp_zero] at hx₁_gt1
        have := WithZero.exp_lt_exp.mp hx₁_gt1; omega
      · have hx_v : x₁ = (d : K) := sub_eq_zero.mp h2_0
        rw [hx_v, hvd_K] at hx₁_gt1; exact lt_irrefl 1 hx₁_gt1
    · have hx_v : x₁ = 2 * (d : K) := sub_eq_zero.mp h3_0
      rw [hx_v, Valuation.map_mul, hv2_K, hvd_K, mul_one, ← WithZero.exp_zero] at hx₁_gt1
      have := WithZero.exp_lt_exp.mp hx₁_gt1; omega
  have hind : ∀ k : ℕ, ∃ (xk yk : K) (hk : W.toAffine.Nonsingular xk yk),
      (2 ^ k) • Point.some x₁ y₁ h₁ = Point.some xk yk hk ∧
      yk ≠ 0 ∧
      v₂.valuation K xk = WithZero.exp (2 * (k : ℤ)) * v₂.valuation K x₁ := by
    intro k
    induction k with
    | zero =>
      exact ⟨x₁, y₁, h₁, by simp, hy₁_ne, by rw [Nat.cast_zero, mul_zero, WithZero.exp_zero, one_mul]⟩
    | succ k ih =>
      obtain ⟨xk, yk, hk, hpow_k, hyk_ne, hval_k⟩ := ih
      have hxk_gt1 : 1 < v₂.valuation K xk := by
        rw [hval_k]
        calc (1 : ℤᵐ⁰) < 1 * v₂.valuation K x₁ := by rw [one_mul]; exact hx₁_gt1
          _ ≤ WithZero.exp (2 * (k : ℤ)) * v₂.valuation K x₁ :=
            mul_le_mul' (by rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by positivity)) le_rfl
      have hxk_gt2 : WithZero.exp (-2 : ℤ) < v₂.valuation K xk :=
        lt_trans (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)) hxk_gt1
      obtain ⟨xk1, yk1, hk1, h2Pk, hyk1_ne, _, hgrow⟩ :=
        x024Twist_duplication_inertTwo_growth p d hp3 hd4 h2 hk hyk_ne hxk_gt2
      refine ⟨xk1, yk1, hk1, ?_, hyk1_ne, ?_⟩
      · rw [pow_succ', mul_nsmul', hpow_k, h2Pk]
      · rw [hgrow hxk_gt1, hval_k, ← mul_assoc, ← WithZero.exp_add]
        congr 2; push_cast; ring
  obtain ⟨m, hm_pos, hm_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  let f_idx : Fin (m + 1) → Fin m := fun j ↦ ⟨(2 ^ j.1) % m, Nat.mod_lt _ hm_pos⟩
  have hnot_inj : ¬ Function.Injective f_idx := by
    intro hinj
    have hle := Fintype.card_le_of_injective f_idx hinj
    simp at hle
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, hij_mod, hij_ne⟩ := hnot_inj
  have hmod_eq : (2 ^ i.1) % m = (2 ^ j.1) % m := congrArg Fin.val hij_mod
  have hnsmul_mod : ∀ n : ℕ, (n % m) • Point.some x₁ y₁ h₁ = n • Point.some x₁ y₁ h₁ := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n m]
    rw [add_nsmul, mul_comm, mul_nsmul', hm_zero, nsmul_zero, zero_add]
  have hpt_eq : (2 ^ i.1) • Point.some x₁ y₁ h₁ = (2 ^ j.1) • Point.some x₁ y₁ h₁ := by
    rw [← hnsmul_mod (2 ^ i.1), ← hnsmul_mod (2 ^ j.1), hmod_eq]
  obtain ⟨xi, yi, hi, hpi, _, hvi⟩ := hind i.1
  obtain ⟨xj, yj, hj, hpj, _, hvj⟩ := hind j.1
  rw [hpi, hpj] at hpt_eq
  have hxi_xj : xi = xj := by injection hpt_eq
  have hv_eq : WithZero.exp (2 * (i.1 : ℤ)) * v₂.valuation K x₁ =
      WithZero.exp (2 * (j.1 : ℤ)) * v₂.valuation K x₁ := by
    rw [← hvi, ← hvj, hxi_xj]
  have hx₁_ne0 : v₂.valuation K x₁ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx₁_gt1)
  have hexp_eq : WithZero.exp (2 * (i.1 : ℤ)) = WithZero.exp (2 * (j.1 : ℤ)) :=
    mul_right_cancel₀ hx₁_ne0 hv_eq
  have hij_z : 2 * (i.1 : ℤ) = 2 * (j.1 : ℤ) := WithZero.exp_injective hexp_eq
  exact hij_ne (Fin.ext (by omega))

/-- **Exact Torsion Finiteness and Cardinality `#E_{p, q}(K_p)_tors = 4`** when `2` is inert in
`CyclicCubicField p` (`p % 3 = 1`) and `q % 24 = 5`. -/
theorem numberFieldTorsionCard_x024Twist_cyclicCubic
    (p q : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) (hq24 : q % 24 = 5)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let E_pq := (x024Twist q).baseChange (CyclicCubicField p)
    Finite {Q : E_pq.toAffine.Point // IsOfFinAddOrder Q} ∧
    numberFieldTorsionCard E_pq = 4 := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  letI : NeZero q := ⟨by omega⟩
  let K := CyclicCubicField p
  let v₂ := inertHeightOneSpectrum K 2 h2
  let K₂ := v₂.adicCompletion K
  let E_pq := (x024Twist q).baseChange K
  have hq_ne0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hns_root : ∀ e : K,
      (e = -2 * (q : K) ∨ e = (q : K) ∨ e = 2 * (q : K)) →
      E_pq.toAffine.Nonsingular e 0 := by
    intro e he
    refine (E_pq.toAffine.equation_iff_nonsingular).mp ?_
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [E_pq, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add,
      map_mul, map_ofNat, map_natCast]
    rcases he with rfl | rfl | rfl <;> ring
  let T₁ : E_pq.toAffine.Point := Point.some (-2 * (q : K)) 0 (hns_root _ (Or.inl rfl))
  let T₂ : E_pq.toAffine.Point := Point.some (q : K) 0 (hns_root _ (Or.inr (Or.inl rfl)))
  let T₃ : E_pq.toAffine.Point := Point.some (2 * (q : K)) 0 (hns_root _ (Or.inr (Or.inr rfl)))
  have h2_zero : ∀ e : K, ∀ hns : E_pq.toAffine.Nonsingular e 0,
      IsOfFinAddOrder (Point.some e 0 hns) := by
    intro e hns
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, ?_⟩
    rw [two_nsmul]
    refine Point.add_self_of_Y_eq ?_
    unfold WeierstrassCurve.Affine.negY
    simp [E_pq, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map]
  have hzero_fin : IsOfFinAddOrder (0 : E_pq.toAffine.Point) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, nsmul_zero 1⟩
  let coord : E_pq.toAffine.Point → Option K
    | 0 => none
    | Point.some x _ _ => some x
  let f : Fin 4 → {Q : E_pq.toAffine.Point // IsOfFinAddOrder Q}
    | ⟨0, _⟩ => ⟨0, hzero_fin⟩
    | ⟨1, _⟩ => ⟨T₁, h2_zero _ _⟩
    | ⟨2, _⟩ => ⟨T₂, h2_zero _ _⟩
    | ⟨3, _⟩ => ⟨T₃, h2_zero _ _⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hval := congrArg (fun u ↦ coord u.1) hij
      fin_cases i <;> fin_cases j <;> dsimp [f, coord, T₁, T₂, T₃] at hval
      all_goals try rfl
      all_goals try (cases hval)
      all_goals (exfalso; injection hval with hx)
      · exact hq_ne0 (by linear_combination -(1 / 3 : K) * hx)
      · exact hq_ne0 (by linear_combination -(1 / 4 : K) * hx)
      · exact hq_ne0 (by linear_combination (1 / 3 : K) * hx)
      · exact hq_ne0 (by linear_combination -hx)
      · exact hq_ne0 (by linear_combination (1 / 4 : K) * hx)
      · exact hq_ne0 (by linear_combination hx)
    · rintro ⟨Q, hQ⟩
      rcases Q with _ | ⟨x, y, h⟩
      · exact ⟨0, rfl⟩
      · have hy0 : y = 0 := by
          by_contra hy_ne
          have hns_c : (E_pq.baseChange K₂).toAffine.Nonsingular
              (algebraMap K K₂ x) (algebraMap K K₂ y) := by
            exact (E_pq.baseChange K₂).toAffine.equation_iff_nonsingular.mp (by
              have heq := (E_pq.toAffine.equation_iff x y).mp h.1
              rw [WeierstrassCurve.Affine.equation_iff]
              have hmap := congrArg (algebraMap K K₂) heq
              simpa [baseChange_eq_map] using hmap)
          have hgt2_c := x024Twist_inertTwo_val_gt_exp_neg_two p q hp3 (by omega) h2 hns_c
          change WithZero.exp (-2 : ℤ) < Valued.v (((x : K) : K₂)) at hgt2_c
          rw [v₂.valuedAdicCompletion_eq_valuation' x] at hgt2_c
          obtain ⟨x₂, y₂, h₂, h2P, _, hx₂_gt1, _⟩ :=
            x024Twist_duplication_inertTwo_growth p q hp3 (by omega) h2 h hy_ne hgt2_c
          have hfin2 : IsOfFinAddOrder (Point.some x₂ y₂ h₂) := by
            rw [← h2P]; exact hQ.nsmul
          exact not_isOfFinAddOrder_of_one_lt_val_inertTwo p q hp3 (by omega) h2 h₂ hx₂_gt1 hfin2
        subst hy0
        have heq := (E_pq.toAffine.equation_iff x 0).mp h.1
        have hcub : (x + 2 * (q : K)) * (x - (q : K)) * (x - 2 * (q : K)) = 0 := by
          simp only [E_pq, x024Twist, cubicTwoTorsionCurve, baseChange_eq_map,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
            WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add,
            map_mul, map_ofNat, map_natCast] at heq
          linear_combination -heq
        rcases mul_eq_zero.mp hcub with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2_eq
          · have hx_v : x = -2 * (q : K) := by linear_combination h1
            subst hx_v; exact ⟨1, rfl⟩
          · have hx_v : x = (q : K) := sub_eq_zero.mp h2_eq
            subst hx_v; exact ⟨2, rfl⟩
        · have hx_v : x = 2 * (q : K) := sub_eq_zero.mp h3
          subst hx_v; exact ⟨3, rfl⟩
  let e_fin := Equiv.ofBijective f hf_bij
  dsimp only
  refine ⟨Finite.of_equiv (Fin 4) e_fin, ?_⟩
  rw [numberFieldTorsionCard_eq_natCard]
  exact (Nat.card_congr e_fin.symm).trans (by simp)

private theorem x024Curve_torsion_coords_cyclicCubic
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (h3 : IsInertPrimeInNumberField (CyclicCubicField p) 3) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let E_p := x024Curve.baseChange (CyclicCubicField p)
    ∀ {x y : CyclicCubicField p} (h : E_p.toAffine.Nonsingular x y),
      IsOfFinAddOrder (Point.some x y h) →
      (x = -2 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 0) ∨
      (x = 0 ∧ (y = 2 ∨ y = -2)) ∨ (x = 4 ∧ (y = 6 ∨ y = -6)) := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  let v₂ := inertHeightOneSpectrum K 2 h2
  let v₃ := inertHeightOneSpectrum K 3 h3
  have hw := isTotallyReal_cyclicCubicField p hp3
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  let emb_R : K →+* ℝ := w₀.embedding_of_isReal (hw.isReal w₀)
  let E_p := x024Curve.baseChange K
  have hemb0 : emb_R 0 = 0 := map_zero emb_R
  have hemb2 : emb_R 2 = 2 := map_ofNat emb_R 2
  have hemb4 : emb_R 4 = 4 := map_ofNat emb_R 4
  have hEqW : (x024Twist 1).baseChange K = E_p := by
    dsimp [E_p]; rw [x024Twist_one_eq_x024Curve]
  have hnot_inf_of_gt2 :
      ∀ {x y : K} (h : E_p.toAffine.Nonsingular x y),
        y ≠ 0 → WithZero.exp (-2 : ℤ) < v₂.valuation K x →
        ¬ IsOfFinAddOrder (Point.some x y h) := by
    intro x y h hy hgt2 hfin
    have h' : ((x024Twist 1).baseChange K).toAffine.Nonsingular x y := hEqW.symm ▸ h
    obtain ⟨x₂, y₂, h₂, h2P, _, hx₂_gt1, _⟩ :=
      x024Twist_duplication_inertTwo_growth p 1 hp3 (by decide) h2 h' hy hgt2
    have hfin' : IsOfFinAddOrder (Point.some x y h') := by
      have htrans : ∀ (W₁ W₂ : WeierstrassCurve K) (hW : W₁ = W₂)
          (h₁ : W₂.toAffine.Nonsingular x y),
          IsOfFinAddOrder (Point.some x y h₁) →
          IsOfFinAddOrder (Point.some (W' := W₁.toAffine) x y (hW.symm ▸ h₁)) := by
        rintro W₁ _ rfl h₁ hord; exact hord
      exact htrans _ _ hEqW h hfin
    have hfin2 : IsOfFinAddOrder (Point.some x₂ y₂ h₂) := by
      rw [← h2P]; exact hfin'.nsmul
    exact not_isOfFinAddOrder_of_one_lt_val_inertTwo p 1 hp3 (by decide) h2 h₂ hx₂_gt1 hfin2
  dsimp only
  intro x y h hQ
  by_cases hy0 : y = 0
  · subst hy0
    have heq := (E_p.toAffine.equation_iff x 0).mp h.1
    have hcub : (x + 2) * (x - 1) * (x - 2) = 0 := by
      simp only [E_p, x024Curve, cubicTwoTorsionCurve, baseChange_eq_map,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add,
        map_mul, map_ofNat, map_one] at heq
      linear_combination -heq
    rcases mul_eq_zero.mp hcub with h12 | h3_0
    · rcases mul_eq_zero.mp h12 with h1_0 | h2_0
      · exact Or.inl ⟨by linear_combination h1_0, rfl⟩
      · exact Or.inr (Or.inl ⟨sub_eq_zero.mp h2_0, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨sub_eq_zero.mp h3_0, rfl⟩))
  · have hx_le2 : v₂.valuation K x ≤ WithZero.exp (-2 : ℤ) := by
      by_contra hgt2
      exact hnot_inf_of_gt2 h hy0 (not_le.mp hgt2) hQ
    have heq : y ^ 2 = (x + 2) * (x - 1) * (x - 2) := by
      have h1 := (E_p.toAffine.equation_iff x y).mp h.1
      simp only [E_p, x024Curve, cubicTwoTorsionCurve, baseChange_eq_map,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add,
        map_mul, map_ofNat, map_one] at h1
      linear_combination h1
    have hy_ne : y ≠ E_p.toAffine.negY x y := by
      unfold WeierstrassCurve.Affine.negY
      simp only [E_p, x024Curve, cubicTwoTorsionCurve, baseChange_eq_map,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, map_zero, zero_mul, sub_zero]
      intro h0; exact hy0 (by linear_combination (1 / 2 : K) * h0)
    set L_val := E_p.toAffine.slope x x y y
    let x₂ : K := E_p.toAffine.addX x x L_val
    let y₂ : K := E_p.toAffine.addY x x y L_val
    have h₂ : E_p.toAffine.Nonsingular x₂ y₂ :=
      E_p.toAffine.nonsingular_add h h (fun hxy ↦ hy_ne hxy.2)
    have h2P : (2 : ℕ) • Point.some x y h = Point.some x₂ y₂ h₂ := by
      rw [two_nsmul]; exact Point.add_self_of_Y_ne hy_ne
    have hfin2 : IsOfFinAddOrder (Point.some x₂ y₂ h₂) := by
      rw [← h2P]; exact hQ.nsmul
    have hx₂_formula : x₂ = (x ^ 4 + 8 * x ^ 2 - 32 * x + 32) / (4 * y ^ 2) := by
      dsimp [x₂, L_val]
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
      have ha₁ : E_p.toAffine.a₁ = 0 := by simp [E_p, x024Curve, cubicTwoTorsionCurve, baseChange_eq_map]
      have ha₂ : E_p.toAffine.a₂ = -1 := by simp [E_p, x024Curve, cubicTwoTorsionCurve, baseChange_eq_map]
      have ha₃ : E_p.toAffine.a₃ = 0 := by simp [E_p, x024Curve, cubicTwoTorsionCurve, baseChange_eq_map]
      have ha₄ : E_p.toAffine.a₄ = -4 := by
        simp [E_p, x024Curve, cubicTwoTorsionCurve, baseChange_eq_map]; ring
      have hny : E_p.toAffine.negY x y = -y := by
        unfold WeierstrassCurve.Affine.negY; rw [ha₁, ha₃]; ring
      change ((3 * x ^ 2 + 2 * E_p.toAffine.a₂ * x + E_p.toAffine.a₄ - E_p.toAffine.a₁ * y) /
          (y - E_p.toAffine.negY x y)) ^ 2 + E_p.toAffine.a₁ * _ - E_p.toAffine.a₂ - x - x = _
      rw [hny, ha₁, ha₂, ha₄]; simp only [zero_mul, add_zero, sub_zero]; rw [show y - -y = 2 * y by ring, div_pow]
      have h4_ne_K : (4 : K) ≠ 0 := fun h0 ↦ by
        have := congrArg emb_R h0; rw [hemb4, hemb0] at this; norm_num at this
      have h4y2 : (4 : K) * y ^ 2 ≠ 0 := mul_ne_zero h4_ne_K (pow_ne_zero 2 hy0)
      have h2y_sq : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
      rw [h2y_sq, eq_div_iff h4y2]
      have hmul : ((3 * x ^ 2 + 2 * (-1 : K) * x + (-4 : K)) ^ 2 / (4 * y ^ 2)) * (4 * y ^ 2) =
          (3 * x ^ 2 + 2 * (-1 : K) * x + (-4 : K)) ^ 2 :=
        div_mul_cancel₀ _ h4y2
      linear_combination hmul - 4 * (2 * x - 1) * heq
    have hv2_K : v₂.valuation K (2 : K) = WithZero.exp (-1 : ℤ) :=
      valuation_inertHeightOneSpectrum_self 2 h2
    have hv4_K : v₂.valuation K (4 : K) = WithZero.exp (-2 : ℤ) := by
      have : (4 : K) = (2 : K) ^ 2 := by ring
      rw [this, Valuation.map_pow, hv2_K, ← WithZero.exp_nsmul]; norm_num
    have hv32_K : v₂.valuation K (32 : K) = WithZero.exp (-5 : ℤ) := by
      have : (32 : K) = (2 : K) ^ 5 := by ring
      rw [this, Valuation.map_pow, hv2_K, ← WithZero.exp_nsmul]; norm_num
    have hx₂_gt2 : WithZero.exp (-2 : ℤ) < v₂.valuation K x₂ := by
      have hnum_5 : v₂.valuation K (x ^ 4 + 8 * x ^ 2 - 32 * x + 32) = WithZero.exp (-5 : ℤ) := by
        have ht1 : v₂.valuation K (x ^ 4) < WithZero.exp (-5 : ℤ) := by
          rw [Valuation.map_pow]
          calc v₂.valuation K x ^ 4 ≤ WithZero.exp (-2 : ℤ) ^ 4 := pow_le_pow_left' hx_le2 4
            _ = WithZero.exp (-8 : ℤ) := by rw [← WithZero.exp_nsmul]; norm_num
            _ < WithZero.exp (-5 : ℤ) := WithZero.exp_lt_exp.mpr (by omega)
        have ht2 : v₂.valuation K (8 * x ^ 2) < WithZero.exp (-5 : ℤ) := by
          have hv8 : v₂.valuation K (8 : K) = WithZero.exp (-3 : ℤ) := by
            have : (8 : K) = (2 : K) ^ 3 := by ring
            rw [this, Valuation.map_pow, hv2_K, ← WithZero.exp_nsmul]; norm_num
          rw [Valuation.map_mul, hv8, Valuation.map_pow]
          calc WithZero.exp (-3 : ℤ) * v₂.valuation K x ^ 2
              ≤ WithZero.exp (-3 : ℤ) * WithZero.exp (-2 : ℤ) ^ 2 :=
                mul_le_mul' le_rfl (pow_le_pow_left' hx_le2 2)
            _ = WithZero.exp (-7 : ℤ) := by
                rw [← WithZero.exp_nsmul, ← WithZero.exp_add]; norm_num
            _ < WithZero.exp (-5 : ℤ) := WithZero.exp_lt_exp.mpr (by omega)
        have ht3 : v₂.valuation K (-(32 * x)) < WithZero.exp (-5 : ℤ) := by
          rw [Valuation.map_neg, Valuation.map_mul, hv32_K]
          calc WithZero.exp (-5 : ℤ) * v₂.valuation K x
              ≤ WithZero.exp (-5 : ℤ) * WithZero.exp (-2 : ℤ) := mul_le_mul' le_rfl hx_le2
            _ = WithZero.exp (-7 : ℤ) := by rw [← WithZero.exp_add]; norm_num
            _ < WithZero.exp (-5 : ℤ) := WithZero.exp_lt_exp.mpr (by omega)
        have hrest : v₂.valuation K (x ^ 4 + 8 * x ^ 2 - 32 * x) < v₂.valuation K (32 : K) := by
          rw [hv32_K, sub_eq_add_neg]
          exact (Valuation.map_add _ _ _).trans_lt
            (max_lt ((Valuation.map_add _ _ _).trans_lt (max_lt ht1 ht2)) ht3)
        have hrew : x ^ 4 + 8 * x ^ 2 - 32 * x + 32 = (32 : K) + (x ^ 4 + 8 * x ^ 2 - 32 * x) := by
          ring
        rw [hrew, val_add_eq_left_of_lt _ hrest, hv32_K]
      have hvy2 : v₂.valuation K (y ^ 2) = WithZero.exp (-2 : ℤ) := by
        have hrew_y : y ^ 2 = (4 : K) + (x ^ 3 - x ^ 2 - 4 * x) := by rw [heq]; ring
        have hx3_lt : v₂.valuation K (x ^ 3) < WithZero.exp (-2 : ℤ) := by
          rw [Valuation.map_pow]
          calc v₂.valuation K x ^ 3 ≤ WithZero.exp (-2 : ℤ) ^ 3 := pow_le_pow_left' hx_le2 3
            _ = WithZero.exp (-6 : ℤ) := by rw [← WithZero.exp_nsmul]; norm_num
            _ < WithZero.exp (-2 : ℤ) := WithZero.exp_lt_exp.mpr (by omega)
        have hx2_lt : v₂.valuation K (-(x ^ 2)) < WithZero.exp (-2 : ℤ) := by
          rw [Valuation.map_neg, Valuation.map_pow]
          calc v₂.valuation K x ^ 2 ≤ WithZero.exp (-2 : ℤ) ^ 2 := pow_le_pow_left' hx_le2 2
            _ = WithZero.exp (-4 : ℤ) := by rw [← WithZero.exp_nsmul]; norm_num
            _ < WithZero.exp (-2 : ℤ) := WithZero.exp_lt_exp.mpr (by omega)
        have h4x_lt : v₂.valuation K (-(4 * x)) < WithZero.exp (-2 : ℤ) := by
          rw [Valuation.map_neg, Valuation.map_mul, hv4_K]
          calc WithZero.exp (-2 : ℤ) * v₂.valuation K x
              ≤ WithZero.exp (-2 : ℤ) * WithZero.exp (-2 : ℤ) := mul_le_mul' le_rfl hx_le2
            _ = WithZero.exp (-4 : ℤ) := by rw [← WithZero.exp_add]; norm_num
            _ < WithZero.exp (-2 : ℤ) := WithZero.exp_lt_exp.mpr (by omega)
        have hrest : v₂.valuation K (x ^ 3 - x ^ 2 - 4 * x) < v₂.valuation K (4 : K) := by
          rw [hv4_K, sub_eq_add_neg, sub_eq_add_neg]
          exact (Valuation.map_add _ _ _).trans_lt
            (max_lt ((Valuation.map_add _ _ _).trans_lt (max_lt hx3_lt hx2_lt)) h4x_lt)
        rw [hrew_y, val_add_eq_left_of_lt _ hrest, hv4_K]
      rw [hx₂_formula, map_div₀, hnum_5, Valuation.map_mul, hv4_K, hvy2,
        ← WithZero.exp_add, ← WithZero.exp_sub]
      exact WithZero.exp_lt_exp.mpr (by omega)
    have hy₂_zero : y₂ = 0 := by
      by_contra hy₂_ne
      exact hnot_inf_of_gt2 h₂ hy₂_ne hx₂_gt2 hfin2
    have heq₂ := (E_p.toAffine.equation_iff x₂ y₂).mp h₂.1
    rw [hy₂_zero] at heq₂
    have hcub₂ : (x₂ + 2) * (x₂ - 1) * (x₂ - 2) = 0 := by
      simp only [E_p, x024Curve, cubicTwoTorsionCurve, baseChange_eq_map,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add,
        map_mul, map_ofNat, map_one] at heq₂
      linear_combination -heq₂
    have h4_ne_K : (4 : K) ≠ 0 := fun h0 ↦ by
      have := congrArg emb_R h0; rw [hemb4, hemb0] at this; norm_num at this
    have h4y2_ne : (4 : K) * y ^ 2 ≠ 0 := mul_ne_zero h4_ne_K (pow_ne_zero 2 hy0)
    rcases mul_eq_zero.mp hcub₂ with h12_2 | h3_2
    · rcases mul_eq_zero.mp h12_2 with h1_2 | h2_2
      · exfalso
        have hx₂_m2 : x₂ = -2 := by linear_combination h1_2
        rw [hx₂_formula] at hx₂_m2
        have hpoly : (x ^ 2 + 4 * x - 8) ^ 2 = 0 := by
          have hclear : x ^ 4 + 8 * x ^ 2 - 32 * x + 32 = -2 * (4 * y ^ 2) :=
            (div_eq_iff h4y2_ne).mp hx₂_m2
          rw [heq] at hclear
          linear_combination hclear
        have hquad : ((x + 2) / 2) ^ 2 = (3 : K) := by
          have h0 := sq_eq_zero_iff.mp hpoly
          rw [div_pow, div_eq_iff (pow_ne_zero 2 (two_ne_zero (α := K)))]
          linear_combination h0
        have hv3_eq := congrArg (v₃.valuation K) hquad
        have h3_cast : (3 : K) = ((3 : ℕ) : K) := by simp
        rw [Valuation.map_pow, h3_cast, valuation_inertHeightOneSpectrum_self 3 h3] at hv3_eq
        have hvz_ne0 : v₃.valuation K ((x + 2) / 2) ≠ 0 := by
          intro h0; rw [h0, zero_pow two_ne_zero] at hv3_eq
          exact WithZero.exp_ne_zero hv3_eq.symm
        rw [← WithZero.exp_log hvz_ne0, ← WithZero.exp_nsmul, nsmul_eq_mul] at hv3_eq
        have := WithZero.exp_injective hv3_eq; omega
      · exfalso
        have hx₂_1 : x₂ = 1 := sub_eq_zero.mp h2_2
        rw [hx₂_formula] at hx₂_1
        have hpoly : (x ^ 2 - 2 * x + 4) ^ 2 = 0 := by
          have hclear : x ^ 4 + 8 * x ^ 2 - 32 * x + 32 = 1 * (4 * y ^ 2) :=
            (div_eq_iff h4y2_ne).mp hx₂_1
          rw [heq] at hclear
          linear_combination hclear
        have h0 := congrArg emb_R (sq_eq_zero_iff.mp hpoly)
        rw [map_add, map_sub, map_pow, map_mul, hemb2, hemb4, hemb0] at h0
        nlinarith [sq_nonneg (emb_R x - 1)]
    · have hx₂_2 : x₂ = 2 := sub_eq_zero.mp h3_2
      rw [hx₂_formula] at hx₂_2
      have hpoly : x ^ 2 * (x - 4) ^ 2 = 0 := by
        have hclear : x ^ 4 + 8 * x ^ 2 - 32 * x + 32 = 2 * (4 * y ^ 2) :=
          (div_eq_iff h4y2_ne).mp hx₂_2
        rw [heq] at hclear
        linear_combination hclear
      rcases mul_eq_zero.mp hpoly with hx0 | hx4
      · have hxv : x = 0 := sq_eq_zero_iff.mp hx0
        have hy2 : y ^ 2 = 2 ^ 2 := by rw [heq, hxv]; ring
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hxv, sq_eq_sq_iff_eq_or_eq_neg.mp hy2⟩)))
      · have hxv : x = 4 := sub_eq_zero.mp (sq_eq_zero_iff.mp hx4)
        have hy6 : y ^ 2 = 6 ^ 2 := by rw [heq, hxv]; ring
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxv, sq_eq_sq_iff_eq_or_eq_neg.mp hy6⟩)))

/-- **Exact Torsion Finiteness and Cardinality `#E_p(K_p)_tors = 8`** when `2` and `3` are inert in
`CyclicCubicField p` (`p % 3 = 1`): all torsion points of `x024Curve.baseChange K_p` are the `8`
rational points `{0, (-2, 0), (1, 0), (2, 0), (0, 2), (0, -2), (4, 6), (4, -6)}`. -/
theorem numberFieldTorsionCard_x024Curve_cyclicCubic
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (h3 : IsInertPrimeInNumberField (CyclicCubicField p) 3) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let E_p := x024Curve.baseChange (CyclicCubicField p)
    Finite {Q : E_p.toAffine.Point // IsOfFinAddOrder Q} ∧
    numberFieldTorsionCard E_p = 8 := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  have hw := isTotallyReal_cyclicCubicField p hp3
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  let emb_R : K →+* ℝ := w₀.embedding_of_isReal (hw.isReal w₀)
  let E_p := x024Curve.baseChange K
  have hemb0 : emb_R 0 = 0 := map_zero emb_R
  have hemb1 : emb_R 1 = 1 := map_one emb_R
  have hemb2 : emb_R 2 = 2 := map_ofNat emb_R 2
  have hemb4 : emb_R 4 = 4 := map_ofNat emb_R 4
  have hemb6 : emb_R 6 = 6 := map_ofNat emb_R 6
  have hembm2 : emb_R (-2) = -2 := by rw [map_neg, hemb2]
  have hembm6 : emb_R (-6) = -6 := by rw [map_neg, hemb6]
  have hns_mk : ∀ (x y : K), y ^ 2 = (x + 2) * (x - 1) * (x - 2) → E_p.toAffine.Nonsingular x y := by
    intro x y hxy
    refine (E_p.toAffine.equation_iff_nonsingular).mp ?_
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [E_p, x024Curve, cubicTwoTorsionCurve, baseChange_eq_map,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_add,
      map_mul, map_ofNat, map_one]
    linear_combination hxy
  let P₁ : E_p.toAffine.Point := Point.some (-2) 0 (hns_mk _ _ (by ring))
  let P₂ : E_p.toAffine.Point := Point.some 1 0 (hns_mk _ _ (by ring))
  let P₃ : E_p.toAffine.Point := Point.some 2 0 (hns_mk _ _ (by ring))
  let P₄ : E_p.toAffine.Point := Point.some 0 2 (hns_mk _ _ (by ring))
  let P₅ : E_p.toAffine.Point := Point.some 0 (-2) (hns_mk _ _ (by ring))
  let P₆ : E_p.toAffine.Point := Point.some 4 6 (hns_mk _ _ (by ring))
  let P₇ : E_p.toAffine.Point := Point.some 4 (-6) (hns_mk _ _ (by ring))
  have h2_tors : ∀ (x : K) (hns : E_p.toAffine.Nonsingular x 0),
      (2 : ℕ) • Point.some x 0 hns = 0 := by
    intro x hns
    rw [two_nsmul]
    refine Point.add_self_of_Y_eq ?_
    unfold WeierstrassCurve.Affine.negY
    simp [E_p, x024Curve, cubicTwoTorsionCurve, baseChange_eq_map]
  have h4_tors : ∀ (x y : K) (hns : E_p.toAffine.Nonsingular x y),
      y ≠ 0 → (x = 0 ∧ (y = 2 ∨ y = -2) ∨ x = 4 ∧ (y = 6 ∨ y = -6)) →
      (4 : ℕ) • Point.some x y hns = 0 := by
    intro x y hns hy hcases
    have hy_ne : y ≠ E_p.toAffine.negY x y := by
      unfold WeierstrassCurve.Affine.negY
      simp only [E_p, x024Curve, cubicTwoTorsionCurve, baseChange_eq_map,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, map_zero, zero_mul, sub_zero]
      intro h0; exact hy (by linear_combination (1 / 2 : K) * h0)
    have hdouble : (2 : ℕ) • Point.some x y hns = P₃ := by
      rw [two_nsmul, Point.add_self_of_Y_ne hy_ne]
      dsimp [P₃]
      have ha₁ : E_p.toAffine.a₁ = 0 := by simp [E_p, x024Curve, cubicTwoTorsionCurve, baseChange_eq_map]
      have ha₂ : E_p.toAffine.a₂ = -1 := by simp [E_p, x024Curve, cubicTwoTorsionCurve, baseChange_eq_map]
      have ha₃ : E_p.toAffine.a₃ = 0 := by simp [E_p, x024Curve, cubicTwoTorsionCurve, baseChange_eq_map]
      have ha₄ : E_p.toAffine.a₄ = -4 := by simp [E_p, x024Curve, cubicTwoTorsionCurve, baseChange_eq_map]; ring
      refine (Point.some.injEq _ _ _ _ _ _).mpr ⟨?_, ?_⟩
      · apply emb_R.injective
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
        dsimp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY]
        rw [ha₁, ha₂, ha₃, ha₄]
        rcases hcases with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
          (simp only [map_zero, map_one, map_neg, map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat]; norm_num)
      · apply emb_R.injective
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
        dsimp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
          WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY]
        rw [ha₁, ha₂, ha₃, ha₄]
        rcases hcases with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
          (simp only [map_zero, map_one, map_neg, map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat]; norm_num)
    have : (4 : ℕ) = 2 * 2 := rfl
    rw [this, mul_nsmul', hdouble]
    exact h2_tors 2 _
  have h2_ne_K : (2 : K) ≠ 0 := two_ne_zero
  have hm2_ne_K : (-2 : K) ≠ 0 := neg_ne_zero.mpr h2_ne_K
  have h6_ne_K : (6 : K) ≠ 0 := fun h0 ↦ by
    have := congrArg emb_R h0; rw [hemb6, hemb0] at this; norm_num at this
  have hm6_ne_K : (-6 : K) ≠ 0 := neg_ne_zero.mpr h6_ne_K
  have hzero_fin : IsOfFinAddOrder (0 : E_p.toAffine.Point) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, nsmul_zero 1⟩
  let coordR : E_p.toAffine.Point → Option (ℝ × ℝ)
    | 0 => none
    | Point.some x y _ => some (emb_R x, emb_R y)
  let f_pair : Fin 8 → Option (ℝ × ℝ)
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some (-2, 0)
    | ⟨2, _⟩ => some (1, 0)
    | ⟨3, _⟩ => some (2, 0)
    | ⟨4, _⟩ => some (0, 2)
    | ⟨5, _⟩ => some (0, -2)
    | ⟨6, _⟩ => some (4, 6)
    | ⟨7, _⟩ => some (4, -6)
  let f : Fin 8 → {Q : E_p.toAffine.Point // IsOfFinAddOrder Q}
    | ⟨0, _⟩ => ⟨0, hzero_fin⟩
    | ⟨1, _⟩ => ⟨P₁, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, h2_tors _ _⟩⟩
    | ⟨2, _⟩ => ⟨P₂, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, h2_tors _ _⟩⟩
    | ⟨3, _⟩ => ⟨P₃, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, h2_tors _ _⟩⟩
    | ⟨4, _⟩ => ⟨P₄, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by decide,
        h4_tors 0 2 _ h2_ne_K (Or.inl ⟨rfl, Or.inl rfl⟩)⟩⟩
    | ⟨5, _⟩ => ⟨P₅, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by decide,
        h4_tors 0 (-2) _ hm2_ne_K (Or.inl ⟨rfl, Or.inr rfl⟩)⟩⟩
    | ⟨6, _⟩ => ⟨P₆, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by decide,
        h4_tors 4 6 _ h6_ne_K (Or.inr ⟨rfl, Or.inl rfl⟩)⟩⟩
    | ⟨7, _⟩ => ⟨P₇, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by decide,
        h4_tors 4 (-6) _ hm6_ne_K (Or.inr ⟨rfl, Or.inr rfl⟩)⟩⟩
  have hcoord : ∀ i : Fin 8, coordR (f i).1 = f_pair i := by
    intro i
    fin_cases i <;>
      dsimp [f, f_pair, coordR, P₁, P₂, P₃, P₄, P₅, P₆, P₇] <;>
      simp only [hemb0, hemb1, hemb2, hemb4, hemb6, hembm2, hembm6]
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hval : f_pair i = f_pair j := by
        rw [← hcoord i, ← hcoord j, hij]
      clear * - hval
      fin_cases i <;> fin_cases j <;> dsimp [f_pair] at hval
      all_goals try rfl
      all_goals try (cases hval)
      all_goals (exfalso; injection hval with hp_eq; injection hp_eq with hx hy; (try norm_num at hx); (try norm_num at hy))
    · rintro ⟨Q, hQ⟩
      rcases Q with _ | ⟨x, y, h⟩
      · exact ⟨0, rfl⟩
      · rcases x024Curve_torsion_coords_cyclicCubic p hp3 h2 h3 h hQ with
          ⟨hxv, hyv⟩ | ⟨hxv, hyv⟩ | ⟨hxv, hyv⟩ | ⟨hxv, hyv | hyv⟩ | ⟨hxv, hyv | hyv⟩
        · exact ⟨⟨1, by decide⟩, Subtype.ext ((Point.some.injEq (-2) 0 _ x y h).mpr ⟨hxv.symm, hyv.symm⟩)⟩
        · exact ⟨⟨2, by decide⟩, Subtype.ext ((Point.some.injEq 1 0 _ x y h).mpr ⟨hxv.symm, hyv.symm⟩)⟩
        · exact ⟨⟨3, by decide⟩, Subtype.ext ((Point.some.injEq 2 0 _ x y h).mpr ⟨hxv.symm, hyv.symm⟩)⟩
        · exact ⟨⟨4, by decide⟩, Subtype.ext ((Point.some.injEq 0 2 _ x y h).mpr ⟨hxv.symm, hyv.symm⟩)⟩
        · exact ⟨⟨5, by decide⟩, Subtype.ext ((Point.some.injEq 0 (-2) _ x y h).mpr ⟨hxv.symm, hyv.symm⟩)⟩
        · exact ⟨⟨6, by decide⟩, Subtype.ext ((Point.some.injEq 4 6 _ x y h).mpr ⟨hxv.symm, hyv.symm⟩)⟩
        · exact ⟨⟨7, by decide⟩, Subtype.ext ((Point.some.injEq 4 (-6) _ x y h).mpr ⟨hxv.symm, hyv.symm⟩)⟩
  let e_fin := Equiv.ofBijective f hf_bij
  dsimp only
  refine ⟨Finite.of_equiv (Fin 8) e_fin, ?_⟩
  rw [numberFieldTorsionCard_eq_natCard]
  exact (Nat.card_congr e_fin.symm).trans (by simp)

end TwoAdicDuplicationAndTorsion

end TruthMines.CyclicCubicTwoPartBsd

end
