module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Affine points under Weierstrass changes of variables

The existing Weierstrass coordinate formulas preserve the nonsingular
equations and point addition. Their forward and inverse constructions give
an additive equivalence on Mathlib's actual affine point group, including
the point at infinity. We also retain the existing short-model constructor.
-/

@[expose] public section

noncomputable section

open WeierstrassCurve

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

section FieldVariableChange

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

/-- A change of Weierstrass coordinates gives a bijection of nonsingular points
over any field; the statement does not require decidable equality. -/
def variableChangeAffinePointEquiv (C : VariableChange F) (W : WeierstrassCurve F) :
    (C • W).toAffine.Point ≃ W.toAffine.Point where
  toFun := variableChangePointFun C W
  invFun := variableChangePointInvFun C W
  left_inv := variableChangePointFun_left_inv C W
  right_inv := variableChangePointFun_right_inv C W

/-- Group isomorphism `(C • W).toAffine.Point ≃+ W.toAffine.Point` induced by `C : VariableChange F`. -/
def variableChangePointEquiv [DecidableEq F] (C : VariableChange F) (W : WeierstrassCurve F) :
    (C • W).toAffine.Point ≃+ W.toAffine.Point where
  toFun := variableChangePointFun C W
  invFun := variableChangePointInvFun C W
  left_inv := variableChangePointFun_left_inv C W
  right_inv := variableChangePointFun_right_inv C W
  map_add' := variableChangePointFun_add C W

/-- Canonical `AddEquiv` `W₁.Point ≃+ W₂.Point` induced by an equality `h : W₁ = W₂` of affine
Weierstrass curves over `F`, preserving coordinates `(x, y)` without dependent `Point` casts. -/
def affineCurveEqPointEquiv [DecidableEq F] {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) :
    W₁.Point ≃+ W₂.Point where
  toFun P := match P with
    | 0 => 0
    | .some x y hns => .some x y (h ▸ hns)
  invFun P := match P with
    | 0 => 0
    | .some x y hns => .some x y (h.symm ▸ hns)
  left_inv P := by subst h; cases P <;> rfl
  right_inv P := by subst h; cases P <;> rfl
  map_add' P Q := by
    subst h
    have hid : ∀ R : W₁.Point,
        (match R with
          | 0 => 0
          | .some x y hns => Affine.Point.some x y hns) = R := by
      intro R; cases R <;> rfl
    rw [hid, hid, hid]

end FieldVariableChange

/-- The short Weierstrass equation `y² = x³ + A x + B` over a commutative ring. -/
def shortWeierstrassCurve {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, A, B⟩

theorem shortWeierstrassCurve_Δ {R : Type*} [CommRing R] (A B : R) :
    (shortWeierstrassCurve A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
  simp only [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

end TruthMines.Core.NumberTheory.EllipticArithmetic
