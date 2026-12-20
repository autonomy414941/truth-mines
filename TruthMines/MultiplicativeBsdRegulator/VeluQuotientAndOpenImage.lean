module

public import TruthMines.MultiplicativeBsdRegulator.PadicTateCurve
public import TruthMines.MultiplicativeBsdRegulator.TateUniformizationAndTorsion
public import TruthMines.MultiplicativeBsdRegulator.MultiplicativeBorelAndSl2
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Automorphism
public import TruthMines.Core.NumberTheory.Arith.Local.ModCyc
public import TruthMines.Core.NumberTheory.Arith.Local.Unramified
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Vélu Quotient Discriminants, Roquette–Tate Identities, and Multiplicative `SL₂(𝔽_ℓ)` Open Image

Establishes in 100% pure Lean 4 that every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`)
with multiplicative (or potentially multiplicative) reduction at a prime `p`
(`1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖`) has full `SL(2, ZMod ℓ)` inclusion in the Galois image
on `W[ℓ]` over `ℚ` and over every abelian or solvable extension of `ℚ` for all sufficiently large
primes `ℓ` (`multiplicative_sl2_open_image`).
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial WeierstrassCurve

namespace TruthMines.MultiplicativeBsdRegulator

/-! ## Section 1: Weierstrass `VariableChange` Point Group Isomorphism and Short Integral Scaling -/

section VariableChangeAndShortIntegralModel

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

/-- Group isomorphism `((C • W).toAffine.baseChange F).Point ≃+ (W.toAffine.baseChange F).Point`
induced by a rational `C : VariableChange ℚ` over any `ℚ`-algebra field `F`. -/
def baseChangeVariableChangePointEquiv [DecidableEq F] [Algebra ℚ F]
    (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    (Affine.baseChange (C • W).toAffine F).Point ≃+ (Affine.baseChange W.toAffine F).Point :=
  (affineCurveEqPointEquiv (F := F)
    (show Affine.baseChange (C • W).toAffine F =
        (C.map (algebraMap ℚ F) • W.map (algebraMap ℚ F)).toAffine from
      congrArg WeierstrassCurve.toAffine (W.map_variableChange C (algebraMap ℚ F)).symm)).trans
    ((variableChangePointEquiv (C.map (algebraMap ℚ F)) (W.map (algebraMap ℚ F))).trans
      (affineCurveEqPointEquiv (F := F) rfl))

/-- Equivariance of `baseChangeVariableChangePointEquiv` under any `ℚ`-algebra homomorphism
`σ : F →ₐ[ℚ] K`. -/
theorem map_baseChangeVariableChangePointEquiv {K : Type*} [Field K] [DecidableEq F]
    [DecidableEq K] [Algebra ℚ F] [Algebra ℚ K] (C : VariableChange ℚ) (W : WeierstrassCurve ℚ)
    (σ : F →ₐ[ℚ] K) (P : (Affine.baseChange (C • W).toAffine F).Point) :
    Affine.Point.map σ (baseChangeVariableChangePointEquiv C W P) =
      baseChangeVariableChangePointEquiv C W (Affine.Point.map σ P) := by
  have hcomp : ∀ q : ℚ, σ (algebraMap ℚ F q) = algebraMap ℚ K q := σ.commutes
  cases P with
  | zero => rfl
  | some x y hns =>
    change Affine.Point.map σ (Affine.Point.some
        (variableChangeX (C.map (algebraMap ℚ F)) x)
        (variableChangeY (C.map (algebraMap ℚ F)) x y) _) =
      Affine.Point.some
        (variableChangeX (C.map (algebraMap ℚ K)) (σ x))
        (variableChangeY (C.map (algebraMap ℚ K)) (σ x) (σ y)) _
    rw [Affine.Point.map_some, Affine.Point.some.injEq]
    refine ⟨?_, ?_⟩
    · simp only [variableChangeX, VariableChange.map, Units.coe_map, MonoidHom.coe_ofClass,
        map_add, map_mul, map_pow, hcomp]
    · simp only [variableChangeY, VariableChange.map, Units.coe_map, MonoidHom.coe_ofClass,
        map_add, map_mul, map_pow, hcomp]

end FieldVariableChange

/-! ### 1.2 Canonical Short Integral Scaling of Any `W : WeierstrassCurve ℚ` -/

section ShortIntegralScaling

/-- Positive denominator-clearing scale `d₀(W) = W.c₄.den * W.c₆.den ≥ 1` for `W : WeierstrassCurve ℚ`. -/
def shortIntegralScale (W : WeierstrassCurve ℚ) : ℕ :=
  W.c₄.den * W.c₆.den

theorem shortIntegralScale_pos (W : WeierstrassCurve ℚ) : 0 < shortIntegralScale W :=
  Nat.mul_pos W.c₄.pos W.c₆.pos

theorem shortIntegralScale_ne_zero (W : WeierstrassCurve ℚ) :
    (shortIntegralScale W : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (shortIntegralScale_pos W).ne'

/-- Explicit `VariableChange ℚ` sending `W : WeierstrassCurve ℚ` to its short integral model
`y² = x³ + A x + B` with `A, B ∈ ℤ`. -/
def shortIntegralChange (W : WeierstrassCurve ℚ) : VariableChange ℚ where
  u := Units.mk0 ((6 * (shortIntegralScale W : ℚ))⁻¹)
    (inv_ne_zero (mul_ne_zero (by norm_num) (shortIntegralScale_ne_zero W)))
  r := -W.b₂ / 12
  s := -W.a₁ / 2
  t := (W.a₁ * W.b₂ / 12 - W.a₃) / 2

/-- Integer `A`-coefficient `-27 · d₀(W)⁴ · W.c₄ ∈ ℤ` of the short integral model of `W`. -/
def shortIntegralA (W : WeierstrassCurve ℚ) : ℤ :=
  -27 * (W.c₄.num * ((W.c₄.den : ℤ) ^ 3 * (W.c₆.den : ℤ) ^ 4))

/-- Integer `B`-coefficient `-54 · d₀(W)⁶ · W.c₆ ∈ ℤ` of the short integral model of `W`. -/
def shortIntegralB (W : WeierstrassCurve ℚ) : ℤ :=
  -54 * (W.c₆.num * ((W.c₄.den : ℤ) ^ 6 * (W.c₆.den : ℤ) ^ 5))

theorem shortIntegralA_cast (W : WeierstrassCurve ℚ) :
    (shortIntegralA W : ℚ) = -27 * (shortIntegralScale W : ℚ) ^ 4 * W.c₄ := by
  have hd4 : (W.c₄.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W.c₄.den_nz
  have h4 : (W.c₄.num : ℚ) = W.c₄ * (W.c₄.den : ℚ) :=
    calc (W.c₄.num : ℚ)
        = ((W.c₄.num : ℚ) / (W.c₄.den : ℚ)) * (W.c₄.den : ℚ) := (div_mul_cancel₀ _ hd4).symm
      _ = W.c₄ * (W.c₄.den : ℚ) := by rw [Rat.num_div_den]
  unfold shortIntegralA shortIntegralScale
  push_cast
  rw [h4]
  ring

theorem shortIntegralB_cast (W : WeierstrassCurve ℚ) :
    (shortIntegralB W : ℚ) = -54 * (shortIntegralScale W : ℚ) ^ 6 * W.c₆ := by
  have hd6 : (W.c₆.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W.c₆.den_nz
  have h6 : (W.c₆.num : ℚ) = W.c₆ * (W.c₆.den : ℚ) :=
    calc (W.c₆.num : ℚ)
        = ((W.c₆.num : ℚ) / (W.c₆.den : ℚ)) * (W.c₆.den : ℚ) := (div_mul_cancel₀ _ hd6).symm
      _ = W.c₆ * (W.c₆.den : ℚ) := by rw [Rat.num_div_den]
  unfold shortIntegralB shortIntegralScale
  push_cast
  rw [h6]
  ring

/-- Canonical short Weierstrass model `y² = x³ + A x + B` (`A, B ∈ ℤ`) over `ℚ`. -/
def shortWeierstrassCurve {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, A, B⟩

theorem shortIntegralChange_smul_eq (W : WeierstrassCurve ℚ) :
    shortIntegralChange W • W =
      shortWeierstrassCurve (shortIntegralA W : ℚ) (shortIntegralB W : ℚ) := by
  set C := shortIntegralChange W
  have hd : (shortIntegralScale W : ℚ) ≠ 0 := shortIntegralScale_ne_zero W
  have hu_inv : (↑(C.u⁻¹) : ℚ) = 6 * (shortIntegralScale W : ℚ) := by
    rw [Units.val_inv_eq_inv_val]
    dsimp [C, shortIntegralChange]
    exact inv_inv _
  ext
  · rw [variableChange_a₁, hu_inv]
    dsimp [C, shortIntegralChange, shortWeierstrassCurve]
    ring
  · rw [variableChange_a₂, hu_inv]
    dsimp [C, shortIntegralChange, shortWeierstrassCurve, WeierstrassCurve.b₂]
    ring
  · rw [variableChange_a₃, hu_inv]
    dsimp [C, shortIntegralChange, shortWeierstrassCurve, WeierstrassCurve.b₂]
    ring
  · rw [variableChange_a₄, hu_inv, shortIntegralA_cast]
    dsimp [C, shortIntegralChange, shortWeierstrassCurve, WeierstrassCurve.c₄,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  · rw [variableChange_a₆, hu_inv, shortIntegralB_cast]
    dsimp [C, shortIntegralChange, shortWeierstrassCurve, WeierstrassCurve.c₆,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring

theorem shortWeierstrassCurve_Δ {R : Type*} [CommRing R] (A B : R) :
    (shortWeierstrassCurve A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
  simp only [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem shortIntegralModel_isElliptic (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    (shortWeierstrassCurve (shortIntegralA W : ℚ) (shortIntegralB W : ℚ)).IsElliptic := by
  rw [← shortIntegralChange_smul_eq W]
  infer_instance

theorem shortIntegralModel_j (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    haveI := shortIntegralModel_isElliptic W
    (shortWeierstrassCurve (shortIntegralA W : ℚ) (shortIntegralB W : ℚ)).j = W.j := by
  have hEq := shortIntegralChange_smul_eq W
  have hj : (shortIntegralChange W • W).j = W.j := W.variableChange_j (shortIntegralChange W)
  have := shortIntegralModel_isElliptic W
  rw [WeierstrassCurve.j_eq, ← hj, WeierstrassCurve.j_eq, inv_mul_eq_div, inv_mul_eq_div]
  rw [hEq]

end ShortIntegralScaling

end VariableChangeAndShortIntegralModel

/-! ## Section 2: Unified Lutz–Vieta Formal-at-Infinity Torsion Bounds (`ℂ_[q]`, `ℂ_[ℓ]`, `ℚ`, `ℂ`) -/

section LutzVietaTorsionBounds

section FormalAtInfinityVieta

variable {K : Type*} [Field K]

/-- Local uniformizer `z(P) = -x/y` at infinity (`z(O) = 0`) on a short Weierstrass curve
`y² = x³ + A x + B`. -/
def shortPointZ {A B : K} : (shortWeierstrassCurve A B).toAffine.Point → K
  | 0 => 0
  | .some x y _ => -x / y

/-- Local auxiliary coordinate `w(P) = -1/y` at infinity (`w(O) = 0`) on `y² = x³ + A x + B`. -/
def shortPointW {A B : K} : (shortWeierstrassCurve A B).toAffine.Point → K
  | 0 => 0
  | .some _ y _ => -1 / y

@[simp]
theorem shortPointZ_zero {A B : K} : shortPointZ (0 : (shortWeierstrassCurve A B).toAffine.Point) = 0 :=
  rfl

@[simp]
theorem shortPointW_zero {A B : K} : shortPointW (0 : (shortWeierstrassCurve A B).toAffine.Point) = 0 :=
  rfl

theorem shortWeierstrass_zw_equation {A B x y : K}
    (heq : (shortWeierstrassCurve A B).toAffine.Equation x y) (hy : y ≠ 0) :
    (-1 / y) = (-x / y) ^ 3 + A * (-x / y) * (-1 / y) ^ 2 + B * (-1 / y) ^ 3 := by
  have h1 : y ^ 2 = x ^ 3 + A * x + B := by
    have h0 := ((shortWeierstrassCurve A B).toAffine.equation_iff x y).mp heq
    dsimp [shortWeierstrassCurve] at h0
    linear_combination h0
  have h2 : (-1 / y) - ((-x / y) ^ 3 + A * (-x / y) * (-1 / y) ^ 2 + B * (-1 / y) ^ 3) =
      (x ^ 3 + A * x + B - y ^ 2) / y ^ 3 := by
    field_simp [hy]
    ring
  have h0 : x ^ 3 + A * x + B - y ^ 2 = 0 := by linear_combination -h1
  have hdiff : (-1 / y) - ((-x / y) ^ 3 + A * (-x / y) * (-1 / y) ^ 2 + B * (-1 / y) ^ 3) = 0 := by
    rw [h2, h0, zero_div]
  exact sub_eq_zero.mp hdiff

theorem vieta_sub_zw_identity {A B z₁ w₁ z₂ w₂ : K}
    (h₁ : w₁ = z₁ ^ 3 + A * z₁ * w₁ ^ 2 + B * w₁ ^ 3)
    (h₂ : w₂ = z₂ ^ 3 + A * z₂ * w₂ ^ 2 + B * w₂ ^ 3) :
    (w₂ - w₁) * (1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)) =
      (z₂ - z₁) * (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2) := by
  linear_combination h₂ - h₁

/-- Unified secant/tangent `(z, w)`-slope
`λ = (z₂² + z₂ z₁ + z₁² + A w₂²) / (1 - A z₁ (w₂ + w₁) - B (w₂² + w₂ w₁ + w₁²))`. -/
def vietaSlope (A B z₁ w₁ z₂ w₂ : K) : K :=
  (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2) /
    (1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2))

/-- Unified `(z, w)`-intercept `ν = w₁ - λ z₁`. -/
def vietaIntercept (A B z₁ w₁ z₂ w₂ : K) : K :=
  w₁ - vietaSlope A B z₁ w₁ z₂ w₂ * z₁

/-- Cubic Vieta polynomial
`(1 + A λ² + B λ³) Z³ + (2 A λ ν + 3 B λ² ν) Z² + (A ν² + 3 B λ ν² - λ) Z + (B ν³ - ν)`
cutting out `w = λ z + ν` against `w = z³ + A z w² + B w³`. -/
def vietaCubic (A B lam nu : K) : K[X] :=
  C (1 + A * lam ^ 2 + B * lam ^ 3) * X ^ 3 +
    C (2 * A * lam * nu + 3 * B * lam ^ 2 * nu) * X ^ 2 +
    C (A * nu ^ 2 + 3 * B * lam * nu ^ 2 - lam) * X +
    C (B * nu ^ 3 - nu)

theorem vietaCubic_eval (A B lam nu z : K) :
    (vietaCubic A B lam nu).eval z =
      z ^ 3 + A * z * (lam * z + nu) ^ 2 + B * (lam * z + nu) ^ 3 - (lam * z + nu) := by
  unfold vietaCubic
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

theorem vietaCubic_derivative_eval (A B lam nu z : K) :
    (vietaCubic A B lam nu).derivative.eval z =
      3 * z ^ 2 + A * (lam * z + nu) ^ 2 +
        (2 * A * z * (lam * z + nu) + 3 * B * (lam * z + nu) ^ 2 - 1) * lam := by
  unfold vietaCubic
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, derivative_X, mul_one, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    add_zero, Nat.cast_ofNat]
  ring

theorem cubic_factor_of_dvd_quad {c₃ c₂ c₁ c₀ z₁ z₂ : K} (hc₃ : c₃ ≠ 0) {L : K[X]}
    (hL : C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ = (X - C z₁) * (X - C z₂) * L) :
    C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ =
      C c₃ * (X - C z₁) * (X - C z₂) * (X - C (-(z₁ + z₂) - c₂ / c₃)) := by
  have hL_deg : L.natDegree ≤ 1 := by
    have hdeg_le : (C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).natDegree ≤ 3 := by
      compute_degree
    have hq_ne : (X - C z₁) * (X - C z₂) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero z₁) (X_sub_C_ne_zero z₂)
    by_cases hL0 : L = 0
    · simp [hL0]
    · have hmul_deg := natDegree_mul hq_ne hL0
      have hq_deg : ((X - C z₁) * (X - C z₂)).natDegree = 2 := by compute_degree!
      rw [← hL, hq_deg] at hmul_deg
      omega
  have hL_eq : L = C (L.coeff 0) + C (L.coeff 1) * X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hlt : L.natDegree < n + 2 := by omega
      rw [coeff_eq_zero_of_natDegree_lt hlt]
      simp
  have hrhs_expand : (X - C z₁) * (X - C z₂) * (C (L.coeff 0) + C (L.coeff 1) * X) =
      C (L.coeff 1) * X ^ 3 + C (L.coeff 0 - (z₁ + z₂) * L.coeff 1) * X ^ 2 +
        C (z₁ * z₂ * L.coeff 1 - (z₁ + z₂) * L.coeff 0) * X +
        C (z₁ * z₂ * L.coeff 0) := by
    simp only [map_sub, map_add, map_mul]
    ring
  have hpoly_coeff3 : ∀ a₃ a₂ a₁ a₀ : K,
      (C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).coeff 3 = a₃ := by
    intro a₃ a₂ a₁ a₀
    simp [coeff_X_pow]
  have hpoly_coeff2 : ∀ a₃ a₂ a₁ a₀ : K,
      (C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).coeff 2 = a₂ := by
    intro a₃ a₂ a₁ a₀
    simp [coeff_X_pow]
  have hc3_match : L.coeff 1 = c₃ := by
    have h3 := congrArg (fun p : K[X] ↦ p.coeff 3) (hL.trans (by rw [hL_eq, hrhs_expand]))
    rw [hpoly_coeff3, hpoly_coeff3] at h3
    exact h3.symm
  have hc2_match : L.coeff 0 = -c₃ * (-(z₁ + z₂) - c₂ / c₃) := by
    have h2 := congrArg (fun p : K[X] ↦ p.coeff 2) (hL.trans (by rw [hL_eq, hrhs_expand]))
    rw [hpoly_coeff2, hpoly_coeff2, hc3_match] at h2
    have hmul : -c₃ * (-(z₁ + z₂) - c₂ / c₃) = c₂ + (z₁ + z₂) * c₃ := by
      field_simp [hc₃]; ring
    rw [hmul, h2]
    ring
  rw [hL, hL_eq, hc3_match, hc2_match]
  simp only [map_neg, map_sub, map_add, map_mul]
  ring

theorem homog_cubic_eq_vietaCubic {A B lam nu : K} (hnu : nu ≠ 0) :
    let m := lam / nu
    let b := -1 / nu
    let Wpoly : K[X] := C lam * X + C nu
    X ^ 3 + C (-m ^ 2) * X ^ 2 * Wpoly + C (A - 2 * m * b) * X * Wpoly ^ 2 +
      C (B - b ^ 2) * Wpoly ^ 3 = vietaCubic A B lam nu := by
  dsimp only [vietaCubic]
  have hs3 : 1 + (-(lam / nu) ^ 2) * lam + (A - 2 * (lam / nu) * (-1 / nu)) * lam ^ 2 +
      (B - (-1 / nu) ^ 2) * lam ^ 3 = 1 + A * lam ^ 2 + B * lam ^ 3 := by
    field_simp [hnu]; ring
  have hs2 : (-(lam / nu) ^ 2) * nu + (A - 2 * (lam / nu) * (-1 / nu)) * (2 * lam * nu) +
      (B - (-1 / nu) ^ 2) * (3 * lam ^ 2 * nu) = 2 * A * lam * nu + 3 * B * lam ^ 2 * nu := by
    field_simp [hnu]; ring
  have hs1 : (A - 2 * (lam / nu) * (-1 / nu)) * nu ^ 2 +
      (B - (-1 / nu) ^ 2) * (3 * lam * nu ^ 2) = A * nu ^ 2 + 3 * B * lam * nu ^ 2 - lam := by
    field_simp [hnu]; ring
  have hs0 : (B - (-1 / nu) ^ 2) * nu ^ 3 = B * nu ^ 3 - nu := by
    field_simp [hnu]
  rw [← hs3, ← hs2, ← hs1, ← hs0]
  simp only [C_add, C_sub, C_mul, C_neg, C_pow, C_1, C_ofNat]
  ring

theorem quad_lead_eq_zero_of_homog_zero {a₂ a₁ a₀ lam nu : K} (hnu : nu ≠ 0)
    (hq : C a₂ * X ^ 2 + C a₁ * X * (C lam * X + C nu) + C a₀ * (C lam * X + C nu) ^ 2 = 0) :
    a₂ = 0 := by
  by_cases hlam : lam = 0
  · rw [hlam, map_zero, zero_mul, zero_add] at hq
    have hrew1 : C a₁ * X * C nu = C (a₁ * nu) * X := by
      rw [mul_right_comm, ← C_mul]
    have hrew2 : C a₀ * C nu ^ 2 = C (a₀ * nu ^ 2) := by
      rw [← C_pow, ← C_mul]
    rw [hrew1, hrew2] at hq
    have hc2 := congrArg (fun p : K[X] ↦ p.coeff 2) hq
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc2
    norm_num at hc2
    exact hc2
  · set z₀ := -nu / lam
    have hz0_ne : z₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hnu) hlam
    have hW0 : lam * z₀ + nu = 0 := by dsimp [z₀]; field_simp [hlam]; ring
    have hev := congrArg (fun p : K[X] ↦ p.eval z₀) hq
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero, hW0, mul_zero,
      zero_pow (by omega : 2 ≠ 0), add_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_right (pow_ne_zero 2 hz0_ne)

/-- Exact algebraic Vieta addition law at infinity on `y² = x³ + A x + B`:
for any two affine points `P₁ = (x₁, y₁)` and `P₂ = (x₂, y₂)` with `x₁ ≠ 0`, `x₂ ≠ 0`,
`y₁ ≠ 0`, `y₂ ≠ 0`,
`1 - A z₁ (w₂ + w₁) - B (w₂² + w₂ w₁ + w₁²) ≠ 0`, `1 + A λ² + B λ³ ≠ 0`, and `1 - B ν² ≠ 0`
(where `(zᵢ, wᵢ) = (-xᵢ/yᵢ, -1/yᵢ)`, `λ = vietaSlope`, `ν = vietaIntercept`), we have:
1. `shortPointZ (P₁ + P₂) - (z₁ + z₂) = (2 A λ ν + 3 B λ² ν) / (1 + A λ² + B λ³)`,
2. `shortPointW (P₁ + P₂) = λ * shortPointZ (P₁ + P₂) - ν`,
3. `P₁ + P₂ ≠ 0 → shortPointZ (P₁ + P₂) ≠ 0 ∧ shortPointW (P₁ + P₂) ≠ 0`. -/
theorem shortPointZW_add_vieta [DecidableEq K] [CharZero K] {A B x₁ y₁ x₂ y₂ : K}
    (h₁ : (shortWeierstrassCurve A B).toAffine.Nonsingular x₁ y₁)
    (h₂ : (shortWeierstrassCurve A B).toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hden_lam : 1 - A * (-x₁ / y₁) * ((-1 / y₂) + (-1 / y₁)) -
      B * ((-1 / y₂) ^ 2 + (-1 / y₂) * (-1 / y₁) + (-1 / y₁) ^ 2) ≠ 0)
    (hc3 : 1 + A * (vietaSlope A B (-x₁ / y₁) (-1 / y₁) (-x₂ / y₂) (-1 / y₂)) ^ 2 +
      B * (vietaSlope A B (-x₁ / y₁) (-1 / y₁) (-x₂ / y₂) (-1 / y₂)) ^ 3 ≠ 0)
    (hnu_unit : 1 - B * (vietaIntercept A B (-x₁ / y₁) (-1 / y₁) (-x₂ / y₂) (-1 / y₂)) ^ 2 ≠ 0) :
    let z₁ := -x₁ / y₁
    let w₁ := -1 / y₁
    let z₂ := -x₂ / y₂
    let w₂ := -1 / y₂
    let lam := vietaSlope A B z₁ w₁ z₂ w₂
    let nu := vietaIntercept A B z₁ w₁ z₂ w₂
    let P₃ := Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂
    shortPointZ P₃ - (z₁ + z₂) =
        (2 * A * lam * nu + 3 * B * lam ^ 2 * nu) / (1 + A * lam ^ 2 + B * lam ^ 3) ∧
      shortPointW P₃ = lam * shortPointZ P₃ - nu ∧
      (P₃ ≠ 0 → shortPointZ P₃ ≠ 0 ∧ shortPointW P₃ ≠ 0) := by
  dsimp only
  set z₁ := -x₁ / y₁
  set w₁ := -1 / y₁
  set z₂ := -x₂ / y₂
  set w₂ := -1 / y₂
  set lam := vietaSlope A B z₁ w₁ z₂ w₂
  set nu := vietaIntercept A B z₁ w₁ z₂ w₂
  have hz₁_ne : z₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx₁) hy₁
  have hz₂_ne : z₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx₂) hy₂
  have hw₁_ne : w₁ ≠ 0 := div_ne_zero (by norm_num) hy₁
  have hw₂_ne : w₂ ≠ 0 := div_ne_zero (by norm_num) hy₂
  have hx₁_zw : x₁ = z₁ / w₁ := by dsimp [z₁, w₁]; field_simp [hy₁]
  have hy₁_zw : y₁ = -1 / w₁ := by dsimp [w₁]; field_simp [hy₁]
  have hx₂_zw : x₂ = z₂ / w₂ := by dsimp [z₂, w₂]; field_simp [hy₂]
  have hy₂_zw : y₂ = -1 / w₂ := by dsimp [w₂]; field_simp [hy₂]
  have hzw₁ : w₁ = z₁ ^ 3 + A * z₁ * w₁ ^ 2 + B * w₁ ^ 3 :=
    shortWeierstrass_zw_equation h₁.1 hy₁
  have hzw₂ : w₂ = z₂ ^ 3 + A * z₂ * w₂ ^ 2 + B * w₂ ^ 3 :=
    shortWeierstrass_zw_equation h₂.1 hy₂
  have hcurve₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B := by
    have he := ((shortWeierstrassCurve A B).toAffine.equation_iff x₁ y₁).mp h₁.1
    dsimp [shortWeierstrassCurve] at he
    linear_combination he
  have hline₁ : lam * z₁ + nu = w₁ := by
    change lam * z₁ + (w₁ - lam * z₁) = w₁
    ring
  have hsub_zw : (w₂ - w₁) * (1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)) =
      (z₂ - z₁) * (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2) :=
    vieta_sub_zw_identity hzw₁ hzw₂
  have hline₂ : lam * z₂ + nu = w₂ := by
    have hmul : lam * (z₂ - z₁) = w₂ - w₁ := by
      change ((z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2) /
        (1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2))) * (z₂ - z₁) = w₂ - w₁
      rw [div_mul_eq_mul_div, div_eq_iff hden_lam, mul_comm _ (z₂ - z₁)]
      exact hsub_zw.symm
    change lam * z₂ + (w₁ - lam * z₁) = w₂
    linear_combination hmul
  have heval₁ : (vietaCubic A B lam nu).eval z₁ = 0 := by
    rw [vietaCubic_eval, hline₁]
    exact sub_eq_zero.mpr hzw₁.symm
  have heval₂ : (vietaCubic A B lam nu).eval z₂ = 0 := by
    rw [vietaCubic_eval, hline₂]
    exact sub_eq_zero.mpr hzw₂.symm
  set c₃ := 1 + A * lam ^ 2 + B * lam ^ 3
  set c₂ := 2 * A * lam * nu + 3 * B * lam ^ 2 * nu
  set z₃' := -(z₁ + z₂) - c₂ / c₃
  have hquad_dvd : (X - C z₁) * (X - C z₂) ∣ vietaCubic A B lam nu := by
    by_cases hz12 : z₁ = z₂
    · have hw12 : w₁ = w₂ := by
        have h0 := hsub_zw
        have hdiff0 : z₂ - z₁ = 0 := sub_eq_zero.mpr hz12.symm
        rw [hdiff0, zero_mul] at h0
        exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hden_lam)).symm
      have hderiv₁ : (vietaCubic A B lam nu).derivative.eval z₁ = 0 := by
        rw [vietaCubic_derivative_eval, hline₁]
        have hlam_eq : lam * (1 - A * z₁ * (w₁ + w₁) - B * (w₁ ^ 2 + w₁ * w₁ + w₁ ^ 2)) =
            z₁ ^ 2 + z₁ * z₁ + z₁ ^ 2 + A * w₁ ^ 2 := by
          have hd : 1 - A * z₁ * (w₁ + w₁) - B * (w₁ ^ 2 + w₁ * w₁ + w₁ ^ 2) ≠ 0 := by
            have hd0 : 1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2) ≠ 0 := hden_lam
            rwa [← hw12] at hd0
          have hl : lam = (z₁ ^ 2 + z₁ * z₁ + z₁ ^ 2 + A * w₁ ^ 2) /
              (1 - A * z₁ * (w₁ + w₁) - B * (w₁ ^ 2 + w₁ * w₁ + w₁ ^ 2)) := by
            change (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2) /
              (1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)) = _
            rw [← hz12, ← hw12]
          rw [hl, div_mul_cancel₀ _ hd]
        have hlin : ∀ l u v a b : K,
            l * (1 - a * v * (u + u) - b * (u ^ 2 + u * u + u ^ 2)) =
              v ^ 2 + v * v + v ^ 2 + a * u ^ 2 →
            3 * v ^ 2 + a * u ^ 2 + (2 * a * v * u + 3 * b * u ^ 2 - 1) * l = 0 := by
          intro l u v a b h; linear_combination -h
        exact hlin lam w₁ z₁ A B hlam_eq
      obtain ⟨Q₁, hQ₁⟩ := dvd_iff_isRoot.mpr heval₁
      have hderiv_Q : Q₁.eval z₁ = 0 := by
        have hd := congrArg (fun p : K[X] ↦ p.derivative.eval z₁) hQ₁
        simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
          eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
        exact hd.symm.trans hderiv₁
      obtain ⟨Q₂, hQ₂⟩ := dvd_iff_isRoot.mpr hderiv_Q
      exact ⟨Q₂, by rw [← hz12, hQ₁, hQ₂]; ring⟩
    · obtain ⟨Q₁, hQ₁⟩ := dvd_iff_isRoot.mpr heval₁
      have hQ₁_root : Q₁.eval z₂ = 0 := by
        have he := congrArg (fun p : K[X] ↦ p.eval z₂) hQ₁
        simp only [eval_mul, eval_sub, eval_X, eval_C] at he
        have h2 : (z₂ - z₁) * Q₁.eval z₂ = 0 := he.symm.trans heval₂
        exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm hz12))
      obtain ⟨Q₂, hQ₂⟩ := dvd_iff_isRoot.mpr hQ₁_root
      exact ⟨Q₂, by rw [hQ₁, hQ₂]; ring⟩
  obtain ⟨L, hL⟩ := hquad_dvd
  have hfactor : vietaCubic A B lam nu = C c₃ * (X - C z₁) * (X - C z₂) * (X - C z₃') :=
    cubic_factor_of_dvd_quad hc3 hL
  have hconst_rel : c₃ * z₁ * z₂ * z₃' = nu * (1 - B * nu ^ 2) := by
    have h0 := congrArg (fun p : K[X] ↦ p.eval 0) hfactor
    rw [vietaCubic_eval] at h0
    simp only [mul_zero, zero_mul, zero_add, zero_pow three_ne_zero,
      eval_mul, eval_sub, eval_C, eval_X, zero_sub] at h0
    have hlin : ∀ b u c a₁ a₂ a₃ : K,
        b * u ^ 3 - u = c * -a₁ * -a₂ * -a₃ → c * a₁ * a₂ * a₃ = u * (1 - b * u ^ 2) := by
      intro b u c a₁ a₂ a₃ h; linear_combination h
    exact hlin B nu c₃ z₁ z₂ z₃' h0
  have hnegY_short : ∀ x y : K, (shortWeierstrassCurve A B).toAffine.negY x y = -y := by
    intro x y; simp [Affine.negY, shortWeierstrassCurve]
  by_cases hsum0 : x₁ = x₂ ∧ y₁ = (shortWeierstrassCurve A B).toAffine.negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hsum0.1 hsum0.2, shortPointZ_zero, shortPointW_zero, zero_sub]
    have hy12 : y₁ = -y₂ := by rw [hnegY_short] at hsum0; exact hsum0.2
    have hz2_eq : z₂ = -z₁ := by
      dsimp only [z₁, z₂]; rw [hsum0.1, hy12]; field_simp [hy₂]
    have hw2_eq : w₂ = -w₁ := by
      dsimp only [w₁, w₂]; rw [hy12]; field_simp [hy₂]
    have hden0 : 1 - B * w₁ ^ 2 ≠ 0 := by
      have hd : 1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2) ≠ 0 := hden_lam
      rw [hw2_eq] at hd
      have hrew : 1 - A * z₁ * (-w₁ + w₁) - B * ((-w₁) ^ 2 + (-w₁) * w₁ + w₁ ^ 2) =
          1 - B * w₁ ^ 2 := by ring
      rwa [hrew] at hd
    have hnu0 : nu = 0 := by
      have hlam_opp : lam = (z₁ ^ 2 + A * w₁ ^ 2) / (1 - B * w₁ ^ 2) := by
        change (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2) /
          (1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)) = _
        rw [hz2_eq, hw2_eq]
        congr 1 <;> ring
      change w₁ - lam * z₁ = 0
      rw [hlam_opp]
      have hlin : ∀ u v a b : K, 1 - b * u ^ 2 ≠ 0 → u = v ^ 3 + a * v * u ^ 2 + b * u ^ 3 →
          u - (v ^ 2 + a * u ^ 2) / (1 - b * u ^ 2) * v = 0 := by
        intro u v a b hd h
        rw [div_mul_eq_mul_div, sub_eq_zero, eq_comm, div_eq_iff hd]
        linear_combination -h
      exact hlin w₁ z₁ A B hden0 hzw₁
    have hc2_0 : c₂ = 0 := by dsimp only [c₂]; rw [hnu0]; ring
    refine ⟨?_, ?_, fun hne ↦ (hne rfl).elim⟩
    · change -(z₁ + z₂) = c₂ / c₃
      rw [hz2_eq, hc2_0]
      simp
    · rw [hnu0]
      simp
  · have hnu_ne : nu ≠ 0 := by
      intro hnu0
      have hc2_0 : c₂ = 0 := by dsimp only [c₂]; rw [hnu0]; ring
      have hz3_0 : z₃' = 0 := by
        have hcr := hconst_rel
        rw [hnu0, zero_mul] at hcr
        have h12 : c₃ * z₁ * z₂ ≠ 0 := mul_ne_zero (mul_ne_zero hc3 hz₁_ne) hz₂_ne
        exact (mul_eq_zero.mp hcr).resolve_left h12
      have hz12 : z₁ + z₂ = 0 := by
        dsimp only [z₃'] at hz3_0
        rw [hc2_0, zero_div, sub_zero, neg_eq_zero] at hz3_0
        exact hz3_0
      have hw12 : w₁ + w₂ = 0 := by
        have hl1 := hline₁
        have hl2 := hline₂
        rw [hnu0, add_zero] at hl1 hl2
        rw [← hl1, ← hl2, ← mul_add, hz12, mul_zero]
      have hy_opp : y₁ = -y₂ := by
        rw [hy₁_zw, hy₂_zw]
        have hw2_neg : w₂ = -w₁ := eq_neg_of_add_eq_zero_right hw12
        rw [hw2_neg]
        field_simp [hw₁_ne]
      have hx_eq : x₁ = x₂ := by
        rw [hx₁_zw, hx₂_zw]
        have hz2_neg : z₂ = -z₁ := eq_neg_of_add_eq_zero_right hz12
        have hw2_neg : w₂ = -w₁ := eq_neg_of_add_eq_zero_right hw12
        rw [hz2_neg, hw2_neg]
        field_simp [hw₁_ne]
      exact hsum0 ⟨hx_eq, by rw [hnegY_short]; exact hy_opp⟩
    have hz3_ne : z₃' ≠ 0 := by
      intro hz0
      have hcr := hconst_rel
      rw [hz0, mul_zero] at hcr
      exact mul_ne_zero hnu_ne hnu_unit hcr.symm
    set w₃' := lam * z₃' + nu
    have heval₃ : (vietaCubic A B lam nu).eval z₃' = 0 := by
      rw [hfactor]
      simp
    have hzw₃ : w₃' = z₃' ^ 3 + A * z₃' * w₃' ^ 2 + B * w₃' ^ 3 := by
      have hv : z₃' ^ 3 + A * z₃' * w₃' ^ 2 + B * w₃' ^ 3 - w₃' = 0 :=
        (vietaCubic_eval A B lam nu z₃').symm.trans heval₃
      exact (sub_eq_zero.mp hv).symm
    have hw₃_ne : w₃' ≠ 0 := by
      intro hw0
      have h0 := hzw₃
      rw [hw0] at h0
      simp only [zero_pow (by omega : 2 ≠ 0), zero_pow (by omega : 3 ≠ 0), mul_zero,
        add_zero] at h0
      exact pow_ne_zero 3 hz3_ne h0.symm
    set x₃' := z₃' / w₃'
    set y₃' := -1 / w₃'
    set m := lam / nu
    set b := -1 / nu
    have hm_line : ∀ {z w : K}, w ≠ 0 → lam * z + nu = w → (-1 / w) = m * (z / w) + b := by
      intro z w hw hlw
      dsimp only [m, b]
      field_simp [hw, hnu_ne]
      linear_combination -hlw
    have hy1_line : y₁ = m * x₁ + b := by
      rw [hx₁_zw, hy₁_zw]; exact hm_line hw₁_ne hline₁
    have hy2_line : y₂ = m * x₂ + b := by
      rw [hx₂_zw, hy₂_zw]; exact hm_line hw₂_ne hline₂
    have hy3_line : y₃' = m * x₃' + b := hm_line hw₃_ne rfl
    have hm_eq_slope : m = (shortWeierstrassCurve A B).toAffine.slope x₁ x₂ y₁ y₂ := by
      by_cases hx12 : x₁ = x₂
      · subst hx12
        have hy_ne : y₁ ≠ (shortWeierstrassCurve A B).toAffine.negY x₁ y₂ := fun hy ↦
          hsum0 ⟨rfl, hy⟩
        have hy_eq : y₁ = y₂ :=
          (shortWeierstrassCurve A B).toAffine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl hy_ne
        subst hy_eq
        rw [Affine.slope_of_Y_ne rfl hy_ne]
        have hsl_simp : (shortWeierstrassCurve A B).toAffine.slope x₁ x₁ y₁ y₁ =
            (3 * x₁ ^ 2 + A) / (2 * y₁) := by
          rw [Affine.slope_of_Y_ne rfl hy_ne]
          dsimp [shortWeierstrassCurve, Affine.negY]
          congr 1 <;> ring
        rw [← Affine.slope_of_Y_ne rfl hy_ne, hsl_simp]
        have hden1 : 1 - 2 * A * z₁ * w₁ - 3 * B * w₁ ^ 2 ≠ 0 := by
          have hd : 1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2) ≠ 0 := hden_lam
          have hrew : 1 - A * z₁ * (w₁ + w₁) - B * (w₁ ^ 2 + w₁ * w₁ + w₁ ^ 2) =
              1 - 2 * A * z₁ * w₁ - 3 * B * w₁ ^ 2 := by ring
          exact fun h0 ↦ hd (by change 1 - A * z₁ * (w₁ + w₁) - B * (w₁ ^ 2 + w₁ * w₁ + w₁ ^ 2) = 0; rwa [hrew])
        have hlam1 : lam = (3 * z₁ ^ 2 + A * w₁ ^ 2) / (1 - 2 * A * z₁ * w₁ - 3 * B * w₁ ^ 2) := by
          change (z₁ ^ 2 + z₁ * z₁ + z₁ ^ 2 + A * w₁ ^ 2) /
            (1 - A * z₁ * (w₁ + w₁) - B * (w₁ ^ 2 + w₁ * w₁ + w₁ ^ 2)) = _
          congr 1 <;> ring
        change lam / nu = (3 * x₁ ^ 2 + A) / (2 * y₁)
        rw [div_eq_div_iff hnu_ne (mul_ne_zero two_ne_zero hy₁)]
        change lam * (2 * y₁) = (3 * x₁ ^ 2 + A) * (w₁ - lam * z₁)
        have hrearr : lam * (2 * y₁ + (3 * x₁ ^ 2 + A) * z₁) = (3 * x₁ ^ 2 + A) * w₁ := by
          rw [hlam1, div_mul_eq_mul_div, div_eq_iff hden1]
          dsimp only [z₁, w₁]
          field_simp [hy₁]
          linear_combination 3 * (3 * x₁ ^ 2 + A) * hcurve₁
        linear_combination hrearr
      · rw [Affine.slope_of_X_ne hx12]
        have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
        rw [hy1_line, hy2_line]
        field_simp [hsub]
        ring
    let Wpoly : K[X] := C lam * X + C nu
    have hW_ne : Wpoly ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun p : K[X] ↦ p.coeff 0) h0
      simp [Wpoly] at hc0
      exact hnu_ne hc0
    have hhomog1 : X ^ 3 + C (-m ^ 2) * X ^ 2 * Wpoly + C (A - 2 * m * b) * X * Wpoly ^ 2 +
        C (B - b ^ 2) * Wpoly ^ 3 = vietaCubic A B lam nu :=
      homog_cubic_eq_vietaCubic hnu_ne
    have hlin_factor : ∀ {z w x : K}, w ≠ 0 → x = z / w → lam * z + nu = w →
        X - C x * Wpoly = C (nu / w) * (X - C z) := by
      intro z w x hw hxz hlw
      have hs1 : 1 - x * lam = nu / w := by
        rw [hxz]; field_simp [hw]; linear_combination -hlw
      have hs0 : -(x * nu) = -(nu / w * z) := by
        rw [hxz]; field_simp [hw]
      calc X - C x * (C lam * X + C nu)
          = C (1 - x * lam) * X + C (-(x * nu)) := by
            simp only [C_sub, C_mul, C_neg, C_1]; ring
        _ = C (nu / w) * (X - C z) := by
            rw [hs1, hs0]; simp only [C_mul, C_neg]; ring
    have hhomog2 : X ^ 3 + C (-(x₁ + x₂ + x₃')) * X ^ 2 * Wpoly +
        C (x₁ * x₂ + x₁ * x₃' + x₂ * x₃') * X * Wpoly ^ 2 +
        C (-(x₁ * x₂ * x₃')) * Wpoly ^ 3 =
        C (nu ^ 3 / (w₁ * w₂ * w₃')) * (X - C z₁) * (X - C z₂) * (X - C z₃') := by
      have hprod : X ^ 3 + C (-(x₁ + x₂ + x₃')) * X ^ 2 * Wpoly +
          C (x₁ * x₂ + x₁ * x₃' + x₂ * x₃') * X * Wpoly ^ 2 +
          C (-(x₁ * x₂ * x₃')) * Wpoly ^ 3 =
          (X - C x₁ * Wpoly) * (X - C x₂ * Wpoly) * (X - C x₃' * Wpoly) := by
        simp only [map_neg, map_add, map_mul]
        ring
      rw [hprod, hlin_factor hw₁_ne hx₁_zw hline₁, hlin_factor hw₂_ne hx₂_zw hline₂,
        hlin_factor hw₃_ne rfl rfl]
      have hscalar : C (nu ^ 3 / (w₁ * w₂ * w₃')) =
          C (nu / w₁) * C (nu / w₂) * C (nu / w₃') := by
        rw [← map_mul, ← map_mul]
        congr 1
        field_simp [hw₁_ne, hw₂_ne, hw₃_ne]
      rw [hscalar]
      ring
    have hc3_scalar : c₃ = nu ^ 3 / (w₁ * w₂ * w₃') := by
      by_cases hlam0 : lam = 0
      · have hw1_0 : w₁ = nu := by rw [← hline₁, hlam0, zero_mul, zero_add]
        have hw2_0 : w₂ = nu := by rw [← hline₂, hlam0, zero_mul, zero_add]
        have hw3_0 : w₃' = nu := by dsimp only [w₃']; rw [hlam0, zero_mul, zero_add]
        dsimp only [c₃]
        rw [hlam0, hw1_0, hw2_0, hw3_0]
        field_simp [hnu_ne]
        ring
      · set z₀ := -nu / lam
        have hW0 : Wpoly.eval z₀ = 0 := by
          simp [Wpoly, z₀]; field_simp [hlam0]; ring
        have hev1 := congrArg (fun p : K[X] ↦ p.eval z₀) (hhomog1.trans hfactor)
        have hev2 := congrArg (fun p : K[X] ↦ p.eval z₀) hhomog2
        simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X, hW0, mul_zero,
          zero_pow (by omega : 2 ≠ 0), zero_pow (by omega : 3 ≠ 0), add_zero] at hev1 hev2
        have heq_ev : c₃ * ((z₀ - z₁) * (z₀ - z₂) * (z₀ - z₃')) =
            (nu ^ 3 / (w₁ * w₂ * w₃')) * ((z₀ - z₁) * (z₀ - z₂) * (z₀ - z₃')) := by
          calc c₃ * ((z₀ - z₁) * (z₀ - z₂) * (z₀ - z₃'))
              = c₃ * (z₀ - z₁) * (z₀ - z₂) * (z₀ - z₃') := by ring
            _ = z₀ ^ 3 := hev1.symm
            _ = (nu ^ 3 / (w₁ * w₂ * w₃')) * (z₀ - z₁) * (z₀ - z₂) * (z₀ - z₃') := hev2
            _ = (nu ^ 3 / (w₁ * w₂ * w₃')) * ((z₀ - z₁) * (z₀ - z₂) * (z₀ - z₃')) := by ring
        have hprod_ne : (z₀ - z₁) * (z₀ - z₂) * (z₀ - z₃') ≠ 0 := by
          have hz0_ne : z₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hnu_ne) hlam0
          have hev_ne : z₀ ^ 3 ≠ 0 := pow_ne_zero 3 hz0_ne
          intro hp0
          apply hev_ne
          rw [hev1]
          linear_combination c₃ * hp0
        exact mul_right_cancel₀ hprod_ne heq_ev
    have hx3_addX : x₃' = m ^ 2 - x₁ - x₂ := by
      have hdiff_poly : (C (-m ^ 2 - -(x₁ + x₂ + x₃')) * X ^ 2 +
          C ((A - 2 * m * b) - (x₁ * x₂ + x₁ * x₃' + x₂ * x₃')) * X * Wpoly +
          C ((B - b ^ 2) - -(x₁ * x₂ * x₃')) * Wpoly ^ 2) * Wpoly = 0 := by
        have hsame : X ^ 3 + C (-m ^ 2) * X ^ 2 * Wpoly + C (A - 2 * m * b) * X * Wpoly ^ 2 +
            C (B - b ^ 2) * Wpoly ^ 3 =
            X ^ 3 + C (-(x₁ + x₂ + x₃')) * X ^ 2 * Wpoly +
              C (x₁ * x₂ + x₁ * x₃' + x₂ * x₃') * X * Wpoly ^ 2 +
              C (-(x₁ * x₂ * x₃')) * Wpoly ^ 3 := by
          rw [hhomog1, hfactor, hhomog2, hc3_scalar]
        have hsub0 := sub_eq_zero.mpr hsame
        calc (C (-m ^ 2 - -(x₁ + x₂ + x₃')) * X ^ 2 +
              C ((A - 2 * m * b) - (x₁ * x₂ + x₁ * x₃' + x₂ * x₃')) * X * Wpoly +
              C ((B - b ^ 2) - -(x₁ * x₂ * x₃')) * Wpoly ^ 2) * Wpoly
            = (X ^ 3 + C (-m ^ 2) * X ^ 2 * Wpoly + C (A - 2 * m * b) * X * Wpoly ^ 2 +
                C (B - b ^ 2) * Wpoly ^ 3) -
              (X ^ 3 + C (-(x₁ + x₂ + x₃')) * X ^ 2 * Wpoly +
                C (x₁ * x₂ + x₁ * x₃' + x₂ * x₃') * X * Wpoly ^ 2 +
                C (-(x₁ * x₂ * x₃')) * Wpoly ^ 3) := by
              simp only [map_sub, map_neg]; ring
          _ = 0 := hsub0
      have hquad0 := (mul_eq_zero.mp hdiff_poly).resolve_right hW_ne
      have hlead0 : -m ^ 2 - -(x₁ + x₂ + x₃') = 0 :=
        quad_lead_eq_zero_of_homog_zero hnu_ne hquad0
      have hlin : ∀ u v₁ v₂ v₃ : K, -u - -(v₁ + v₂ + v₃) = 0 → v₃ = u - v₁ - v₂ := by
        intro u v₁ v₂ v₃ h; linear_combination h
      exact hlin (m ^ 2) x₁ x₂ x₃' hlead0
    have hy3_addY : -y₃' = m * (x₁ - x₃') - y₁ := by
      rw [hy3_line, hy1_line]; ring
    have hz_pt : shortPointZ (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) = -z₃' := by
      have h1 : shortPointZ (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) =
          -(m ^ 2 - x₁ - x₂) / (m * (x₁ - (m ^ 2 - x₁ - x₂)) - y₁) := by
        rw [Affine.Point.add_some hsum0]
        dsimp only [shortPointZ]
        rw [← hm_eq_slope]
        dsimp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, shortWeierstrassCurve]
        congr 1 <;> ring
      rw [h1, ← hx3_addX, ← hy3_addY]
      dsimp only [x₃', y₃']
      field_simp [hw₃_ne]
    have hw_pt : shortPointW (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) = -w₃' := by
      have h1 : shortPointW (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) =
          -1 / (m * (x₁ - (m ^ 2 - x₁ - x₂)) - y₁) := by
        rw [Affine.Point.add_some hsum0]
        dsimp only [shortPointW]
        rw [← hm_eq_slope]
        dsimp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, shortWeierstrassCurve]
        congr 1; ring
      rw [h1, ← hx3_addX, ← hy3_addY]
      dsimp only [y₃']
      field_simp [hw₃_ne]
    refine ⟨?_, ?_, fun _ ↦ ⟨?_, ?_⟩⟩
    · rw [hz_pt]
      dsimp only [z₃', c₂, c₃]
      ring
    · rw [hw_pt, hz_pt]
      dsimp only [w₃']
      ring
    · rw [hz_pt]
      exact neg_ne_zero.mpr hz3_ne
    · rw [hw_pt]
      exact neg_ne_zero.mpr hw₃_ne

end FormalAtInfinityVieta

/-! ### 2.2 Ultrametric Formal-Disk Invariance and Lutz Torsion Bounds (`q ≠ ℓ` and `q = ℓ`) -/

section UltrametricFormalDiskTorsion

theorem shortCurve_eq_of_affine {F : Type*} [Field F] {A B x y : F}
    (heq : (shortWeierstrassCurve A B).toAffine.Equation x y) :
    y ^ 2 = x ^ 3 + A * x + B := by
  have h0 := ((shortWeierstrassCurve A B).toAffine.equation_iff x y).mp heq
  dsimp [shortWeierstrassCurve] at h0
  linear_combination h0

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem ultrametric_norm_one_add_eq_one_of_lt {u : K} (h : ‖u‖ < 1) :
    ‖(1 : K) + u‖ = 1 := by
  have h1 : ‖u‖ < ‖(1 : K)‖ := by simpa using h
  simpa using ultrametric_norm_add_eq_left_of_lt h1

theorem ultrametric_norm_one_sub_eq_one_of_lt {u : K} (h : ‖u‖ < 1) :
    ‖(1 : K) - u‖ = 1 := by
  rw [sub_eq_add_neg]
  exact ultrametric_norm_one_add_eq_one_of_lt (by simpa using h)

theorem ultrametric_norm_y_le_one_of_norm_x_le_one {A B x y : K}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (heq : (shortWeierstrassCurve A B).toAffine.Equation x y) (hx : ‖x‖ ≤ 1) :
    ‖y‖ ≤ 1 := by
  have hcurve := shortCurve_eq_of_affine heq
  have hx3 : ‖x ^ 3‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg x) hx
  have hAx : ‖A * x‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul hA hx (norm_nonneg x) zero_le_one).trans_eq (one_mul 1)
  have hysq : ‖y‖ ^ 2 ≤ 1 := by
    rw [← norm_pow, hcurve]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hB)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx3 hAx)
  nlinarith [norm_nonneg y]

theorem ultrametric_norm_y_sq_eq_cube_of_one_lt {A B x y : K}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (heq : (shortWeierstrassCurve A B).toAffine.Equation x y) (hx : 1 < ‖x‖) :
    ‖y‖ ^ 2 = ‖x‖ ^ 3 ∧ x ≠ 0 ∧ y ≠ 0 ∧
      ‖-x / y‖ ^ 2 = ‖x‖⁻¹ ∧ 0 < ‖-x / y‖ ∧ ‖-x / y‖ < 1 ∧ ‖-1 / y‖ = ‖-x / y‖ ^ 3 := by
  have hcurve := shortCurve_eq_of_affine heq
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hrem : ‖A * x + B‖ < ‖x ^ 3‖ := by
    have hAx : ‖A * x‖ ≤ ‖x‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg x) hA
    have hle : ‖A * x + B‖ ≤ ‖x‖ :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hAx (hB.trans hx.le))
    have hlt : ‖x‖ < ‖x‖ ^ 3 := by
      calc ‖x‖ = ‖x‖ * 1 := (mul_one _).symm
        _ < ‖x‖ * ‖x‖ ^ 2 := mul_lt_mul_of_pos_left (one_lt_pow₀ hx (by omega)) hx_pos
        _ = ‖x‖ ^ 3 := by ring
    rw [norm_pow]
    exact hle.trans_lt hlt
  have hysq : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
    rw [← norm_pow, hcurve, add_assoc]
    exact (ultrametric_norm_add_eq_left_of_lt hrem).trans (norm_pow x 3)
  have hy_pos : 0 < ‖y‖ := by
    by_contra hy0
    have h0 : ‖y‖ = 0 := le_antisymm (not_lt.mp hy0) (norm_nonneg y)
    have hx3_pos : 0 < ‖x‖ ^ 3 := pow_pos hx_pos 3
    rw [← hysq, h0] at hx3_pos
    norm_num at hx3_pos
  have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hz_sq : ‖-x / y‖ ^ 2 = ‖x‖⁻¹ := by
    rw [norm_div, norm_neg, div_pow, hysq]
    field_simp [hx_pos.ne']
  have hz_pos : 0 < ‖-x / y‖ := by
    rw [norm_div, norm_neg]
    exact div_pos hx_pos hy_pos
  have hz_lt : ‖-x / y‖ < 1 := by
    have hinv_lt : ‖x‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    rw [← hz_sq] at hinv_lt
    nlinarith [hz_pos]
  have hw_eq : ‖-1 / y‖ = ‖-x / y‖ ^ 3 := by
    have hsq : ‖-1 / y‖ ^ 2 = (‖-x / y‖ ^ 3) ^ 2 := by
      rw [norm_div, norm_neg, norm_one, div_pow, one_pow, hysq]
      have hpow : (‖-x / y‖ ^ 3) ^ 2 = (‖-x / y‖ ^ 2) ^ 3 := by ring
      rw [hpow, hz_sq, inv_pow]
      field_simp [hx_pos.ne']
    nlinarith [norm_nonneg (-1 / y), pow_nonneg (norm_nonneg (-x / y)) 3, hsq]
  exact ⟨hysq, hx_ne, hy_ne, hz_sq, hz_pos, hz_lt, hw_eq⟩

/-- Ultrametric formal disk of radius `r` around infinity on `y² = x³ + A x + B`. -/
def inUltrametricFormalDisk (A B : K) (r : ℝ)
    (P : (shortWeierstrassCurve A B).toAffine.Point) : Prop :=
  P = 0 ∨ ∃ x y h, P = Affine.Point.some x y h ∧ 1 < ‖x‖ ∧ ‖shortPointZ P‖ ≤ r

theorem ultrametricFormalDisk_add [DecidableEq K] [CharZero K] {A B : K} {r : ℝ}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {P₁ P₂ : (shortWeierstrassCurve A B).toAffine.Point}
    (hP₁ : inUltrametricFormalDisk A B r P₁) (hP₂ : inUltrametricFormalDisk A B r P₂) :
    inUltrametricFormalDisk A B r (P₁ + P₂) ∧
      ‖shortPointZ (P₁ + P₂) - (shortPointZ P₁ + shortPointZ P₂)‖ ≤ r ^ 5 := by
  rcases hP₁ with rfl | ⟨x₁, y₁, h₁, rfl, hx₁_gt, hz₁_le⟩
  · simp [hP₂, pow_nonneg hr0]
  rcases hP₂ with rfl | ⟨x₂, y₂, h₂, rfl, hx₂_gt, hz₂_le⟩
  · refine ⟨Or.inr ⟨x₁, y₁, h₁, by simp, hx₁_gt, by simpa using hz₁_le⟩, ?_⟩
    simp [pow_nonneg hr0]
  obtain ⟨_, hx₁_ne, hy₁_ne, _, _, _, hw₁_eq⟩ :=
    ultrametric_norm_y_sq_eq_cube_of_one_lt hA hB h₁.1 hx₁_gt
  obtain ⟨_, hx₂_ne, hy₂_ne, _, _, _, hw₂_eq⟩ :=
    ultrametric_norm_y_sq_eq_cube_of_one_lt hA hB h₂.1 hx₂_gt
  set z₁ := -x₁ / y₁
  set w₁ := -1 / y₁
  set z₂ := -x₂ / y₂
  set w₂ := -1 / y₂
  have hz₁_r : ‖z₁‖ ≤ r := hz₁_le
  have hz₂_r : ‖z₂‖ ≤ r := hz₂_le
  have hw₁_r : ‖w₁‖ ≤ r ^ 3 := by
    rw [hw₁_eq]
    exact pow_le_pow_left₀ (norm_nonneg z₁) hz₁_r 3
  have hw₂_r : ‖w₂‖ ≤ r ^ 3 := by
    rw [hw₂_eq]
    exact pow_le_pow_left₀ (norm_nonneg z₂) hz₂_r 3
  have hr_pow_lt : ∀ {n : ℕ}, 1 ≤ n → r ^ n < 1 := fun {n} hn ↦
    pow_lt_one₀ hr0 hr1 (by omega)
  have hr6_le_r4 : r ^ 6 ≤ r ^ 4 := by
    have hr2 : r ^ 2 ≤ 1 := (hr_pow_lt (by omega : 1 ≤ 2)).le
    calc r ^ 6 = r ^ 4 * r ^ 2 := by ring
      _ ≤ r ^ 4 * 1 := mul_le_mul_of_nonneg_left hr2 (pow_nonneg hr0 4)
      _ = r ^ 4 := mul_one _
  have hr6_le_r2 : r ^ 6 ≤ r ^ 2 := by
    have hr4 : r ^ 4 ≤ 1 := (hr_pow_lt (by omega : 1 ≤ 4)).le
    calc r ^ 6 = r ^ 2 * r ^ 4 := by ring
      _ ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left hr4 (pow_nonneg hr0 2)
      _ = r ^ 2 := mul_one _
  have hr7_le_r5 : r ^ 7 ≤ r ^ 5 := by
    have hr2 : r ^ 2 ≤ 1 := (hr_pow_lt (by omega : 1 ≤ 2)).le
    calc r ^ 7 = r ^ 5 * r ^ 2 := by ring
      _ ≤ r ^ 5 * 1 := mul_le_mul_of_nonneg_left hr2 (pow_nonneg hr0 5)
      _ = r ^ 5 := mul_one _
  have hr5_le_r : r ^ 5 ≤ r := by
    have hr4 : r ^ 4 ≤ 1 := (hr_pow_lt (by omega : 1 ≤ 4)).le
    calc r ^ 5 = r * r ^ 4 := by ring
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left hr4 hr0
      _ = r := mul_one _
  -- Bound `den_lam = 1 - A z₁ (w₂ + w₁) - B (w₂² + w₂ w₁ + w₁²)`.
  have hden_rem : ‖A * z₁ * (w₂ + w₁) + B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)‖ < 1 := by
    have h1 : ‖A * z₁ * (w₂ + w₁)‖ ≤ r ^ 4 := by
      rw [norm_mul, norm_mul]
      have hw_sum : ‖w₂ + w₁‖ ≤ r ^ 3 :=
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw₂_r hw₁_r)
      calc ‖A‖ * ‖z₁‖ * ‖w₂ + w₁‖
          ≤ 1 * r * r ^ 3 := mul_le_mul
            (mul_le_mul hA hz₁_r (norm_nonneg z₁) zero_le_one) hw_sum
            (norm_nonneg _) (by positivity)
        _ = r ^ 4 := by ring
    have h2 : ‖B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)‖ ≤ r ^ 6 := by
      rw [norm_mul]
      have hw_q : ‖w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2‖ ≤ r ^ 6 := by
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [norm_pow]
            exact (pow_le_pow_left₀ (norm_nonneg w₂) hw₂_r 2).trans_eq (by ring)
          · rw [norm_mul]
            exact (mul_le_mul hw₂_r hw₁_r (norm_nonneg w₁) (pow_nonneg hr0 3)).trans_eq (by ring)
        · rw [norm_pow]
          exact (pow_le_pow_left₀ (norm_nonneg w₁) hw₁_r 2).trans_eq (by ring)
      calc ‖B‖ * ‖w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2‖
          ≤ 1 * r ^ 6 := mul_le_mul hB hw_q (norm_nonneg _) zero_le_one
        _ = r ^ 6 := one_mul _
    exact ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le h1 (h2.trans hr6_le_r4))).trans_lt (hr_pow_lt (by omega : 1 ≤ 4))
  have hden_lam_norm : ‖1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)‖ = 1 := by
    have hrew : 1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2) =
        1 - (A * z₁ * (w₂ + w₁) + B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)) := by ring
    rw [hrew]
    exact ultrametric_norm_one_sub_eq_one_of_lt hden_rem
  have hden_lam_ne : 1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hden_lam_norm
    norm_num at hden_lam_norm
  set lam := vietaSlope A B z₁ w₁ z₂ w₂
  set nu := vietaIntercept A B z₁ w₁ z₂ w₂
  have hlam_le : ‖lam‖ ≤ r ^ 2 := by
    change ‖(z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2) /
      (1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2))‖ ≤ r ^ 2
    rw [norm_div, hden_lam_norm, div_one]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z₂) hz₂_r 2
        · rw [norm_mul]; exact (mul_le_mul hz₂_r hz₁_r (norm_nonneg z₁) hr0).trans_eq (by ring)
      · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z₁) hz₁_r 2
    · rw [norm_mul, norm_pow]
      have hw2_sq : ‖w₂‖ ^ 2 ≤ r ^ 6 :=
        (pow_le_pow_left₀ (norm_nonneg w₂) hw₂_r 2).trans_eq (by ring)
      exact (mul_le_mul hA hw2_sq (by positivity) zero_le_one).trans (by linarith)
  have hc3_rem : ‖A * lam ^ 2 + B * lam ^ 3‖ < 1 := by
    have h1 : ‖A * lam ^ 2‖ ≤ r ^ 4 := by
      rw [norm_mul, norm_pow]
      have hl2 : ‖lam‖ ^ 2 ≤ r ^ 4 :=
        (pow_le_pow_left₀ (norm_nonneg lam) hlam_le 2).trans_eq (by ring)
      exact (mul_le_mul hA hl2 (by positivity) zero_le_one).trans_eq (one_mul _)
    have h2 : ‖B * lam ^ 3‖ ≤ r ^ 6 := by
      rw [norm_mul, norm_pow]
      have hl3 : ‖lam‖ ^ 3 ≤ r ^ 6 :=
        (pow_le_pow_left₀ (norm_nonneg lam) hlam_le 3).trans_eq (by ring)
      exact (mul_le_mul hB hl3 (by positivity) zero_le_one).trans_eq (one_mul _)
    exact ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le h1 (h2.trans hr6_le_r4))).trans_lt (hr_pow_lt (by omega : 1 ≤ 4))
  have hc3_norm : ‖1 + A * lam ^ 2 + B * lam ^ 3‖ = 1 := by
    rw [add_assoc]
    exact ultrametric_norm_one_add_eq_one_of_lt hc3_rem
  have hc3_ne : 1 + A * lam ^ 2 + B * lam ^ 3 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc3_norm; norm_num at hc3_norm
  have hnu_le : ‖nu‖ ≤ r ^ 3 := by
    change ‖w₁ - lam * z₁‖ ≤ r ^ 3
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw₁_r ?_)
    rw [norm_neg, norm_mul]
    exact (mul_le_mul hlam_le hz₁_r (norm_nonneg z₁) (pow_nonneg hr0 2)).trans_eq (by ring)
  have hnu_unit_ne : 1 - B * nu ^ 2 ≠ 0 := by
    have hrem : ‖B * nu ^ 2‖ < 1 := by
      rw [norm_mul, norm_pow]
      have hn2 : ‖nu‖ ^ 2 ≤ r ^ 6 :=
        (pow_le_pow_left₀ (norm_nonneg nu) hnu_le 2).trans_eq (by ring)
      exact ((mul_le_mul hB hn2 (by positivity) zero_le_one).trans_eq (one_mul _)).trans_lt
        (hr_pow_lt (by omega : 1 ≤ 6))
    have hn1 := ultrametric_norm_one_sub_eq_one_of_lt hrem
    intro h0; rw [h0, norm_zero] at hn1; norm_num at hn1
  obtain ⟨herr_eq, hw3_eq, hne_zw⟩ :=
    shortPointZW_add_vieta h₁ h₂ hx₁_ne hx₂_ne hy₁_ne hy₂_ne hden_lam_ne hc3_ne hnu_unit_ne
  set P₃ := Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂
  have herr_le : ‖shortPointZ P₃ - (z₁ + z₂)‖ ≤ r ^ 5 := by
    rw [herr_eq, norm_div, hc3_norm, div_one]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_mul, norm_mul]
      have h2 : ‖(2 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 2
      have h2A : ‖(2 : K)‖ * ‖A‖ ≤ 1 :=
        (mul_le_mul h2 hA (norm_nonneg A) zero_le_one).trans_eq (one_mul 1)
      have h2Al : ‖(2 : K)‖ * ‖A‖ * ‖lam‖ ≤ r ^ 2 :=
        (mul_le_mul h2A hlam_le (norm_nonneg lam) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul h2Al hnu_le (norm_nonneg nu) (pow_nonneg hr0 2)).trans_eq (by ring)
    · rw [norm_mul, norm_mul, norm_mul, norm_pow]
      have h3 : ‖(3 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 3
      have h3B : ‖(3 : K)‖ * ‖B‖ ≤ 1 :=
        (mul_le_mul h3 hB (norm_nonneg B) zero_le_one).trans_eq (one_mul 1)
      have hl2 : ‖lam‖ ^ 2 ≤ r ^ 4 :=
        (pow_le_pow_left₀ (norm_nonneg lam) hlam_le 2).trans_eq (by ring)
      have h3Bl2 : ‖(3 : K)‖ * ‖B‖ * ‖lam‖ ^ 2 ≤ r ^ 4 :=
        (mul_le_mul h3B hl2 (by positivity) zero_le_one).trans_eq (one_mul _)
      exact ((mul_le_mul h3Bl2 hnu_le (norm_nonneg nu) (pow_nonneg hr0 4)).trans_eq
        (by ring)).trans hr7_le_r5
  have hz3_le : ‖shortPointZ P₃‖ ≤ r := by
    have hsplit : shortPointZ P₃ = (shortPointZ P₃ - (z₁ + z₂)) + (z₁ + z₂) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (herr_le.trans hr5_le_r) ?_)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz₁_r hz₂_r)
  have hw3_le : ‖shortPointW P₃‖ ≤ r ^ 3 := by
    rw [hw3_eq, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_mul hlam_le hz3_le (norm_nonneg _) (pow_nonneg hr0 2)).trans_eq (by ring)
    · rw [norm_neg]; exact hnu_le
  refine ⟨?_, herr_le⟩
  cases hP₃ : P₃ with
  | zero => exact Or.inl rfl
  | some x₃ y₃ h₃ =>
    right
    refine ⟨x₃, y₃, h₃, rfl, ?_, ?_⟩
    · have hne0 : P₃ ≠ 0 := by rw [hP₃]; intro h0; cases h0
      have hw3_ne : shortPointW P₃ ≠ 0 := (hne_zw hne0).2
      rw [hP₃] at hw3_ne hw3_le
      dsimp only [shortPointW] at hw3_ne hw3_le
      have hy3_ne : y₃ ≠ 0 := by
        intro hy0; rw [hy0, div_zero] at hw3_ne; exact hw3_ne rfl
      have hw3_lt1 : ‖-1 / y₃‖ < 1 := hw3_le.trans_lt (hr_pow_lt (by omega : 1 ≤ 3))
      rw [norm_div, norm_neg, norm_one] at hw3_lt1
      have hy3_pos : 0 < ‖y₃‖ := norm_pos_iff.mpr hy3_ne
      have hy3_gt1 : 1 < ‖y₃‖ := by
        have h1 : (1 : ℝ) < 1 * ‖y₃‖ := (div_lt_iff₀ hy3_pos).mp hw3_lt1
        linarith
      by_contra hx3_le1
      exact not_le_of_gt hy3_gt1
        (ultrametric_norm_y_le_one_of_norm_x_le_one hA hB h₃.1 (not_lt.mp hx3_le1))
    · rw [← hP₃]
      exact hz3_le

theorem ultrametricFormalDisk_nsmul [DecidableEq K] [CharZero K] {A B : K} {r : ℝ}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {P : (shortWeierstrassCurve A B).toAffine.Point}
    (hP : inUltrametricFormalDisk A B r P) (k : ℕ) :
    inUltrametricFormalDisk A B r (k • P) ∧
      ‖shortPointZ (k • P) - (k : K) * shortPointZ P‖ ≤ r ^ 5 := by
  induction k with
  | zero =>
    refine ⟨Or.inl (zero_nsmul P), ?_⟩
    simp [pow_nonneg hr0]
  | succ k ih =>
    rw [succ_nsmul]
    obtain ⟨hdisk, herr⟩ := ultrametricFormalDisk_add hA hB hr0 hr1 ih.1 hP
    refine ⟨hdisk, ?_⟩
    have hsplit : shortPointZ (k • P + P) - ((k + 1 : ℕ) : K) * shortPointZ P =
        (shortPointZ (k • P + P) - (shortPointZ (k • P) + shortPointZ P)) +
          (shortPointZ (k • P) - (k : K) * shortPointZ P) := by
      push_cast
      ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le herr ih.2)

/-- **Unified Ultrametric Lutz–Vieta Torsion Inequality**:
On `y² = x³ + A x + B` over any ultrametric normed field `K` (`[CharZero K]`) with `‖A‖ ≤ 1` and
`‖B‖ ≤ 1`, every point `P = (x, y)` satisfying `1 < ‖x‖` and `ℓ • P = 0` (`ℓ : ℕ`) obeys
`‖x‖ ^ 2 * ‖(ℓ : K)‖ ≤ 1`. -/
theorem ultrametric_torsion_norm_sq_mul_natCast_le_one [DecidableEq K] [CharZero K]
    {A B x y : K} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (h : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    (hx : 1 < ‖x‖) {ℓ : ℕ} (htors : ℓ • Affine.Point.some x y h = 0) :
    ‖x‖ ^ 2 * ‖(ℓ : K)‖ ≤ 1 := by
  obtain ⟨_, _, _, hz_sq, hz_pos, hz_lt, _⟩ :=
    ultrametric_norm_y_sq_eq_cube_of_one_lt hA hB h.1 hx
  set P := Affine.Point.some x y h
  set r := ‖shortPointZ P‖
  have hr_eq : r = ‖-x / y‖ := rfl
  have hr_pos : 0 < r := hz_pos
  have hr_lt : r < 1 := hz_lt
  have hdisk : inUltrametricFormalDisk A B r P :=
    Or.inr ⟨x, y, h, rfl, hx, le_rfl⟩
  have hnsmul := (ultrametricFormalDisk_nsmul hA hB hr_pos.le hr_lt hdisk ℓ).2
  rw [htors, shortPointZ_zero, zero_sub, norm_neg, norm_mul] at hnsmul
  have hl_le : ‖(ℓ : K)‖ ≤ r ^ 4 := by
    have hmul : ‖(ℓ : K)‖ * r ≤ r ^ 4 * r := by
      calc ‖(ℓ : K)‖ * r ≤ r ^ 5 := hnsmul
        _ = r ^ 4 * r := by ring
    exact le_of_mul_le_mul_right hmul hr_pos
  have hr4 : r ^ 4 = (‖x‖ ^ 2)⁻¹ := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (‖x‖⁻¹) ^ 2 := by rw [hr_eq, hz_sq]
      _ = (‖x‖ ^ 2)⁻¹ := by rw [inv_pow]
  rw [hr4] at hl_le
  have hx2_pos : 0 < ‖x‖ ^ 2 := pow_pos (zero_lt_one.trans hx) 2
  calc ‖x‖ ^ 2 * ‖(ℓ : K)‖
      ≤ ‖x‖ ^ 2 * (‖x‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hl_le hx2_pos.le
    _ = 1 := mul_inv_cancel₀ hx2_pos.ne'

/-- **Ultrametric `ℓ`-Torsion Integrality Away from `ℓ` (`‖(ℓ : K)‖ = 1`)**:
Whenever `‖A‖ ≤ 1`, `‖B‖ ≤ 1`, and `‖(ℓ : K)‖ = 1`, every affine `ℓ`-torsion point `P = (x, y)`
on `y² = x³ + A x + B` satisfies `‖x‖ ≤ 1` and `‖y‖ ≤ 1`. -/
theorem ultrametric_torsion_norm_le_one_of_norm_natCast_eq_one [DecidableEq K] [CharZero K]
    {A B x y : K} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (h : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    {ℓ : ℕ} (hℓ : ‖(ℓ : K)‖ = 1) (htors : ℓ • Affine.Point.some x y h = 0) :
    ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 := by
  have hx_le : ‖x‖ ≤ 1 := by
    by_contra hx_gt
    have hx1 : 1 < ‖x‖ := not_le.mp hx_gt
    have hbound := ultrametric_torsion_norm_sq_mul_natCast_le_one hA hB h hx1 htors
    rw [hℓ, mul_one] at hbound
    nlinarith
  exact ⟨hx_le, ultrametric_norm_y_le_one_of_norm_x_le_one hA hB h.1 hx_le⟩

/-- **Ultrametric `ℓ`-adic Lutz Torsion Bound (`‖(ℓ : K)‖ = ℓ⁻¹`)**:
Whenever `‖A‖ ≤ 1`, `‖B‖ ≤ 1`, `1 ≤ ℓ`, and `‖(ℓ : K)‖ = (ℓ : ℝ)⁻¹` (as in `ℂ_[ℓ]`), every affine
`ℓ`-torsion point `P = (x, y)` on `y² = x³ + A x + B` satisfies `‖x‖ ^ 2 ≤ (ℓ : ℝ)` and
`‖y‖ ^ 4 ≤ (ℓ : ℝ) ^ 3`. -/
theorem ultrametric_torsion_norm_bound_of_norm_natCast_inv [DecidableEq K] [CharZero K]
    {A B x y : K} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (h : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ_norm : ‖(ℓ : K)‖ = ((ℓ : ℝ))⁻¹)
    (htors : ℓ • Affine.Point.some x y h = 0) :
    ‖x‖ ^ 2 ≤ (ℓ : ℝ) ∧ ‖y‖ ^ 4 ≤ (ℓ : ℝ) ^ 3 := by
  have hℓ_real1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := zero_lt_one.trans_le hℓ_real1
  by_cases hx1 : 1 < ‖x‖
  · have hbound := ultrametric_torsion_norm_sq_mul_natCast_le_one hA hB h hx1 htors
    rw [hℓ_norm] at hbound
    have hx2 : ‖x‖ ^ 2 ≤ (ℓ : ℝ) := by
      calc ‖x‖ ^ 2 = (‖x‖ ^ 2 * ((ℓ : ℝ))⁻¹) * (ℓ : ℝ) := by field_simp [hℓ_pos.ne']
        _ ≤ 1 * (ℓ : ℝ) := mul_le_mul_of_nonneg_right hbound hℓ_pos.le
        _ = (ℓ : ℝ) := one_mul _
    obtain ⟨hysq, _, _, _, _, _, _⟩ :=
      ultrametric_norm_y_sq_eq_cube_of_one_lt hA hB h.1 hx1
    have hy4 : ‖y‖ ^ 4 ≤ (ℓ : ℝ) ^ 3 := by
      calc ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 := by ring
        _ = (‖x‖ ^ 3) ^ 2 := by rw [hysq]
        _ = (‖x‖ ^ 2) ^ 3 := by ring
        _ ≤ (ℓ : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hx2 3
    exact ⟨hx2, hy4⟩
  · have hx_le1 : ‖x‖ ≤ 1 := not_lt.mp hx1
    have hy_le1 : ‖y‖ ≤ 1 := ultrametric_norm_y_le_one_of_norm_x_le_one hA hB h.1 hx_le1
    refine ⟨(pow_le_one₀ (norm_nonneg x) hx_le1).trans hℓ_real1,
      (pow_le_one₀ (norm_nonneg y) hy_le1).trans (one_le_pow₀ hℓ_real1)⟩

end UltrametricFormalDiskTorsion

/-! ### 2.3 Adelic Rational Integrality via `ℂ_[q]` Ultrametric Norms -/

section AdelicRationalIntegrality

/-- Bézout ultrametric unit lemma: in any ultrametric normed field `K`, if `‖(q : K)‖ < 1` and
`Nat.Coprime q m`, then `‖(m : K)‖ = 1`. -/
theorem ultrametric_norm_natCast_eq_one_of_coprime {K : Type*} [NormedField K]
    [IsUltrametricDist K] {q m : ℕ} (hq : ‖(q : K)‖ < 1) (hcop : Nat.Coprime q m) :
    ‖(m : K)‖ = 1 := by
  apply le_antisymm (IsUltrametricDist.norm_natCast_le_one K m)
  have hbez : ((Nat.gcd q m : ℕ) : ℤ) = (q : ℤ) * Nat.gcdA q m + (m : ℤ) * Nat.gcdB q m := by
    simpa using Nat.gcd_eq_gcd_ab q m
  rw [hcop.gcd_eq_one] at hbez
  have hcast : (1 : K) = (q : K) * (Nat.gcdA q m : K) + (m : K) * (Nat.gcdB q m : K) := by
    have h0 := congrArg (Int.cast (R := K)) hbez
    simpa using h0
  have h1 : (1 : ℝ) ≤ max (‖(q : K)‖ * ‖(Nat.gcdA q m : K)‖)
      (‖(m : K)‖ * ‖(Nat.gcdB q m : K)‖) := by
    have hn : ‖(1 : K)‖ = 1 := norm_one
    rw [← hn, hcast]
    simpa only [norm_mul] using
      IsUltrametricDist.norm_add_le_max ((q : K) * (Nat.gcdA q m : K))
        ((m : K) * (Nat.gcdB q m : K))
  have hA_le : ‖(q : K)‖ * ‖(Nat.gcdA q m : K)‖ ≤ ‖(q : K)‖ :=
    mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K _)
  have hB_le : ‖(m : K)‖ * ‖(Nat.gcdB q m : K)‖ ≤ ‖(m : K)‖ :=
    mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K _)
  have hmax : (1 : ℝ) ≤ max ‖(q : K)‖ ‖(m : K)‖ :=
    h1.trans (max_le_max hA_le hB_le)
  rcases max_choice ‖(q : K)‖ ‖(m : K)‖ with hm | hm
  · rw [hm] at hmax
    exact (not_lt_of_ge hmax hq).elim
  · rwa [hm] at hmax

theorem padicComplex_norm_natCast_eq_padic (q : ℕ) [Fact q.Prime] (m : ℕ) :
    ‖(m : ℂ_[q])‖ = ‖(m : ℚ_[q])‖ := by
  have hmap : (m : ℂ_[q]) = algebraMap ℚ_[q] ℂ_[q] (m : ℚ_[q]) := by simp
  rw [hmap, norm_algebraMap']

theorem padicComplex_norm_self (q : ℕ) [Fact q.Prime] :
    ‖(q : ℂ_[q])‖ = ((q : ℝ))⁻¹ := by
  rw [padicComplex_norm_natCast_eq_padic, Padic.norm_p]

theorem padicComplex_norm_lt_one (q : ℕ) [Fact q.Prime] :
    ‖(q : ℂ_[q])‖ < 1 := by
  rw [padicComplex_norm_natCast_eq_padic]
  exact Padic.norm_p_lt_one

theorem padicComplex_norm_prime_eq_one_of_ne {q ℓ : ℕ} [hq : Fact q.Prime]
    (hℓ : Nat.Prime ℓ) (hne : q ≠ ℓ) :
    ‖(ℓ : ℂ_[q])‖ = 1 := by
  have hcop : Nat.Coprime q ℓ :=
    (hq.out.coprime_iff_not_dvd).mpr fun hdvd ↦ by
      rcases (Nat.dvd_prime hℓ).mp hdvd with h1 | h2
      · exact hq.out.ne_one h1
      · exact hne h2
  exact ultrametric_norm_natCast_eq_one_of_coprime (padicComplex_norm_lt_one q) hcop

/-- **Adelic Rational Integrality Criterion**:
If `r : ℚ` has `‖(r : ℂ_[q])‖ ≤ 1` for every prime `q`, then `r.den = 1` (hence `(r.num : ℚ) = r`). -/
theorem rat_den_eq_one_of_forall_padicComplex_norm_le_one {r : ℚ}
    (h : ∀ (q : ℕ) [Fact q.Prime], ‖(r : ℂ_[q])‖ ≤ 1) :
    r.den = 1 := by
  by_contra hden
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hden
  let _ : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨k, hk⟩ := hq_dvd
  have hcop_den : Nat.Coprime r.den r.num.natAbs := r.reduced.symm
  have hcop_q : Nat.Coprime q r.num.natAbs := by
    refine Nat.Coprime.coprime_dvd_left ?_ hcop_den
    exact ⟨k, hk⟩
  have hnum_norm : ‖(r.num : ℂ_[q])‖ = 1 := by
    have hnat : ‖(r.num.natAbs : ℂ_[q])‖ = 1 :=
      ultrametric_norm_natCast_eq_one_of_coprime (padicComplex_norm_lt_one q) hcop_q
    rcases Int.natAbs_eq r.num with hpos | hneg
    · have hc : (r.num : ℂ_[q]) = (r.num.natAbs : ℂ_[q]) := by
        have h0 := congrArg (Int.cast (R := ℂ_[q])) hpos
        simpa using h0
      rw [hc, hnat]
    · have hc : (r.num : ℂ_[q]) = -(r.num.natAbs : ℂ_[q]) := by
        have h0 := congrArg (Int.cast (R := ℂ_[q])) hneg
        simpa using h0
      rw [hc, norm_neg, hnat]
  have hrat_eq : (r.num : ℂ_[q]) = (r : ℂ_[q]) * (q : ℂ_[q]) * (k : ℂ_[q]) := by
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
    have hq_rat : (r.num : ℚ) = r * (r.den : ℚ) := by
      have hd := Rat.num_div_den r
      exact (div_eq_iff hden_ne).mp hd
    have hc := congrArg (Rat.cast (K := ℂ_[q])) hq_rat
    rw [hk] at hc
    push_cast at hc
    simpa only [mul_assoc] using hc
  have hlt1 : ‖(r.num : ℂ_[q])‖ < 1 := by
    rw [hrat_eq, norm_mul, norm_mul]
    have hr_le : ‖(r : ℂ_[q])‖ ≤ 1 := h q
    have hk_le : ‖(k : ℂ_[q])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℂ_[q] k
    have hq_lt : ‖(q : ℂ_[q])‖ < 1 := padicComplex_norm_lt_one q
    have h1 : ‖(r : ℂ_[q])‖ * ‖(q : ℂ_[q])‖ ≤ ‖(q : ℂ_[q])‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hr_le
    calc ‖(r : ℂ_[q])‖ * ‖(q : ℂ_[q])‖ * ‖(k : ℂ_[q])‖
        ≤ ‖(q : ℂ_[q])‖ * 1 := mul_le_mul h1 hk_le (norm_nonneg _) (norm_nonneg _)
      _ = ‖(q : ℂ_[q])‖ := mul_one _
      _ < 1 := hq_lt
  rw [hnum_norm] at hlt1
  exact lt_irrefl (1 : ℝ) hlt1

end AdelicRationalIntegrality

/-! ### 2.4 Archimedean Formal-Disk Invariance and Polynomial `ℓ⁴` Torsion Bound -/

section ArchimedeanFormalDiskTorsion

variable {K : Type*} [NormedField K]

theorem archimedean_norm_y_sq_bounds_of_ge {A B x y : K}
    (heq : (shortWeierstrassCurve A B).toAffine.Equation x y)
    {M : ℝ} (hM1 : 1 ≤ M) (hMA : ‖A‖ ≤ M) (hMB : ‖B‖ ≤ M) (hx : 4 * M ≤ ‖x‖) :
    (1 / 2 : ℝ) * ‖x‖ ^ 3 ≤ ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ 2 * ‖x‖ ^ 3 ∧
      x ≠ 0 ∧ y ≠ 0 ∧ ‖-x / y‖ ^ 2 ≤ 2 / ‖x‖ ∧ ‖-1 / y‖ ≤ 4 * ‖-x / y‖ ^ 3 := by
  have hcurve : y ^ 2 = x ^ 3 + A * x + B := by
    have h0 := ((shortWeierstrassCurve A B).toAffine.equation_iff x y).mp heq
    dsimp [shortWeierstrassCurve] at h0
    linear_combination h0
  have hx4 : 4 ≤ ‖x‖ := by linarith
  have hx_pos : 0 < ‖x‖ := by linarith
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hrem : ‖A * x + B‖ ≤ (1 / 2 : ℝ) * ‖x‖ ^ 3 := by
    have h1 : ‖A * x + B‖ ≤ ‖A‖ * ‖x‖ + ‖B‖ := by
      calc ‖A * x + B‖ ≤ ‖A * x‖ + ‖B‖ := norm_add_le _ _
        _ = ‖A‖ * ‖x‖ + ‖B‖ := by rw [norm_mul]
    have h2 : ‖A‖ * ‖x‖ + ‖B‖ ≤ M * ‖x‖ + M := by nlinarith [norm_nonneg A, norm_nonneg B]
    have h3 : M * ‖x‖ + M ≤ (1 / 2 : ℝ) * ‖x‖ ^ 3 := by
      have hMx : M ≤ ‖x‖ / 4 := by linarith
      have hx_sq : 16 ≤ ‖x‖ ^ 2 := by nlinarith
      nlinarith
    exact h1.trans (h2.trans h3)
  have hlo : (1 / 2 : ℝ) * ‖x‖ ^ 3 ≤ ‖y‖ ^ 2 := by
    have htri : ‖x ^ 3‖ ≤ ‖x ^ 3 + (A * x + B)‖ + ‖A * x + B‖ := by
      calc ‖x ^ 3‖ = ‖(x ^ 3 + (A * x + B)) - (A * x + B)‖ := by
            rw [add_sub_cancel_right]
        _ ≤ ‖x ^ 3 + (A * x + B)‖ + ‖A * x + B‖ := norm_sub_le _ _
    have hy2 : ‖y‖ ^ 2 = ‖x ^ 3 + (A * x + B)‖ := by
      rw [← norm_pow y 2, hcurve, add_assoc]
    rw [norm_pow] at htri
    linarith
  have hhi : ‖y‖ ^ 2 ≤ 2 * ‖x‖ ^ 3 := by
    have htri := norm_add_le (x ^ 3) (A * x + B)
    have hy2 : ‖y‖ ^ 2 = ‖x ^ 3 + (A * x + B)‖ := by
      rw [← norm_pow y 2, hcurve, add_assoc]
    rw [norm_pow] at htri
    linarith
  have hy_pos : 0 < ‖y‖ := by
    by_contra hy0
    have h0 : ‖y‖ = 0 := le_antisymm (not_lt.mp hy0) (norm_nonneg y)
    have hpos : 0 < (1 / 2 : ℝ) * ‖x‖ ^ 3 := by positivity
    rw [h0] at hlo
    nlinarith
  have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hz_hi : ‖-x / y‖ ^ 2 ≤ 2 / ‖x‖ := by
    rw [norm_div, norm_neg, div_pow, div_le_div_iff₀ (pow_pos hy_pos 2) hx_pos]
    nlinarith
  have hz_lo : 1 / (2 * ‖x‖) ≤ ‖-x / y‖ ^ 2 := by
    rw [norm_div, norm_neg, div_pow, div_le_div_iff₀ (by positivity) (pow_pos hy_pos 2)]
    nlinarith
  have hw_le : ‖-1 / y‖ ≤ 4 * ‖-x / y‖ ^ 3 := by
    have h2x_cube : (1 : ℝ) ≤ (2 * ‖x‖) ^ 3 * (‖-x / y‖ ^ 2) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (2 * ‖x‖) * ‖-x / y‖ ^ 2 := by
        have hpos2x : 0 < 2 * ‖x‖ := by positivity
        have h0 := (div_le_iff₀ hpos2x).mp hz_lo
        linarith
      have hpow : (1 : ℝ) ^ 3 ≤ ((2 * ‖x‖) * ‖-x / y‖ ^ 2) ^ 3 :=
        pow_le_pow_left₀ zero_le_one h1 3
      simpa only [one_pow, mul_pow] using hpow
    have hsq : ‖-1 / y‖ ^ 2 ≤ (4 * ‖-x / y‖ ^ 3) ^ 2 := by
      rw [norm_div, norm_neg, norm_one, div_pow, one_pow]
      have hw_hi : 1 / ‖y‖ ^ 2 ≤ 2 / ‖x‖ ^ 3 := by
        rw [div_le_div_iff₀ (pow_pos hy_pos 2) (pow_pos hx_pos 3)]
        nlinarith
      have h2x_eq : 2 / ‖x‖ ^ 3 = 16 / (2 * ‖x‖) ^ 3 := by
        field_simp [hx_pos.ne']
        ring
      have h16 : 16 / (2 * ‖x‖) ^ 3 ≤ (4 * ‖-x / y‖ ^ 3) ^ 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 * ‖x‖) ^ 3)]
        have hrew : (4 * ‖-x / y‖ ^ 3) ^ 2 * (2 * ‖x‖) ^ 3 =
            16 * ((2 * ‖x‖) ^ 3 * (‖-x / y‖ ^ 2) ^ 3) := by ring
        rw [hrew]
        linarith
      exact hw_hi.trans (h2x_eq.le.trans h16)
    nlinarith [norm_nonneg (-1 / y), pow_nonneg (norm_nonneg (-x / y)) 3, hsq]
  exact ⟨hlo, hhi, hx_ne, hy_ne, hz_hi, hw_le⟩

/-- Archimedean formal disk predicate on `y² = x³ + A x + B`: either `O` or `(x, y)` with
`‖x‖ ≥ 4 M` and `‖z(P)‖ ≤ R`. -/
def inArchimedeanFormalDisk (A B : K) (M R : ℝ)
    (P : (shortWeierstrassCurve A B).toAffine.Point) : Prop :=
  P = 0 ∨ ∃ x y h, P = Affine.Point.some x y h ∧ 4 * M ≤ ‖x‖ ∧ ‖shortPointZ P‖ ≤ R

theorem norm_one_sub_ge_half_of_le_half {δ : K} (h : ‖δ‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ ‖1 - δ‖ := by
  have htri : ‖(1 : K)‖ ≤ ‖1 - δ‖ + ‖δ‖ := by
    calc ‖(1 : K)‖ = ‖(1 - δ) + δ‖ := by rw [sub_add_cancel]
      _ ≤ ‖1 - δ‖ + ‖δ‖ := norm_add_le _ _
  rw [norm_one] at htri
  linarith

theorem norm_one_add_ge_half_of_le_half {δ : K} (h : ‖δ‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ ‖1 + δ‖ := by
  have htri : ‖(1 : K)‖ ≤ ‖1 + δ‖ + ‖δ‖ := by
    calc ‖(1 : K)‖ = ‖(1 + δ) - δ‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖1 + δ‖ + ‖δ‖ := norm_sub_le _ _
  rw [norm_one] at htri
  linarith

theorem archimedean_vieta_real_bounds {M R : ℝ} (hM1 : 1 ≤ M) (hR0 : 0 ≤ R)
    (hRM : M * R ≤ 1 / 100) :
    8 * (M * R) * R ^ 3 + 48 * (M * R) * R ^ 5 ≤ 1 / 2 ∧
      16 * (M * R) * R ^ 3 ≤ 1 ∧
      64 * (M * R) * R ^ 3 + 512 * (M * R) * R ^ 5 ≤ 1 / 2 ∧
      144 * (M * R) * R ^ 5 ≤ 1 / 2 ∧
      2304 * R ^ 2 ≤ 8 ∧
      20 * R ^ 3 * (16 * M ^ 2) < 1 := by
  have hR1 : R ≤ 1 / 100 := by nlinarith
  have hR2 : R ^ 2 ≤ 1 / 10000 := by nlinarith
  have hR3 : R ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hR5 : R ^ 5 ≤ 1 / 1000000 := by nlinarith
  refine ⟨by nlinarith [pow_nonneg hR0 3, pow_nonneg hR0 5],
    by nlinarith [pow_nonneg hR0 3],
    by nlinarith [pow_nonneg hR0 3, pow_nonneg hR0 5],
    by nlinarith [pow_nonneg hR0 5],
    by linarith,
    ?_⟩
  have hMR2 : (M * R) ^ 2 ≤ 1 / 10000 := by nlinarith [mul_nonneg (zero_le_one.trans hM1) hR0]
  have h1 : 320 * (M * R) ^ 2 * R < 1 := by nlinarith [sq_nonneg (M * R)]
  have h2 : 20 * R ^ 3 * (16 * M ^ 2) = 320 * (M * R) ^ 2 * R := by ring
  linarith

theorem archimedeanFormalDisk_vieta_step [DecidableEq K] [CharZero K] {A B : K} {M R : ℝ}
    (hM1 : 1 ≤ M) (hMA : ‖A‖ ≤ M) (hMB : ‖B‖ ≤ M) (hR0 : 0 ≤ R) (hRM : M * R ≤ 1 / 100)
    {P₁ P₂ : (shortWeierstrassCurve A B).toAffine.Point}
    (hP₁ : inArchimedeanFormalDisk A B M R P₁) (hP₂ : inArchimedeanFormalDisk A B M R P₂) :
    ‖shortPointZ (P₁ + P₂) - (shortPointZ P₁ + shortPointZ P₂)‖ ≤ 400 * M * R ^ 5 ∧
      (‖shortPointZ (P₁ + P₂)‖ ≤ R → inArchimedeanFormalDisk A B M R (P₁ + P₂)) := by
  have hR_small : R ≤ 1 / 100 := by nlinarith
  have hMR5_nonneg : 0 ≤ 400 * M * R ^ 5 := by positivity
  rcases hP₁ with rfl | ⟨x₁, y₁, h₁, rfl, hx₁_ge, hz₁_le⟩
  · refine ⟨by simp [hMR5_nonneg], fun _ ↦ ?_⟩
    simpa using hP₂
  rcases hP₂ with rfl | ⟨x₂, y₂, h₂, rfl, hx₂_ge, hz₂_le⟩
  · refine ⟨by simp [hMR5_nonneg], fun hz3 ↦ ?_⟩
    exact Or.inr ⟨x₁, y₁, h₁, by simp, hx₁_ge, hz3⟩
  obtain ⟨_, _, hx₁_ne, hy₁_ne, _, hw₁_le_z⟩ :=
    archimedean_norm_y_sq_bounds_of_ge h₁.1 hM1 hMA hMB hx₁_ge
  obtain ⟨_, _, hx₂_ne, hy₂_ne, _, hw₂_le_z⟩ :=
    archimedean_norm_y_sq_bounds_of_ge h₂.1 hM1 hMA hMB hx₂_ge
  set z₁ := -x₁ / y₁
  set w₁ := -1 / y₁
  set z₂ := -x₂ / y₂
  set w₂ := -1 / y₂
  have hz₁_R : ‖z₁‖ ≤ R := hz₁_le
  have hz₂_R : ‖z₂‖ ≤ R := hz₂_le
  have hw₁_R : ‖w₁‖ ≤ 4 * R ^ 3 :=
    hw₁_le_z.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z₁) hz₁_R 3)
      (by norm_num))
  have hw₂_R : ‖w₂‖ ≤ 4 * R ^ 3 :=
    hw₂_le_z.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z₂) hz₂_R 3)
      (by norm_num))
  obtain ⟨hb_den, hb_Aw2, hb_c3, hb_nu2, hb_2304, hb_y3⟩ :=
    archimedean_vieta_real_bounds hM1 hR0 hRM
  -- Lower bound `‖den_lam‖ ≥ 1 / 2`.
  have hden_rem : ‖A * z₁ * (w₂ + w₁) + B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)‖ ≤ 1 / 2 := by
    have h1 : ‖A * z₁ * (w₂ + w₁)‖ ≤ 8 * (M * R) * R ^ 3 := by
      rw [norm_mul, norm_mul]
      have hw_sum : ‖w₂ + w₁‖ ≤ 8 * R ^ 3 := by
        calc ‖w₂ + w₁‖ ≤ ‖w₂‖ + ‖w₁‖ := norm_add_le _ _
          _ ≤ 4 * R ^ 3 + 4 * R ^ 3 := add_le_add hw₂_R hw₁_R
          _ = 8 * R ^ 3 := by ring
      have hAz : ‖A‖ * ‖z₁‖ ≤ M * R :=
        mul_le_mul hMA hz₁_R (norm_nonneg z₁) (by linarith)
      calc ‖A‖ * ‖z₁‖ * ‖w₂ + w₁‖
          ≤ (M * R) * (8 * R ^ 3) := mul_le_mul hAz hw_sum (norm_nonneg _) (by positivity)
        _ = 8 * (M * R) * R ^ 3 := by ring
    have h2 : ‖B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)‖ ≤ 48 * (M * R) * R ^ 5 := by
      rw [norm_mul]
      have hw_q : ‖w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2‖ ≤ 48 * R ^ 6 := by
        have hq1 : ‖w₂ ^ 2‖ ≤ 16 * R ^ 6 := by
          rw [norm_pow]
          exact (pow_le_pow_left₀ (norm_nonneg w₂) hw₂_R 2).trans_eq (by ring)
        have hq2 : ‖w₂ * w₁‖ ≤ 16 * R ^ 6 := by
          rw [norm_mul]
          exact (mul_le_mul hw₂_R hw₁_R (norm_nonneg w₁) (by positivity)).trans_eq (by ring)
        have hq3 : ‖w₁ ^ 2‖ ≤ 16 * R ^ 6 := by
          rw [norm_pow]
          exact (pow_le_pow_left₀ (norm_nonneg w₁) hw₁_R 2).trans_eq (by ring)
        calc ‖w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2‖
            ≤ ‖w₂ ^ 2 + w₂ * w₁‖ + ‖w₁ ^ 2‖ := norm_add_le _ _
          _ ≤ ‖w₂ ^ 2‖ + ‖w₂ * w₁‖ + ‖w₁ ^ 2‖ :=
              add_le_add (norm_add_le (w₂ ^ 2) (w₂ * w₁)) le_rfl
          _ ≤ 16 * R ^ 6 + 16 * R ^ 6 + 16 * R ^ 6 :=
              add_le_add (add_le_add hq1 hq2) hq3
          _ = 48 * R ^ 6 := by ring
      calc ‖B‖ * ‖w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2‖
          ≤ M * (48 * R ^ 6) := mul_le_mul hMB hw_q (norm_nonneg _) (by linarith)
        _ = 48 * (M * R) * R ^ 5 := by ring
    calc ‖A * z₁ * (w₂ + w₁) + B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)‖
        ≤ ‖A * z₁ * (w₂ + w₁)‖ + ‖B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)‖ := norm_add_le _ _
      _ ≤ 8 * (M * R) * R ^ 3 + 48 * (M * R) * R ^ 5 := add_le_add h1 h2
      _ ≤ 1 / 2 := hb_den
  have hden_lam_ge : (1 / 2 : ℝ) ≤
      ‖1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)‖ := by
    rw [sub_sub]
    exact norm_one_sub_ge_half_of_le_half hden_rem
  have hden_lam_ne : 1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hden_lam_ge; norm_num at hden_lam_ge
  set lam := vietaSlope A B z₁ w₁ z₂ w₂
  set nu := vietaIntercept A B z₁ w₁ z₂ w₂
  have hlam_le : ‖lam‖ ≤ 8 * R ^ 2 := by
    change ‖(z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2) /
      (1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2))‖ ≤ 8 * R ^ 2
    have hden_pos : (0 : ℝ) < ‖1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)‖ :=
      lt_of_lt_of_le (by norm_num) hden_lam_ge
    rw [norm_div, div_le_iff₀ hden_pos]
    have hnum : ‖z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2‖ ≤ 4 * R ^ 2 := by
      have hz2_2 : ‖z₂ ^ 2‖ ≤ R ^ 2 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z₂) hz₂_R 2
      have hz12 : ‖z₂ * z₁‖ ≤ R ^ 2 := by
        rw [norm_mul]; exact (mul_le_mul hz₂_R hz₁_R (norm_nonneg z₁) hR0).trans_eq (by ring)
      have hz1_2 : ‖z₁ ^ 2‖ ≤ R ^ 2 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z₁) hz₁_R 2
      have hAw2 : ‖A * w₂ ^ 2‖ ≤ 16 * (M * R) * R ^ 3 * R ^ 2 := by
        rw [norm_mul, norm_pow]
        have hw2_2 : ‖w₂‖ ^ 2 ≤ 16 * R ^ 6 :=
          (pow_le_pow_left₀ (norm_nonneg w₂) hw₂_R 2).trans_eq (by ring)
        calc ‖A‖ * ‖w₂‖ ^ 2 ≤ M * (16 * R ^ 6) :=
              mul_le_mul hMA hw2_2 (by positivity) (zero_le_one.trans hM1)
          _ = 16 * (M * R) * R ^ 3 * R ^ 2 := by ring
      have hAw2' : ‖A * w₂ ^ 2‖ ≤ R ^ 2 := by
        calc ‖A * w₂ ^ 2‖ ≤ 16 * (M * R) * R ^ 3 * R ^ 2 := hAw2
          _ ≤ 1 * R ^ 2 := mul_le_mul_of_nonneg_right hb_Aw2 (pow_nonneg hR0 2)
          _ = R ^ 2 := one_mul _
      calc ‖z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2‖
          ≤ ‖z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2‖ + ‖A * w₂ ^ 2‖ := norm_add_le _ _
        _ ≤ (‖z₂ ^ 2 + z₂ * z₁‖ + ‖z₁ ^ 2‖) + ‖A * w₂ ^ 2‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ((‖z₂ ^ 2‖ + ‖z₂ * z₁‖) + ‖z₁ ^ 2‖) + ‖A * w₂ ^ 2‖ :=
            add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
        _ ≤ ((R ^ 2 + R ^ 2) + R ^ 2) + R ^ 2 :=
            add_le_add (add_le_add (add_le_add hz2_2 hz12) hz1_2) hAw2'
        _ = 4 * R ^ 2 := by ring
    calc ‖z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2‖
        ≤ 4 * R ^ 2 := hnum
      _ = (8 * R ^ 2) * (1 / 2 : ℝ) := by ring
      _ ≤ 8 * R ^ 2 * ‖1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)‖ :=
          mul_le_mul_of_nonneg_left hden_lam_ge (by positivity)
  have hc3_ge : (1 / 2 : ℝ) ≤ ‖1 + A * lam ^ 2 + B * lam ^ 3‖ := by
    have hrem : ‖A * lam ^ 2 + B * lam ^ 3‖ ≤ 1 / 2 := by
      have h1 : ‖A * lam ^ 2‖ ≤ 64 * (M * R) * R ^ 3 := by
        rw [norm_mul, norm_pow]
        have hl2 : ‖lam‖ ^ 2 ≤ 64 * R ^ 4 :=
          (pow_le_pow_left₀ (norm_nonneg lam) hlam_le 2).trans_eq (by ring)
        calc ‖A‖ * ‖lam‖ ^ 2 ≤ M * (64 * R ^ 4) :=
              mul_le_mul hMA hl2 (by positivity) (zero_le_one.trans hM1)
          _ = 64 * (M * R) * R ^ 3 := by ring
      have h2 : ‖B * lam ^ 3‖ ≤ 512 * (M * R) * R ^ 5 := by
        rw [norm_mul, norm_pow]
        have hl3 : ‖lam‖ ^ 3 ≤ 512 * R ^ 6 :=
          (pow_le_pow_left₀ (norm_nonneg lam) hlam_le 3).trans_eq (by ring)
        calc ‖B‖ * ‖lam‖ ^ 3 ≤ M * (512 * R ^ 6) :=
              mul_le_mul hMB hl3 (by positivity) (zero_le_one.trans hM1)
          _ = 512 * (M * R) * R ^ 5 := by ring
      calc ‖A * lam ^ 2 + B * lam ^ 3‖
          ≤ ‖A * lam ^ 2‖ + ‖B * lam ^ 3‖ := norm_add_le _ _
        _ ≤ 64 * (M * R) * R ^ 3 + 512 * (M * R) * R ^ 5 := add_le_add h1 h2
        _ ≤ 1 / 2 := hb_c3
    rw [add_assoc]
    exact norm_one_add_ge_half_of_le_half hrem
  have hc3_ne : 1 + A * lam ^ 2 + B * lam ^ 3 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc3_ge; norm_num at hc3_ge
  have hnu_le : ‖nu‖ ≤ 12 * R ^ 3 := by
    change ‖w₁ - lam * z₁‖ ≤ 12 * R ^ 3
    have hlz : ‖lam * z₁‖ ≤ 8 * R ^ 3 := by
      rw [norm_mul]
      exact (mul_le_mul hlam_le hz₁_R (norm_nonneg z₁) (by positivity)).trans_eq (by ring)
    calc ‖w₁ - lam * z₁‖ ≤ ‖w₁‖ + ‖lam * z₁‖ := norm_sub_le _ _
      _ ≤ 4 * R ^ 3 + 8 * R ^ 3 := add_le_add hw₁_R hlz
      _ = 12 * R ^ 3 := by ring
  have hnu_unit_ne : 1 - B * nu ^ 2 ≠ 0 := by
    have hrem : ‖B * nu ^ 2‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_pow]
      have hn2 : ‖nu‖ ^ 2 ≤ 144 * R ^ 6 :=
        (pow_le_pow_left₀ (norm_nonneg nu) hnu_le 2).trans_eq (by ring)
      calc ‖B‖ * ‖nu‖ ^ 2 ≤ M * (144 * R ^ 6) :=
            mul_le_mul hMB hn2 (by positivity) (zero_le_one.trans hM1)
        _ = 144 * (M * R) * R ^ 5 := by ring
        _ ≤ 1 / 2 := hb_nu2
    intro h0
    have heq1 : (1 : K) = B * nu ^ 2 := sub_eq_zero.mp h0
    rw [← heq1, norm_one] at hrem
    norm_num at hrem
  obtain ⟨herr_eq, hw3_eq, hne_zw⟩ :=
    shortPointZW_add_vieta h₁ h₂ hx₁_ne hx₂_ne hy₁_ne hy₂_ne hden_lam_ne hc3_ne hnu_unit_ne
  set P₃ := Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂
  have herr_le : ‖shortPointZ P₃ - (z₁ + z₂)‖ ≤ 400 * M * R ^ 5 := by
    have hc3_pos : (0 : ℝ) < ‖1 + A * lam ^ 2 + B * lam ^ 3‖ :=
      lt_of_lt_of_le (by norm_num) hc3_ge
    rw [herr_eq, norm_div, div_le_iff₀ hc3_pos]
    have hnum : ‖2 * A * lam * nu + 3 * B * lam ^ 2 * nu‖ ≤ 200 * M * R ^ 5 := by
      have h1 : ‖2 * A * lam * nu‖ ≤ 192 * M * R ^ 5 := by
        rw [norm_mul, norm_mul, norm_mul]
        have h2 : ‖(2 : K)‖ ≤ 2 := by
          simpa only [one_add_one_eq_two, norm_one] using norm_add_le (1 : K) 1
        have h2A : ‖(2 : K)‖ * ‖A‖ ≤ 2 * M :=
          mul_le_mul h2 hMA (norm_nonneg A) (by norm_num)
        have h2Al : ‖(2 : K)‖ * ‖A‖ * ‖lam‖ ≤ 16 * M * R ^ 2 :=
          (mul_le_mul h2A hlam_le (norm_nonneg lam) (by positivity)).trans_eq (by ring)
        exact (mul_le_mul h2Al hnu_le (norm_nonneg nu) (by positivity)).trans_eq (by ring)
      have h2 : ‖3 * B * lam ^ 2 * nu‖ ≤ 2304 * R ^ 2 * (M * R ^ 5) := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow]
        have h3 : ‖(3 : K)‖ ≤ 3 := by
          have h2' : ‖(2 : K)‖ ≤ 2 := by
            simpa only [one_add_one_eq_two, norm_one] using norm_add_le (1 : K) 1
          have h3_eq : (3 : K) = 2 + 1 := by norm_num
          rw [h3_eq]
          exact (norm_add_le (2 : K) 1).trans (by rw [norm_one]; linarith)
        have h3B : ‖(3 : K)‖ * ‖B‖ ≤ 3 * M :=
          mul_le_mul h3 hMB (norm_nonneg B) (by norm_num)
        have hl2 : ‖lam‖ ^ 2 ≤ 64 * R ^ 4 :=
          (pow_le_pow_left₀ (norm_nonneg lam) hlam_le 2).trans_eq (by ring)
        have h3Bl2 : ‖(3 : K)‖ * ‖B‖ * ‖lam‖ ^ 2 ≤ 192 * M * R ^ 4 :=
          (mul_le_mul h3B hl2 (by positivity) (by positivity)).trans_eq (by ring)
        exact (mul_le_mul h3Bl2 hnu_le (norm_nonneg nu) (by positivity)).trans_eq (by ring)
      have h2' : ‖3 * B * lam ^ 2 * nu‖ ≤ 8 * M * R ^ 5 := by
        calc ‖3 * B * lam ^ 2 * nu‖ ≤ 2304 * R ^ 2 * (M * R ^ 5) := h2
          _ ≤ 8 * (M * R ^ 5) := mul_le_mul_of_nonneg_right hb_2304 (by positivity)
          _ = 8 * M * R ^ 5 := by ring
      calc ‖2 * A * lam * nu + 3 * B * lam ^ 2 * nu‖
          ≤ ‖2 * A * lam * nu‖ + ‖3 * B * lam ^ 2 * nu‖ := norm_add_le _ _
        _ ≤ 192 * M * R ^ 5 + 8 * M * R ^ 5 := add_le_add h1 h2'
        _ = 200 * M * R ^ 5 := by ring
    calc ‖2 * A * lam * nu + 3 * B * lam ^ 2 * nu‖
        ≤ 200 * M * R ^ 5 := hnum
      _ = (400 * M * R ^ 5) * (1 / 2 : ℝ) := by ring
      _ ≤ (400 * M * R ^ 5) * ‖1 + A * lam ^ 2 + B * lam ^ 3‖ :=
          mul_le_mul_of_nonneg_left hc3_ge hMR5_nonneg
  refine ⟨herr_le, fun hz3_R ↦ ?_⟩
  cases hP₃ : P₃ with
  | zero => exact Or.inl rfl
  | some x₃ y₃ h₃ =>
    right
    refine ⟨x₃, y₃, h₃, rfl, ?_, ?_⟩
    · have hne0 : P₃ ≠ 0 := by rw [hP₃]; intro h0; cases h0
      have hw3_ne : shortPointW P₃ ≠ 0 := (hne_zw hne0).2
      have hw3_le : ‖shortPointW P₃‖ ≤ 20 * R ^ 3 := by
        rw [hw3_eq]
        have hlz : ‖lam * shortPointZ P₃‖ ≤ 8 * R ^ 3 := by
          rw [norm_mul]
          exact (mul_le_mul hlam_le hz3_R (norm_nonneg _) (by positivity)).trans_eq (by ring)
        calc ‖lam * shortPointZ P₃ - nu‖ ≤ ‖lam * shortPointZ P₃‖ + ‖nu‖ := norm_sub_le _ _
          _ ≤ 8 * R ^ 3 + 12 * R ^ 3 := add_le_add hlz hnu_le
          _ = 20 * R ^ 3 := by ring
      rw [hP₃] at hw3_ne hw3_le
      dsimp only [shortPointW] at hw3_ne hw3_le
      have hy3_ne : y₃ ≠ 0 := by
        intro hy0; rw [hy0, div_zero] at hw3_ne; exact hw3_ne rfl
      have hy3_pos : 0 < ‖y₃‖ := norm_pos_iff.mpr hy3_ne
      have hw3_small : ‖-1 / y₃‖ < 1 / (16 * M ^ 2) := by
        have hpos16 : 0 < 16 * M ^ 2 := by positivity
        exact hw3_le.trans_lt ((lt_div_iff₀ hpos16).mpr hb_y3)
      rw [norm_div, norm_neg, norm_one] at hw3_small
      have hy3_large : 16 * M ^ 2 < ‖y₃‖ := by
        have hpos16 : 0 < 16 * M ^ 2 := by positivity
        have h0 := (div_lt_div_iff₀ hy3_pos hpos16).mp hw3_small
        simpa using h0
      by_contra hx3_lt
      have hx3_ub : ‖x₃‖ < 4 * M := not_le.mp hx3_lt
      have hcurve3 := shortCurve_eq_of_affine h₃.1
      have hy3_sq_ub : ‖y₃‖ ^ 2 ≤ 69 * M ^ 3 := by
        rw [← norm_pow y₃ 2, hcurve3]
        have hx3_3 : ‖x₃ ^ 3‖ ≤ 64 * M ^ 3 := by
          rw [norm_pow]
          exact (pow_le_pow_left₀ (norm_nonneg x₃) hx3_ub.le 3).trans_eq (by ring)
        have hAx3 : ‖A * x₃‖ ≤ 4 * M ^ 2 := by
          rw [norm_mul]
          exact (mul_le_mul hMA hx3_ub.le (norm_nonneg x₃) (zero_le_one.trans hM1)).trans_eq
            (by ring)
        have hsum3 : 64 * M ^ 3 + 4 * M ^ 2 + M ≤ 69 * M ^ 3 := by
          have hM2 : M ^ 2 ≤ M ^ 3 := by
            calc M ^ 2 = M ^ 2 * 1 := (mul_one _).symm
              _ ≤ M ^ 2 * M := mul_le_mul_of_nonneg_left hM1 (by positivity)
              _ = M ^ 3 := by ring
          have hM13 : M ≤ M ^ 3 := by
            calc M = M * 1 := (mul_one _).symm
              _ ≤ M * M := mul_le_mul_of_nonneg_left hM1 (zero_le_one.trans hM1)
              _ = M ^ 2 := by ring
              _ ≤ M ^ 3 := hM2
          linarith
        calc ‖x₃ ^ 3 + A * x₃ + B‖
            ≤ ‖x₃ ^ 3 + A * x₃‖ + ‖B‖ := norm_add_le _ _
          _ ≤ (‖x₃ ^ 3‖ + ‖A * x₃‖) + ‖B‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ 64 * M ^ 3 + 4 * M ^ 2 + M := add_le_add (add_le_add hx3_3 hAx3) hMB
          _ ≤ 69 * M ^ 3 := hsum3
      have hy3_sq_lb : 256 * M ^ 4 < ‖y₃‖ ^ 2 := by
        calc 256 * M ^ 4 = (16 * M ^ 2) ^ 2 := by ring
          _ < ‖y₃‖ ^ 2 := sq_lt_sq₀ (by positivity) hy3_pos.le |>.mpr hy3_large
      have h69_lt : 69 * M ^ 3 < 256 * M ^ 4 := by
        have hM34 : M ^ 3 ≤ M ^ 4 := by
          calc M ^ 3 = M ^ 3 * 1 := (mul_one _).symm
            _ ≤ M ^ 3 * M := mul_le_mul_of_nonneg_left hM1 (by positivity)
            _ = M ^ 4 := by ring
        have hM4_pos : 1 ≤ M ^ 4 := one_le_pow₀ hM1
        linarith
      exact not_lt_of_ge hy3_sq_ub (h69_lt.trans hy3_sq_lb)
    · rw [← hP₃]
      exact hz3_R

/-- **Archimedean Polynomial `ℓ⁴` Torsion Bound**:
Over any normed field `K` (`[CharZero K]`) satisfying `∀ n : ℕ, ‖(n : K)‖ = (n : ℝ)` (such as `ℂ`),
every affine `ℓ`-torsion point `P = (x, y)` (`1 ≤ ℓ`) on `y² = x³ + A x + B` satisfies
`‖x‖ ≤ 80000 * (max 1 (max ‖A‖ ‖B‖)) ^ 2 * (ℓ : ℝ) ^ 4` and
`‖y‖ ^ 2 ≤ ‖x‖ ^ 3 + ‖A‖ * ‖x‖ + ‖B‖`. -/
theorem archimedean_torsion_norm_le [DecidableEq K] [CharZero K]
    (hnorm_nat : ∀ n : ℕ, ‖(n : K)‖ = (n : ℝ))
    {A B x y : K} (h : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (htors : ℓ • Affine.Point.some x y h = 0) :
    let M := max (1 : ℝ) (max ‖A‖ ‖B‖)
    ‖x‖ ≤ 80000 * M ^ 2 * (ℓ : ℝ) ^ 4 ∧
      ‖y‖ ^ 2 ≤ ‖x‖ ^ 3 + ‖A‖ * ‖x‖ + ‖B‖ := by
  dsimp only
  set M := max (1 : ℝ) (max ‖A‖ ‖B‖)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMA : ‖A‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMB : ‖B‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hℓ_real1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hy_bound : ‖y‖ ^ 2 ≤ ‖x‖ ^ 3 + ‖A‖ * ‖x‖ + ‖B‖ := by
    have hcurve : y ^ 2 = x ^ 3 + A * x + B := by
      have h0 := ((shortWeierstrassCurve A B).toAffine.equation_iff x y).mp h.1
      dsimp [shortWeierstrassCurve] at h0
      linear_combination h0
    rw [← norm_pow, hcurve]
    calc ‖x ^ 3 + A * x + B‖ ≤ ‖x ^ 3 + A * x‖ + ‖B‖ := norm_add_le _ _
      _ ≤ ‖x ^ 3‖ + ‖A * x‖ + ‖B‖ := by linarith [norm_add_le (x ^ 3) (A * x)]
      _ = ‖x‖ ^ 3 + ‖A‖ * ‖x‖ + ‖B‖ := by rw [norm_pow, norm_mul]
  refine ⟨?_, hy_bound⟩
  by_contra hx_gt
  have hx_big : 80000 * M ^ 2 * (ℓ : ℝ) ^ 4 < ‖x‖ := not_le.mp hx_gt
  have hx_ge4M : 4 * M ≤ ‖x‖ := by
    have hℓ4 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 4 := one_le_pow₀ hℓ_real1
    nlinarith
  obtain ⟨_, _, hx_ne, hy_ne, hz_sq_hi, _⟩ :=
    archimedean_norm_y_sq_bounds_of_ge h.1 hM1 hMA hMB hx_ge4M
  set P := Affine.Point.some x y h
  set r₀ := ‖shortPointZ P‖
  have hr₀_pos : 0 < r₀ :=
    norm_pos_iff.mpr (div_ne_zero (neg_ne_zero.mpr hx_ne) hy_ne)
  have hr₀_ub : r₀ < 1 / (200 * M * (ℓ : ℝ) ^ 2) := by
    have hpos_den : 0 < 200 * M * (ℓ : ℝ) ^ 2 := by positivity
    have hsq_lt : r₀ ^ 2 < (1 / (200 * M * (ℓ : ℝ) ^ 2)) ^ 2 := by
      have h1 : r₀ ^ 2 ≤ 2 / ‖x‖ := hz_sq_hi
      have h2 : 2 / ‖x‖ < (1 / (200 * M * (ℓ : ℝ) ^ 2)) ^ 2 := by
        rw [one_div, inv_pow, div_lt_iff₀ (by linarith : 0 < ‖x‖)]
        have hrew : (200 * M * (ℓ : ℝ) ^ 2) ^ 2 = 40000 * M ^ 2 * (ℓ : ℝ) ^ 4 := by ring
        rw [hrew, lt_inv_mul_iff₀ (by positivity)]
        linarith
      exact h1.trans_lt h2
    exact (sq_lt_sq₀ hr₀_pos.le (by positivity)).mp hsq_lt
  set R := 2 * (ℓ : ℝ) * r₀
  have hR_pos : 0 < R := by positivity
  have hR_ub : R < 1 / (100 * M * (ℓ : ℝ)) := by
    have hpos1 : 0 < 100 * M * (ℓ : ℝ) := by positivity
    have hpos2 : 0 < 200 * M * (ℓ : ℝ) ^ 2 := by positivity
    rw [lt_div_iff₀ hpos1]
    have h1 : r₀ * (200 * M * (ℓ : ℝ) ^ 2) < 1 := (lt_div_iff₀ hpos2).mp hr₀_ub
    dsimp only [R]
    linarith
  have hRM : M * R ≤ 1 / 100 := by
    have h1 : R * (100 * M * (ℓ : ℝ)) < 1 :=
      (lt_div_iff₀ (by positivity : 0 < 100 * M * (ℓ : ℝ))).mp hR_ub
    nlinarith
  have herr_small : (ℓ : ℝ) * (400 * M * R ^ 4) ≤ 1 / 2 := by
    have h1 : R * (100 * M * (ℓ : ℝ)) ≤ 1 :=
      ((lt_div_iff₀ (by positivity : 0 < 100 * M * (ℓ : ℝ))).mp hR_ub).le
    have hpow4 : (R * (100 * M * (ℓ : ℝ))) ^ 4 ≤ 1 :=
      pow_le_one₀ (by positivity) h1
    have hM3 : (1 : ℝ) ≤ M ^ 3 * (ℓ : ℝ) ^ 3 := by
      have hm : (1 : ℝ) ≤ M ^ 3 := one_le_pow₀ hM1
      have hl : (1 : ℝ) ≤ (ℓ : ℝ) ^ 3 := one_le_pow₀ hℓ_real1
      nlinarith
    have hrew : (R * (100 * M * (ℓ : ℝ))) ^ 4 =
        250000 * (M ^ 3 * (ℓ : ℝ) ^ 3) * ((ℓ : ℝ) * (400 * M * R ^ 4)) := by ring
    rw [hrew] at hpow4
    have hnonneg : 0 ≤ (ℓ : ℝ) * (400 * M * R ^ 4) := by positivity
    nlinarith
  have hr₀_le_R : r₀ ≤ R := by
    dsimp only [R]
    nlinarith
  have hP_disk : inArchimedeanFormalDisk A B M R P :=
    Or.inr ⟨x, y, h, rfl, hx_ge4M, hr₀_le_R⟩
  have hind : ∀ k : ℕ, k ≤ ℓ →
      inArchimedeanFormalDisk A B M R (k • P) ∧
        ‖shortPointZ (k • P) - (k : K) * shortPointZ P‖ ≤ (k : ℝ) * (400 * M * R ^ 5) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Or.inl (zero_nsmul P), by simp⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨hdisk_k, herr_k⟩ := ih (Nat.le_of_succ_le hk_le)
      obtain ⟨hstep_err, hstep_disk⟩ :=
        archimedeanFormalDisk_vieta_step hM1 hMA hMB hR_pos.le hRM hdisk_k hP_disk
      have herr_succ : ‖shortPointZ ((k + 1) • P) - ((k + 1 : ℕ) : K) * shortPointZ P‖ ≤
          ((k + 1 : ℕ) : ℝ) * (400 * M * R ^ 5) := by
        rw [succ_nsmul]
        have hsplit : shortPointZ (k • P + P) - ((k + 1 : ℕ) : K) * shortPointZ P =
            (shortPointZ (k • P + P) - (shortPointZ (k • P) + shortPointZ P)) +
              (shortPointZ (k • P) - (k : K) * shortPointZ P) := by
          push_cast; ring
        rw [hsplit]
        calc ‖(shortPointZ (k • P + P) - (shortPointZ (k • P) + shortPointZ P)) +
                (shortPointZ (k • P) - (k : K) * shortPointZ P)‖
            ≤ ‖shortPointZ (k • P + P) - (shortPointZ (k • P) + shortPointZ P)‖ +
                ‖shortPointZ (k • P) - (k : K) * shortPointZ P‖ := norm_add_le _ _
          _ ≤ 400 * M * R ^ 5 + (k : ℝ) * (400 * M * R ^ 5) := add_le_add hstep_err herr_k
          _ = ((k + 1 : ℕ) : ℝ) * (400 * M * R ^ 5) := by push_cast; ring
      have hz_succ_le : ‖shortPointZ ((k + 1) • P)‖ ≤ R := by
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hk_le
        have h1 : ‖((k + 1 : ℕ) : K) * shortPointZ P‖ ≤ R / 2 := by
          rw [norm_mul, hnorm_nat]
          change ((k + 1 : ℕ) : ℝ) * r₀ ≤ 2 * (ℓ : ℝ) * r₀ / 2
          nlinarith
        have h2 : ((k + 1 : ℕ) : ℝ) * (400 * M * R ^ 5) ≤ R / 2 := by
          calc ((k + 1 : ℕ) : ℝ) * (400 * M * R ^ 5)
              ≤ (ℓ : ℝ) * (400 * M * R ^ 5) :=
                mul_le_mul_of_nonneg_right hk1_le (by positivity)
            _ = ((ℓ : ℝ) * (400 * M * R ^ 4)) * R := by ring
            _ ≤ (1 / 2) * R := mul_le_mul_of_nonneg_right herr_small hR_pos.le
            _ = R / 2 := by ring
        have hsplit : shortPointZ ((k + 1) • P) =
            (shortPointZ ((k + 1) • P) - ((k + 1 : ℕ) : K) * shortPointZ P) +
              ((k + 1 : ℕ) : K) * shortPointZ P := by ring
        rw [hsplit]
        calc ‖(shortPointZ ((k + 1) • P) - ((k + 1 : ℕ) : K) * shortPointZ P) +
                ((k + 1 : ℕ) : K) * shortPointZ P‖
            ≤ ‖shortPointZ ((k + 1) • P) - ((k + 1 : ℕ) : K) * shortPointZ P‖ +
                ‖((k + 1 : ℕ) : K) * shortPointZ P‖ := norm_add_le _ _
          _ ≤ R / 2 + R / 2 := add_le_add (herr_succ.trans h2) h1
          _ = R := by ring
      rw [succ_nsmul] at hz_succ_le
      exact ⟨by rw [succ_nsmul]; exact hstep_disk hz_succ_le, herr_succ⟩
  have hfinal := (hind ℓ le_rfl).2
  rw [htors, shortPointZ_zero, zero_sub, norm_neg, norm_mul, hnorm_nat] at hfinal
  have hfinal_ub : (ℓ : ℝ) * (400 * M * R ^ 5) < (ℓ : ℝ) * r₀ := by
    have h1 : (ℓ : ℝ) * (400 * M * R ^ 4) < 1 / 2 := by
      -- Wait: let's prove strict `< R / 2` cleanly from `herr_small`? No, `herr_small` gave `≤ 1/2`, and `1/2 * R = (ℓ : ℝ) * r₀`! Let's use `1/4` instead of `1/2`!
      have hR_lt : R * (100 * M * (ℓ : ℝ)) < 1 :=
        (lt_div_iff₀ (by positivity : 0 < 100 * M * (ℓ : ℝ))).mp hR_ub
      have hpow4 : (R * (100 * M * (ℓ : ℝ))) ^ 4 < 1 :=
        pow_lt_one₀ (by positivity) hR_lt (by omega)
      have hM3 : (1 : ℝ) ≤ M ^ 3 * (ℓ : ℝ) ^ 3 := by
        have hm : (1 : ℝ) ≤ M ^ 3 := one_le_pow₀ hM1
        have hl : (1 : ℝ) ≤ (ℓ : ℝ) ^ 3 := one_le_pow₀ hℓ_real1
        nlinarith
      have hrew : (R * (100 * M * (ℓ : ℝ))) ^ 4 =
          250000 * (M ^ 3 * (ℓ : ℝ) ^ 3) * ((ℓ : ℝ) * (400 * M * R ^ 4)) := by ring
      rw [hrew] at hpow4
      have hnonneg : 0 ≤ (ℓ : ℝ) * (400 * M * R ^ 4) := by positivity
      nlinarith
    calc (ℓ : ℝ) * (400 * M * R ^ 5)
        = ((ℓ : ℝ) * (400 * M * R ^ 4)) * R := by ring
      _ < (1 / 2) * R := mul_lt_mul_of_pos_right h1 hR_pos
      _ = (ℓ : ℝ) * r₀ := by dsimp only [R]; ring
  exact not_lt_of_ge hfinal hfinal_ub

end ArchimedeanFormalDiskTorsion

end LutzVietaTorsionBounds

/-! ## Section 3: Elementary Vélu Odd-Order Isogeny and Nonsingularity (`veluDelta ≠ 0`) -/

section ElementaryVeluIsogeny

open scoped BigOperators

section VeluPolynomialIdentities

variable {K : Type*} [Field K]

/-- Affine `x`-coordinate (`0` at `O`) on `shortWeierstrassCurve A B`. -/
def shortPointX {A B : K} : (shortWeierstrassCurve A B).toAffine.Point → K
  | 0 => 0
  | .some x _ _ => x

/-- Affine `y`-coordinate (`0` at `O`) on `shortWeierstrassCurve A B`. -/
def shortPointY {A B : K} : (shortWeierstrassCurve A B).toAffine.Point → K
  | 0 => 0
  | .some _ y _ => y

/-- Vélu pair weight `v_a = 6 a² + 2 A` for an opposite pair `{Q_a, -Q_a}` with `x(Q_a) = a`
on `y² = x³ + A x + B`. -/
def veluVx (A a : K) : K :=
  6 * a ^ 2 + 2 * A

/-- Vélu pair weight `u_a = 4 (a³ + A a + B)` for `{Q_a, -Q_a}` with `x(Q_a) = a`. -/
def veluUx (A B a : K) : K :=
  4 * (a ^ 3 + A * a + B)

/-- Total Vélu `v`-sum `V_S = ∑_{a ∈ S} (6 a² + 2 A)` over the set `S` of nonzero `x`-coordinates. -/
def veluSumV (S : Finset K) (A : K) : K :=
  ∑ a ∈ S, veluVx A a

/-- Total Vélu `w`-sum `W_S = ∑_{a ∈ S} (u_a + a v_a)`. -/
def veluSumW (S : Finset K) (A B : K) : K :=
  ∑ a ∈ S, (veluUx A B a + a * veluVx A a)

/-- Vélu quotient short-Weierstrass coefficient `A_S = A - 5 V_S`. -/
def veluA (S : Finset K) (A : K) : K :=
  A - 5 * veluSumV S A

/-- Vélu quotient short-Weierstrass coefficient `B_S = B - 7 W_S`. -/
def veluB (S : Finset K) (A B : K) : K :=
  B - 7 * veluSumW S A B

/-- Vélu quotient short-Weierstrass discriminant `Δ_S = -16 (4 A_S³ + 27 B_S²)`. -/
def veluDelta (S : Finset K) (A B : K) : K :=
  -16 * (4 * (veluA S A) ^ 3 + 27 * (veluB S A B) ^ 2)

/-- Vélu rational `x`-coordinate map `X_S(x) = x + ∑_{a ∈ S} (v_a / (x - a) + u_a / (x - a)²)`. -/
def veluX (S : Finset K) (A B x : K) : K :=
  x + ∑ a ∈ S, (veluVx A a / (x - a) + veluUx A B a / (x - a) ^ 2)

/-- Formal `x`-derivative `X_S'(x) = 1 - ∑_{a ∈ S} (v_a / (x - a)² + 2 u_a / (x - a)³)`. -/
def veluXDeriv (S : Finset K) (A B x : K) : K :=
  1 - ∑ a ∈ S, (veluVx A a / (x - a) ^ 2 + 2 * veluUx A B a / (x - a) ^ 3)

/-- Vélu rational `y`-coordinate map `Y_S(x, y) = y · X_S'(x)`. -/
def veluY (S : Finset K) (A B x y : K) : K :=
  y * veluXDeriv S A B x

theorem map_veluA {L : Type*} [Field L] [DecidableEq K] [DecidableEq L]
    (i : K →+* L) (S : Finset K) (A : K) :
    veluA (S.image i) (i A) = i (veluA S A) := by
  unfold veluA veluSumV veluVx
  rw [Finset.sum_image fun x _ y _ hxy ↦ i.injective hxy]
  simp [map_sub, map_mul, map_add, map_pow, map_sum, map_ofNat]

theorem map_veluB {L : Type*} [Field L] [DecidableEq K] [DecidableEq L]
    (i : K →+* L) (S : Finset K) (A B : K) :
    veluB (S.image i) (i A) (i B) = i (veluB S A B) := by
  unfold veluB veluSumW veluUx veluVx
  rw [Finset.sum_image fun x _ y _ hxy ↦ i.injective hxy]
  simp [map_sub, map_mul, map_add, map_pow, map_sum, map_ofNat]

theorem map_veluDelta {L : Type*} [Field L] [DecidableEq K] [DecidableEq L]
    (i : K →+* L) (S : Finset K) (A B : K) :
    veluDelta (S.image i) (i A) (i B) = i (veluDelta S A B) := by
  unfold veluDelta
  rw [map_veluA, map_veluB]
  simp [map_mul, map_add, map_pow, map_neg, map_ofNat]

/-- Denominator polynomial `D_S(X) = ∏_{a ∈ S} (X - C a)`. -/
def veluDenPoly (S : Finset K) : K[X] :=
  ∏ a ∈ S, (X - C a)

/-- Cofactor polynomial `E_{S, a}(X) = ∏_{b ∈ S.erase a} (X - C b)`. -/
def veluOtherPoly [DecidableEq K] (S : Finset K) (a : K) : K[X] :=
  ∏ b ∈ S.erase a, (X - C b)

/-- Cleared numerator polynomial `N_S(X) = D_S(X)² X_S(X)` of degree `2 |S| + 1`. -/
def veluNumPoly [DecidableEq K] (S : Finset K) (A B : K) : K[X] :=
  X * (veluDenPoly S) ^ 2 +
    ∑ a ∈ S, (C (veluVx A a) * (X - C a) + C (veluUx A B a)) * (veluOtherPoly S a) ^ 2

/-- Cleared derivative polynomial `M_S(X) = D_S(X)³ X_S'(X)` of degree `3 |S|`. -/
def veluSlopePoly [DecidableEq K] (S : Finset K) (A B : K) : K[X] :=
  (veluDenPoly S) ^ 3 -
    ∑ a ∈ S, (C (veluVx A a) * (X - C a) + C (2 * veluUx A B a)) * (veluOtherPoly S a) ^ 3

/-- Cleared Weierstrass residual polynomial
`P_R(X) = (X³ + A X + B) M_S(X)² - (N_S(X)³ + A_S N_S(X) D_S(X)⁴ + B_S D_S(X)⁶)`. -/
def veluResidualPoly [DecidableEq K] (S : Finset K) (A B : K) : K[X] :=
  (X ^ 3 + C A * X + C B) * (veluSlopePoly S A B) ^ 2 -
    ((veluNumPoly S A B) ^ 3 + C (veluA S A) * veluNumPoly S A B * (veluDenPoly S) ^ 4 +
      C (veluB S A B) * (veluDenPoly S) ^ 6)

theorem veluDenPoly_monic (S : Finset K) : (veluDenPoly S).Monic :=
  monic_prod_of_monic S (fun a ↦ X - C a) fun a _ ↦ monic_X_sub_C a

theorem veluDenPoly_natDegree (S : Finset K) : (veluDenPoly S).natDegree = S.card := by
  unfold veluDenPoly
  rw [natDegree_prod_of_monic _ _ (fun a _ ↦ monic_X_sub_C a)]
  simp

theorem veluDenPoly_eval (S : Finset K) (x : K) :
    (veluDenPoly S).eval x = ∏ a ∈ S, (x - a) := by
  simp [veluDenPoly, eval_prod]

theorem veluDenPoly_eval_ne_zero {S : Finset K} {x : K} (hx : x ∉ S) :
    (veluDenPoly S).eval x ≠ 0 := by
  rw [veluDenPoly_eval]
  exact Finset.prod_ne_zero_iff.mpr fun a ha ↦ sub_ne_zero.mpr fun h ↦ hx (h ▸ ha)

theorem veluOtherPoly_natDegree [DecidableEq K] {S : Finset K} {a : K} (ha : a ∈ S) :
    (veluOtherPoly S a).natDegree = S.card - 1 := by
  unfold veluOtherPoly
  rw [natDegree_prod_of_monic _ _ (fun b _ ↦ monic_X_sub_C b)]
  simp [Finset.card_erase_of_mem ha]

theorem veluOtherPoly_mul [DecidableEq K] {S : Finset K} {a : K} (ha : a ∈ S) :
    (X - C a) * veluOtherPoly S a = veluDenPoly S := by
  unfold veluOtherPoly veluDenPoly
  exact Finset.mul_prod_erase S (fun b ↦ X - C b) ha

theorem veluNumPoly_eval [DecidableEq K] {S : Finset K} (A B : K) {x : K} (hx : x ∉ S) :
    (veluNumPoly S A B).eval x = (veluDenPoly S).eval x ^ 2 * veluX S A B x := by
  unfold veluNumPoly veluX
  rw [eval_add, eval_mul, eval_X, eval_pow, eval_finsetSum, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ ha)
    have hD : (veluDenPoly S).eval x = (x - a) * (veluOtherPoly S a).eval x := by
      have hm := congrArg (fun p : K[X] ↦ p.eval x) (veluOtherPoly_mul ha)
      simpa [eval_mul, eval_sub, eval_X, eval_C] using hm.symm
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, hD]
    field_simp [hxa]

theorem veluSlopePoly_eval [DecidableEq K] {S : Finset K} (A B : K) {x : K} (hx : x ∉ S) :
    (veluSlopePoly S A B).eval x = (veluDenPoly S).eval x ^ 3 * veluXDeriv S A B x := by
  unfold veluSlopePoly veluXDeriv
  rw [eval_sub, eval_pow, eval_finsetSum, mul_sub, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ ha)
  have hD : (veluDenPoly S).eval x = (x - a) * (veluOtherPoly S a).eval x := by
    have hm := congrArg (fun p : K[X] ↦ p.eval x) (veluOtherPoly_mul ha)
    simpa [eval_mul, eval_sub, eval_X, eval_C] using hm.symm
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, hD]
  field_simp [hxa]

theorem veluNumPoly_monic_and_natDegree [DecidableEq K] (S : Finset K) (A B : K) :
    (veluNumPoly S A B).Monic ∧ (veluNumPoly S A B).natDegree = 2 * S.card + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [veluNumPoly, veluDenPoly, monic_X]
  · have hm : 1 ≤ S.card := Finset.Nonempty.card_pos hne
    have hlead_monic : (X * veluDenPoly S ^ 2).Monic :=
      monic_X.mul ((veluDenPoly_monic S).pow 2)
    have hlead_deg : (X * veluDenPoly S ^ 2).natDegree = 2 * S.card + 1 := by
      rw [monic_X.natDegree_mul ((veluDenPoly_monic S).pow 2), natDegree_X,
        (veluDenPoly_monic S).natDegree_pow 2, veluDenPoly_natDegree]
      ring
    have hrem_deg : (∑ a ∈ S, (C (veluVx A a) * (X - C a) + C (veluUx A B a)) *
        veluOtherPoly S a ^ 2).natDegree < (X * veluDenPoly S ^ 2).natDegree := by
      rw [hlead_deg]
      refine lt_of_le_of_lt (natDegree_sum_le S _) ?_
      refine (Finset.sup_le fun a ha ↦ ?_).trans_lt (by omega : 2 * S.card - 1 < 2 * S.card + 1)
      refine natDegree_mul_le.trans ?_
      have h1 : (C (veluVx A a) * (X - C a) + C (veluUx A B a)).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
        refine natDegree_mul_le.trans ?_
        rw [natDegree_C, zero_add, natDegree_X_sub_C]
      have h2 : (veluOtherPoly S a ^ 2).natDegree ≤ 2 * (S.card - 1) := by
        refine natDegree_pow_le.trans ?_
        rw [veluOtherPoly_natDegree ha]
      omega
    unfold veluNumPoly
    exact ⟨hlead_monic.add_of_left (degree_lt_degree hrem_deg),
      (natDegree_add_eq_left_of_natDegree_lt hrem_deg).trans hlead_deg⟩

theorem natDegree_C_mul_X_pow_le (c : K) (k d : ℕ) (hk : k ≤ d) :
    (C c * X ^ k).natDegree ≤ d := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add, natDegree_X_pow]
  exact hk

theorem natDegree_C_mul_X_le (c : K) (d : ℕ) (hd : 1 ≤ d) :
    (C c * X).natDegree ≤ d := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add, natDegree_X]
  exact hd

/-- **Asymptotic `O(x⁻¹)` Cancellation of Vélu's Residual Polynomial (`deg P_R < 6 |S|`)**:
For **every** finite set `S : Finset K` and any `A B : K`, either `veluResidualPoly S A B = 0` or
`(veluResidualPoly S A B).natDegree < 6 * S.card`. -/
theorem veluResidualPoly_eq_zero_or_natDegree_lt [DecidableEq K] (S : Finset K) (A B : K) :
    veluResidualPoly S A B = 0 ∨ (veluResidualPoly S A B).natDegree < 6 * S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · left
    simp [veluResidualPoly, veluSlopePoly, veluNumPoly, veluDenPoly, veluA, veluB,
      veluSumV, veluSumW]
  by_cases h0 : veluResidualPoly S A B = 0
  · exact Or.inl h0
  right
  have hm : 1 ≤ S.card := Finset.Nonempty.card_pos hne
  set m := S.card
  set D := veluDenPoly S
  set V := veluSumV S A
  set W := veluSumW S A B
  have hD_deg : D.natDegree = m := veluDenPoly_natDegree S
  -- Step 1: `X ^ 3 * N = P_N * D ^ 2 + E_N` with `deg E_N ≤ 2 m`.
  set P_N : K[X] := X ^ 4 + C V * X ^ 2 + C W * X
  set E_N : K[X] := X * (∑ a ∈ S,
    (C (a * (2 * veluUx A B a + a * veluVx A a)) * X -
      C (a ^ 2 * (veluUx A B a + a * veluVx A a))) * veluOtherPoly S a ^ 2)
  have hX3N : X ^ 3 * veluNumPoly S A B = P_N * D ^ 2 + E_N := by
    have hsum_id : X ^ 2 * (∑ a ∈ S,
        (C (veluVx A a) * (X - C a) + C (veluUx A B a)) * veluOtherPoly S a ^ 2) =
        (C V * X + C W) * D ^ 2 +
          ∑ a ∈ S, (C (a * (2 * veluUx A B a + a * veluVx A a)) * X -
            C (a ^ 2 * (veluUx A B a + a * veluVx A a))) * veluOtherPoly S a ^ 2 := by
      have hV : C V = ∑ a ∈ S, C (veluVx A a) := by simp [V, veluSumV, map_sum]
      have hW : C W = ∑ a ∈ S, C (veluUx A B a + a * veluVx A a) := by
        simp [W, veluSumW, map_sum]
      have hsplit : (C V * X + C W) * D ^ 2 = C V * (X * D ^ 2) + C W * D ^ 2 := by ring
      rw [Finset.mul_sum, hsplit, hV, hW, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hDa : D = (X - C a) * veluOtherPoly S a := (veluOtherPoly_mul ha).symm
      rw [hDa]
      simp only [C_add, C_mul, C_pow, C_ofNat]
      ring
    calc X ^ 3 * veluNumPoly S A B
        = X ^ 4 * D ^ 2 + X * (X ^ 2 * (∑ a ∈ S,
            (C (veluVx A a) * (X - C a) + C (veluUx A B a)) * veluOtherPoly S a ^ 2)) := by
          unfold veluNumPoly; ring
      _ = P_N * D ^ 2 + E_N := by
          rw [hsum_id]
          dsimp only [P_N, E_N]
          ring
  have hEN_deg : E_N.natDegree ≤ 2 * m := by
    dsimp only [E_N]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    have hs : (∑ a ∈ S,
        (C (a * (2 * veluUx A B a + a * veluVx A a)) * X -
          C (a ^ 2 * (veluUx A B a + a * veluVx A a))) * veluOtherPoly S a ^ 2).natDegree ≤
        2 * m - 1 := by
      refine (natDegree_sum_le S _).trans (Finset.sup_le fun a ha ↦ ?_)
      refine natDegree_mul_le.trans ?_
      have h1 : (C (a * (2 * veluUx A B a + a * veluVx A a)) * X -
          C (a ^ 2 * (veluUx A B a + a * veluVx A a))).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans
          (max_le (natDegree_C_mul_X_le _ 1 le_rfl) (by rw [natDegree_C]; omega))
      have h2 : (veluOtherPoly S a ^ 2).natDegree ≤ 2 * (m - 1) := by
        refine natDegree_pow_le.trans ?_
        rw [veluOtherPoly_natDegree ha]
      omega
    omega
  -- Step 2: `X ^ 3 * M = P_M * D ^ 3 + E_M` with `deg E_M ≤ 3 m - 1`.
  set P_M : K[X] := X ^ 3 - C V * X - C (2 * W)
  set E_M : K[X] := -(∑ a ∈ S,
    (C (3 * a ^ 2 * veluVx A a + 6 * a * veluUx A B a) * X ^ 2 -
      C (5 * a ^ 3 * veluVx A a + 6 * a ^ 2 * veluUx A B a) * X +
      C (2 * a ^ 4 * veluVx A a + 2 * a ^ 3 * veluUx A B a)) * veluOtherPoly S a ^ 3)
  have hX3M : X ^ 3 * veluSlopePoly S A B = P_M * D ^ 3 + E_M := by
    have hsum_id : X ^ 3 * (∑ a ∈ S,
        (C (veluVx A a) * (X - C a) + C (2 * veluUx A B a)) * veluOtherPoly S a ^ 3) =
        (C V * X + C (2 * W)) * D ^ 3 +
          ∑ a ∈ S, (C (3 * a ^ 2 * veluVx A a + 6 * a * veluUx A B a) * X ^ 2 -
            C (5 * a ^ 3 * veluVx A a + 6 * a ^ 2 * veluUx A B a) * X +
            C (2 * a ^ 4 * veluVx A a + 2 * a ^ 3 * veluUx A B a)) * veluOtherPoly S a ^ 3 := by
      have hV : C V = ∑ a ∈ S, C (veluVx A a) := by simp [V, veluSumV, map_sum]
      have h2W : C (2 * W) = ∑ a ∈ S, C (2 * (veluUx A B a + a * veluVx A a)) := by
        simp [W, veluSumW, Finset.mul_sum, map_sum]
      have hsplit : (C V * X + C (2 * W)) * D ^ 3 = C V * (X * D ^ 3) + C (2 * W) * D ^ 3 := by
        ring
      rw [Finset.mul_sum, hsplit, hV, h2W, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hDa : D = (X - C a) * veluOtherPoly S a := (veluOtherPoly_mul ha).symm
      rw [hDa]
      simp only [C_add, C_mul, C_pow, C_ofNat]
      ring
    calc X ^ 3 * veluSlopePoly S A B
        = X ^ 3 * D ^ 3 - X ^ 3 * (∑ a ∈ S,
            (C (veluVx A a) * (X - C a) + C (2 * veluUx A B a)) * veluOtherPoly S a ^ 3) := by
          unfold veluSlopePoly; ring
      _ = P_M * D ^ 3 + E_M := by
          rw [hsum_id]
          dsimp only [P_M, E_M]
          ring
  have hEM_deg : E_M.natDegree ≤ 3 * m - 1 := by
    dsimp only [E_M]
    rw [natDegree_neg]
    refine (natDegree_sum_le S _).trans (Finset.sup_le fun a ha ↦ ?_)
    refine natDegree_mul_le.trans ?_
    have h1 : (C (3 * a ^ 2 * veluVx A a + 6 * a * veluUx A B a) * X ^ 2 -
        C (5 * a ^ 3 * veluVx A a + 6 * a ^ 2 * veluUx A B a) * X +
        C (2 * a ^ 4 * veluVx A a + 2 * a ^ 3 * veluUx A B a)).natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
      exact (natDegree_sub_le _ _).trans
        (max_le (natDegree_C_mul_X_pow_le _ 2 2 le_rfl) (natDegree_C_mul_X_le _ 2 (by omega)))
    have h2 : (veluOtherPoly S a ^ 3).natDegree ≤ 3 * (m - 1) := by
      refine natDegree_pow_le.trans ?_
      rw [veluOtherPoly_natDegree ha]
    omega
  -- Step 3: Expand `X ^ 9 * veluResidualPoly S A B` and bound its degree by `6 m + 8`.
  set L_lead : K[X] :=
    C (-3 * A * V + 3 * V ^ 2) * X ^ 8 +
      C (-5 * A * W - 2 * B * V + 3 * V * W) * X ^ 7 +
      C (A * V ^ 2 - 4 * B * W - V ^ 3 + W ^ 2) * X ^ 6 +
      C (4 * A * V * W + B * V ^ 2 - 3 * V ^ 2 * W) * X ^ 5 +
      C (4 * A * W ^ 2 + 4 * B * V * W - 3 * V * W ^ 2) * X ^ 4 +
      C (4 * B * W ^ 2 - W ^ 3) * X ^ 3
  have hlead_id : X ^ 3 * (X ^ 3 + C A * X + C B) * P_M ^ 2 -
      (P_N ^ 3 + C (veluA S A) * X ^ 6 * P_N + C (veluB S A B) * X ^ 9) = L_lead := by
    dsimp only [P_M, P_N, L_lead, veluA, veluB]
    simp only [C_add, C_sub, C_mul, C_neg, C_pow, C_ofNat]
    ring
  have hX9R : X ^ 9 * veluResidualPoly S A B =
      L_lead * D ^ 6 +
        X ^ 3 * (X ^ 3 + C A * X + C B) * (C 2 * P_M * D ^ 3 * E_M + E_M ^ 2) -
        (C 3 * P_N ^ 2 * D ^ 4 * E_N + C 3 * P_N * D ^ 2 * E_N ^ 2 + E_N ^ 3 +
          C (veluA S A) * X ^ 6 * E_N * D ^ 4) := by
    have h1 : X ^ 9 * ((X ^ 3 + C A * X + C B) * veluSlopePoly S A B ^ 2) =
        X ^ 3 * (X ^ 3 + C A * X + C B) * (X ^ 3 * veluSlopePoly S A B) ^ 2 := by ring
    have h2 : X ^ 9 * (veluNumPoly S A B ^ 3 + C (veluA S A) * veluNumPoly S A B * D ^ 4 +
        C (veluB S A B) * D ^ 6) =
        (X ^ 3 * veluNumPoly S A B) ^ 3 +
          C (veluA S A) * X ^ 6 * (X ^ 3 * veluNumPoly S A B) * D ^ 4 +
          C (veluB S A B) * X ^ 9 * D ^ 6 := by ring
    unfold veluResidualPoly
    rw [mul_sub, h1, h2, hX3M, hX3N, ← hlead_id, C_ofNat, C_ofNat]
    ring
  have hPN_deg : P_N.natDegree ≤ 4 := by
    dsimp only [P_N]
    refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_le _ 4 (by omega)))
    exact (natDegree_add_le _ _).trans
      (max_le (by rw [natDegree_X_pow]) (natDegree_C_mul_X_pow_le _ 2 4 (by omega)))
  have hPM_deg : P_M.natDegree ≤ 3 := by
    dsimp only [P_M]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
    exact (natDegree_sub_le _ _).trans
      (max_le (by rw [natDegree_X_pow]) (natDegree_C_mul_X_le _ 3 (by omega)))
  have hL_deg : L_lead.natDegree ≤ 8 := by
    dsimp only [L_lead]
    refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le _ 3 8 (by omega)))
    refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le _ 4 8 (by omega)))
    refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le _ 5 8 (by omega)))
    refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le _ 6 8 (by omega)))
    exact (natDegree_add_le _ _).trans
      (max_le (natDegree_C_mul_X_pow_le _ 8 8 le_rfl) (natDegree_C_mul_X_pow_le _ 7 8 (by omega)))
  have hcub_deg : (X ^ 3 * (X ^ 3 + C A * X + C B)).natDegree ≤ 6 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have hf : (X ^ 3 + C A * X + C B).natDegree ≤ 3 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
      exact (natDegree_add_le _ _).trans
        (max_le (by rw [natDegree_X_pow]) (natDegree_C_mul_X_le _ 3 (by omega)))
    exact Nat.add_le_add_left hf 3
  have hD_pow_deg : ∀ k : ℕ, (D ^ k).natDegree ≤ k * m := fun k ↦
    natDegree_pow_le.trans (by rw [hD_deg])
  have hmul4_deg : ∀ (p₁ p₂ p₃ p₄ : K[X]),
      (p₁ * p₂ * p₃ * p₄).natDegree ≤ p₁.natDegree + p₂.natDegree + p₃.natDegree + p₄.natDegree := by
    intro p₁ p₂ p₃ p₄
    refine natDegree_mul_le.trans (Nat.add_le_add_right ?_ _)
    exact natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
  have hdeg_X9R : (X ^ 9 * veluResidualPoly S A B).natDegree ≤ 6 * m + 8 := by
    have hm_pos : 1 ≤ m := hm
    rw [hX9R]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans ((Nat.add_le_add hL_deg (hD_pow_deg 6)).trans (by omega))
      · refine natDegree_mul_le.trans ((Nat.add_le_add_left ?_ _).trans
          ((Nat.add_le_add_right hcub_deg _).trans (by omega : 6 + (6 * m + 2) ≤ 6 * m + 8)))
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (hmul4_deg _ _ _ _).trans ?_
          rw [natDegree_C]
          have h3 := hD_pow_deg 3
          omega
        · exact natDegree_pow_le.trans (by omega)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · refine (hmul4_deg _ _ _ _).trans ?_
            rw [natDegree_C]
            have hp2 : (P_N ^ 2).natDegree ≤ 8 :=
              natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hPN_deg)
            have hd4 := hD_pow_deg 4
            linarith
          · refine (hmul4_deg _ _ _ _).trans ?_
            rw [natDegree_C]
            have he2 : (E_N ^ 2).natDegree ≤ 4 * m :=
              natDegree_pow_le.trans (by linarith)
            have hd2 := hD_pow_deg 2
            linarith
        · exact natDegree_pow_le.trans (by linarith)
      · refine (hmul4_deg _ _ _ _).trans ?_
        rw [natDegree_C, natDegree_X_pow]
        have hd4 := hD_pow_deg 4
        linarith
  have hX9_ne : (X ^ 9 : K[X]) ≠ 0 := pow_ne_zero 9 X_ne_zero
  rw [natDegree_mul hX9_ne h0, natDegree_X_pow] at hdeg_X9R
  linarith

end VeluPolynomialIdentities

/-! ### 3.2 Odd-Order Finite Subgroups, Translation Invariance, and Exact Vélu Equation & Nonsingularity -/

section OddOrderSubgroupVelu

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-- Predicate that a `Finset` `G` of points on `shortWeierstrassCurve A B` is a finite subgroup of
odd order (containing `0`, closed under `-` and `+`, and free of nonzero `2`-torsion points). -/
structure IsOddOrderFiniteSubgroup {A B : K}
    (G : Finset (shortWeierstrassCurve A B).toAffine.Point) : Prop where
  zero_mem : (0 : (shortWeierstrassCurve A B).toAffine.Point) ∈ G
  neg_mem : ∀ {P}, P ∈ G → -P ∈ G
  add_mem : ∀ {P Q}, P ∈ G → Q ∈ G → P + Q ∈ G
  ne_neg_of_ne_zero : ∀ {Q}, Q ∈ G → Q ≠ 0 → Q ≠ -Q

/-- Set `S = { x(Q) : Q ∈ G \ {0} }` of distinct `x`-coordinates of nonzero points of `G`. -/
def veluXCoordSet {A B : K} (G : Finset (shortWeierstrassCurve A B).toAffine.Point) :
    Finset K :=
  (G.erase 0).image shortPointX

omit [DecidableEq K] [CharZero K] in
theorem shortPoint_eq_or_eq_neg_of_same_x {A B x y₁ y₂ : K}
    (h₁ : (shortWeierstrassCurve A B).toAffine.Nonsingular x y₁)
    (h₂ : (shortWeierstrassCurve A B).toAffine.Nonsingular x y₂) :
    Affine.Point.some x y₁ h₁ = Affine.Point.some x y₂ h₂ ∨
      Affine.Point.some x y₁ h₁ = -Affine.Point.some x y₂ h₂ := by
  have hc1 := shortCurve_eq_of_affine h₁.1
  have hc2 := shortCurve_eq_of_affine h₂.1
  have hsq : y₁ ^ 2 = y₂ ^ 2 := hc1.trans hc2.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hy
  · exact Or.inl rfl
  · right
    rw [Affine.Point.neg_some]
    have hneg : (shortWeierstrassCurve A B).toAffine.negY x y₂ = -y₂ := by
      simp [Affine.negY, shortWeierstrassCurve]
    congr 1
    exact hy.trans hneg.symm

omit [CharZero K] in
theorem not_mem_of_x_not_mem_veluXCoordSet {A B x y : K}
    {G : Finset (shortWeierstrassCurve A B).toAffine.Point}
    (h : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    (hx : x ∉ veluXCoordSet G) :
    Affine.Point.some x y h ∉ G := by
  intro hmem
  apply hx
  unfold veluXCoordSet
  refine Finset.mem_image.mpr ⟨Affine.Point.some x y h, ?_, rfl⟩
  exact Finset.mem_erase.mpr ⟨(fun h0 ↦ by nomatch h0), hmem⟩

omit [CharZero K] in
theorem pair_sum_veluX_and_veluY {A B x y a b : K}
    (hP : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    (hQ : (shortWeierstrassCurve A B).toAffine.Nonsingular a b)
    (hxa : x ≠ a) :
    let P := Affine.Point.some x y hP
    let Q := Affine.Point.some a b hQ
    (shortPointX (P + Q) - a) + (shortPointX (P + (-Q)) - a) =
        veluVx A a / (x - a) + veluUx A B a / (x - a) ^ 2 ∧
      shortPointY (P + Q) + shortPointY (P + (-Q)) =
        y * (-(veluVx A a / (x - a) ^ 2 + 2 * veluUx A B a / (x - a) ^ 3)) := by
  dsimp only
  have hcP := shortCurve_eq_of_affine hP.1
  have hcQ := shortCurve_eq_of_affine hQ.1
  have hsub : x - a ≠ 0 := sub_ne_zero.mpr hxa
  have hsum1 : ¬ (x = a ∧ y = (shortWeierstrassCurve A B).toAffine.negY a b) :=
    fun h ↦ hxa h.1
  have hsum2 : ¬ (x = a ∧ y = (shortWeierstrassCurve A B).toAffine.negY a
      ((shortWeierstrassCurve A B).toAffine.negY a b)) :=
    fun h ↦ hxa h.1
  rw [Affine.Point.neg_some, Affine.Point.add_some hsum1, Affine.Point.add_some hsum2]
  dsimp only [shortPointX, shortPointY]
  rw [Affine.slope_of_X_ne hxa, Affine.slope_of_X_ne hxa]
  dsimp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, shortWeierstrassCurve,
    veluVx, veluUx]
  constructor
  · field_simp [hsub]
    linear_combination 2 * hcP + 2 * hcQ
  · field_simp [hsub]
    linear_combination -2 * y * hcP - 6 * y * hcQ

omit [CharZero K] in
theorem veluX_and_veluY_eq_group_sum {A B : K}
    {G : Finset (shortWeierstrassCurve A B).toAffine.Point}
    (hG : IsOddOrderFiniteSubgroup G)
    {x y : K} (hP : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    (hx : x ∉ veluXCoordSet G) :
    let P := Affine.Point.some x y hP
    let S := veluXCoordSet G
    veluX S A B x = x + ∑ Q ∈ G.erase 0, (shortPointX (P + Q) - shortPointX Q) ∧
      veluY S A B x y = ∑ Q ∈ G, shortPointY (P + Q) := by
  dsimp only
  set P := Affine.Point.some x y hP
  set S := veluXCoordSet G
  have hpartX := (Finset.sum_fiberwise_of_maps_to
    (s := G.erase 0) (t := S) (g := shortPointX)
    (fun Q hQ ↦ Finset.mem_image_of_mem shortPointX hQ)
    (fun Q ↦ shortPointX (P + Q) - shortPointX Q)).symm
  have hpartY := (Finset.sum_fiberwise_of_maps_to
    (s := G.erase 0) (t := S) (g := shortPointX)
    (fun Q hQ ↦ Finset.mem_image_of_mem shortPointX hQ)
    (fun Q ↦ shortPointY (P + Q))).symm
  have hfib : ∀ a ∈ S,
      (∑ Q ∈ (G.erase 0).filter (fun Q ↦ shortPointX Q = a),
          (shortPointX (P + Q) - shortPointX Q)) =
        veluVx A a / (x - a) + veluUx A B a / (x - a) ^ 2 ∧
      (∑ Q ∈ (G.erase 0).filter (fun Q ↦ shortPointX Q = a), shortPointY (P + Q)) =
        y * (-(veluVx A a / (x - a) ^ 2 + 2 * veluUx A B a / (x - a) ^ 3)) := by
    intro a ha
    obtain ⟨Q₀, hQ₀_er, ha_eq⟩ := Finset.mem_image.mp ha
    obtain ⟨hQ₀_ne0, hQ₀_G⟩ := Finset.mem_erase.mp hQ₀_er
    cases Q₀ with
    | zero => exact (hQ₀_ne0 rfl).elim
    | some a' b hQ₀ =>
      dsimp only [shortPointX] at ha_eq
      subst a'
      set Q := Affine.Point.some a b hQ₀
      have hQ_ne_neg : Q ≠ -Q := hG.ne_neg_of_ne_zero hQ₀_G hQ₀_ne0
      have hnegQ_ne0 : -Q ≠ 0 := neg_ne_zero.mpr hQ₀_ne0
      have hnegQ_er : -Q ∈ G.erase 0 := Finset.mem_erase.mpr ⟨hnegQ_ne0, hG.neg_mem hQ₀_G⟩
      have hfilter_eq : (G.erase 0).filter (fun R ↦ shortPointX R = a) = {Q, -Q} := by
        ext R
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hR_er, hRx⟩
          obtain ⟨hR_ne0, _⟩ := Finset.mem_erase.mp hR_er
          cases R with
          | zero => exact (hR_ne0 rfl).elim
          | some rx ry hR =>
            dsimp only [shortPointX] at hRx
            subst rx
            exact shortPoint_eq_or_eq_neg_of_same_x hR hQ₀
        · rintro (rfl | rfl)
          · exact ⟨hQ₀_er, rfl⟩
          · refine ⟨hnegQ_er, ?_⟩
            dsimp only [Q]
            rw [Affine.Point.neg_some]
            rfl
      have hxa : x ≠ a := fun h ↦ hx (h ▸ ha)
      obtain ⟨hpairX, hpairY⟩ := pair_sum_veluX_and_veluY hP hQ₀ hxa
      have hneg_x : shortPointX (-Q) = a := by
        dsimp only [Q]; rw [Affine.Point.neg_some]; rfl
      have hxQ : shortPointX Q = a := rfl
      rw [hfilter_eq, Finset.sum_pair hQ_ne_neg, Finset.sum_pair hQ_ne_neg, hxQ, hneg_x]
      exact ⟨hpairX, hpairY⟩
  constructor
  · unfold veluX
    rw [hpartX]
    congr 1
    exact Finset.sum_congr rfl fun a ha ↦ (hfib a ha).1.symm
  · have hG_split : (∑ Q ∈ G, shortPointY (P + Q)) =
        shortPointY (P + 0) + ∑ Q ∈ G.erase 0, shortPointY (P + Q) :=
      (Finset.add_sum_erase G (fun Q ↦ shortPointY (P + Q)) hG.zero_mem).symm
    rw [hG_split, add_zero]
    have hyP : shortPointY P = y := rfl
    rw [hyP, hpartY]
    have hsumY : (∑ a ∈ S, ∑ Q ∈ (G.erase 0).filter (fun Q ↦ shortPointX Q = a),
        shortPointY (P + Q)) =
        ∑ a ∈ S, y * (-(veluVx A a / (x - a) ^ 2 + 2 * veluUx A B a / (x - a) ^ 3)) :=
      Finset.sum_congr rfl fun a ha ↦ (hfib a ha).2
    rw [hsumY, ← Finset.mul_sum, Finset.sum_neg_distrib]
    unfold veluY veluXDeriv
    ring

omit [CharZero K] in
/-- **`G`-Translation Invariance of Vélu's `(X_G, Y_G)`**:
For any `Q₀ ∈ G` and any affine point `P = (x, y)` with `x ∉ veluXCoordSet G`, the translate
`P + Q₀` is an affine point `(x₁, y₁)` with `x₁ ∉ veluXCoordSet G`,
`veluX S A B x₁ = veluX S A B x`, and `veluY S A B x₁ y₁ = veluY S A B x y`. -/
theorem velu_translate_invariance {A B : K}
    {G : Finset (shortWeierstrassCurve A B).toAffine.Point}
    (hG : IsOddOrderFiniteSubgroup G)
    {Q₀ : (shortWeierstrassCurve A B).toAffine.Point} (hQ₀ : Q₀ ∈ G)
    {x y : K} (hP : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    (hx : x ∉ veluXCoordSet G) :
    ∃ (x₁ y₁ : K) (hP₁ : (shortWeierstrassCurve A B).toAffine.Nonsingular x₁ y₁),
      Affine.Point.some x y hP + Q₀ = Affine.Point.some x₁ y₁ hP₁ ∧
        x₁ ∉ veluXCoordSet G ∧
        veluX (veluXCoordSet G) A B x₁ = veluX (veluXCoordSet G) A B x ∧
        veluY (veluXCoordSet G) A B x₁ y₁ = veluY (veluXCoordSet G) A B x y := by
  set P := Affine.Point.some x y hP
  set S := veluXCoordSet G
  have hP_not_G : P ∉ G := not_mem_of_x_not_mem_veluXCoordSet hP hx
  have hPQ₀_not_G : P + Q₀ ∉ G := by
    intro hmem
    have h1 : (P + Q₀) + (-Q₀) ∈ G := hG.add_mem hmem (hG.neg_mem hQ₀)
    rw [add_neg_cancel_right] at h1
    exact hP_not_G h1
  cases hPQ₀ : P + Q₀ with
  | zero => exact (hPQ₀_not_G (hPQ₀ ▸ hG.zero_mem)).elim
  | some x₁ y₁ hP₁ =>
    have hx₁_not_S : x₁ ∉ S := by
      intro hx₁S
      obtain ⟨Q₁, hQ₁_er, hQ₁_x⟩ := Finset.mem_image.mp hx₁S
      obtain ⟨hQ₁_ne0, hQ₁_G⟩ := Finset.mem_erase.mp hQ₁_er
      cases Q₁ with
      | zero => exact (hQ₁_ne0 rfl).elim
      | some a₁ b₁ hQ₁ =>
        dsimp only [shortPointX] at hQ₁_x
        subst hQ₁_x
        rcases shortPoint_eq_or_eq_neg_of_same_x hP₁ hQ₁ with heq | heq
        · exact hPQ₀_not_G (hPQ₀ ▸ heq ▸ hQ₁_G)
        · exact hPQ₀_not_G (hPQ₀ ▸ heq ▸ hG.neg_mem hQ₁_G)
    refine ⟨x₁, y₁, hP₁, rfl, hx₁_not_S, ?_, ?_⟩
    · obtain ⟨hX0, _⟩ := veluX_and_veluY_eq_group_sum hG hP hx
      obtain ⟨hX1, _⟩ := veluX_and_veluY_eq_group_sum hG hP₁ hx₁_not_S
      rw [hX1, hX0, ← hPQ₀]
      have h1 : x₁ + ∑ Q ∈ G.erase 0, (shortPointX ((P + Q₀) + Q) - shortPointX Q) =
          (∑ Q ∈ G, shortPointX (P + (Q₀ + Q))) - ∑ Q ∈ G.erase 0, shortPointX Q := by
        have hsp := (Finset.add_sum_erase G (fun Q ↦ shortPointX ((P + Q₀) + Q)) hG.zero_mem).symm
        have hx1_eq : shortPointX ((P + Q₀) + 0) = x₁ := by rw [add_zero, hPQ₀]; rfl
        rw [Finset.sum_sub_distrib]
        have hassoc : (∑ Q ∈ G, shortPointX ((P + Q₀) + Q)) =
            ∑ Q ∈ G, shortPointX (P + (Q₀ + Q)) :=
          Finset.sum_congr rfl fun Q _ ↦ by rw [add_assoc]
        rw [← hassoc, hsp, hx1_eq]
        ring
      have h2 : x + ∑ Q ∈ G.erase 0, (shortPointX (P + Q) - shortPointX Q) =
          (∑ Q ∈ G, shortPointX (P + Q)) - ∑ Q ∈ G.erase 0, shortPointX Q := by
        have hsp := (Finset.add_sum_erase G (fun Q ↦ shortPointX (P + Q)) hG.zero_mem).symm
        have hx_eq : shortPointX (P + 0) = x := by rw [add_zero]; rfl
        rw [Finset.sum_sub_distrib, hsp, hx_eq]
        ring
      rw [h1, h2]
      congr 1
      refine Finset.sum_bij (fun Q _ ↦ Q₀ + Q) (fun Q hQ ↦ hG.add_mem hQ₀ hQ)
        (fun Q₁ _ Q₂ _ h ↦ add_left_cancel h)
        (fun R hR ↦ ⟨-Q₀ + R, hG.add_mem (hG.neg_mem hQ₀) hR, add_neg_cancel_left Q₀ R⟩)
        (fun _ _ ↦ rfl)
    · obtain ⟨_, hY0⟩ := veluX_and_veluY_eq_group_sum hG hP hx
      obtain ⟨_, hY1⟩ := veluX_and_veluY_eq_group_sum hG hP₁ hx₁_not_S
      rw [hY1, hY0, ← hPQ₀]
      refine Finset.sum_bij (fun Q _ ↦ Q₀ + Q) (fun Q hQ ↦ hG.add_mem hQ₀ hQ)
        (fun Q₁ _ Q₂ _ h ↦ add_left_cancel h)
        (fun R hR ↦ ⟨-Q₀ + R, hG.add_mem (hG.neg_mem hQ₀) hR, add_neg_cancel_left Q₀ R⟩)
        (fun Q _ ↦ by rw [add_assoc])

/-- In a field of characteristic `0`, any polynomial vanishing outside a finite set `B` is `0`. -/
theorem polynomial_eq_zero_of_eval_zero_outside_finset {P : K[X]} (B : Finset K)
    (h : ∀ x : K, x ∉ B → P.eval x = 0) : P = 0 := by
  by_contra hP
  let N := B.card + P.natDegree + 2
  let T : Finset K := (Finset.range N).image (fun n : ℕ ↦ (n : K))
  have hT_card : T.card = N := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hdiff_sub : T \ B ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨_, hxB⟩ := Finset.mem_sdiff.mp hx
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot]
    exact h x hxB
  have hcard_le : (T \ B).card ≤ P.natDegree := by
    calc (T \ B).card ≤ P.roots.toFinset.card := Finset.card_le_card hdiff_sub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := card_roots' P
  have hsdiff_ge : T.card - B.card ≤ (T \ B).card := Finset.le_card_sdiff B T
  omega

/-- Reduction of `(E_0(X) + O_0 · y)^j` modulo `y² - f(X)` into univariate pair `(E_j, O_j) ∈ K[X]²`. -/
def curvePowerPair (f E₀ : K[X]) (c₀ : K) : ℕ → K[X] × K[X]
  | 0 => (1, 0)
  | j + 1 =>
    let p := curvePowerPair f E₀ c₀ j
    (p.1 * E₀ + C c₀ * p.2 * f, C c₀ * p.1 + p.2 * E₀)

omit [DecidableEq K] [CharZero K] in
theorem curvePowerPair_eval (f E₀ : K[X]) (c₀ : K) (j : ℕ) {x y : K}
    (hy : y ^ 2 = f.eval x) :
    (curvePowerPair f E₀ c₀ j).1.eval x + y * (curvePowerPair f E₀ c₀ j).2.eval x =
      (E₀.eval x + c₀ * y) ^ j := by
  induction j with
  | zero => simp [curvePowerPair]
  | succ j ih =>
    dsimp only [curvePowerPair]
    simp only [eval_add, eval_mul, eval_C]
    calc ((curvePowerPair f E₀ c₀ j).1.eval x * E₀.eval x +
            c₀ * (curvePowerPair f E₀ c₀ j).2.eval x * f.eval x) +
          y * (c₀ * (curvePowerPair f E₀ c₀ j).1.eval x +
            (curvePowerPair f E₀ c₀ j).2.eval x * E₀.eval x)
        = ((curvePowerPair f E₀ c₀ j).1.eval x + y * (curvePowerPair f E₀ c₀ j).2.eval x) *
            (E₀.eval x + c₀ * y) +
          c₀ * (curvePowerPair f E₀ c₀ j).2.eval x * (f.eval x - y ^ 2) := by ring
      _ = (E₀.eval x + c₀ * y) ^ (j + 1) := by
          rw [ih, hy, sub_self, mul_zero, add_zero, pow_succ]

/-- **Exact Vanishing of Vélu's Residual Polynomial over Algebraically Closed Fields**:
For any odd-order finite subgroup `G` of `shortWeierstrassCurve A B` over `[IsAlgClosed K]`,
`veluResidualPoly (veluXCoordSet G) A B = 0`. -/
theorem veluResidualPoly_eq_zero_of_isAlgClosed [IsAlgClosed K] {A B : K}
    {G : Finset (shortWeierstrassCurve A B).toAffine.Point}
    (hG : IsOddOrderFiniteSubgroup G) :
    veluResidualPoly (veluXCoordSet G) A B = 0 := by
  set S := veluXCoordSet G
  by_contra hPR_ne
  have hdeg_lt : (veluResidualPoly S A B).natDegree < 6 * S.card :=
    (veluResidualPoly_eq_zero_or_natDegree_lt S A B).resolve_left hPR_ne
  -- Cancel all shared roots `a ∈ S` between `P_R` and `D_S ^ 6`.
  have hcancel : ∀ (k : ℕ) (U V : K[X]), U.natDegree = k → U ≠ 0 →
      V.Monic → U.natDegree < V.natDegree →
      (∀ r : K, V.eval r = 0 → r ∈ S) →
      (∀ x : K, x ∉ S → U.eval x * (veluDenPoly S).eval x ^ 6 =
        V.eval x * (veluResidualPoly S A B).eval x) → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U V hk hU_ne hV_monic hUV_lt hV_roots hrat
      have hV_deg_pos : 0 < V.natDegree := Nat.zero_lt_of_lt hUV_lt
      obtain ⟨a₀, ha₀_root⟩ :=
        IsAlgClosed.exists_root V (natDegree_pos_iff_degree_pos.mp hV_deg_pos).ne'
      rw [IsRoot] at ha₀_root
      have ha₀_S : a₀ ∈ S := hV_roots a₀ ha₀_root
      by_cases hU_root : U.eval a₀ = 0
      · obtain ⟨U₁, hU₁⟩ := dvd_iff_isRoot.mpr hU_root
        obtain ⟨V₁, hV₁⟩ := dvd_iff_isRoot.mpr ha₀_root
        have hlin_ne : (X - C a₀ : K[X]) ≠ 0 := X_sub_C_ne_zero a₀
        have hU₁_ne : U₁ ≠ 0 := fun h0 ↦ hU_ne (by rw [hU₁, h0, mul_zero])
        have hV₁_monic : V₁.Monic := by
          have hm : ((X - C a₀) * V₁).leadingCoeff = 1 := hV₁ ▸ hV_monic
          rw [leadingCoeff_mul, (monic_X_sub_C a₀).leadingCoeff, one_mul] at hm
          exact hm
        have hU_deg : U.natDegree = U₁.natDegree + 1 := by
          rw [hU₁, natDegree_mul hlin_ne hU₁_ne, natDegree_X_sub_C, add_comm]
        have hV_deg : V.natDegree = V₁.natDegree + 1 := by
          rw [hV₁, (monic_X_sub_C a₀).natDegree_mul hV₁_monic, natDegree_X_sub_C, add_comm]
        refine ih U₁.natDegree (by omega) U₁ V₁ rfl hU₁_ne hV₁_monic (by omega) ?_ ?_
        · intro r hr
          apply hV_roots r
          rw [hV₁, eval_mul, hr, mul_zero]
        · intro x hx
          have hxa : x - a₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ ha₀_S)
          have hr := hrat x hx
          rw [hU₁, hV₁, eval_mul, eval_mul, eval_sub, eval_X, eval_C] at hr
          have hr' : (x - a₀) * (U₁.eval x * (veluDenPoly S).eval x ^ 6) =
              (x - a₀) * (V₁.eval x * (veluResidualPoly S A B).eval x) := by
            linear_combination hr
          exact mul_left_cancel₀ hxa hr'
      · obtain ⟨Q₀, hQ₀_er, hQ₀_x⟩ := Finset.mem_image.mp ha₀_S
        obtain ⟨hQ₀_ne0, hQ₀_G⟩ := Finset.mem_erase.mp hQ₀_er
        cases Q₀ with
        | zero => exact (hQ₀_ne0 rfl).elim
        | some a₀' b₀ hQ₀ =>
          dsimp only [shortPointX] at hQ₀_x
          subst a₀'
          have hb₀_ne : b₀ ≠ 0 := by
            intro hb0
            apply hG.ne_neg_of_ne_zero hQ₀_G hQ₀_ne0
            rw [Affine.Point.neg_some]
            congr 1
            simp [Affine.negY, shortWeierstrassCurve, hb0]
          have hcQ₀ := shortCurve_eq_of_affine hQ₀.1
          set f_poly : K[X] := X ^ 3 + C A * X + C B
          set E₀ : K[X] := f_poly + C (a₀ ^ 3 + A * a₀ + B) - (X + C a₀) * (X - C a₀) ^ 2
          set d := V.natDegree
          let V_even : K[X] := ∑ j ∈ Finset.range (d + 1),
            C (V.coeff j) * (curvePowerPair f_poly E₀ (2 * b₀) j).1 * (X - C a₀) ^ (2 * (d - j))
          let V_odd : K[X] := ∑ j ∈ Finset.range (d + 1),
            C (V.coeff j) * (curvePowerPair f_poly E₀ (2 * b₀) j).2 * (X - C a₀) ^ (2 * (d - j))
          let U_even : K[X] := ∑ j ∈ Finset.range (d + 1),
            C (U.coeff j) * (curvePowerPair f_poly E₀ (2 * b₀) j).1 * (X - C a₀) ^ (2 * (d - j))
          let U_odd : K[X] := ∑ j ∈ Finset.range (d + 1),
            C (U.coeff j) * (curvePowerPair f_poly E₀ (2 * b₀) j).2 * (X - C a₀) ^ (2 * (d - j))
          let Δ_even : K[X] := U * V_even - V * U_even
          let Δ_odd : K[X] := U * V_odd - V * U_odd
          have hpoly_homog : ∀ (P : K[X]) (hP_deg : P.natDegree ≤ d) {x₁ y₁ : K}
              (hx₁a : x₁ - a₀ ≠ 0) (hy₁ : y₁ ^ 2 = f_poly.eval x₁),
              (∑ j ∈ Finset.range (d + 1),
                C (P.coeff j) * (curvePowerPair f_poly E₀ (2 * b₀) j).1 *
                  (X - C a₀) ^ (2 * (d - j))).eval x₁ +
                y₁ * (∑ j ∈ Finset.range (d + 1),
                  C (P.coeff j) * (curvePowerPair f_poly E₀ (2 * b₀) j).2 *
                    (X - C a₀) ^ (2 * (d - j))).eval x₁ =
                (x₁ - a₀) ^ (2 * d) *
                  P.eval (((y₁ + b₀) / (x₁ - a₀)) ^ 2 - x₁ - a₀) := by
            intro P hP_deg x₁ y₁ hx₁a hy₁
            have hN₀ : E₀.eval x₁ + 2 * b₀ * y₁ =
                (y₁ + b₀) ^ 2 - (x₁ + a₀) * (x₁ - a₀) ^ 2 := by
              have hEev : E₀.eval x₁ = f_poly.eval x₁ + (a₀ ^ 3 + A * a₀ + B) -
                  (x₁ + a₀) * (x₁ - a₀) ^ 2 := by
                simp [E₀]
              rw [hEev, ← hy₁, ← hcQ₀]
              ring
            have hx_sub : ((y₁ + b₀) / (x₁ - a₀)) ^ 2 - x₁ - a₀ =
                (E₀.eval x₁ + 2 * b₀ * y₁) / (x₁ - a₀) ^ 2 := by
              rw [hN₀]
              field_simp [hx₁a]
              ring
            rw [eval_finsetSum, eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib,
              hx_sub, eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg), Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp only [eval_mul, eval_pow, eval_sub, eval_C, eval_X]
            have hpair := curvePowerPair_eval f_poly E₀ (2 * b₀) j hy₁
            have hpow_split : (x₁ - a₀) ^ (2 * d) =
                (x₁ - a₀) ^ (2 * j) * (x₁ - a₀) ^ (2 * (d - j)) := by
              rw [← pow_add]
              congr 1
              omega
            have hpow_cancel : (x₁ - a₀) ^ (2 * j) *
                ((E₀.eval x₁ + 2 * b₀ * y₁) / (x₁ - a₀) ^ 2) ^ j =
                (E₀.eval x₁ + 2 * b₀ * y₁) ^ j := by
              rw [div_pow, ← pow_mul, mul_comm 2 j, mul_div_cancel₀ _ (pow_ne_zero _ hx₁a)]
            calc P.coeff j * (curvePowerPair f_poly E₀ (2 * b₀) j).1.eval x₁ *
                    (x₁ - a₀) ^ (2 * (d - j)) +
                  y₁ * (P.coeff j * (curvePowerPair f_poly E₀ (2 * b₀) j).2.eval x₁ *
                    (x₁ - a₀) ^ (2 * (d - j)))
                = P.coeff j * ((curvePowerPair f_poly E₀ (2 * b₀) j).1.eval x₁ +
                    y₁ * (curvePowerPair f_poly E₀ (2 * b₀) j).2.eval x₁) *
                    (x₁ - a₀) ^ (2 * (d - j)) := by ring
              _ = P.coeff j * (E₀.eval x₁ + 2 * b₀ * y₁) ^ j * (x₁ - a₀) ^ (2 * (d - j)) := by
                  rw [hpair]
              _ = (x₁ - a₀) ^ (2 * d) *
                    (P.coeff j * ((E₀.eval x₁ + 2 * b₀ * y₁) / (x₁ - a₀) ^ 2) ^ j) := by
                  rw [hpow_split, ← hpow_cancel]; ring
          -- Show `Δ_even` and `Δ_odd` vanish outside `B₀ = S ∪ f_poly.roots.toFinset`.
          have hf_ne0 : f_poly ≠ 0 := by
            intro hf0
            have hc3 := congrArg (fun p : K[X] ↦ p.coeff 3) hf0
            simp only [f_poly, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
              coeff_zero] at hc3
            norm_num at hc3
          let B₀ : Finset K := S ∪ f_poly.roots.toFinset
          have hΔ_outside : ∀ x₁ : K, x₁ ∉ B₀ → Δ_even.eval x₁ = 0 ∧ Δ_odd.eval x₁ = 0 := by
            intro x₁ hx₁B
            have hx₁S : x₁ ∉ S := fun h ↦ hx₁B (Finset.mem_union_left _ h)
            have hfx₁_ne : f_poly.eval x₁ ≠ 0 := by
              intro hf0
              apply hx₁B
              refine Finset.mem_union_right _ ?_
              rw [Multiset.mem_toFinset, mem_roots hf_ne0, IsRoot]
              exact hf0
            obtain ⟨y₁, hy₁_root⟩ := IsAlgClosed.exists_root (X ^ 2 - C (f_poly.eval x₁))
              (natDegree_pos_iff_degree_pos.mp (by rw [natDegree_X_pow_sub_C]; omega)).ne'
            rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy₁_root
            have hy₁_ne : y₁ ≠ 0 := by
              intro hy0; rw [hy0, zero_pow (by omega)] at hy₁_root
              exact hfx₁_ne hy₁_root.symm
            have hfev_x₁ : f_poly.eval x₁ = x₁ ^ 3 + A * x₁ + B := by simp [f_poly]
            have hns_pos : (shortWeierstrassCurve A B).toAffine.Nonsingular x₁ y₁ := by
              rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
              dsimp [shortWeierstrassCurve]
              refine ⟨by linear_combination hy₁_root.trans hfev_x₁, Or.inr ?_⟩
              rw [zero_mul, add_zero, add_zero]
              exact mul_ne_zero two_ne_zero hy₁_ne
            have hns_neg : (shortWeierstrassCurve A B).toAffine.Nonsingular x₁ (-y₁) := by
              rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
              dsimp [shortWeierstrassCurve]
              refine ⟨by linear_combination hy₁_root.trans hfev_x₁, Or.inr ?_⟩
              rw [zero_mul, add_zero, add_zero]
              exact mul_ne_zero two_ne_zero (neg_ne_zero.mpr hy₁_ne)
            have heval_curve : ∀ (y : K)
                (hns : (shortWeierstrassCurve A B).toAffine.Nonsingular x₁ y),
                Δ_even.eval x₁ + y * Δ_odd.eval x₁ = 0 := by
              intro y hns
              have hy_sq : y ^ 2 = f_poly.eval x₁ := by
                have hc := shortCurve_eq_of_affine hns.1
                have hfev : f_poly.eval x₁ = x₁ ^ 3 + A * x₁ + B := by simp [f_poly]
                exact hc.trans hfev.symm
              have hx₁a : x₁ - a₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hx₁S (h ▸ ha₀_S)
              obtain ⟨x₂, y₂, hns₂, hadd_eq, hx₂S, hveluX_eq, hveluY_eq⟩ :=
                velu_translate_invariance hG (hG.neg_mem hQ₀_G) hns hx₁S
              have hx₂_formula : x₂ = ((y + b₀) / (x₁ - a₀)) ^ 2 - x₁ - a₀ := by
                have hx₁_ne_a₀ : x₁ ≠ a₀ := fun h ↦ hx₁a (sub_eq_zero.mpr h)
                have hsum_ne : ¬ (x₁ = a₀ ∧ y = (shortWeierstrassCurve A B).toAffine.negY a₀
                    ((shortWeierstrassCurve A B).toAffine.negY a₀ b₀)) :=
                  fun h ↦ hx₁_ne_a₀ h.1
                rw [Affine.Point.neg_some, Affine.Point.add_some hsum_ne] at hadd_eq
                have hx_inj := congrArg shortPointX hadd_eq
                dsimp only [shortPointX] at hx_inj
                rw [← hx_inj, Affine.slope_of_X_ne hx₁_ne_a₀]
                dsimp [Affine.addX, Affine.negY, shortWeierstrassCurve]
                ring
              have hres_formula : ∀ {u v : K},
                  (shortWeierstrassCurve A B).toAffine.Nonsingular u v → u ∉ S →
                  (veluResidualPoly S A B).eval u / (veluDenPoly S).eval u ^ 6 =
                    (veluY S A B u v) ^ 2 -
                      ((veluX S A B u) ^ 3 + veluA S A * veluX S A B u + veluB S A B) := by
                intro u v hns_u huS
                have hDu_ne : (veluDenPoly S).eval u ≠ 0 := veluDenPoly_eval_ne_zero huS
                have hcu := shortCurve_eq_of_affine hns_u.1
                unfold veluResidualPoly veluY
                simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
                rw [veluNumPoly_eval A B huS, veluSlopePoly_eval A B huS, ← hcu]
                field_simp [hDu_ne]
              have hR_eq : (veluResidualPoly S A B).eval x₁ / (veluDenPoly S).eval x₁ ^ 6 =
                  (veluResidualPoly S A B).eval x₂ / (veluDenPoly S).eval x₂ ^ 6 := by
                rw [hres_formula hns hx₁S, hres_formula hns₂ hx₂S, hveluX_eq, hveluY_eq]
              have hDx₁ : (veluDenPoly S).eval x₁ ^ 6 ≠ 0 :=
                pow_ne_zero 6 (veluDenPoly_eval_ne_zero hx₁S)
              have hDx₂ : (veluDenPoly S).eval x₂ ^ 6 ≠ 0 :=
                pow_ne_zero 6 (veluDenPoly_eval_ne_zero hx₂S)
              have hUV_eq : U.eval x₁ * V.eval x₂ = V.eval x₁ * U.eval x₂ := by
                have hr1 := hrat x₁ hx₁S
                have hr2 := hrat x₂ hx₂S
                have hR12 := (div_eq_div_iff hDx₁ hDx₂).mp hR_eq
                have hmul : (U.eval x₁ * V.eval x₂ - V.eval x₁ * U.eval x₂) *
                    ((veluDenPoly S).eval x₁ ^ 6 * (veluDenPoly S).eval x₂ ^ 6) = 0 := by
                  calc (U.eval x₁ * V.eval x₂ - V.eval x₁ * U.eval x₂) *
                          ((veluDenPoly S).eval x₁ ^ 6 * (veluDenPoly S).eval x₂ ^ 6)
                      = (U.eval x₁ * (veluDenPoly S).eval x₁ ^ 6) *
                          (V.eval x₂ * (veluDenPoly S).eval x₂ ^ 6) -
                        (V.eval x₁ * (veluDenPoly S).eval x₁ ^ 6) *
                          (U.eval x₂ * (veluDenPoly S).eval x₂ ^ 6) := by ring
                    _ = V.eval x₁ * V.eval x₂ *
                          ((veluResidualPoly S A B).eval x₁ * (veluDenPoly S).eval x₂ ^ 6 -
                            (veluResidualPoly S A B).eval x₂ * (veluDenPoly S).eval x₁ ^ 6) := by
                        rw [hr1, hr2]; ring
                    _ = 0 := by rw [sub_eq_zero.mpr hR12, mul_zero]
                exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hDx₁ hDx₂))
              have hVh := hpoly_homog V le_rfl hx₁a hy_sq
              have hUh := hpoly_homog U hUV_lt.le hx₁a hy_sq
              rw [← hx₂_formula] at hVh hUh
              change (U * V_even - V * U_even).eval x₁ + y * (U * V_odd - V * U_odd).eval x₁ = 0
              simp only [eval_sub, eval_mul]
              calc (U.eval x₁ * V_even.eval x₁ - V.eval x₁ * U_even.eval x₁) +
                      y * (U.eval x₁ * V_odd.eval x₁ - V.eval x₁ * U_odd.eval x₁)
                  = U.eval x₁ * (V_even.eval x₁ + y * V_odd.eval x₁) -
                      V.eval x₁ * (U_even.eval x₁ + y * U_odd.eval x₁) := by ring
                _ = (x₁ - a₀) ^ (2 * d) * (U.eval x₁ * V.eval x₂ - V.eval x₁ * U.eval x₂) := by
                    dsimp only [V_even, V_odd, U_even, U_odd]
                    rw [hVh, hUh]
                    ring
                _ = 0 := by rw [hUV_eq, sub_self, mul_zero]
            have hpos := heval_curve y₁ hns_pos
            have hneg := heval_curve (-y₁) hns_neg
            have hev0 : Δ_even.eval x₁ = 0 := by
              have hsum : 2 * Δ_even.eval x₁ = 0 := by linear_combination hpos + hneg
              exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero
            have hod0 : Δ_odd.eval x₁ = 0 := by
              have hdiff : (2 * y₁) * Δ_odd.eval x₁ = 0 := by linear_combination hpos - hneg
              exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero hy₁_ne)
            exact ⟨hev0, hod0⟩
          have hΔ_even_zero : Δ_even = 0 :=
            polynomial_eq_zero_of_eval_zero_outside_finset B₀ fun x hx ↦ (hΔ_outside x hx).1
          have hΔ_odd_zero : Δ_odd = 0 :=
            polynomial_eq_zero_of_eval_zero_outside_finset B₀ fun x hx ↦ (hΔ_outside x hx).2
          have hat_a₀ : Δ_even.eval a₀ + b₀ * Δ_odd.eval a₀ = 0 := by
            rw [hΔ_even_zero, hΔ_odd_zero]
            simp
          have hy_b₀ : b₀ ^ 2 = f_poly.eval a₀ := by
            have hfev : f_poly.eval a₀ = a₀ ^ 3 + A * a₀ + B := by simp [f_poly]
            exact hcQ₀.trans hfev.symm
          have hE₀_a₀ : E₀.eval a₀ + 2 * b₀ * b₀ = 4 * b₀ ^ 2 := by
            have hEev : E₀.eval a₀ = f_poly.eval a₀ + (a₀ ^ 3 + A * a₀ + B) - 0 := by
              simp [E₀]
            rw [hEev, ← hy_b₀, ← hcQ₀]
            ring
          have hV_at_a₀ : V_even.eval a₀ + b₀ * V_odd.eval a₀ = (4 * b₀ ^ 2) ^ d := by
            dsimp only [V_even, V_odd]
            rw [eval_finsetSum, eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib,
              Finset.sum_eq_single d]
            · simp only [eval_mul, eval_C, Nat.sub_self, mul_zero,
                pow_zero, mul_one]
              have hpair := curvePowerPair_eval f_poly E₀ (2 * b₀) d hy_b₀
              have hVd : V.coeff d = 1 := by
                change V.leadingCoeff = 1
                exact hV_monic
              rw [hVd]
              calc 1 * (curvePowerPair f_poly E₀ (2 * b₀) d).1.eval a₀ +
                      b₀ * (1 * (curvePowerPair f_poly E₀ (2 * b₀) d).2.eval a₀)
                  = (E₀.eval a₀ + 2 * b₀ * b₀) ^ d := by linear_combination hpair
                _ = (4 * b₀ ^ 2) ^ d := by rw [hE₀_a₀]
            · intro j hj hjd
              have hjlt : j < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjd
              have hpos_exp : 2 * (d - j) ≠ 0 := by omega
              simp [eval_mul, eval_pow, sub_self, zero_pow hpos_exp]
            · intro hnot
              exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
          have hat_lhs : Δ_even.eval a₀ + b₀ * Δ_odd.eval a₀ =
              U.eval a₀ * (4 * b₀ ^ 2) ^ d := by
            dsimp only [Δ_even, Δ_odd]
            simp only [eval_sub, eval_mul, ha₀_root, zero_mul, sub_zero]
            calc U.eval a₀ * V_even.eval a₀ + b₀ * (U.eval a₀ * V_odd.eval a₀)
                = U.eval a₀ * (V_even.eval a₀ + b₀ * V_odd.eval a₀) := by ring
              _ = U.eval a₀ * (4 * b₀ ^ 2) ^ d := by rw [hV_at_a₀]
          rw [hat_lhs] at hat_a₀
          have h4b_ne : (4 * b₀ ^ 2) ^ d ≠ 0 :=
            pow_ne_zero d (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb₀_ne))
          exact (mul_eq_zero.mp hat_a₀).elim hU_root h4b_ne
  refine hcancel (veluResidualPoly S A B).natDegree (veluResidualPoly S A B)
    (veluDenPoly S ^ 6) rfl hPR_ne ((veluDenPoly_monic S).pow 6) ?_ ?_
    (fun x _ ↦ by rw [eval_pow]; ring)
  · rw [(veluDenPoly_monic S).natDegree_pow 6, veluDenPoly_natDegree]
    exact hdeg_lt
  · intro r hr
    rw [eval_pow] at hr
    have hDr : (veluDenPoly S).eval r = 0 := eq_zero_of_pow_eq_zero hr
    by_contra hrS
    exact veluDenPoly_eval_ne_zero hrS hDr

/-- **Vélu Point Curve Equation**:
Over any algebraically closed field `K` of characteristic `0`, for any odd-order finite subgroup
`G` of `shortWeierstrassCurve A B` and any point `(x, y)` on the curve with
`x ∉ veluXCoordSet G`, `(veluX S A B x, veluY S A B x y)` lies on
`y² = x³ + veluA S A · x + veluB S A B`. -/
theorem velu_point_curve_equation_of_isAlgClosed [IsAlgClosed K] {A B : K}
    {G : Finset (shortWeierstrassCurve A B).toAffine.Point}
    (hG : IsOddOrderFiniteSubgroup G)
    {x y : K} (hP : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    (hx : x ∉ veluXCoordSet G) :
    let S := veluXCoordSet G
    (veluY S A B x y) ^ 2 =
      (veluX S A B x) ^ 3 + veluA S A * veluX S A B x + veluB S A B := by
  dsimp only
  set S := veluXCoordSet G
  have hP0 := congrArg (fun p : K[X] ↦ p.eval x) (veluResidualPoly_eq_zero_of_isAlgClosed hG)
  rw [eval_zero] at hP0
  unfold veluResidualPoly at hP0
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hP0
  rw [veluNumPoly_eval A B hx, veluSlopePoly_eval A B hx, ← shortCurve_eq_of_affine hP.1] at hP0
  have hD6 : (veluDenPoly S).eval x ^ 6 ≠ 0 := pow_ne_zero 6 (veluDenPoly_eval_ne_zero hx)
  have hfac : (veluDenPoly S).eval x ^ 6 *
      ((veluY S A B x y) ^ 2 -
        ((veluX S A B x) ^ 3 + veluA S A * veluX S A B x + veluB S A B)) = 0 := by
    unfold veluY
    linear_combination hP0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hD6)

end OddOrderSubgroupVelu

end ElementaryVeluIsogeny

/-! ## Section 4: Roquette–Tate Telescoping Addition Law, Curve Equation, and Local `μ_ℓ` Vélu Quotient -/

section RoquetteTateAndLocalMuQuotient

/-! ### 4.1 Short Tate Model and Finite-`N` Telescoping Proof of `(ζ(u₁) + ζ(u₂) - ζ(u₁ u₂))² = x_s(u₁) + x_s(u₂) + x_s(u₁ u₂)` -/

section ShortTateAndZetaQuadratic

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

/-- Short Weierstrass coefficient `A_short(q) = a₄(q) - 1/48` of `tateWeierstrassCurve q`. -/
def tateShortA (q : K) : K :=
  tateA4 q - 1 / 48

/-- Short Weierstrass coefficient `B_short(q) = a₆(q) - a₄(q)/12 + 1/864` of `tateWeierstrassCurve q`. -/
def tateShortB (q : K) : K :=
  tateA6 q - tateA4 q / 12 + 1 / 864

/-- Short Weierstrass `x`-coordinate `x_s(u, q) = X(u, q) + 1/12` on `y² = x³ + A_short(q) x + B_short(q)`. -/
def tateShortX (u q : K) : K :=
  tateX u q + 1 / 12

/-- Short Weierstrass `y`-coordinate `y_s(u, q) = Y(u, q) + X(u, q)/2` on `y² = x³ + A_short(q) x + B_short(q)`. -/
def tateShortY (u q : K) : K :=
  tateY u q + tateX u q / 2

/-- Unipotent (`u = 1`) Weierstrass variable change `(1, -1/12, -1/2, 1/24)` mapping
`shortWeierstrassCurve (tateShortA q) (tateShortB q)` to `tateWeierstrassCurve q`. -/
def tateToShortChange (K : Type*) [Field K] [CharZero K] : VariableChange K where
  u := 1
  r := -1 / 12
  s := -1 / 2
  t := 1 / 24

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateToShortChange_smul (q : K) :
    tateToShortChange K • tateWeierstrassCurve q =
      shortWeierstrassCurve (tateShortA q) (tateShortB q) := by
  ext <;>
    simp [tateToShortChange, tateWeierstrassCurve, shortWeierstrassCurve,
      tateShortA, tateShortB, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆] <;>
    try ring

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem shortTateCurve_Δ (q : K) :
    (shortWeierstrassCurve (tateShortA q) (tateShortB q)).Δ =
      (tateWeierstrassCurve q).Δ := by
  rw [← tateToShortChange_smul q, WeierstrassCurve.variableChange_Δ]
  simp [tateToShortChange]

theorem shortTateCurve_isElliptic {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (shortWeierstrassCurve (tateShortA q) (tateShortB q)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, shortTateCurve_Δ]
  exact (tateWeierstrassCurve_isElliptic hq0 hq1).isUnit

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateShortX_inv (u q : K) :
    tateShortX u⁻¹ q = tateShortX u q := by
  simp [tateShortX, tateX_inv]

theorem tateShortY_inv {u q : K} (hq1 : ‖q‖ < 1) :
    tateShortY u⁻¹ q = -tateShortY u q := by
  unfold tateShortY
  rw [tateY_inv hq1, tateX_inv]
  ring

omit [CharZero K] in
theorem tateShortX_zpow_mul {u q : K} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (m : ℤ) :
    tateShortX (q ^ m * u) q = tateShortX u q := by
  simp [tateShortX, tateX_zpow_mul hq0 hq1 m]

omit [CharZero K] in
theorem tateShortY_zpow_mul {u q : K} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (m : ℤ) :
    tateShortY (q ^ m * u) q = tateShortY u q := by
  simp [tateShortY, tateY_zpow_mul hq0 hq1 m, tateX_zpow_mul hq0 hq1 m]

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateZetaKernel_sq {v : K} (hv1 : v ≠ 1) :
    tateZetaKernel v ^ 2 = tateXKernel v - tateZetaKernel v := by
  have hd : (1 : K) - v ≠ 0 := sub_ne_zero.mpr hv1.symm
  unfold tateZetaKernel tateXKernel
  field_simp [hd]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateZetaKernel_mul_shift {v a : K} (hv1 : v ≠ 1) (ha1 : a ≠ 1) (hav1 : a * v ≠ 1) :
    tateZetaKernel v * tateZetaKernel (a * v) =
      tateZetaKernel a * (tateZetaKernel v - tateZetaKernel (a * v)) -
        tateZetaKernel (a * v) := by
  have hdv : (1 : K) - v ≠ 0 := sub_ne_zero.mpr hv1.symm
  have hda : (1 : K) - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hdav : (1 : K) - a * v ≠ 0 := sub_ne_zero.mpr hav1.symm
  have hdva : (1 : K) - v * a ≠ 0 := by rwa [mul_comm]
  unfold tateZetaKernel
  field_simp [hdv, hda, hdav, hdva]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateZetaKernel_mul_div {v c : K} (hv0 : v ≠ 0) (hv1 : v ≠ 1) (hc1 : c ≠ 1)
    (hcv1 : c * v⁻¹ ≠ 1) :
    tateZetaKernel v * tateZetaKernel (c * v⁻¹) =
      tateZetaKernel c * (tateZetaKernel v + tateZetaKernel (c * v⁻¹) + 1) := by
  have hdv : (1 : K) - v ≠ 0 := sub_ne_zero.mpr hv1.symm
  have hdc : (1 : K) - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  have hdcv : (1 : K) - c * v⁻¹ ≠ 0 := sub_ne_zero.mpr hcv1.symm
  have hvc : v - c ≠ 0 := by
    intro h
    apply hcv1
    rw [(sub_eq_zero.mp h).symm, mul_inv_cancel₀ hv0]
  unfold tateZetaKernel
  field_simp [hv0, hdv, hdc, hdcv, hvc]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateZetaKernel_three_prod_eq_one {v₁ v₂ v₃ : K} (hprod : v₁ * v₂ * v₃ = 1)
    (h₁ : v₁ ≠ 1) (h₂ : v₂ ≠ 1) (h₃ : v₃ ≠ 1) :
    tateZetaKernel v₁ * tateZetaKernel v₂ + tateZetaKernel v₂ * tateZetaKernel v₃ +
        tateZetaKernel v₃ * tateZetaKernel v₁ =
      -(tateZetaKernel v₁ + tateZetaKernel v₂ + tateZetaKernel v₃ + 1) := by
  have hd₁ : (1 : K) - v₁ ≠ 0 := sub_ne_zero.mpr h₁.symm
  have hd₂ : (1 : K) - v₂ ≠ 0 := sub_ne_zero.mpr h₂.symm
  have hd₃ : (1 : K) - v₃ ≠ 0 := sub_ne_zero.mpr h₃.symm
  unfold tateZetaKernel
  field_simp [hd₁, hd₂, hd₃]
  linear_combination -hprod

/-- Finite-`N` partial sum of `tateZeta u q`. -/
def tateZetaPartial (N : ℕ) (u q : K) : K :=
  1 / 2 + tateZetaKernel u +
    ∑ i ∈ Finset.range N,
      (tateZetaKernel (q ^ (i + 1) * u) - tateZetaKernel (q ^ (i + 1) * u⁻¹))

/-- Finite-`N` partial sum of `bilateralTateSum tateXKernel u q`. -/
def tateXPartial (N : ℕ) (u q : K) : K :=
  tateXKernel u +
    ∑ i ∈ Finset.range N,
      (tateXKernel (q ^ (i + 1) * u) + tateXKernel (q ^ (i + 1) * u⁻¹))

/-- Triangular finite-`N` approximation `∑_{d=1}^N d g(q^d) + ∑_{d=N+1}^{2N} (2N + 1 - d) g(q^d)`
to `tateS 1 q`. -/
def tateS1Triangular (N : ℕ) (q : K) : K :=
  ∑ i ∈ Finset.range N,
    (((i + 1 : ℕ) : K) * tateZetaKernel (q ^ (i + 1)) +
      ((N - i : ℕ) : K) * tateZetaKernel (q ^ (N + 1 + i)))

/-- Linear cancelling sum `∑_{i < N} (i + 1) (g(q^{i+1} u) + g(q^{i+1} u⁻¹))`. -/
def tateZetaLinPartial (N : ℕ) (u q : K) : K :=
  ∑ i ∈ Finset.range N,
    ((i + 1 : ℕ) : K) * (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹))

/-- Self-remainder `-2 ∑_{i < N} P(i+1, u) ∑_{j < 2(i+1)} g(q^{N - i + j})` in `tateZetaPartial_sq`. -/
def tateZetaSelfRem (N : ℕ) (u q : K) : K :=
  -2 * ∑ i ∈ Finset.range N,
    (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
      ∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))

/-- Pairwise product `g(q^a u₁) g(q^b u₂) + g(q^a u₁⁻¹) g(q^b u₂⁻¹) + cyc` for `tateZetaCrossRem`. -/
def tateZetaCrossPair (a b : ℕ) (u₁ u₂ u₃ q : K) : K :=
  tateZetaKernel (q ^ a * u₁) * tateZetaKernel (q ^ b * u₂) +
    tateZetaKernel (q ^ a * u₁⁻¹) * tateZetaKernel (q ^ b * u₂⁻¹) +
    tateZetaKernel (q ^ a * u₂) * tateZetaKernel (q ^ b * u₃) +
    tateZetaKernel (q ^ a * u₂⁻¹) * tateZetaKernel (q ^ b * u₃⁻¹) +
    tateZetaKernel (q ^ a * u₃) * tateZetaKernel (q ^ b * u₁) +
    tateZetaKernel (q ^ a * u₃⁻¹) * tateZetaKernel (q ^ b * u₁⁻¹)

/-- Cross-remainder `∑_{i < N} ∑_{j < i + 1} tateZetaCrossPair (i + 1) (N - i + j)` in
`tateZetaPartial_cross`. -/
def tateZetaCrossRem (N : ℕ) (u₁ u₂ u₃ q : K) : K :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (i + 1),
    tateZetaCrossPair (i + 1) (N - i + j) u₁ u₂ u₃ q

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateS1Triangular_succ (N : ℕ) (q : K) :
    tateS1Triangular (N + 1) q =
      tateS1Triangular N q + tateZetaKernel (q ^ (N + 1)) +
        tateZetaKernel (q ^ (2 * (N + 1))) +
        2 * ∑ i ∈ Finset.range N, tateZetaKernel (q ^ (N + 2 + i)) := by
  unfold tateS1Triangular
  rw [Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsub1 : N + 1 - N = 1 := by omega
  have h2M : N + 1 + 1 + N = 2 * (N + 1) := by omega
  rw [hsub1, h2M]
  have hold : (∑ i ∈ Finset.range N, ((N - i : ℕ) : K) * tateZetaKernel (q ^ (N + 1 + i))) =
      ((N : ℕ) : K) * tateZetaKernel (q ^ (N + 1)) +
        ∑ i ∈ Finset.range N, ((N - (i + 1) : ℕ) : K) * tateZetaKernel (q ^ (N + 2 + i)) := by
    rcases N with _ | m
    · simp
    · rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.sub_zero, add_zero, Nat.sub_self, Nat.cast_zero, zero_mul]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 3
      omega
  have hdiff_mid : (∑ i ∈ Finset.range N,
        ((N + 1 - i : ℕ) : K) * tateZetaKernel (q ^ (N + 1 + 1 + i))) -
      (∑ i ∈ Finset.range N,
        ((N - (i + 1) : ℕ) : K) * tateZetaKernel (q ^ (N + 2 + i))) =
      2 * ∑ i ∈ Finset.range N, tateZetaKernel (q ^ (N + 2 + i)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : i < N := Finset.mem_range.mp hi
    have hnat : ((N + 1 - i : ℕ) : K) - ((N - (i + 1) : ℕ) : K) = 2 := by
      have h1 : N + 1 - i = (N - (i + 1)) + 2 := by omega
      rw [h1, Nat.cast_add, Nat.cast_ofNat]
      ring
    have hexp : N + 1 + 1 + i = N + 2 + i := by omega
    rw [hexp, ← sub_mul, hnat]
  rw [hold]
  push_cast
  linear_combination hdiff_mid

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateZetaSelfRem_succ (N : ℕ) (u q : K) :
    tateZetaSelfRem (N + 1) u q - tateZetaSelfRem N u q =
      -2 * (∑ i ∈ Finset.range N,
          (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
            (tateZetaKernel (q ^ (N + 1 + (i + 1))) - tateZetaKernel (q ^ (N + 1 - (i + 1))))) -
        2 * (tateZetaKernel (q ^ (N + 1) * u) + tateZetaKernel (q ^ (N + 1) * u⁻¹)) *
          (tateZetaKernel (q ^ (N + 1)) + tateZetaKernel (q ^ (2 * (N + 1))) +
            ∑ i ∈ Finset.range N,
              (tateZetaKernel (q ^ (N + 1 - (i + 1))) + tateZetaKernel (q ^ (N + 1 + (i + 1))))) := by
  unfold tateZetaSelfRem
  rw [Finset.sum_range_succ]
  have hwindow_diff : (∑ i ∈ Finset.range N,
      (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
        ∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N + 1 - i + j))) -
      (∑ i ∈ Finset.range N,
      (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
        ∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))) =
      ∑ i ∈ Finset.range N,
        (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
          (tateZetaKernel (q ^ (N + 1 + (i + 1))) - tateZetaKernel (q ^ (N + 1 - (i + 1)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← mul_sub]
    congr 1
    have hlt : i < N := Finset.mem_range.mp hi
    have hshift : (∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N + 1 - i + j))) =
        ∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j + 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he : N + 1 - i + j = N - i + j + 1 := by omega
      rw [he]
    rw [hshift]
    have h1 := Finset.sum_range_succ (fun j ↦ tateZetaKernel (q ^ (N - i + j))) (2 * (i + 1))
    have h2 := Finset.sum_range_succ' (fun j ↦ tateZetaKernel (q ^ (N - i + j))) (2 * (i + 1))
    simp only [← add_assoc] at h2
    have ha : N - i + 2 * (i + 1) = N + 1 + (i + 1) := by omega
    have hb : N - i + 0 = N + 1 - (i + 1) := by omega
    rw [ha] at h1
    rw [hb] at h2
    linear_combination h1 - h2
  have hlast_window : (∑ j ∈ Finset.range (2 * (N + 1)), tateZetaKernel (q ^ (N + 1 - N + j))) =
      tateZetaKernel (q ^ (N + 1)) + tateZetaKernel (q ^ (2 * (N + 1))) +
        ∑ i ∈ Finset.range N,
          (tateZetaKernel (q ^ (N + 1 - (i + 1))) + tateZetaKernel (q ^ (N + 1 + (i + 1)))) := by
    have h2 : 2 * (N + 1) = (N + 1) + (N + 1) := two_mul (N + 1)
    rw [h2, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : N + 1 - N + N = N + 1 := by omega
    have h3 : N + 1 - N + (N + 1 + N) = 2 * (N + 1) := by omega
    rw [h1, h3]
    have href : (∑ x ∈ Finset.range N, tateZetaKernel (q ^ (N + 1 - N + x))) =
        ∑ i ∈ Finset.range N, tateZetaKernel (q ^ (N + 1 - (i + 1))) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i < N := Finset.mem_range.mp hi
      congr 2; omega
    have hright : (∑ x ∈ Finset.range N, tateZetaKernel (q ^ (N + 1 - N + (N + 1 + x)))) =
        ∑ i ∈ Finset.range N, tateZetaKernel (q ^ (N + 1 + (i + 1))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2; omega
    rw [href, hright, Finset.sum_add_distrib, ← h2]
    have hcomm : ∀ x₁ x₂ x₃ x₄ : K, (x₁ + x₂) + (x₃ + x₄) = x₂ + x₄ + (x₁ + x₃) :=
      fun _ _ _ _ ↦ by ring
    exact hcomm _ _ _ _
  rw [hlast_window]
  linear_combination -2 * hwindow_diff

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateZetaCrossRem_succ (N : ℕ) (u₁ u₂ u₃ q : K) :
    tateZetaCrossRem (N + 1) u₁ u₂ u₃ q - tateZetaCrossRem N u₁ u₂ u₃ q =
      (∑ i ∈ Finset.range N,
        (tateZetaCrossPair (i + 1) (N + 1) u₁ u₂ u₃ q -
          tateZetaCrossPair (i + 1) (N - i) u₁ u₂ u₃ q)) +
      (∑ j ∈ Finset.range N, tateZetaCrossPair (N + 1) (j + 1) u₁ u₂ u₃ q) +
      tateZetaCrossPair (N + 1) (N + 1) u₁ u₂ u₃ q := by
  unfold tateZetaCrossRem
  rw [Finset.sum_range_succ]
  have hmid : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (i + 1),
        tateZetaCrossPair (i + 1) (N + 1 - i + j) u₁ u₂ u₃ q) -
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (i + 1),
        tateZetaCrossPair (i + 1) (N - i + j) u₁ u₂ u₃ q) =
      ∑ i ∈ Finset.range N,
        (tateZetaCrossPair (i + 1) (N + 1) u₁ u₂ u₃ q -
          tateZetaCrossPair (i + 1) (N - i) u₁ u₂ u₃ q) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : i < N := Finset.mem_range.mp hi
    have hshift : (∑ j ∈ Finset.range (i + 1),
          tateZetaCrossPair (i + 1) (N + 1 - i + j) u₁ u₂ u₃ q) =
        ∑ j ∈ Finset.range (i + 1),
          tateZetaCrossPair (i + 1) (N - i + j + 1) u₁ u₂ u₃ q := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he : N + 1 - i + j = N - i + j + 1 := by omega
      rw [he]
    rw [hshift]
    have h1 := Finset.sum_range_succ
      (fun j ↦ tateZetaCrossPair (i + 1) (N - i + j) u₁ u₂ u₃ q) (i + 1)
    have h2 := Finset.sum_range_succ'
      (fun j ↦ tateZetaCrossPair (i + 1) (N - i + j) u₁ u₂ u₃ q) (i + 1)
    simp only [← add_assoc] at h2
    have ha : N - i + (i + 1) = N + 1 := by omega
    have hb : N - i + 0 = N - i := by omega
    rw [ha] at h1
    rw [hb] at h2
    linear_combination h1 - h2
  have hlast : (∑ j ∈ Finset.range (N + 1),
        tateZetaCrossPair (N + 1) (N + 1 - N + j) u₁ u₂ u₃ q) =
      (∑ j ∈ Finset.range N, tateZetaCrossPair (N + 1) (j + 1) u₁ u₂ u₃ q) +
        tateZetaCrossPair (N + 1) (N + 1) u₁ u₂ u₃ q := by
    rw [Finset.sum_range_succ]
    have htop : N + 1 - N + N = N + 1 := by omega
    rw [htop]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have he : N + 1 - N + j = j + 1 := by omega
    rw [he]
  rw [hlast]
  linear_combination hmid

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- **Finite-`N` One-Variable Quadratic Identity for `tateZetaPartial`**:
`Z_N(u)² = X_N(u) - 2 s_{1,N}(q) + 1/4 - 2 L_N(u) + R_{self, N}(u)`. -/
theorem tateZetaPartial_sq {u q : K} (hq0 : q ≠ 0) (hq_pow1 : ∀ d : ℕ, 1 ≤ d → q ^ d ≠ 1)
    (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) (N : ℕ) :
    tateZetaPartial N u q ^ 2 =
      tateXPartial N u q - 2 * tateS1Triangular N q + 1 / 4 -
        2 * tateZetaLinPartial N u q + tateZetaSelfRem N u q := by
  have hu_pos : ∀ k : ℕ, q ^ k * u ≠ 1 := fun k ↦ by
    simpa only [zpow_natCast] using hu_not_pow (k : ℤ)
  have hu_neg : ∀ k : ℕ, q ^ k * u⁻¹ ≠ 1 := fun k hk ↦ by
    apply hu_not_pow (- (k : ℤ))
    rw [zpow_neg, zpow_natCast]
    have hqk : q ^ k ≠ 0 := pow_ne_zero k hq0
    have h1 : q ^ k = u := (mul_inv_eq_one₀ hu0).mp hk
    rw [h1, inv_mul_cancel₀ hu0]
  induction N with
  | zero =>
    simp only [tateZetaPartial, tateXPartial, tateS1Triangular, tateZetaLinPartial,
      tateZetaSelfRem, Finset.range_zero, Finset.sum_empty, add_zero, mul_zero, sub_zero]
    have hsq := tateZetaKernel_sq (by simpa using hu_pos 0)
    linear_combination hsq
  | succ N ih =>
    set M := N + 1
    have hZ_step : tateZetaPartial M u q = tateZetaPartial N u q +
        (tateZetaKernel (q ^ M * u) - tateZetaKernel (q ^ M * u⁻¹)) := by
      unfold tateZetaPartial
      rw [Finset.sum_range_succ, ← add_assoc]
    have hX_step : tateXPartial M u q = tateXPartial N u q +
        (tateXKernel (q ^ M * u) + tateXKernel (q ^ M * u⁻¹)) := by
      unfold tateXPartial
      rw [Finset.sum_range_succ, ← add_assoc]
    have hL_step : tateZetaLinPartial M u q = tateZetaLinPartial N u q +
        ((M : ℕ) : K) * (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) := by
      unfold tateZetaLinPartial
      rw [Finset.sum_range_succ]
    have hqM0 : q ^ M ≠ 0 := pow_ne_zero M hq0
    have hDM_sq : (tateZetaKernel (q ^ M * u) - tateZetaKernel (q ^ M * u⁻¹)) ^ 2 =
        (tateXKernel (q ^ M * u) + tateXKernel (q ^ M * u⁻¹)) -
          (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) -
          2 * tateZetaKernel (q ^ (2 * M)) *
            (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹) + 1) := by
      have h1 := tateZetaKernel_sq (hu_pos M)
      have h2 := tateZetaKernel_sq (hu_neg M)
      have hprod : q ^ (2 * M) * (q ^ M * u)⁻¹ = q ^ M * u⁻¹ := by
        rw [two_mul, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel_right₀ hqM0]
      have h3 := tateZetaKernel_mul_div (mul_ne_zero hqM0 hu0) (hu_pos M)
        (hq_pow1 (2 * M) (by omega)) (by rw [hprod]; exact hu_neg M)
      rw [hprod] at h3
      linear_combination h1 + h2 - 2 * h3
    have hlead_cross : 2 * (tateZetaKernel (q ^ M * u) - tateZetaKernel (q ^ M * u⁻¹)) *
        (1 / 2 + tateZetaKernel u) =
        -(tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) -
          2 * tateZetaKernel (q ^ M) -
          2 * tateZetaKernel (q ^ M) *
            (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) := by
      have h1 := tateZetaKernel_mul_shift (by simpa using hu_pos 0)
        (hq_pow1 M (by omega)) (hu_pos M)
      have h2 := tateZetaKernel_mul_div hu0 (by simpa using hu_pos 0)
        (hq_pow1 M (by omega)) (hu_neg M)
      linear_combination 2 * h1 - 2 * h2
    have hmid_cross : 2 * (tateZetaKernel (q ^ M * u) - tateZetaKernel (q ^ M * u⁻¹)) *
        (∑ i ∈ Finset.range N,
          (tateZetaKernel (q ^ (i + 1) * u) - tateZetaKernel (q ^ (i + 1) * u⁻¹))) =
        ∑ i ∈ Finset.range N,
          2 * (tateZetaKernel (q ^ (M - (i + 1))) *
              ((tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) -
                (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹))) -
            (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) -
            tateZetaKernel (q ^ (M + (i + 1))) *
              ((tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) +
                (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) + 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i < N := Finset.mem_range.mp hi
      have hsub_pos : 1 ≤ M - (i + 1) := by omega
      have hpow_sub : q ^ (M - (i + 1)) * (q ^ (i + 1) * u) = q ^ M * u := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      have hpow_sub_inv : q ^ (M - (i + 1)) * (q ^ (i + 1) * u⁻¹) = q ^ M * u⁻¹ := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      have h1 := tateZetaKernel_mul_shift (hu_pos (i + 1))
        (hq_pow1 (M - (i + 1)) hsub_pos) (by rw [hpow_sub]; exact hu_pos M)
      rw [hpow_sub] at h1
      have h2 := tateZetaKernel_mul_shift (hu_neg (i + 1))
        (hq_pow1 (M - (i + 1)) hsub_pos) (by rw [hpow_sub_inv]; exact hu_neg M)
      rw [hpow_sub_inv] at h2
      have hpow_add1 : q ^ (M + (i + 1)) * (q ^ M * u)⁻¹ = q ^ (i + 1) * u⁻¹ := by
        rw [pow_add, mul_inv]
        calc q ^ M * q ^ (i + 1) * ((q ^ M)⁻¹ * u⁻¹)
            = (q ^ M * (q ^ M)⁻¹) * (q ^ (i + 1) * u⁻¹) := by ring
          _ = q ^ (i + 1) * u⁻¹ := by rw [mul_inv_cancel₀ hqM0, one_mul]
      have h3 := tateZetaKernel_mul_div (mul_ne_zero hqM0 hu0) (hu_pos M)
        (hq_pow1 (M + (i + 1)) (by omega)) (by rw [hpow_add1]; exact hu_neg (i + 1))
      rw [hpow_add1] at h3
      have hpow_add2 : q ^ (M + (i + 1)) * (q ^ M * u⁻¹)⁻¹ = q ^ (i + 1) * u := by
        rw [pow_add, mul_inv, inv_inv]
        calc q ^ M * q ^ (i + 1) * ((q ^ M)⁻¹ * u)
            = (q ^ M * (q ^ M)⁻¹) * (q ^ (i + 1) * u) := by ring
          _ = q ^ (i + 1) * u := by rw [mul_inv_cancel₀ hqM0, one_mul]
      have h4 := tateZetaKernel_mul_div (mul_ne_zero hqM0 (inv_ne_zero hu0)) (hu_neg M)
        (hq_pow1 (M + (i + 1)) (by omega)) (by rw [hpow_add2]; exact hu_pos (i + 1))
      rw [hpow_add2] at h4
      linear_combination 2 * h1 + 2 * h2 - 2 * h3 - 2 * h4
    have hZ_expand : tateZetaPartial M u q ^ 2 =
        tateZetaPartial N u q ^ 2 +
          (tateZetaKernel (q ^ M * u) - tateZetaKernel (q ^ M * u⁻¹)) ^ 2 +
          2 * (tateZetaKernel (q ^ M * u) - tateZetaKernel (q ^ M * u⁻¹)) *
            (1 / 2 + tateZetaKernel u) +
          2 * (tateZetaKernel (q ^ M * u) - tateZetaKernel (q ^ M * u⁻¹)) *
            (∑ i ∈ Finset.range N,
              (tateZetaKernel (q ^ (i + 1) * u) - tateZetaKernel (q ^ (i + 1) * u⁻¹))) := by
      rw [hZ_step]
      unfold tateZetaPartial
      ring
    have hsum_const : (∑ _i ∈ Finset.range N,
        (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹))) =
        (N : K) * (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hrem_step := tateZetaSelfRem_succ N u q
    have hs1_step := tateS1Triangular_succ N q
    have hmid_split : (∑ i ∈ Finset.range N,
        2 * (tateZetaKernel (q ^ (M - (i + 1))) *
            ((tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) -
              (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹))) -
          (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) -
          tateZetaKernel (q ^ (M + (i + 1))) *
            ((tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) +
              (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) + 2))) =
        -2 * (∑ i ∈ Finset.range N,
          (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
            (tateZetaKernel (q ^ (M + (i + 1))) - tateZetaKernel (q ^ (M - (i + 1))))) -
        2 * (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹)) *
          (∑ i ∈ Finset.range N,
            (tateZetaKernel (q ^ (M - (i + 1))) + tateZetaKernel (q ^ (M + (i + 1))))) -
        2 * ((N : K) * (tateZetaKernel (q ^ M * u) + tateZetaKernel (q ^ M * u⁻¹))) -
        4 * ∑ i ∈ Finset.range N, tateZetaKernel (q ^ (N + 2 + i)) := by
      have h1 : (∑ i ∈ Finset.range N, tateZetaKernel (q ^ (M + (i + 1)))) =
          ∑ i ∈ Finset.range N, tateZetaKernel (q ^ (N + 2 + i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have he : M + (i + 1) = N + 2 + i := by omega
        rw [he]
      rw [← h1, ← hsum_const, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hZ_expand, ih, hDM_sq, hlead_cross, hmid_cross, hmid_split, hX_step, hs1_step, hL_step]
    dsimp only [M] at hrem_step ⊢
    simp only [Nat.succ_sub_succ_eq_sub] at hrem_step ⊢
    push_cast
    linear_combination -hrem_step

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- **Finite-`N` Three-Variable Cross Identity for `tateZetaPartial`** (`u₁ u₂ u₃ = 1`):
`Z_N(u₁) Z_N(u₂) + Z_N(u₂) Z_N(u₃) + Z_N(u₃) Z_N(u₁) = -1/4 + L_N(u₁) + L_N(u₂) + L_N(u₃) + R_{cross, N}`. -/
theorem tateZetaPartial_cross {u₁ u₂ u₃ q : K} (hprod : u₁ * u₂ * u₃ = 1)
    (hq0 : q ≠ 0) (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1)
    (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1) (hu₃ : ∀ m : ℤ, q ^ m * u₃ ≠ 1) (N : ℕ) :
    tateZetaPartial N u₁ q * tateZetaPartial N u₂ q +
        tateZetaPartial N u₂ q * tateZetaPartial N u₃ q +
        tateZetaPartial N u₃ q * tateZetaPartial N u₁ q =
      -1 / 4 + tateZetaLinPartial N u₁ q + tateZetaLinPartial N u₂ q +
        tateZetaLinPartial N u₃ q + tateZetaCrossRem N u₁ u₂ u₃ q := by
  have hu₁0 : u₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul, zero_mul] at hprod; exact zero_ne_one hprod
  have hu₂0 : u₂ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, zero_mul] at hprod; exact zero_ne_one hprod
  have hu₃0 : u₃ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hprod; exact zero_ne_one hprod
  have hinv_prod : u₁⁻¹ * u₂⁻¹ * u₃⁻¹ = 1 := by
    rw [← mul_inv, ← mul_inv, hprod, inv_one]
  have hpos : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) → ∀ k : ℕ, q ^ k * w ≠ 1 :=
    fun _ hw k ↦ by simpa only [zpow_natCast] using hw (k : ℤ)
  have hneg : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) → ∀ k : ℕ, q ^ k * w⁻¹ ≠ 1 := by
    intro w hw0 hw k hk
    apply hw (- (k : ℤ))
    rw [zpow_neg, zpow_natCast]
    have h1 : q ^ k = w := (mul_inv_eq_one₀ hw0).mp hk
    rw [h1, inv_mul_cancel₀ hw0]
  have hne_inv : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) → w⁻¹ ≠ 1 := fun hw0 hw ↦ by
    simpa using hneg hw0 hw 0
  induction N with
  | zero =>
    simp only [tateZetaPartial, tateZetaLinPartial, tateZetaCrossRem, Finset.range_zero,
      Finset.sum_empty, add_zero]
    have h3 := tateZetaKernel_three_prod_eq_one hprod
      (by simpa using hpos hu₁0 hu₁ 0)
      (by simpa using hpos hu₂0 hu₂ 0)
      (by simpa using hpos hu₃0 hu₃ 0)
    linear_combination h3
  | succ N ih =>
    set M := N + 1
    have hZ1 : tateZetaPartial M u₁ q = tateZetaPartial N u₁ q +
        (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) := by
      unfold tateZetaPartial; rw [Finset.sum_range_succ, ← add_assoc]
    have hZ2 : tateZetaPartial M u₂ q = tateZetaPartial N u₂ q +
        (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) := by
      unfold tateZetaPartial; rw [Finset.sum_range_succ, ← add_assoc]
    have hZ3 : tateZetaPartial M u₃ q = tateZetaPartial N u₃ q +
        (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) := by
      unfold tateZetaPartial; rw [Finset.sum_range_succ, ← add_assoc]
    have hL : ∀ w : K, tateZetaLinPartial M w q = tateZetaLinPartial N w q +
        ((M : ℕ) : K) * (tateZetaKernel (q ^ M * w) + tateZetaKernel (q ^ M * w⁻¹)) := by
      intro w; unfold tateZetaLinPartial; rw [Finset.sum_range_succ]
    have hqM0 : q ^ M ≠ 0 := pow_ne_zero M hq0
    -- Family (A): the 6 permutations of `(q^M w_a, (q^M w_c⁻¹)⁻¹, w_b)` (`= 1`):
    have hpA : ∀ {x y z : K}, x * y * z = 1 → (q ^ M * x) * (q ^ M * z⁻¹)⁻¹ * y = 1 := by
      intro x y z hxyz
      rw [mul_inv, inv_inv]
      calc (q ^ M * x) * ((q ^ M)⁻¹ * z) * y
          = (q ^ M * (q ^ M)⁻¹) * (x * y * z) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hqM0, hxyz, one_mul]
    have hinv_qM : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) →
        tateZetaKernel (q ^ M * w⁻¹) + tateZetaKernel ((q ^ M * w⁻¹)⁻¹) = -1 :=
      fun hw0 hw ↦ tateZetaKernel_add_inv (mul_ne_zero hqM0 (inv_ne_zero hw0)) (hneg hw0 hw M)
    have hne_qMinv : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) → (q ^ M * w⁻¹)⁻¹ ≠ 1 :=
      fun hw0 hw h1 ↦ hneg hw0 hw M (inv_eq_one.mp h1)
    have hu1_ne1 : u₁ ≠ 1 := by simpa using hpos hu₁0 hu₁ 0
    have hu2_ne1 : u₂ ≠ 1 := by simpa using hpos hu₂0 hu₂ 0
    have hu3_ne1 : u₃ ≠ 1 := by simpa using hpos hu₃0 hu₃ 0
    have hA1 := tateZetaKernel_three_prod_eq_one (hpA hprod)
      (hpos hu₁0 hu₁ M) (hne_qMinv hu₃0 hu₃) hu2_ne1
    have hA2 := tateZetaKernel_three_prod_eq_one
      (hpA (show u₂ * u₃ * u₁ = 1 by linear_combination hprod))
      (hpos hu₂0 hu₂ M) (hne_qMinv hu₁0 hu₁) hu3_ne1
    have hA3 := tateZetaKernel_three_prod_eq_one
      (hpA (show u₃ * u₁ * u₂ = 1 by linear_combination hprod))
      (hpos hu₃0 hu₃ M) (hne_qMinv hu₂0 hu₂) hu1_ne1
    have hA4 := tateZetaKernel_three_prod_eq_one
      (hpA (show u₁ * u₃ * u₂ = 1 by linear_combination hprod))
      (hpos hu₁0 hu₁ M) (hne_qMinv hu₂0 hu₂) hu3_ne1
    have hA5 := tateZetaKernel_three_prod_eq_one
      (hpA (show u₂ * u₁ * u₃ = 1 by linear_combination hprod))
      (hpos hu₂0 hu₂ M) (hne_qMinv hu₃0 hu₃) hu1_ne1
    have hA6 := tateZetaKernel_three_prod_eq_one
      (hpA (show u₃ * u₂ * u₁ = 1 by linear_combination hprod))
      (hpos hu₃0 hu₃ M) (hne_qMinv hu₁0 hu₁) hu2_ne1
    have hcorner :
        (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) * (1 / 2 + tateZetaKernel u₂) +
        (1 / 2 + tateZetaKernel u₁) * (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
        (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) * (1 / 2 + tateZetaKernel u₃) +
        (1 / 2 + tateZetaKernel u₂) * (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
        (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) * (1 / 2 + tateZetaKernel u₁) +
        (1 / 2 + tateZetaKernel u₃) * (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) +
        (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) *
          (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
        (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) *
          (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
        (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) *
          (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) =
        (tateZetaKernel (q ^ M * u₁) + tateZetaKernel (q ^ M * u₁⁻¹)) +
          (tateZetaKernel (q ^ M * u₂) + tateZetaKernel (q ^ M * u₂⁻¹)) +
          (tateZetaKernel (q ^ M * u₃) + tateZetaKernel (q ^ M * u₃⁻¹)) +
          tateZetaCrossPair M M u₁ u₂ u₃ q := by
      unfold tateZetaCrossPair
      have hq1m := hinv_qM hu₁0 hu₁
      have hq2m := hinv_qM hu₂0 hu₂
      have hq3m := hinv_qM hu₃0 hu₃
      linear_combination
        hA1 + hA2 + hA3 + hA4 + hA5 + hA6 -
        (tateZetaKernel (q ^ M * u₁) + tateZetaKernel (q ^ M * u₂) +
          tateZetaKernel u₁ + tateZetaKernel u₂ + 2) * hq3m -
        (tateZetaKernel (q ^ M * u₂) + tateZetaKernel (q ^ M * u₃) +
          tateZetaKernel u₂ + tateZetaKernel u₃ + 2) * hq1m -
        (tateZetaKernel (q ^ M * u₃) + tateZetaKernel (q ^ M * u₁) +
          tateZetaKernel u₃ + tateZetaKernel u₁ + 2) * hq2m
    -- Families (B) & (C): `1 ≤ a ≤ N` (`i ∈ Finset.range N`, `a = i + 1`, `b = N - i`):
    have hmid_step :
        (∑ i ∈ Finset.range N,
          ((tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) *
              (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) +
            (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) *
              (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
            (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) *
              (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) +
            (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) *
              (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
            (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) *
              (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) +
            (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) *
              (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)))) =
        (N : K) * ((tateZetaKernel (q ^ M * u₁) + tateZetaKernel (q ^ M * u₁⁻¹)) +
            (tateZetaKernel (q ^ M * u₂) + tateZetaKernel (q ^ M * u₂⁻¹)) +
            (tateZetaKernel (q ^ M * u₃) + tateZetaKernel (q ^ M * u₃⁻¹))) +
          (∑ i ∈ Finset.range N,
            (tateZetaCrossPair (i + 1) M u₁ u₂ u₃ q -
              tateZetaCrossPair (i + 1) (N - i) u₁ u₂ u₃ q)) +
          (∑ i ∈ Finset.range N, tateZetaCrossPair M (i + 1) u₁ u₂ u₃ q) := by
      have hpt : ∀ i ∈ Finset.range N,
          (-tateZetaKernel (q ^ M * u₁) * tateZetaKernel (q ^ (i + 1) * u₂⁻¹) -
            tateZetaKernel (q ^ (N - i) * u₁⁻¹) * tateZetaKernel (q ^ M * u₂) -
            tateZetaKernel (q ^ M * u₂) * tateZetaKernel (q ^ (i + 1) * u₃⁻¹) -
            tateZetaKernel (q ^ (N - i) * u₂⁻¹) * tateZetaKernel (q ^ M * u₃) -
            tateZetaKernel (q ^ M * u₃) * tateZetaKernel (q ^ (i + 1) * u₁⁻¹) -
            tateZetaKernel (q ^ (N - i) * u₃⁻¹) * tateZetaKernel (q ^ M * u₁) -
            tateZetaKernel (q ^ M * u₁⁻¹) * tateZetaKernel (q ^ (i + 1) * u₂) -
            tateZetaKernel (q ^ (N - i) * u₁) * tateZetaKernel (q ^ M * u₂⁻¹) -
            tateZetaKernel (q ^ M * u₂⁻¹) * tateZetaKernel (q ^ (i + 1) * u₃) -
            tateZetaKernel (q ^ (N - i) * u₂) * tateZetaKernel (q ^ M * u₃⁻¹) -
            tateZetaKernel (q ^ M * u₃⁻¹) * tateZetaKernel (q ^ (i + 1) * u₁) -
            tateZetaKernel (q ^ (N - i) * u₃) * tateZetaKernel (q ^ M * u₁⁻¹) +
            tateZetaCrossPair (i + 1) (N - i) u₁ u₂ u₃ q) =
          (tateZetaKernel (q ^ M * u₁) + tateZetaKernel (q ^ M * u₁⁻¹)) +
            (tateZetaKernel (q ^ M * u₂) + tateZetaKernel (q ^ M * u₂⁻¹)) +
            (tateZetaKernel (q ^ M * u₃) + tateZetaKernel (q ^ M * u₃⁻¹)) := by
        intro i hi
        have hlt : i < N := Finset.mem_range.mp hi
        set a := i + 1
        set b := N - i
        have hab : a + b = M := by omega
        have hqa : q ^ a ≠ 0 := pow_ne_zero a hq0
        have hqb : q ^ b ≠ 0 := pow_ne_zero b hq0
        have hpB : ∀ {x y z : K}, x * y * z = 1 →
            (q ^ M * x) * (q ^ a * y⁻¹)⁻¹ * (q ^ b * z⁻¹)⁻¹ = 1 := by
          intro x y z hxyz
          rw [mul_inv, mul_inv, inv_inv, inv_inv, ← hab, pow_add]
          calc (q ^ a * q ^ b * x) * ((q ^ a)⁻¹ * y) * ((q ^ b)⁻¹ * z)
              = (q ^ a * (q ^ a)⁻¹) * (q ^ b * (q ^ b)⁻¹) * (x * y * z) := by ring
            _ = 1 := by rw [mul_inv_cancel₀ hqa, mul_inv_cancel₀ hqb, hxyz]; ring
        have hinv_qa : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) →
            tateZetaKernel (q ^ a * w⁻¹) + tateZetaKernel ((q ^ a * w⁻¹)⁻¹) = -1 :=
          fun hw0 hw ↦ tateZetaKernel_add_inv (mul_ne_zero hqa (inv_ne_zero hw0)) (hneg hw0 hw a)
        have hinv_qb : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) →
            tateZetaKernel (q ^ b * w⁻¹) + tateZetaKernel ((q ^ b * w⁻¹)⁻¹) = -1 :=
          fun hw0 hw ↦ tateZetaKernel_add_inv (mul_ne_zero hqb (inv_ne_zero hw0)) (hneg hw0 hw b)
        have hinv_qap : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) →
            tateZetaKernel (q ^ a * w) + tateZetaKernel ((q ^ a * w)⁻¹) = -1 :=
          fun hw0 hw ↦ tateZetaKernel_add_inv (mul_ne_zero hqa hw0) (hpos hw0 hw a)
        have hinv_qbp : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) →
            tateZetaKernel (q ^ b * w) + tateZetaKernel ((q ^ b * w)⁻¹) = -1 :=
          fun hw0 hw ↦ tateZetaKernel_add_inv (mul_ne_zero hqb hw0) (hpos hw0 hw b)
        have hne_qa : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) → (q ^ a * w⁻¹)⁻¹ ≠ 1 :=
          fun hw0 hw h1 ↦ hneg hw0 hw a (inv_eq_one.mp h1)
        have hne_qb : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) → (q ^ b * w⁻¹)⁻¹ ≠ 1 :=
          fun hw0 hw h1 ↦ hneg hw0 hw b (inv_eq_one.mp h1)
        have hne_qap : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) → (q ^ a * w)⁻¹ ≠ 1 :=
          fun hw0 hw h1 ↦ hpos hw0 hw a (inv_eq_one.mp h1)
        have hne_qbp : ∀ {w : K}, w ≠ 0 → (∀ m : ℤ, q ^ m * w ≠ 1) → (q ^ b * w)⁻¹ ≠ 1 :=
          fun hw0 hw h1 ↦ hpos hw0 hw b (inv_eq_one.mp h1)
        have hB1 := tateZetaKernel_three_prod_eq_one (hpB hprod)
          (hpos hu₁0 hu₁ M) (hne_qa hu₂0 hu₂) (hne_qb hu₃0 hu₃)
        have hB2 := tateZetaKernel_three_prod_eq_one
          (hpB (show u₂ * u₃ * u₁ = 1 by linear_combination hprod))
          (hpos hu₂0 hu₂ M) (hne_qa hu₃0 hu₃) (hne_qb hu₁0 hu₁)
        have hB3 := tateZetaKernel_three_prod_eq_one
          (hpB (show u₃ * u₁ * u₂ = 1 by linear_combination hprod))
          (hpos hu₃0 hu₃ M) (hne_qa hu₁0 hu₁) (hne_qb hu₂0 hu₂)
        have hC1 := tateZetaKernel_three_prod_eq_one (hpB hinv_prod)
          (hneg hu₁0 hu₁ M) (by simpa only [inv_inv] using hne_qap hu₂0 hu₂)
          (by simpa only [inv_inv] using hne_qbp hu₃0 hu₃)
        have hC2 := tateZetaKernel_three_prod_eq_one
          (hpB (show u₂⁻¹ * u₃⁻¹ * u₁⁻¹ = 1 by linear_combination hinv_prod))
          (hneg hu₂0 hu₂ M) (by simpa only [inv_inv] using hne_qap hu₃0 hu₃)
          (by simpa only [inv_inv] using hne_qbp hu₁0 hu₁)
        have hC3 := tateZetaKernel_three_prod_eq_one
          (hpB (show u₃⁻¹ * u₁⁻¹ * u₂⁻¹ = 1 by linear_combination hinv_prod))
          (hneg hu₃0 hu₃ M) (by simpa only [inv_inv] using hne_qap hu₁0 hu₁)
          (by simpa only [inv_inv] using hne_qbp hu₂0 hu₂)
        simp only [inv_inv] at hC1 hC2 hC3
        have ia2 := hinv_qa hu₂0 hu₂
        have ia3 := hinv_qa hu₃0 hu₃
        have ia1 := hinv_qa hu₁0 hu₁
        have ib3 := hinv_qb hu₃0 hu₃
        have ib1 := hinv_qb hu₁0 hu₁
        have ib2 := hinv_qb hu₂0 hu₂
        have iap2 := hinv_qap hu₂0 hu₂
        have iap3 := hinv_qap hu₃0 hu₃
        have iap1 := hinv_qap hu₁0 hu₁
        have ibp3 := hinv_qbp hu₃0 hu₃
        have ibp1 := hinv_qbp hu₁0 hu₁
        have ibp2 := hinv_qbp hu₂0 hu₂
        unfold tateZetaCrossPair
        dsimp only [a, b] at *
        linear_combination
          hB1 + hB2 + hB3 + hC1 + hC2 + hC3 +
          (tateZetaKernel (q ^ (N - i) * u₃⁻¹) - tateZetaKernel (q ^ M * u₁)) * ia2 -
          (tateZetaKernel (q ^ M * u₁) + tateZetaKernel ((q ^ (i + 1) * u₂⁻¹)⁻¹) + 1) * ib3 +
          (tateZetaKernel (q ^ (N - i) * u₁⁻¹) - tateZetaKernel (q ^ M * u₂)) * ia3 -
          (tateZetaKernel (q ^ M * u₂) + tateZetaKernel ((q ^ (i + 1) * u₃⁻¹)⁻¹) + 1) * ib1 +
          (tateZetaKernel (q ^ (N - i) * u₂⁻¹) - tateZetaKernel (q ^ M * u₃)) * ia1 -
          (tateZetaKernel (q ^ M * u₃) + tateZetaKernel ((q ^ (i + 1) * u₁⁻¹)⁻¹) + 1) * ib2 +
          (tateZetaKernel (q ^ (N - i) * u₃) - tateZetaKernel (q ^ M * u₁⁻¹)) * iap2 -
          (tateZetaKernel (q ^ M * u₁⁻¹) + tateZetaKernel ((q ^ (i + 1) * u₂)⁻¹) + 1) * ibp3 +
          (tateZetaKernel (q ^ (N - i) * u₁) - tateZetaKernel (q ^ M * u₂⁻¹)) * iap3 -
          (tateZetaKernel (q ^ M * u₂⁻¹) + tateZetaKernel ((q ^ (i + 1) * u₃)⁻¹) + 1) * ibp1 +
          (tateZetaKernel (q ^ (N - i) * u₂) - tateZetaKernel (q ^ M * u₃⁻¹)) * iap1 -
          (tateZetaKernel (q ^ M * u₃⁻¹) + tateZetaKernel ((q ^ (i + 1) * u₁)⁻¹) + 1) * ibp2
      have hsum_pt := Finset.sum_congr rfl hpt
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_pt
      have href_b : ∀ (w₁ w₂ : K),
          (∑ i ∈ Finset.range N,
            tateZetaKernel (q ^ (N - i) * w₁) * tateZetaKernel (q ^ M * w₂)) =
          ∑ i ∈ Finset.range N,
            tateZetaKernel (q ^ (i + 1) * w₁) * tateZetaKernel (q ^ M * w₂) := by
        intro w₁ w₂
        rw [← Finset.sum_range_reflect
          (fun k ↦ tateZetaKernel (q ^ (k + 1) * w₁) * tateZetaKernel (q ^ M * w₂)) N]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt : i < N := Finset.mem_range.mp hi
        have he : N - 1 - i + 1 = N - i := by omega
        rw [he]
      have hsum_lhs_pt :
          (∑ i ∈ Finset.range N,
            (-tateZetaKernel (q ^ M * u₁) * tateZetaKernel (q ^ (i + 1) * u₂⁻¹) -
              tateZetaKernel (q ^ (N - i) * u₁⁻¹) * tateZetaKernel (q ^ M * u₂) -
              tateZetaKernel (q ^ M * u₂) * tateZetaKernel (q ^ (i + 1) * u₃⁻¹) -
              tateZetaKernel (q ^ (N - i) * u₂⁻¹) * tateZetaKernel (q ^ M * u₃) -
              tateZetaKernel (q ^ M * u₃) * tateZetaKernel (q ^ (i + 1) * u₁⁻¹) -
              tateZetaKernel (q ^ (N - i) * u₃⁻¹) * tateZetaKernel (q ^ M * u₁) -
              tateZetaKernel (q ^ M * u₁⁻¹) * tateZetaKernel (q ^ (i + 1) * u₂) -
              tateZetaKernel (q ^ (N - i) * u₁) * tateZetaKernel (q ^ M * u₂⁻¹) -
              tateZetaKernel (q ^ M * u₂⁻¹) * tateZetaKernel (q ^ (i + 1) * u₃) -
              tateZetaKernel (q ^ (N - i) * u₂) * tateZetaKernel (q ^ M * u₃⁻¹) -
              tateZetaKernel (q ^ M * u₃⁻¹) * tateZetaKernel (q ^ (i + 1) * u₁) -
              tateZetaKernel (q ^ (N - i) * u₃) * tateZetaKernel (q ^ M * u₁⁻¹) +
              tateZetaCrossPair (i + 1) (N - i) u₁ u₂ u₃ q)) =
          (∑ i ∈ Finset.range N,
            ((tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) *
                (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) +
              (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) *
                (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
              (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) *
                (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) +
              (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) *
                (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
              (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) *
                (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) +
              (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) *
                (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)))) -
          (∑ i ∈ Finset.range N, tateZetaCrossPair (i + 1) M u₁ u₂ u₃ q) -
          (∑ i ∈ Finset.range N, tateZetaCrossPair M (i + 1) u₁ u₂ u₃ q) +
          (∑ i ∈ Finset.range N, tateZetaCrossPair (i + 1) (N - i) u₁ u₂ u₃ q) := by
        have hstep1 :
            (∑ i ∈ Finset.range N,
              (-tateZetaKernel (q ^ M * u₁) * tateZetaKernel (q ^ (i + 1) * u₂⁻¹) -
                tateZetaKernel (q ^ (N - i) * u₁⁻¹) * tateZetaKernel (q ^ M * u₂) -
                tateZetaKernel (q ^ M * u₂) * tateZetaKernel (q ^ (i + 1) * u₃⁻¹) -
                tateZetaKernel (q ^ (N - i) * u₂⁻¹) * tateZetaKernel (q ^ M * u₃) -
                tateZetaKernel (q ^ M * u₃) * tateZetaKernel (q ^ (i + 1) * u₁⁻¹) -
                tateZetaKernel (q ^ (N - i) * u₃⁻¹) * tateZetaKernel (q ^ M * u₁) -
                tateZetaKernel (q ^ M * u₁⁻¹) * tateZetaKernel (q ^ (i + 1) * u₂) -
                tateZetaKernel (q ^ (N - i) * u₁) * tateZetaKernel (q ^ M * u₂⁻¹) -
                tateZetaKernel (q ^ M * u₂⁻¹) * tateZetaKernel (q ^ (i + 1) * u₃) -
                tateZetaKernel (q ^ (N - i) * u₂) * tateZetaKernel (q ^ M * u₃⁻¹) -
                tateZetaKernel (q ^ M * u₃⁻¹) * tateZetaKernel (q ^ (i + 1) * u₁) -
                tateZetaKernel (q ^ (N - i) * u₃) * tateZetaKernel (q ^ M * u₁⁻¹))) =
            ∑ i ∈ Finset.range N,
              (-tateZetaKernel (q ^ M * u₁) * tateZetaKernel (q ^ (i + 1) * u₂⁻¹) -
                tateZetaKernel (q ^ (i + 1) * u₁⁻¹) * tateZetaKernel (q ^ M * u₂) -
                tateZetaKernel (q ^ M * u₂) * tateZetaKernel (q ^ (i + 1) * u₃⁻¹) -
                tateZetaKernel (q ^ (i + 1) * u₂⁻¹) * tateZetaKernel (q ^ M * u₃) -
                tateZetaKernel (q ^ M * u₃) * tateZetaKernel (q ^ (i + 1) * u₁⁻¹) -
                tateZetaKernel (q ^ (i + 1) * u₃⁻¹) * tateZetaKernel (q ^ M * u₁) -
                tateZetaKernel (q ^ M * u₁⁻¹) * tateZetaKernel (q ^ (i + 1) * u₂) -
                tateZetaKernel (q ^ (i + 1) * u₁) * tateZetaKernel (q ^ M * u₂⁻¹) -
                tateZetaKernel (q ^ M * u₂⁻¹) * tateZetaKernel (q ^ (i + 1) * u₃) -
                tateZetaKernel (q ^ (i + 1) * u₂) * tateZetaKernel (q ^ M * u₃⁻¹) -
                tateZetaKernel (q ^ M * u₃⁻¹) * tateZetaKernel (q ^ (i + 1) * u₁) -
                tateZetaKernel (q ^ (i + 1) * u₃) * tateZetaKernel (q ^ M * u₁⁻¹)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, neg_mul,
            href_b u₁⁻¹ u₂, href_b u₂⁻¹ u₃, href_b u₃⁻¹ u₁,
            href_b u₁ u₂⁻¹, href_b u₂ u₃⁻¹, href_b u₃ u₁⁻¹]
        rw [Finset.sum_add_distrib, hstep1]
        have hstep2 :
            (∑ i ∈ Finset.range N,
              (-tateZetaKernel (q ^ M * u₁) * tateZetaKernel (q ^ (i + 1) * u₂⁻¹) -
                tateZetaKernel (q ^ (i + 1) * u₁⁻¹) * tateZetaKernel (q ^ M * u₂) -
                tateZetaKernel (q ^ M * u₂) * tateZetaKernel (q ^ (i + 1) * u₃⁻¹) -
                tateZetaKernel (q ^ (i + 1) * u₂⁻¹) * tateZetaKernel (q ^ M * u₃) -
                tateZetaKernel (q ^ M * u₃) * tateZetaKernel (q ^ (i + 1) * u₁⁻¹) -
                tateZetaKernel (q ^ (i + 1) * u₃⁻¹) * tateZetaKernel (q ^ M * u₁) -
                tateZetaKernel (q ^ M * u₁⁻¹) * tateZetaKernel (q ^ (i + 1) * u₂) -
                tateZetaKernel (q ^ (i + 1) * u₁) * tateZetaKernel (q ^ M * u₂⁻¹) -
                tateZetaKernel (q ^ M * u₂⁻¹) * tateZetaKernel (q ^ (i + 1) * u₃) -
                tateZetaKernel (q ^ (i + 1) * u₂) * tateZetaKernel (q ^ M * u₃⁻¹) -
                tateZetaKernel (q ^ M * u₃⁻¹) * tateZetaKernel (q ^ (i + 1) * u₁) -
                tateZetaKernel (q ^ (i + 1) * u₃) * tateZetaKernel (q ^ M * u₁⁻¹))) =
            (∑ i ∈ Finset.range N,
              ((tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) *
                  (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) +
                (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) *
                  (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
                (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) *
                  (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) +
                (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) *
                  (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
                (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) *
                  (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) +
                (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) *
                  (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)))) -
            (∑ i ∈ Finset.range N, tateZetaCrossPair (i + 1) M u₁ u₂ u₃ q) -
            (∑ i ∈ Finset.range N, tateZetaCrossPair M (i + 1) u₁ u₂ u₃ q) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          unfold tateZetaCrossPair
          ring
        rw [hstep2]
      rw [hsum_lhs_pt] at hsum_pt
      rw [Finset.sum_sub_distrib]
      linear_combination hsum_pt
    have hexpand_cross :
        tateZetaPartial M u₁ q * tateZetaPartial M u₂ q +
          tateZetaPartial M u₂ q * tateZetaPartial M u₃ q +
          tateZetaPartial M u₃ q * tateZetaPartial M u₁ q =
        (tateZetaPartial N u₁ q * tateZetaPartial N u₂ q +
          tateZetaPartial N u₂ q * tateZetaPartial N u₃ q +
          tateZetaPartial N u₃ q * tateZetaPartial N u₁ q) +
        ((tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) * (1 / 2 + tateZetaKernel u₂) +
          (1 / 2 + tateZetaKernel u₁) * (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
          (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) * (1 / 2 + tateZetaKernel u₃) +
          (1 / 2 + tateZetaKernel u₂) * (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
          (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) * (1 / 2 + tateZetaKernel u₁) +
          (1 / 2 + tateZetaKernel u₃) * (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) +
          (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) *
            (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
          (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) *
            (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
          (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) *
            (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹))) +
        (∑ i ∈ Finset.range N,
          ((tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) *
              (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) +
            (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) *
              (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
            (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) *
              (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) +
            (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) *
              (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
            (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) *
              (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) +
            (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) *
              (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)))) := by
      have hlin_Z :
          (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) * tateZetaPartial N u₂ q +
          tateZetaPartial N u₁ q * (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
          (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) * tateZetaPartial N u₃ q +
          tateZetaPartial N u₂ q * (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
          (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) * tateZetaPartial N u₁ q +
          tateZetaPartial N u₃ q * (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) =
          ((tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) * (1 / 2 + tateZetaKernel u₂) +
            (1 / 2 + tateZetaKernel u₁) * (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
            (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) * (1 / 2 + tateZetaKernel u₃) +
            (1 / 2 + tateZetaKernel u₂) * (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
            (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) * (1 / 2 + tateZetaKernel u₁) +
            (1 / 2 + tateZetaKernel u₃) * (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹))) +
          (∑ i ∈ Finset.range N,
            ((tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)) *
                (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) +
              (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) *
                (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) +
              (tateZetaKernel (q ^ M * u₂) - tateZetaKernel (q ^ M * u₂⁻¹)) *
                (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) +
              (tateZetaKernel (q ^ (i + 1) * u₂) - tateZetaKernel (q ^ (i + 1) * u₂⁻¹)) *
                (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) +
              (tateZetaKernel (q ^ M * u₃) - tateZetaKernel (q ^ M * u₃⁻¹)) *
                (tateZetaKernel (q ^ (i + 1) * u₁) - tateZetaKernel (q ^ (i + 1) * u₁⁻¹)) +
              (tateZetaKernel (q ^ (i + 1) * u₃) - tateZetaKernel (q ^ (i + 1) * u₃⁻¹)) *
                (tateZetaKernel (q ^ M * u₁) - tateZetaKernel (q ^ M * u₁⁻¹)))) := by
        unfold tateZetaPartial
        simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
        ring
      rw [hZ1, hZ2, hZ3]
      linear_combination hlin_Z
    have hrem_c := tateZetaCrossRem_succ N u₁ u₂ u₃ q
    rw [hexpand_cross, ih, hcorner, hmid_step, hL u₁, hL u₂, hL u₃]
    dsimp only [M] at hrem_c ⊢
    push_cast
    linear_combination -hrem_c

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- **Finite-`N` Total Telescoping Identity** (`u₁ u₂ u₃ = 1`):
`(Z_N(u₁) + Z_N(u₂) + Z_N(u₃))² = X_N(u₁) + X_N(u₂) + X_N(u₃) - 6 s_{1,N}(q) + 1/4 + R_N`. -/
theorem tateZetaPartial_sum_three_sq {u₁ u₂ u₃ q : K} (hprod : u₁ * u₂ * u₃ = 1)
    (hq0 : q ≠ 0) (hq_pow1 : ∀ d : ℕ, 1 ≤ d → q ^ d ≠ 1)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hu₃ : ∀ m : ℤ, q ^ m * u₃ ≠ 1) (N : ℕ) :
    (tateZetaPartial N u₁ q + tateZetaPartial N u₂ q + tateZetaPartial N u₃ q) ^ 2 =
      (tateXPartial N u₁ q + tateXPartial N u₂ q + tateXPartial N u₃ q) -
        6 * tateS1Triangular N q + 1 / 4 +
        (tateZetaSelfRem N u₁ q + tateZetaSelfRem N u₂ q + tateZetaSelfRem N u₃ q +
          2 * tateZetaCrossRem N u₁ u₂ u₃ q) := by
  have hu₁0 : u₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul, zero_mul] at hprod; exact zero_ne_one hprod
  have hu₂0 : u₂ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, zero_mul] at hprod; exact zero_ne_one hprod
  have hu₃0 : u₃ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hprod; exact zero_ne_one hprod
  have h1 := tateZetaPartial_sq hq0 hq_pow1 hu₁0 hu₁ N
  have h2 := tateZetaPartial_sq hq0 hq_pow1 hu₂0 hu₂ N
  have h3 := tateZetaPartial_sq hq0 hq_pow1 hu₃0 hu₃ N
  have hc := tateZetaPartial_cross hprod hq0 hu₁ hu₂ hu₃ N
  linear_combination h1 + h2 + h3 + 2 * hc

omit [CharZero K] in
theorem tendsto_tateZetaPartial {u q : K} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateZetaPartial N u q) atTop (𝓝 (tateZeta u q)) := by
  unfold tateZetaPartial tateZeta
  have hs := ((summable_tateZetaKernel_shift hq1 u).sub
    (summable_tateZetaKernel_shift hq1 u⁻¹)).hasSum
  exact tendsto_const_nhds.add (hs.tendsto_sum_nat)

omit [CharZero K] in
theorem tendsto_tateXPartial {u q : K} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateXPartial N u q - 2 * tateS 1 q + 1 / 12) atTop
      (𝓝 (tateShortX u q)) := by
  unfold tateXPartial tateShortX
  rw [tateX_eq_series]
  have hs := ((summable_tateXKernel_shift hq1 u).add
    (summable_tateXKernel_shift hq1 u⁻¹)).hasSum
  exact ((tendsto_const_nhds.add hs.tendsto_sum_nat).sub tendsto_const_nhds).add tendsto_const_nhds

omit [CharZero K] in
theorem tendsto_tateS1Triangular {q : K} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateS1Triangular N q) atTop (𝓝 (tateS 1 q)) := by
  have hmain : Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : K) * tateZetaKernel (q ^ (i + 1)))
      atTop (𝓝 (tateS 1 q)) := by
    unfold tateS lambertSeries
    have hshift : (∑' n : ℕ, lambertTerm (fun n ↦ (n : ℤ) ^ 1) q n) =
        ∑' i : ℕ, ((i + 1 : ℕ) : K) * tateZetaKernel (q ^ (i + 1)) := by
      have hs : Summable (fun i : ℕ ↦ lambertTerm (fun n ↦ (n : ℤ) ^ 1) q (i + 1)) :=
        (summable_lambertTerm (fun n ↦ (n : ℤ) ^ 1) hq1).comp_injective
          (fun _ _ h ↦ Nat.succ.inj h)
      rw [tsum_eq_zero_add_of_summable hs, lambertTerm_zero, zero_add]
      refine tsum_congr fun i ↦ ?_
      simp [lambertTerm, tateZetaKernel, mul_div_assoc]
    rw [hshift]
    have hs : Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : K) * tateZetaKernel (q ^ (i + 1))) := by
      have hs0 : Summable (fun i : ℕ ↦ lambertTerm (fun n ↦ (n : ℤ) ^ 1) q (i + 1)) :=
        (summable_lambertTerm (fun n ↦ (n : ℤ) ^ 1) hq1).comp_injective
          (fun _ _ h ↦ Nat.succ.inj h)
      refine hs0.congr fun i ↦ ?_
      simp [lambertTerm, tateZetaKernel, mul_div_assoc]
    exact hs.hasSum.tendsto_sum_nat
  have hrem : Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N,
        ((N - i : ℕ) : K) * tateZetaKernel (q ^ (N + 1 + i))) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp (tendsto_add_atTop_nat 1))
    intro N
    dsimp only [Function.comp_def]
    refine ultrametric_norm_sum_le _ _ (pow_nonneg (norm_nonneg q) _) fun i _ ↦ ?_
    have hpow_lt : ‖q ^ (N + 1 + i)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    rw [norm_mul, norm_tateZetaKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one hpow_lt),
      norm_pow]
    calc ‖((N - i : ℕ) : K)‖ * ‖q‖ ^ (N + 1 + i)
        ≤ 1 * ‖q‖ ^ (N + 1) := mul_le_mul (IsUltrametricDist.norm_natCast_le_one K _)
          (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)) (pow_nonneg (norm_nonneg q) _)
          zero_le_one
      _ = ‖q‖ ^ (N + 1) := one_mul _
  simpa only [tateS1Triangular, Finset.sum_add_distrib, add_zero] using hmain.add hrem

omit [CompleteSpace K] [CharZero K] in
theorem eventually_norm_tateZetaKernel_shift_le {w q : K} (hq1 : ‖q‖ < 1) :
    ∃ (K₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖tateZetaKernel (q ^ n * w)‖ ≤ C * ‖q‖ ^ n ∧
      (K₀ ≤ n → ‖tateZetaKernel (q ^ n * w)‖ ≤ ‖q‖ ^ n * max 1 ‖w‖) := by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (eventually_norm_q_pow_mul_lt_one hq1 w)
  let B : ℝ := (Finset.range (K₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun k ↦ if hq0 : ‖q‖ = 0 then 1 else ‖tateZetaKernel (q ^ (k + 1) * w)‖ / ‖q‖ ^ (k + 1))
  let C : ℝ := max (max 1 ‖w‖) B
  refine ⟨K₀ + 1, C, (le_max_left 1 ‖w‖).trans (le_max_left _ _), fun n hn ↦ ?_⟩
  constructor
  · by_cases hge : K₀ + 1 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : K₀ ≤ m := by omega
      rw [norm_tateZetaKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one (hK₀ m hm)),
        norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((le_max_right 1 ‖w‖).trans (le_max_left _ B)) (pow_nonneg (norm_nonneg q) _)
    · by_cases hq0 : ‖q‖ = 0
      · have hqn : q ^ n = 0 := norm_eq_zero.mp (by rw [norm_pow, hq0, zero_pow (by omega)])
        have hC0 : 0 ≤ C := zero_le_one.trans ((le_max_left 1 ‖w‖).trans (le_max_left _ B))
        simp [hqn, tateZetaKernel, mul_nonneg hC0 (pow_nonneg (norm_nonneg q) n)]
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have hk : k ∈ Finset.range (K₀ + 1) := Finset.mem_range.mpr (by omega)
        have hpos : 0 < ‖q‖ ^ (k + 1) :=
          pow_pos (lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq0)) _
        have hle_B : ‖tateZetaKernel (q ^ (k + 1) * w)‖ / ‖q‖ ^ (k + 1) ≤ B := by
          dsimp only [B]
          have hs := Finset.le_sup'
            (f := fun j ↦ if ‖q‖ = 0 then (1 : ℝ) else
              ‖tateZetaKernel (q ^ (j + 1) * w)‖ / ‖q‖ ^ (j + 1)) hk
          simpa [hq0] using hs
        have hle_C : ‖tateZetaKernel (q ^ (k + 1) * w)‖ / ‖q‖ ^ (k + 1) ≤ C :=
          hle_B.trans (le_max_right _ _)
        exact (div_le_iff₀ hpos).mp hle_C
  · intro hge
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : K₀ ≤ m := by omega
    rw [norm_tateZetaKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one (hK₀ m hm)),
      norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (le_max_right 1 ‖w‖) (pow_nonneg (norm_nonneg q) _)

omit [CompleteSpace K] [CharZero K] in
theorem tendsto_tateZetaSelfRem_zero {u q : K} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateZetaSelfRem N u q) atTop (𝓝 0) := by
  obtain ⟨_, C₁, hC₁, hb₁⟩ := eventually_norm_tateZetaKernel_shift_le (w := u) hq1
  obtain ⟨_, C₂, _, hb₂⟩ := eventually_norm_tateZetaKernel_shift_le (w := u⁻¹) hq1
  let C : ℝ := max C₁ C₂
  have hC0 : 0 ≤ C := zero_le_one.trans (hC₁.trans (le_max_left _ _))
  refine squeeze_zero_norm ?_
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
      (tendsto_add_atTop_nat 1)).const_mul C |> fun h ↦ by simpa only [mul_zero] using h)
  intro N
  dsimp only [Function.comp_def, tateZetaSelfRem]
  rw [norm_mul, norm_neg]
  have h2 : ‖(2 : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K 2
  calc ‖(2 : K)‖ * ‖∑ i ∈ Finset.range N,
          (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
            ∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))‖
      ≤ 1 * (C * ‖q‖ ^ (N + 1)) := by
        refine mul_le_mul h2 ?_ (norm_nonneg _) zero_le_one
        refine ultrametric_norm_sum_le _ _
          (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) _)) fun i hi ↦ ?_
        have hlt : i < N := Finset.mem_range.mp hi
        rw [norm_mul]
        have hp_le : ‖tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)‖ ≤
            C * ‖q‖ ^ (i + 1) := by
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · exact ((hb₁ (i + 1) (by omega)).1).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg q) _))
          · exact ((hb₂ (i + 1) (by omega)).1).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg q) _))
        have hw_le : ‖∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))‖ ≤
            ‖q‖ ^ (N - i) := by
          refine ultrametric_norm_sum_le _ _
            (pow_nonneg (norm_nonneg q) _) fun j _ ↦ ?_
          have hq_lt : ‖q ^ (N - i + j)‖ < 1 := by
            rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
          rw [norm_tateZetaKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one hq_lt), norm_pow]
          exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)
        calc ‖tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)‖ *
                ‖∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))‖
            ≤ (C * ‖q‖ ^ (i + 1)) * ‖q‖ ^ (N - i) :=
              mul_le_mul hp_le hw_le (norm_nonneg _)
                (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) _))
          _ = C * ‖q‖ ^ (i + 1 + (N - i)) := by rw [mul_assoc, ← pow_add]
          _ = C * ‖q‖ ^ (N + 1) := by congr 2; omega
    _ = C * ‖q‖ ^ (N + 1) := one_mul _

omit [CompleteSpace K] [CharZero K] in
theorem tendsto_tateZetaCrossRem_zero {u₁ u₂ u₃ q : K} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateZetaCrossRem N u₁ u₂ u₃ q) atTop (𝓝 0) := by
  obtain ⟨_, C₁, hC₁, hb₁⟩ := eventually_norm_tateZetaKernel_shift_le (w := u₁) hq1
  obtain ⟨_, C₁', _, hb₁'⟩ := eventually_norm_tateZetaKernel_shift_le (w := u₁⁻¹) hq1
  obtain ⟨_, C₂, _, hb₂⟩ := eventually_norm_tateZetaKernel_shift_le (w := u₂) hq1
  obtain ⟨_, C₂', _, hb₂'⟩ := eventually_norm_tateZetaKernel_shift_le (w := u₂⁻¹) hq1
  obtain ⟨_, C₃, _, hb₃⟩ := eventually_norm_tateZetaKernel_shift_le (w := u₃) hq1
  obtain ⟨_, C₃', _, hb₃'⟩ := eventually_norm_tateZetaKernel_shift_le (w := u₃⁻¹) hq1
  let C : ℝ := max (max (max C₁ C₁') (max C₂ C₂')) (max C₃ C₃')
  have hC1 : 1 ≤ C := hC₁.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hC_sq0 : 0 ≤ C * C := mul_nonneg hC0 hC0
  refine squeeze_zero_norm ?_
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
      (tendsto_add_atTop_nat 1)).const_mul (C * C) |> fun h ↦ by simpa only [mul_zero] using h)
  intro N
  dsimp only [Function.comp_def, tateZetaCrossRem]
  refine ultrametric_norm_sum_le _ _
    (mul_nonneg hC_sq0 (pow_nonneg (norm_nonneg q) _)) fun i hi ↦ ?_
  have hlt : i < N := Finset.mem_range.mp hi
  refine ultrametric_norm_sum_le _ _
    (mul_nonneg hC_sq0 (pow_nonneg (norm_nonneg q) _)) fun j _ ↦ ?_
  set a := i + 1
  set b := N - i + j
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  have hab : N + 1 ≤ a + b := by omega
  have hterm : ∀ {w₁ w₂ : K},
      (‖tateZetaKernel (q ^ a * w₁)‖ ≤ C * ‖q‖ ^ a) →
      (‖tateZetaKernel (q ^ b * w₂)‖ ≤ C * ‖q‖ ^ b) →
      ‖tateZetaKernel (q ^ a * w₁) * tateZetaKernel (q ^ b * w₂)‖ ≤ C * C * ‖q‖ ^ (N + 1) := by
    intro w₁ w₂ h₁ h₂
    rw [norm_mul]
    calc ‖tateZetaKernel (q ^ a * w₁)‖ * ‖tateZetaKernel (q ^ b * w₂)‖
        ≤ (C * ‖q‖ ^ a) * (C * ‖q‖ ^ b) :=
          mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) _))
      _ = C * C * ‖q‖ ^ (a + b) := by rw [pow_add]; ring
      _ ≤ C * C * ‖q‖ ^ (N + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq1.le hab) hC_sq0
  have hleC : ∀ {x : ℝ}, x ≤ C → ∀ {r : ℝ}, 0 ≤ r → x * r ≤ C * r :=
    fun {_} hx {_} hr ↦ mul_le_mul_of_nonneg_right hx hr
  have hqa0 : 0 ≤ ‖q‖ ^ a := pow_nonneg (norm_nonneg q) a
  have hqb0 : 0 ≤ ‖q‖ ^ b := pow_nonneg (norm_nonneg q) b
  have t1 := hterm (((hb₁ a ha).1).trans (hleC ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hqa0))
    (((hb₂ b hb).1).trans (hleC ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hqb0))
  have t2 := hterm (((hb₁' a ha).1).trans (hleC ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hqa0))
    (((hb₂' b hb).1).trans (hleC ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hqb0))
  have t3 := hterm (((hb₂ a ha).1).trans (hleC ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hqa0))
    (((hb₃ b hb).1).trans (hleC ((le_max_left _ _).trans (le_max_right _ _)) hqb0))
  have t4 := hterm (((hb₂' a ha).1).trans (hleC ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hqa0))
    (((hb₃' b hb).1).trans (hleC ((le_max_right _ _).trans (le_max_right _ _)) hqb0))
  have t5 := hterm (((hb₃ a ha).1).trans (hleC ((le_max_left _ _).trans (le_max_right _ _)) hqa0))
    (((hb₁ b hb).1).trans (hleC ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hqb0))
  have t6 := hterm (((hb₃' a ha).1).trans (hleC ((le_max_right _ _).trans (le_max_right _ _)) hqa0))
    (((hb₁' b hb).1).trans (hleC ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hqb0))
  unfold tateZetaCrossPair
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ t6)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ t5)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ t4)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ t3)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le t1 t2)

/-- **Global Ultrametric Tate Quasi-Period Quadratic Identity**:
For `0 < ‖q‖ < 1` and any `u₁ u₂ u₃ : K` with `u₁ * u₂ * u₃ = 1` and `u₁, u₂, u₃ ∉ q^ℤ`,
`(tateZeta u₁ q + tateZeta u₂ q + tateZeta u₃ q)² = tateShortX u₁ q + tateShortX u₂ q + tateShortX u₃ q`. -/
theorem tateZeta_sum_three_sq {u₁ u₂ u₃ q : K} (hprod : u₁ * u₂ * u₃ = 1)
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hu₃ : ∀ m : ℤ, q ^ m * u₃ ≠ 1) :
    (tateZeta u₁ q + tateZeta u₂ q + tateZeta u₃ q) ^ 2 =
      tateShortX u₁ q + tateShortX u₂ q + tateShortX u₃ q := by
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hq_pow1 : ∀ d : ℕ, 1 ≤ d → q ^ d ≠ 1 := by
    intro d hd h1
    have hn : ‖q ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    rw [h1, norm_one] at hn
    exact lt_irrefl 1 hn
  have hlim_lhs : Tendsto
      (fun N : ℕ ↦ (tateZetaPartial N u₁ q + tateZetaPartial N u₂ q + tateZetaPartial N u₃ q) ^ 2)
      atTop (𝓝 ((tateZeta u₁ q + tateZeta u₂ q + tateZeta u₃ q) ^ 2)) :=
    (((tendsto_tateZetaPartial hq1).add (tendsto_tateZetaPartial hq1)).add
      (tendsto_tateZetaPartial hq1)).pow 2
  have hlim_rhs : Tendsto
      (fun N : ℕ ↦
        (tateXPartial N u₁ q + tateXPartial N u₂ q + tateXPartial N u₃ q) -
          6 * tateS1Triangular N q + 1 / 4 +
          (tateZetaSelfRem N u₁ q + tateZetaSelfRem N u₂ q + tateZetaSelfRem N u₃ q +
            2 * tateZetaCrossRem N u₁ u₂ u₃ q))
      atTop (𝓝 (tateShortX u₁ q + tateShortX u₂ q + tateShortX u₃ q)) := by
    have hX1 := tendsto_tateXPartial (u := u₁) hq1
    have hX2 := tendsto_tateXPartial (u := u₂) hq1
    have hX3 := tendsto_tateXPartial (u := u₃) hq1
    have hs1 := tendsto_tateS1Triangular hq1
    have hr1 := tendsto_tateZetaSelfRem_zero (u := u₁) hq1
    have hr2 := tendsto_tateZetaSelfRem_zero (u := u₂) hq1
    have hr3 := tendsto_tateZetaSelfRem_zero (u := u₃) hq1
    have hrc := tendsto_tateZetaCrossRem_zero (u₁ := u₁) (u₂ := u₂) (u₃ := u₃) hq1
    have hcomb := (((hX1.add hX2).add hX3).add
      (((tendsto_const_nhds (x := tateS 1 q)).sub hs1).const_mul (6 : K))).add
      (((hr1.add hr2).add hr3).add (hrc.const_mul (2 : K)))
    have hgoal : tateShortX u₁ q + tateShortX u₂ q + tateShortX u₃ q +
        6 * (tateS 1 q - tateS 1 q) + (0 + 0 + 0 + 2 * 0) =
        tateShortX u₁ q + tateShortX u₂ q + tateShortX u₃ q := by ring
    rw [hgoal] at hcomb
    refine hcomb.congr fun N ↦ ?_
    ring
  have hfun_eq : (fun N : ℕ ↦
      (tateZetaPartial N u₁ q + tateZetaPartial N u₂ q + tateZetaPartial N u₃ q) ^ 2) =
      (fun N : ℕ ↦
        (tateXPartial N u₁ q + tateXPartial N u₂ q + tateXPartial N u₃ q) -
          6 * tateS1Triangular N q + 1 / 4 +
          (tateZetaSelfRem N u₁ q + tateZetaSelfRem N u₂ q + tateZetaSelfRem N u₃ q +
            2 * tateZetaCrossRem N u₁ u₂ u₃ q)) :=
    funext fun N ↦ tateZetaPartial_sum_three_sq hprod hq_ne0 hq_pow1 hu₁ hu₂ hu₃ N
  rw [hfun_eq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- **Global Tate Quasi-Period Difference-Square Identity**:
For `0 < ‖q‖ < 1` and `u₁, u₂, u₁ * u₂ ∉ q^ℤ` (`u₁, u₂ ≠ 0`),
`(tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q)² =
  tateShortX u₁ q + tateShortX u₂ q + tateShortX (u₁ * u₂) q`. -/
theorem tateZeta_add_sub_sq {u₁ u₂ q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hu₁₂ : ∀ m : ℤ, q ^ m * (u₁ * u₂) ≠ 1) :
    (tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q) ^ 2 =
      tateShortX u₁ q + tateShortX u₂ q + tateShortX (u₁ * u₂) q := by
  have hu₃ : ∀ m : ℤ, q ^ m * (u₁ * u₂)⁻¹ ≠ 1 := by
    intro m hm
    apply hu₁₂ (-m)
    rw [zpow_neg]
    have h1 : q ^ m = u₁ * u₂ := (mul_inv_eq_one₀ (mul_ne_zero hu₁0 hu₂0)).mp hm
    rw [h1, inv_mul_cancel₀ (mul_ne_zero hu₁0 hu₂0)]
  have hprod : u₁ * u₂ * (u₁ * u₂)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero hu₁0 hu₂0)
  have h3 := tateZeta_sum_three_sq hprod hq0 hq1 hu₁ hu₂ hu₃
  have hu12_ne1 : u₁ * u₂ ≠ 1 := by
    have h0 := hu₁₂ 0
    rwa [zpow_zero, one_mul] at h0
  rw [tateZeta_inv hq1 (mul_ne_zero hu₁0 hu₂0) hu12_ne1, tateShortX_inv] at h3
  simpa only [sub_eq_add_neg] using h3

end ShortTateAndZetaQuadratic

/-! ### 4.1B Calculus-Free `t`-Taylor Coefficient Extraction, Pointwise Cubic Equation, and Group Homomorphism -/

section TateTaylorAndGroupLaw

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
/-- **Ultrametric Polynomial-Plus-Remainder Coefficient Vanishing Lemma**:
If `0 < ‖q‖ < 1` and `∑_{j ≤ d} c_j (q^k)^j + R(q^k) = 0` with `‖R(q^k)‖ ≤ M ‖q^k‖^{d+1}` for all
sufficiently large `k : ℕ`, then `c_j = 0` for every `j ≤ d`. -/
theorem ultrametric_poly_coeff_zero {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (d : ℕ) (c : ℕ → K) (R : K → K) (M : ℝ)
    (heq : ∀ᶠ k : ℕ in atTop,
      (∑ j ∈ Finset.range (d + 1), c j * (q ^ k) ^ j) + R (q ^ k) = 0)
    (hrem : ∀ᶠ k : ℕ in atTop, ‖R (q ^ k)‖ ≤ M * ‖q ^ k‖ ^ (d + 1)) :
    ∀ j ≤ d, c j = 0 := by
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  induction d generalizing c R M with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have hlim : Tendsto (fun k : ℕ ↦ -R (q ^ k)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ M * ‖q‖ ^ k) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).const_mul M
      refine squeeze_zero_norm' ?_ hpow
      filter_upwards [hrem] with k hk
      simpa only [norm_neg, zero_add, pow_one, norm_pow] using hk
    have hconst : Tendsto (fun _ : ℕ ↦ c 0) atTop (𝓝 0) := by
      refine hlim.congr' ?_
      filter_upwards [heq] with k hk
      rw [Finset.sum_range_one] at hk
      simp only [pow_zero, mul_one] at hk
      linear_combination -hk
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  | succ d ih =>
    have hc0 : c 0 = 0 := by
      let R₀ : K → K := fun t ↦ (∑ j ∈ Finset.range (d + 1), c (j + 1) * t ^ (j + 1)) + R t
      have hlim : Tendsto (fun k : ℕ ↦ -R₀ (q ^ k)) atTop (𝓝 0) := by
        have hsum_lim : Tendsto
            (fun k : ℕ ↦ ∑ j ∈ Finset.range (d + 1), c (j + 1) * (q ^ k) ^ (j + 1))
            atTop (𝓝 0) := by
          rw [show (0 : K) = ∑ _j ∈ Finset.range (d + 1), (0 : K) by simp]
          refine tendsto_finsetSum (Finset.range (d + 1)) fun j _ ↦ ?_
          have hp : Tendsto (fun k : ℕ ↦ (q ^ (j + 1)) ^ k) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_norm_lt_one
              (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega))
          have hmul : Tendsto (fun k : ℕ ↦ c (j + 1) * (q ^ (j + 1)) ^ k) atTop (𝓝 0) := by
            simpa only [mul_zero] using hp.const_mul (c (j + 1))
          refine hmul.congr fun k ↦ ?_
          rw [← pow_mul, mul_comm (j + 1) k, pow_mul]
        have hR_lim : Tendsto (fun k : ℕ ↦ R (q ^ k)) atTop (𝓝 0) := by
          have hpow : Tendsto (fun k : ℕ ↦ M * (‖q‖ ^ (d + 2)) ^ k) atTop (𝓝 0) := by
            simpa only [mul_zero] using
              (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg (norm_nonneg q) _)
                (pow_lt_one₀ (norm_nonneg q) hq1 (by omega))).const_mul M
          refine squeeze_zero_norm' ?_ hpow
          filter_upwards [hrem] with k hk
          calc ‖R (q ^ k)‖ ≤ M * ‖q ^ k‖ ^ (d + 1 + 1) := hk
            _ = M * (‖q‖ ^ (d + 2)) ^ k := by
                rw [norm_pow, ← pow_mul, mul_comm k (d + 1 + 1), pow_mul]
        simpa only [R₀, neg_zero, add_zero] using (hsum_lim.add hR_lim).neg
      have hconst : Tendsto (fun _ : ℕ ↦ c 0) atTop (𝓝 0) := by
        refine hlim.congr' ?_
        filter_upwards [heq] with k hk
        rw [Finset.sum_range_succ'] at hk
        simp only [pow_zero, mul_one] at hk
        dsimp only [R₀]
        linear_combination -hk
      exact tendsto_nhds_unique tendsto_const_nhds hconst
    have hrest : ∀ j ≤ d, c (j + 1) = 0 := by
      refine ih (fun j ↦ c (j + 1)) (fun t ↦ R t / t) M ?_ ?_
      · filter_upwards [heq] with k hk
        have hqk0 : q ^ k ≠ 0 := pow_ne_zero k hq_ne0
        rw [Finset.sum_range_succ', hc0, zero_mul, add_zero] at hk
        have hdiv : ((∑ j ∈ Finset.range (d + 1), c (j + 1) * (q ^ k) ^ (j + 1)) + R (q ^ k)) /
            (q ^ k) = 0 := by rw [hk, zero_div]
        rw [add_div, Finset.sum_div] at hdiv
        refine Eq.trans ?_ hdiv
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hqk0]
      · filter_upwards [hrem] with k hk
        have hqk_pos : 0 < ‖q ^ k‖ := by rw [norm_pow]; exact pow_pos hq0 k
        rw [norm_div]
        apply (div_le_iff₀ hqk_pos).mpr
        simpa only [pow_succ, mul_assoc] using hk
    intro j hj
    rcases j with _ | j
    · exact hc0
    · exact hrest j (by omega)

omit [CharZero K] in
/-- Double geometric-Lambert rearrangement (`Fubini` on `ℕ × ℕ` in ultrametric `K`):
if `F(v) = ∑_{m ≥ 1} P(m) v^m` for all `‖v‖ < 1` (with `P : ℕ → ℤ`), then for `‖q‖ < 1`,
`∑_{n ≥ 1} F(q^n) = lambertSeries P q`. -/
theorem tsum_powerSeries_eq_lambertSeries {P : ℕ → ℤ} {F : K → K}
    (hF : ∀ {v : K}, ‖v‖ < 1 → HasSum (fun m : ℕ ↦ (P (m + 1) : K) * v ^ (m + 1)) (F v))
    {q : K} (hq1 : ‖q‖ < 1) :
    (∑' n : ℕ, F (q ^ (n + 1))) = lambertSeries P q := by
  have hgeom : ∀ {v : K}, ‖v‖ < 1 → HasSum (fun n : ℕ ↦ v ^ (n + 1)) (tateZetaKernel v) := by
    intro v hv
    have hv1 : (1 : K) - v ≠ 0 := by
      intro h0
      have hn := norm_one_sub_eq_one_of_lt_one hv
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hrem : Tendsto (fun N : ℕ ↦ tateZetaKernel v - v ^ (N + 1) / (1 - v))
          atTop (𝓝 (tateZetaKernel v)) := by
        have h0 : Tendsto (fun N : ℕ ↦ v ^ (N + 1) / (1 - v)) atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun N ↦ ?_)
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg v) hv).comp
              (tendsto_add_atTop_nat 1))
          dsimp only [Function.comp_def]
          rw [norm_div, norm_one_sub_eq_one_of_lt_one hv, div_one, norm_pow]
        simpa only [sub_zero] using (tendsto_const_nhds (x := tateZetaKernel v)).sub h0
      refine hrem.congr fun N ↦ ?_
      have hid := tateZetaKernel_sub_poly_eq hv1 N
      unfold tateZetaKernelPoly at hid
      linear_combination hid
    · refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg v) hv).comp_injective
          (fun _ _ h ↦ Nat.succ.inj h))
      rw [norm_pow]; rfl
  let gProd : ℕ → ℕ → K := fun n m ↦ (P (m + 1) : K) * q ^ ((n + 1) * (m + 1))
  have hsum_prod : Summable (Function.uncurry gProd) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).eventually
        (gt_mem_nhds hε))
    rw [Filter.eventually_cofinite]
    refine ((Finset.range (L + 1) ×ˢ Finset.range (L + 1)).finite_toSet).subset ?_
    intro ⟨n, m⟩ hnm
    have hnm' : ε ≤ dist (gProd n m) 0 := not_lt.mp hnm
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    by_contra hnot
    have hge : L + 1 ≤ (n + 1) * (m + 1) := by
      by_cases hn : n < L + 1
      · have hm : L + 1 ≤ m := not_lt.mp fun hm' ↦ hnot ⟨hn, hm'⟩
        calc L + 1 ≤ m + 1 := by omega
          _ ≤ (n + 1) * (m + 1) := Nat.le_mul_of_pos_left _ (by omega)
      · have hn' : L + 1 ≤ n := not_lt.mp hn
        calc L + 1 ≤ n + 1 := by omega
          _ ≤ (n + 1) * (m + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hbound : ‖gProd n m‖ ≤ ‖q‖ ^ (L + 1) := by
      dsimp only [gProd]
      rw [norm_mul, norm_pow]
      calc ‖(P (m + 1) : K)‖ * ‖q‖ ^ ((n + 1) * (m + 1))
          ≤ 1 * ‖q‖ ^ (L + 1) := mul_le_mul (IsUltrametricDist.norm_intCast_le_one K _)
            (pow_le_pow_of_le_one (norm_nonneg q) hq1.le hge)
            (pow_nonneg (norm_nonneg q) _) zero_le_one
        _ = ‖q‖ ^ (L + 1) := one_mul _
    rw [dist_zero_right] at hnm'
    exact not_lt_of_ge (hnm'.trans hbound) (hL (L + 1) (by omega))
  have hcomm : (∑' n : ℕ, ∑' m : ℕ, gProd n m) = ∑' m : ℕ, ∑' n : ℕ, gProd n m :=
    (Summable.tsum_comm (f := gProd) hsum_prod).symm
  have hlhs : (∑' n : ℕ, ∑' m : ℕ, gProd n m) = ∑' n : ℕ, F (q ^ (n + 1)) := by
    refine tsum_congr fun n ↦ ?_
    have hqn : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    have hs := (hF hqn).tsum_eq
    rw [← hs]
    refine tsum_congr fun m ↦ ?_
    dsimp only [gProd]
    rw [← pow_mul]
  have hrhs : (∑' m : ℕ, ∑' n : ℕ, gProd n m) = lambertSeries P q := by
    unfold lambertSeries
    have hs_lam : Summable (fun m : ℕ ↦ lambertTerm P q (m + 1)) :=
      (summable_lambertTerm P hq1).comp_injective (fun _ _ h ↦ Nat.succ.inj h)
    rw [tsum_eq_zero_add_of_summable hs_lam]
    have h0 : lambertTerm P q 0 = 0 := lambertTerm_zero P q
    rw [h0, zero_add]
    refine tsum_congr fun m ↦ ?_
    have hqm : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    have hgs := ((hgeom hqm).mul_left (P (m + 1) : K)).tsum_eq
    have heq_inner : (∑' n : ℕ, gProd n m) =
        ∑' n : ℕ, (P (m + 1) : K) * (q ^ (m + 1)) ^ (n + 1) := by
      refine tsum_congr fun n ↦ ?_
      dsimp only [gProd]
      rw [← pow_mul, mul_comm (m + 1) (n + 1)]
    rw [heq_inner, hgs]
    simp [lambertTerm, tateZetaKernel, mul_div_assoc]
  rw [← hlhs, hcomm, hrhs]

/-- Eulerian rational generating functions `E_1(v)`, `E_3(v)`, `E_5(v)` for `∑_{m ≥ 1} m^r v^m`. -/
def eulerianRat1 (v : K) : K :=
  v / (1 - v) ^ 2

def eulerianRat3 (v : K) : K :=
  v * (v ^ 2 + 4 * v + 1) / (1 - v) ^ 4

def eulerianRat5 (v : K) : K :=
  v * (v ^ 4 + 26 * v ^ 3 + 66 * v ^ 2 + 26 * v + 1) / (1 - v) ^ 6

def eulerianRemPoly1 (M : ℕ) (v : K) : K :=
  ((-(M : ℤ)) : K) * v + ((M + 1 : ℤ) : K)

def eulerianRemPoly3 (M : ℕ) (v : K) : K :=
  let m : ℤ := M
  ((-m ^ 3 : ℤ) : K) * v ^ 3 +
    ((3 * m ^ 3 + 3 * m ^ 2 - 3 * m + 1 : ℤ) : K) * v ^ 2 +
    ((-3 * m ^ 3 - 6 * m ^ 2 + 4 : ℤ) : K) * v +
    ((m ^ 3 + 3 * m ^ 2 + 3 * m + 1 : ℤ) : K)

def eulerianRemPoly5 (M : ℕ) (v : K) : K :=
  let m : ℤ := M
  ((-m ^ 5 : ℤ) : K) * v ^ 5 +
    ((5 * m ^ 5 + 5 * m ^ 4 - 10 * m ^ 3 + 10 * m ^ 2 - 5 * m + 1 : ℤ) : K) * v ^ 4 +
    ((-10 * m ^ 5 - 20 * m ^ 4 + 20 * m ^ 3 + 20 * m ^ 2 - 50 * m + 26 : ℤ) : K) * v ^ 3 +
    ((10 * m ^ 5 + 30 * m ^ 4 - 60 * m ^ 2 + 66 : ℤ) : K) * v ^ 2 +
    ((-5 * m ^ 5 - 20 * m ^ 4 - 20 * m ^ 3 + 20 * m ^ 2 + 50 * m + 26 : ℤ) : K) * v +
    ((m ^ 5 + 5 * m ^ 4 + 10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1 : ℤ) : K)

omit [CharZero K] in
theorem tsum_eulerianRat_eq_tateS {r : ℕ} {E : K → K} {Q : ℕ → K → K}
    (hQ_norm : ∀ (M : ℕ) {v : K}, ‖v‖ < 1 → ‖Q M v‖ ≤ 1)
    (hQ0 : ∀ v : K, E v = v * Q 0 v / (1 - v) ^ (r + 1))
    (hQ_step : ∀ (M : ℕ) (v : K),
      Q M v - v * Q (M + 1) v = (((M + 1 : ℕ) : K) ^ r) * (1 - v) ^ (r + 1))
    {q : K} (hq1 : ‖q‖ < 1) :
    (∑' n : ℕ, E (q ^ (n + 1))) = tateS r q := by
  refine tsum_powerSeries_eq_lambertSeries (P := fun n : ℕ ↦ (n : ℤ) ^ r) (fun {v} hv ↦ ?_) hq1
  have hv1 : (1 : K) - v ≠ 0 := by
    intro h0
    have hn := norm_one_sub_eq_one_of_lt_one hv
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hden : ((1 : K) - v) ^ (r + 1) ≠ 0 := pow_ne_zero _ hv1
  have hQ_id : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, (((m + 1 : ℕ) : K) ^ r) * v ^ (m + 1)) =
        E v - v ^ (M + 1) * Q M v / (1 - v) ^ (r + 1) := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one, hQ0 v, sub_self]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have hmul : v ^ (M + 1) * (Q M v - v * Q (M + 1) v) =
          ((((M + 1 : ℕ) : K) ^ r) * v ^ (M + 1)) * (1 - v) ^ (r + 1) := by
        rw [hQ_step M v]; ring
      have hdiv : (v ^ (M + 1) * Q M v - v ^ (M + 1 + 1) * Q (M + 1) v) / (1 - v) ^ (r + 1) =
          (((M + 1 : ℕ) : K) ^ r) * v ^ (M + 1) := by
        have heq_num : v ^ (M + 1) * Q M v - v ^ (M + 1 + 1) * Q (M + 1) v =
            v ^ (M + 1) * (Q M v - v * Q (M + 1) v) := by rw [pow_succ]; ring
        rw [heq_num, hmul, mul_div_cancel_right₀ _ hden]
      rw [sub_div] at hdiv
      linear_combination -hdiv
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have h0 : Tendsto (fun M : ℕ ↦ v ^ (M + 1) * Q M v / (1 - v) ^ (r + 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun M ↦ ?_)
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg v) hv).comp
          (tendsto_add_atTop_nat 1))
      dsimp only [Function.comp_def]
      rw [norm_div, norm_pow, norm_one_sub_eq_one_of_lt_one hv, one_pow, div_one,
        norm_mul, norm_pow]
      calc ‖v‖ ^ (M + 1) * ‖Q M v‖ ≤ ‖v‖ ^ (M + 1) * 1 :=
            mul_le_mul_of_nonneg_left (hQ_norm M hv) (pow_nonneg (norm_nonneg v) _)
        _ = ‖v‖ ^ (M + 1) := mul_one _
    have hlim : Tendsto (fun M : ℕ ↦ E v - v ^ (M + 1) * Q M v / (1 - v) ^ (r + 1))
        atTop (𝓝 (E v)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := E v)).sub h0
    refine hlim.congr fun M ↦ ?_
    simpa only [Int.cast_pow, Int.cast_natCast] using (hQ_id M).symm
  · refine Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg v) hv).comp_injective
        (fun _ _ h ↦ Nat.succ.inj h))
    dsimp only [Function.comp_def]
    rw [norm_mul, norm_pow]
    have hle1 : ‖(((m + 1 : ℕ) : K) ^ r)‖ ≤ 1 := by
      rw [← Nat.cast_pow]
      exact IsUltrametricDist.norm_natCast_le_one K _
    simpa only [Int.cast_pow, Int.cast_natCast, one_mul] using
      mul_le_mul hle1 le_rfl (pow_nonneg (norm_nonneg v) _) zero_le_one

omit [CompleteSpace K] [CharZero K] in
theorem norm_intCast_mul_pow_le_one (c : ℤ) {v : K} (hv : ‖v‖ < 1) (k : ℕ) :
    ‖(c : K) * v ^ k‖ ≤ 1 := by
  rw [norm_mul, norm_pow]
  calc ‖(c : K)‖ * ‖v‖ ^ k ≤ 1 * 1 :=
        mul_le_mul (IsUltrametricDist.norm_intCast_le_one K c)
          (pow_le_one₀ (norm_nonneg v) hv.le) (pow_nonneg (norm_nonneg v) k) zero_le_one
    _ = 1 := one_mul 1

omit [CharZero K] in
theorem tsum_eulerianRat1_eq_tateS1 {q : K} (hq1 : ‖q‖ < 1) :
    (∑' n : ℕ, eulerianRat1 (q ^ (n + 1))) = tateS 1 q :=
  tsum_eulerianRat_eq_tateS (Q := eulerianRemPoly1)
    (fun M {v} hv ↦ by
      unfold eulerianRemPoly1
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · simpa only [Int.cast_neg, Int.cast_natCast, pow_one] using
          norm_intCast_mul_pow_le_one (-(M : ℤ)) hv 1
      · exact IsUltrametricDist.norm_intCast_le_one K _)
    (fun v ↦ by unfold eulerianRat1 eulerianRemPoly1; push_cast; congr 1; ring)
    (fun M v ↦ by unfold eulerianRemPoly1; push_cast; ring) hq1

omit [CharZero K] in
theorem tsum_eulerianRat3_eq_tateS3 {q : K} (hq1 : ‖q‖ < 1) :
    (∑' n : ℕ, eulerianRat3 (q ^ (n + 1))) = tateS 3 q :=
  tsum_eulerianRat_eq_tateS (Q := eulerianRemPoly3)
    (fun M {v} hv ↦ by
      unfold eulerianRemPoly3
      dsimp only
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (IsUltrametricDist.norm_intCast_le_one K _))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (by simpa only [pow_one] using
          norm_intCast_mul_pow_le_one (-3 * (M : ℤ) ^ 3 - 6 * (M : ℤ) ^ 2 + 4) hv 1))
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (norm_intCast_mul_pow_le_one (-(M : ℤ) ^ 3) hv 3)
          (norm_intCast_mul_pow_le_one (3 * (M : ℤ) ^ 3 + 3 * (M : ℤ) ^ 2 - 3 * (M : ℤ) + 1) hv 2)))
    (fun v ↦ by unfold eulerianRat3 eulerianRemPoly3; dsimp only; push_cast; congr 1; ring)
    (fun M v ↦ by unfold eulerianRemPoly3; dsimp only; push_cast; ring) hq1

omit [CharZero K] in
theorem tsum_eulerianRat5_eq_tateS5 {q : K} (hq1 : ‖q‖ < 1) :
    (∑' n : ℕ, eulerianRat5 (q ^ (n + 1))) = tateS 5 q :=
  tsum_eulerianRat_eq_tateS (Q := eulerianRemPoly5)
    (fun M {v} hv ↦ by
      unfold eulerianRemPoly5
      dsimp only
      let m : ℤ := M
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (IsUltrametricDist.norm_intCast_le_one K _))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (by simpa only [pow_one] using
          norm_intCast_mul_pow_le_one (-5 * m ^ 5 - 20 * m ^ 4 - 20 * m ^ 3 + 20 * m ^ 2 + 50 * m + 26) hv 1))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (norm_intCast_mul_pow_le_one (10 * m ^ 5 + 30 * m ^ 4 - 60 * m ^ 2 + 66) hv 2))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (norm_intCast_mul_pow_le_one (-10 * m ^ 5 - 20 * m ^ 4 + 20 * m ^ 3 + 20 * m ^ 2 - 50 * m + 26) hv 3))
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (norm_intCast_mul_pow_le_one (-m ^ 5) hv 5)
          (norm_intCast_mul_pow_le_one (5 * m ^ 5 + 5 * m ^ 4 - 10 * m ^ 3 + 10 * m ^ 2 - 5 * m + 1) hv 4)))
    (fun v ↦ by unfold eulerianRat5 eulerianRemPoly5; dsimp only; push_cast; congr 1; ring)
    (fun M v ↦ by unfold eulerianRemPoly5; dsimp only; push_cast; ring) hq1

/-- Positive-branch Taylor basis `c_k(w) = w^k (w + 1)` for `g(z(1 + t))`. -/
def tateLiePos (k : ℕ) (w : K) : K :=
  w ^ k * (w + 1)

/-- Negative-branch Taylor basis `cn_k(w) = (-1)^{k-1} w (w + 1)^k` for `-g(z / (1 + t))`. -/
def tateLieNeg (k : ℕ) (w : K) : K :=
  (-1 : K) ^ (k - 1) * w * (w + 1) ^ k

/-- Positive-branch Taylor basis `d_k(w) = (k + 1) c_{k+1}(w) + k c_k(w)` for `f_X(z(1 + t))`. -/
def tateXLiePos (k : ℕ) (w : K) : K :=
  ((k + 1 : ℕ) : K) * tateLiePos (k + 1) w + ((k : ℕ) : K) * tateLiePos k w

/-- Negative-branch Taylor basis `dn_k(w) = (k + 1) cn_{k+1}(w) + k cn_k(w)` for `f_X(z / (1 + t))`. -/
def tateXLieNeg (k : ℕ) (w : K) : K :=
  ((k + 1 : ℕ) : K) * tateLieNeg (k + 1) w + ((k : ℕ) : K) * tateLieNeg k w

/-- Bilateral `k`-th Taylor coefficient `C_k(u, q)` of `tateZeta (u * (1 + t)) q` around `t = 0`. -/
def tateC (k : ℕ) (u q : K) : K :=
  tateLiePos k (tateZetaKernel u) +
    ∑' n : ℕ,
      (tateLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
        tateLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))

/-- Bilateral `k`-th Taylor coefficient `D_k(u, q) = (k + 1) C_{k+1}(u, q) + k C_k(u, q)`
of `tateShortX (u * (1 + t)) q` around `t = 0`. -/
def tateD (k : ℕ) (u q : K) : K :=
  ((k + 1 : ℕ) : K) * tateC (k + 1) u q + ((k : ℕ) : K) * tateC k u q

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateZetaKernel_mul_one_add_eq {z t : K} (hz1 : (1 : K) - z ≠ 0)
    (hwt : (1 : K) - tateZetaKernel z * t ≠ 0) :
    tateZetaKernel (z * (1 + t)) =
      tateZetaKernel z * (1 + t) / (1 - tateZetaKernel z * t) := by
  have hrel : (1 : K) - tateZetaKernel z * t = (1 - z * (1 + t)) / (1 - z) := by
    unfold tateZetaKernel
    rw [div_mul_eq_mul_div, one_sub_div hz1]
    congr 1
    ring
  have hzt : (1 : K) - z * (1 + t) ≠ 0 := by
    intro h0; apply hwt; rw [hrel, h0, zero_div]
  change z * (1 + t) / (1 - z * (1 + t)) =
    tateZetaKernel z * (1 + t) / (1 - tateZetaKernel z * t)
  rw [div_eq_div_iff hzt hwt, hrel]
  unfold tateZetaKernel
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem neg_tateZetaKernel_div_one_add_eq {z t : K} (hz1 : (1 : K) - z ≠ 0)
    (ht1 : (1 : K) + t ≠ 0) (hwt : (1 : K) + (tateZetaKernel z + 1) * t ≠ 0) :
    -tateZetaKernel (z * (1 + t)⁻¹) =
      -tateZetaKernel z / (1 + (tateZetaKernel z + 1) * t) := by
  have hrel : (1 : K) + (tateZetaKernel z + 1) * t =
      ((1 + t) - z) / (1 - z) := by
    unfold tateZetaKernel
    rw [div_add_one hz1, div_mul_eq_mul_div, one_add_div hz1]
    congr 1
    ring
  have hzt_sub : (1 : K) + t - z ≠ 0 := by
    intro h0; apply hwt; rw [hrel, h0, zero_div]
  have h2 : (1 : K) - z * (1 + t)⁻¹ = (1 + t - z) / (1 + t) := by
    rw [eq_div_iff ht1, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ ht1, mul_one]
  have hzt : (1 : K) - z * (1 + t)⁻¹ ≠ 0 := by
    rw [h2]; exact div_ne_zero hzt_sub ht1
  change -(z * (1 + t)⁻¹ / (1 - z * (1 + t)⁻¹)) =
    -tateZetaKernel z / (1 + (tateZetaKernel z + 1) * t)
  rw [← neg_div, div_eq_div_iff hzt hwt, hrel, h2]
  unfold tateZetaKernel
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateXKernel_eq_zeta_mul_add_one {z : K} (hz1 : (1 : K) - z ≠ 0) :
    tateXKernel z = tateZetaKernel z * (tateZetaKernel z + 1) := by
  unfold tateXKernel tateZetaKernel
  field_simp [hz1]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateXKernel_mul_one_add_eq {z t : K} (hz1 : (1 : K) - z ≠ 0)
    (hwt : (1 : K) - tateZetaKernel z * t ≠ 0) :
    tateXKernel (z * (1 + t)) =
      tateZetaKernel z * (tateZetaKernel z + 1) * (1 + t) / (1 - tateZetaKernel z * t) ^ 2 := by
  have hzt : (1 : K) - z * (1 + t) ≠ 0 := by
    intro h0; apply hwt
    have hrel : (1 : K) - tateZetaKernel z * t = (1 - z * (1 + t)) / (1 - z) := by
      unfold tateZetaKernel
      rw [div_mul_eq_mul_div, one_sub_div hz1]
      congr 1
      ring
    rw [hrel, h0, zero_div]
  rw [tateXKernel_eq_zeta_mul_add_one hzt, tateZetaKernel_mul_one_add_eq hz1 hwt]
  field_simp [hwt]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateXKernel_div_one_add_eq {z t : K} (hz1 : (1 : K) - z ≠ 0)
    (ht1 : (1 : K) + t ≠ 0) (hwt : (1 : K) + (tateZetaKernel z + 1) * t ≠ 0) :
    tateXKernel (z * (1 + t)⁻¹) =
      tateZetaKernel z * (tateZetaKernel z + 1) * (1 + t) /
        (1 + (tateZetaKernel z + 1) * t) ^ 2 := by
  have hzt : (1 : K) - z * (1 + t)⁻¹ ≠ 0 := by
    intro h0; apply hwt
    have hrel : (1 : K) + (tateZetaKernel z + 1) * t =
        (1 + t) * (1 - z * (1 + t)⁻¹) / (1 - z) := by
      unfold tateZetaKernel; field_simp [hz1, ht1]; ring
    rw [hrel, h0, mul_zero, zero_div]
  have hg : tateZetaKernel (z * (1 + t)⁻¹) =
      tateZetaKernel z / (1 + (tateZetaKernel z + 1) * t) := by
    have hn := neg_tateZetaKernel_div_one_add_eq (t := t) hz1 ht1 hwt
    linear_combination -hn
  rw [tateXKernel_eq_zeta_mul_add_one hzt, hg]
  field_simp [hwt]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateLiePos_taylor5 {w t : K} (hwt : (1 : K) - w * t ≠ 0) :
    w * (1 + t) / (1 - w * t) -
        (w + tateLiePos 1 w * t + tateLiePos 2 w * t ^ 2 + tateLiePos 3 w * t ^ 3 +
          tateLiePos 4 w * t ^ 4 + tateLiePos 5 w * t ^ 5) =
      t ^ 6 * w ^ 6 * (w + 1) / (1 - w * t) := by
  rw [div_sub' hwt]
  congr 1
  unfold tateLiePos
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateLieNeg_taylor5 {w t : K} (hwt : (1 : K) + (w + 1) * t ≠ 0) :
    -w / (1 + (w + 1) * t) -
        (-w + tateLieNeg 1 w * t + tateLieNeg 2 w * t ^ 2 + tateLieNeg 3 w * t ^ 3 +
          tateLieNeg 4 w * t ^ 4 + tateLieNeg 5 w * t ^ 5) =
      -t ^ 6 * w * (w + 1) ^ 6 / (1 + (w + 1) * t) := by
  rw [div_sub' hwt]
  congr 1
  unfold tateLieNeg
  norm_num
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateXLiePos_taylor4 {w t : K} (hwt : (1 : K) - w * t ≠ 0) :
    w * (w + 1) * (1 + t) / (1 - w * t) ^ 2 -
        (w * (w + 1) + tateXLiePos 1 w * t + tateXLiePos 2 w * t ^ 2 +
          tateXLiePos 3 w * t ^ 3 + tateXLiePos 4 w * t ^ 4) =
      -t ^ 5 * w ^ 5 * (w + 1) * (5 * t * w ^ 2 + 4 * t * w - 6 * w - 5) / (1 - w * t) ^ 2 := by
  have hwt2 : ((1 : K) - w * t) ^ 2 ≠ 0 := pow_ne_zero 2 hwt
  rw [div_sub' hwt2]
  congr 1
  unfold tateXLiePos tateLiePos
  push_cast
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateXLieNeg_taylor4 {w t : K} (hwt : (1 : K) + (w + 1) * t ≠ 0) :
    w * (w + 1) * (1 + t) / (1 + (w + 1) * t) ^ 2 -
        (w * (w + 1) + tateXLieNeg 1 w * t + tateXLieNeg 2 w * t ^ 2 +
          tateXLieNeg 3 w * t ^ 3 + tateXLieNeg 4 w * t ^ 4) =
      -t ^ 5 * w * (w + 1) ^ 5 * (5 * t * w ^ 2 + 6 * t * w + t + 6 * w + 1) /
        (1 + (w + 1) * t) ^ 2 := by
  have hwt2 : ((1 : K) + (w + 1) * t) ^ 2 ≠ 0 := pow_ne_zero 2 hwt
  rw [div_sub' hwt2]
  congr 1
  unfold tateXLieNeg tateLieNeg
  push_cast
  norm_num
  ring

omit [CompleteSpace K] [CharZero K] in
theorem norm_tateLiePos_le {w : K} {B : ℝ} (hB1 : 1 ≤ B) (hw : ‖w‖ ≤ B) (k : ℕ) (hk : 1 ≤ k) :
    ‖tateLiePos k w‖ ≤ ‖w‖ * B ^ k := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hw1 : ‖w + 1‖ ≤ B :=
    (IsUltrametricDist.norm_add_le_max w 1).trans (max_le hw (by simpa only [norm_one] using hB1))
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold tateLiePos
  rw [pow_succ', mul_assoc, norm_mul, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
  calc ‖w‖ ^ m * ‖w + 1‖ ≤ B ^ m * B :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw m) hw1 (norm_nonneg _) (pow_nonneg hB0 m)
    _ = B ^ (m + 1) := by rw [pow_succ]

omit [CompleteSpace K] [CharZero K] in
theorem norm_tateLieNeg_le {w : K} {B : ℝ} (hB1 : 1 ≤ B) (hw : ‖w‖ ≤ B) (k : ℕ) :
    ‖tateLieNeg k w‖ ≤ ‖w‖ * B ^ k := by
  have hw1 : ‖w + 1‖ ≤ B :=
    (IsUltrametricDist.norm_add_le_max w 1).trans (max_le hw (by simpa only [norm_one] using hB1))
  unfold tateLieNeg
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw1 k) (norm_nonneg w)

omit [CharZero K] in
theorem summable_tateLiePos_shift {q : K} (hq1 : ‖q‖ < 1) (u : K) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ ↦ tateLiePos k (tateZetaKernel (q ^ (n + 1) * u))) := by
  obtain ⟨_, C, hC1, hb⟩ := eventually_norm_tateZetaKernel_shift_le (w := u) hq1
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  have hpow : Tendsto (fun n : ℕ ↦ (C * C ^ k) * ‖q‖ ^ (n + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
        (tendsto_add_atTop_nat 1)).const_mul (C * C ^ k)
  refine squeeze_zero_norm (fun n ↦ ?_) hpow
  have hwn : ‖tateZetaKernel (q ^ (n + 1) * u)‖ ≤ C * ‖q‖ ^ (n + 1) := (hb (n + 1) (by omega)).1
  have hwnC : ‖tateZetaKernel (q ^ (n + 1) * u)‖ ≤ C :=
    hwn.trans (mul_le_of_le_one_right (zero_le_one.trans hC1)
      (pow_le_one₀ (norm_nonneg q) hq1.le))
  calc ‖tateLiePos k (tateZetaKernel (q ^ (n + 1) * u))‖
      ≤ ‖tateZetaKernel (q ^ (n + 1) * u)‖ * C ^ k := norm_tateLiePos_le hC1 hwnC k hk
    _ ≤ (C * ‖q‖ ^ (n + 1)) * C ^ k :=
        mul_le_mul_of_nonneg_right hwn (pow_nonneg (zero_le_one.trans hC1) k)
    _ = (C * C ^ k) * ‖q‖ ^ (n + 1) := by ring

omit [CharZero K] in
theorem summable_tateLieNeg_shift {q : K} (hq1 : ‖q‖ < 1) (u : K) (k : ℕ) :
    Summable (fun n : ℕ ↦ tateLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹))) := by
  obtain ⟨_, C, hC1, hb⟩ := eventually_norm_tateZetaKernel_shift_le (w := u⁻¹) hq1
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  have hpow : Tendsto (fun n : ℕ ↦ (C * C ^ k) * ‖q‖ ^ (n + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
        (tendsto_add_atTop_nat 1)).const_mul (C * C ^ k)
  refine squeeze_zero_norm (fun n ↦ ?_) hpow
  have hwn : ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ ≤ C * ‖q‖ ^ (n + 1) := (hb (n + 1) (by omega)).1
  have hwnC : ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ ≤ C :=
    hwn.trans (mul_le_of_le_one_right (zero_le_one.trans hC1)
      (pow_le_one₀ (norm_nonneg q) hq1.le))
  calc ‖tateLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹))‖
      ≤ ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ * C ^ k := norm_tateLieNeg_le hC1 hwnC k
    _ ≤ (C * ‖q‖ ^ (n + 1)) * C ^ k :=
        mul_le_mul_of_nonneg_right hwn (pow_nonneg (zero_le_one.trans hC1) k)
    _ = (C * C ^ k) * ‖q‖ ^ (n + 1) := by ring

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateC_one_eq {u q : K} (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    tateC 1 u q = tateShortX u q + 2 * tateS 1 q - 1 / 12 := by
  have hpos : ∀ k : ℕ, (1 : K) - q ^ k * u ≠ 0 := fun k ↦
    sub_ne_zero.mpr (Ne.symm (by simpa only [zpow_natCast] using hu_not_pow k))
  have hneg : ∀ k : ℕ, (1 : K) - q ^ k * u⁻¹ ≠ 0 := fun k hk ↦ by
    apply hu_not_pow (- (k : ℤ))
    rw [zpow_neg, zpow_natCast]
    have h1 : q ^ k = u := (mul_inv_eq_one₀ hu0).mp (sub_eq_zero.mp hk).symm
    rw [h1, inv_mul_cancel₀ hu0]
  unfold tateC tateShortX
  rw [tateX_eq_series]
  have hlead : tateLiePos 1 (tateZetaKernel u) = tateXKernel u := by
    rw [tateXKernel_eq_zeta_mul_add_one (by simpa using hpos 0)]
    unfold tateLiePos; ring
  have hterm : ∀ n : ℕ,
      tateLiePos 1 (tateZetaKernel (q ^ (n + 1) * u)) +
        tateLieNeg 1 (tateZetaKernel (q ^ (n + 1) * u⁻¹)) =
      tateXKernel (q ^ (n + 1) * u) + tateXKernel (q ^ (n + 1) * u⁻¹) := by
    intro n
    rw [tateXKernel_eq_zeta_mul_add_one (hpos (n + 1)),
      tateXKernel_eq_zeta_mul_add_one (hneg (n + 1))]
    unfold tateLiePos tateLieNeg
    norm_num
  simp_rw [hlead, hterm]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateC_two_eq {u q : K} (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    tateC 2 u q = tateShortY u q - tateShortX u q / 2 + 1 / 24 - tateS 1 q := by
  have hpos : ∀ k : ℕ, (1 : K) - q ^ k * u ≠ 0 := fun k ↦
    sub_ne_zero.mpr (Ne.symm (by simpa only [zpow_natCast] using hu_not_pow k))
  have hneg : ∀ k : ℕ, (1 : K) - q ^ k * u⁻¹ ≠ 0 := fun k hk ↦ by
    apply hu_not_pow (- (k : ℤ))
    rw [zpow_neg, zpow_natCast]
    have h1 : q ^ k = u := (mul_inv_eq_one₀ hu0).mp (sub_eq_zero.mp hk).symm
    rw [h1, inv_mul_cancel₀ hu0]
  unfold tateC tateShortY tateShortX tateY bilateralTateSum
  have hlead : tateLiePos 2 (tateZetaKernel u) = tateYKernel u := by
    have hz : (1 : K) - u ≠ 0 := by simpa using hpos 0
    unfold tateLiePos tateZetaKernel tateYKernel
    field_simp [hz]
    ring
  have hterm : ∀ n : ℕ,
      tateLiePos 2 (tateZetaKernel (q ^ (n + 1) * u)) +
        tateLieNeg 2 (tateZetaKernel (q ^ (n + 1) * u⁻¹)) =
      tateYKernel (q ^ (n + 1) * u) + tateYKernel (q ^ (n + 1) * u⁻¹)⁻¹ := by
    intro n
    have hp := hpos (n + 1)
    have hn := hneg (n + 1)
    have hp_eq : tateLiePos 2 (tateZetaKernel (q ^ (n + 1) * u)) =
        tateYKernel (q ^ (n + 1) * u) := by
      unfold tateLiePos tateZetaKernel tateYKernel
      field_simp [hp]; ring
    have hn_eq : ∀ {v : K}, (1 : K) - v ≠ 0 →
        tateLieNeg 2 (tateZetaKernel v) = tateYKernel v⁻¹ := by
      intro v hv1
      rw [tateYKernel_inv_eq]
      unfold tateLieNeg tateZetaKernel
      norm_num
      field_simp [hv1]; ring
    rw [hp_eq, hn_eq hn]
  simp_rw [hlead, hterm]
  ring

/-- **Joint Degree-5 / Degree-4 Ultrametric Taylor Expansion of `tateZeta` and `tateShortX`
around `u ∉ q^ℤ`**:
For `0 < ‖q‖ < 1` and `u ≠ 0` with `u ∉ q^ℤ`, there exist `δ > 0` and `M > 0` such that for every
`t : K` with `‖t‖ ≤ δ`:
- `‖tateZeta (u * (1 + t)) q - (tateZeta u q + ∑_{k=1}^5 C_k(u) t^k)‖ ≤ M * ‖t‖ ^ 6`, and
- `‖tateShortX (u * (1 + t)) q - (tateShortX u q + ∑_{k=1}^4 D_k(u) t^k)‖ ≤ M * ‖t‖ ^ 5`. -/
theorem tateZeta_and_tateShortX_mul_one_add_approx {u q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    ∃ (δ M : ℝ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < M ∧ ∀ {t : K}, ‖t‖ ≤ δ →
      ‖tateZeta (u * (1 + t)) q -
          (tateZeta u q + tateC 1 u q * t + tateC 2 u q * t ^ 2 + tateC 3 u q * t ^ 3 +
            tateC 4 u q * t ^ 4 + tateC 5 u q * t ^ 5)‖ ≤ M * ‖t‖ ^ 6 ∧
      ‖tateShortX (u * (1 + t)) q -
          (tateShortX u q + tateD 1 u q * t + tateD 2 u q * t ^ 2 + tateD 3 u q * t ^ 3 +
            tateD 4 u q * t ^ 4)‖ ≤ M * ‖t‖ ^ 5 := by
  have hpos_ne : ∀ k : ℕ, (1 : K) - q ^ k * u ≠ 0 := fun k ↦
    sub_ne_zero.mpr (Ne.symm (by simpa only [zpow_natCast] using hu_not_pow k))
  have hneg_ne : ∀ k : ℕ, (1 : K) - q ^ k * u⁻¹ ≠ 0 := fun k hk ↦ by
    apply hu_not_pow (- (k : ℤ))
    rw [zpow_neg, zpow_natCast]
    have h1 : q ^ k = u := (mul_inv_eq_one₀ hu0).mp (sub_eq_zero.mp hk).symm
    rw [h1, inv_mul_cancel₀ hu0]
  obtain ⟨_, C₁, hC₁, hb₁⟩ := eventually_norm_tateZetaKernel_shift_le (w := u) hq1
  obtain ⟨_, C₂, hC₂, hb₂⟩ := eventually_norm_tateZetaKernel_shift_le (w := u⁻¹) hq1
  let B : ℝ := max (max C₁ C₂) (max 1 ‖tateZetaKernel u‖)
  have hB1 : 1 ≤ B := (le_max_left 1 _).trans (le_max_right _ _)
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  let δ : ℝ := (1 / 2) / B
  have hδ_pos : 0 < δ := div_pos (by norm_num) hB_pos
  have hδ_half : δ ≤ 1 / 2 := div_le_self (by norm_num) hB1
  let M : ℝ := B ^ 9
  have hM_pos : 0 < M := pow_pos hB_pos 9
  refine ⟨δ, M, hδ_pos, hδ_half, hM_pos, fun {t} ht ↦ ?_⟩
  have ht_lt1 : ‖t‖ < 1 := ht.trans_lt (hδ_half.trans_lt (by norm_num))
  have h1pt_norm : ‖(1 : K) + t‖ = 1 := ultrametric_norm_one_add_eq_one_of_lt ht_lt1
  have h1pt_ne0 : (1 : K) + t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1pt_norm; exact zero_ne_one h1pt_norm
  have hw_denom : ∀ {w : K}, ‖w‖ ≤ B →
      ‖(1 : K) - w * t‖ = 1 ∧ (1 : K) - w * t ≠ 0 ∧
      ‖(1 : K) + (w + 1) * t‖ = 1 ∧ (1 : K) + (w + 1) * t ≠ 0 := by
    intro w hwB
    have hw1B : ‖w + 1‖ ≤ B :=
      (IsUltrametricDist.norm_add_le_max w 1).trans
        (max_le hwB (by simpa only [norm_one] using hB1))
    have hwt_lt : ‖w * t‖ < 1 := by
      rw [norm_mul]
      calc ‖w‖ * ‖t‖ ≤ B * δ := mul_le_mul hwB ht (norm_nonneg t) hB_pos.le
        _ = 1 / 2 := mul_div_cancel₀ (1 / 2) hB_pos.ne'
        _ < 1 := by norm_num
    have hw1t_lt : ‖(w + 1) * t‖ < 1 := by
      rw [norm_mul]
      calc ‖w + 1‖ * ‖t‖ ≤ B * δ := mul_le_mul hw1B ht (norm_nonneg t) hB_pos.le
        _ = 1 / 2 := mul_div_cancel₀ (1 / 2) hB_pos.ne'
        _ < 1 := by norm_num
    have hn1 : ‖(1 : K) - w * t‖ = 1 := norm_one_sub_eq_one_of_lt_one hwt_lt
    have hn2 : ‖(1 : K) + (w + 1) * t‖ = 1 := ultrametric_norm_one_add_eq_one_of_lt hw1t_lt
    refine ⟨hn1, fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hn1),
      hn2, fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hn2)⟩
  have hwu_B : ‖tateZetaKernel u‖ ≤ B := (le_max_right 1 _).trans (le_max_right _ _)
  have hwn_B : ∀ n : ℕ, ‖tateZetaKernel (q ^ (n + 1) * u)‖ ≤ B := fun n ↦
    ((hb₁ (n + 1) (by omega)).1).trans
      ((mul_le_of_le_one_right (zero_le_one.trans hC₁) (pow_le_one₀ (norm_nonneg q) hq1.le)).trans
        ((le_max_left C₁ C₂).trans (le_max_left _ _)))
  have hwn'_B : ∀ n : ℕ, ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ ≤ B := fun n ↦
    ((hb₂ (n + 1) (by omega)).1).trans
      ((mul_le_of_le_one_right (zero_le_one.trans hC₂) (pow_le_one₀ (norm_nonneg q) hq1.le)).trans
        ((le_max_right C₁ C₂).trans (le_max_left _ _)))
  have hremZ_pos : ∀ {w : K}, ‖w‖ ≤ B →
      ‖t ^ 6 * w ^ 6 * (w + 1) / (1 - w * t)‖ ≤ ‖w‖ * B ^ 6 * ‖t‖ ^ 6 := by
    intro w hwB
    obtain ⟨hn1, _, _, _⟩ := hw_denom hwB
    have hw1B : ‖w + 1‖ ≤ B :=
      (IsUltrametricDist.norm_add_le_max w 1).trans
        (max_le hwB (by simpa only [norm_one] using hB1))
    rw [norm_div, hn1, div_one, norm_mul, norm_mul, norm_pow, norm_pow]
    have h6 : ‖w‖ ^ 6 * ‖w + 1‖ ≤ ‖w‖ * B ^ 6 := by
      rw [pow_succ', mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
      calc ‖w‖ ^ 5 * ‖w + 1‖ ≤ B ^ 5 * B :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hwB 5) hw1B
              (norm_nonneg _) (pow_nonneg hB_pos.le 5)
        _ = B ^ 6 := by ring
    calc ‖t‖ ^ 6 * ‖w‖ ^ 6 * ‖w + 1‖ = (‖w‖ ^ 6 * ‖w + 1‖) * ‖t‖ ^ 6 := by ring
      _ ≤ (‖w‖ * B ^ 6) * ‖t‖ ^ 6 :=
          mul_le_mul_of_nonneg_right h6 (pow_nonneg (norm_nonneg t) 6)
  have hremZ_neg : ∀ {w : K}, ‖w‖ ≤ B →
      ‖-t ^ 6 * w * (w + 1) ^ 6 / (1 + (w + 1) * t)‖ ≤ ‖w‖ * B ^ 6 * ‖t‖ ^ 6 := by
    intro w hwB
    obtain ⟨_, _, hn2, _⟩ := hw_denom hwB
    have hw1B : ‖w + 1‖ ≤ B :=
      (IsUltrametricDist.norm_add_le_max w 1).trans
        (max_le hwB (by simpa only [norm_one] using hB1))
    rw [norm_div, hn2, div_one, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow]
    calc ‖t‖ ^ 6 * ‖w‖ * ‖w + 1‖ ^ 6 = ‖w‖ * ‖w + 1‖ ^ 6 * ‖t‖ ^ 6 := by ring
      _ ≤ ‖w‖ * B ^ 6 * ‖t‖ ^ 6 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw1B 6) (norm_nonneg w))
            (pow_nonneg (norm_nonneg t) 6)
  have hpoly_B2 : ∀ {w : K}, ‖w‖ ≤ B →
      ‖(5 : K) * t * w ^ 2 + 4 * t * w - 6 * w - 5‖ ≤ B ^ 2 ∧
      ‖(5 : K) * t * w ^ 2 + 6 * t * w + t + 6 * w + 1‖ ≤ B ^ 2 := by
    intro w hwB
    have h1_B2 : 1 ≤ B ^ 2 := by nlinarith
    have hw_B2 : ‖w‖ ≤ B ^ 2 := hwB.trans (by nlinarith)
    have htw_B2 : ∀ c : ℕ, ‖(c : K) * t * w‖ ≤ B ^ 2 := fun c ↦ by
      rw [norm_mul, norm_mul]
      calc ‖(c : K)‖ * ‖t‖ * ‖w‖ ≤ 1 * 1 * B :=
            mul_le_mul (mul_le_mul (IsUltrametricDist.norm_natCast_le_one K c) ht_lt1.le
              (norm_nonneg t) zero_le_one) hwB (norm_nonneg w) (by norm_num)
        _ ≤ B ^ 2 := by nlinarith
    have htw2_B2 : ‖(5 : K) * t * w ^ 2‖ ≤ B ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow]
      calc ‖(5 : K)‖ * ‖t‖ * ‖w‖ ^ 2 ≤ 1 * 1 * B ^ 2 :=
            mul_le_mul (mul_le_mul (IsUltrametricDist.norm_natCast_le_one K 5) ht_lt1.le
              (norm_nonneg t) zero_le_one) (pow_le_pow_left₀ (norm_nonneg w) hwB 2)
              (pow_nonneg (norm_nonneg w) 2) (by norm_num)
        _ = B ^ 2 := by ring
    have hcw_B2 : ‖(6 : K) * w‖ ≤ B ^ 2 := by
      rw [norm_mul]
      calc ‖(6 : K)‖ * ‖w‖ ≤ 1 * B ^ 2 :=
            mul_le_mul (IsUltrametricDist.norm_natCast_le_one K 6) hw_B2 (norm_nonneg w) zero_le_one
        _ = B ^ 2 := one_mul _
    constructor
    · simp only [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (by rw [norm_neg]; exact (IsUltrametricDist.norm_natCast_le_one K 5).trans h1_B2))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (by rw [norm_neg]; exact hcw_B2))
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le htw2_B2 (htw_B2 4))
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (by simpa only [norm_one] using h1_B2))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hcw_B2)
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (ht_lt1.le.trans h1_B2))
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le htw2_B2 (htw_B2 6))
  have hremX_pos : ∀ {w : K}, ‖w‖ ≤ B →
      ‖-t ^ 5 * w ^ 5 * (w + 1) * (5 * t * w ^ 2 + 4 * t * w - 6 * w - 5) / (1 - w * t) ^ 2‖ ≤
        ‖w‖ * B ^ 7 * ‖t‖ ^ 5 := by
    intro w hwB
    obtain ⟨hn1, _, _, _⟩ := hw_denom hwB
    have hw1B : ‖w + 1‖ ≤ B :=
      (IsUltrametricDist.norm_add_le_max w 1).trans
        (max_le hwB (by simpa only [norm_one] using hB1))
    rw [norm_div, norm_pow, hn1, one_pow, div_one, norm_mul, norm_mul, norm_mul, norm_neg,
      norm_pow, norm_pow]
    have h5 : ‖w‖ ^ 5 * ‖w + 1‖ * ‖(5 : K) * t * w ^ 2 + 4 * t * w - 6 * w - 5‖ ≤ ‖w‖ * B ^ 7 := by
      rw [pow_succ', mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
      calc ‖w‖ ^ 4 * (‖w + 1‖ * ‖(5 : K) * t * w ^ 2 + 4 * t * w - 6 * w - 5‖)
          ≤ B ^ 4 * (B * B ^ 2) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hwB 4)
            (mul_le_mul hw1B (hpoly_B2 hwB).1 (norm_nonneg _) hB_pos.le)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg hB_pos.le 4)
        _ = B ^ 7 := by ring
    calc ‖t‖ ^ 5 * ‖w‖ ^ 5 * ‖w + 1‖ * ‖(5 : K) * t * w ^ 2 + 4 * t * w - 6 * w - 5‖
        = (‖w‖ ^ 5 * ‖w + 1‖ * ‖(5 : K) * t * w ^ 2 + 4 * t * w - 6 * w - 5‖) * ‖t‖ ^ 5 := by ring
      _ ≤ (‖w‖ * B ^ 7) * ‖t‖ ^ 5 :=
          mul_le_mul_of_nonneg_right h5 (pow_nonneg (norm_nonneg t) 5)
  have hremX_neg : ∀ {w : K}, ‖w‖ ≤ B →
      ‖-t ^ 5 * w * (w + 1) ^ 5 * (5 * t * w ^ 2 + 6 * t * w + t + 6 * w + 1) /
          (1 + (w + 1) * t) ^ 2‖ ≤ ‖w‖ * B ^ 7 * ‖t‖ ^ 5 := by
    intro w hwB
    obtain ⟨_, _, hn2, _⟩ := hw_denom hwB
    have hw1B : ‖w + 1‖ ≤ B :=
      (IsUltrametricDist.norm_add_le_max w 1).trans
        (max_le hwB (by simpa only [norm_one] using hB1))
    rw [norm_div, norm_pow, hn2, one_pow, div_one, norm_mul, norm_mul, norm_mul, norm_neg,
      norm_pow, norm_pow]
    have h5 : ‖w + 1‖ ^ 5 * ‖(5 : K) * t * w ^ 2 + 6 * t * w + t + 6 * w + 1‖ ≤ B ^ 7 := by
      calc ‖w + 1‖ ^ 5 * ‖(5 : K) * t * w ^ 2 + 6 * t * w + t + 6 * w + 1‖
          ≤ B ^ 5 * B ^ 2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw1B 5)
            (hpoly_B2 hwB).2 (norm_nonneg _) (pow_nonneg hB_pos.le 5)
        _ = B ^ 7 := by ring
    calc ‖t‖ ^ 5 * ‖w‖ * ‖w + 1‖ ^ 5 * ‖(5 : K) * t * w ^ 2 + 6 * t * w + t + 6 * w + 1‖
        = ‖w‖ * (‖w + 1‖ ^ 5 * ‖(5 : K) * t * w ^ 2 + 6 * t * w + t + 6 * w + 1‖) * ‖t‖ ^ 5 := by ring
      _ ≤ ‖w‖ * B ^ 7 * ‖t‖ ^ 5 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (norm_nonneg w))
            (pow_nonneg (norm_nonneg t) 5)
  constructor
  · -- Part 1: `tateZeta (u * (1 + t)) q` degree-5 Taylor bound:
    let sc : ℕ → K := fun n ↦
      (tateZetaKernel (q ^ (n + 1) * (u * (1 + t))) -
          tateZetaKernel (q ^ (n + 1) * (u * (1 + t))⁻¹)) -
        (tateZetaKernel (q ^ (n + 1) * u) - tateZetaKernel (q ^ (n + 1) * u⁻¹))
    let sp : ℕ → K := fun n ↦
      ∑ k ∈ Finset.range 5,
        (tateLiePos (k + 1) (tateZetaKernel (q ^ (n + 1) * u)) +
          tateLieNeg (k + 1) (tateZetaKernel (q ^ (n + 1) * u⁻¹))) * t ^ (k + 1)
    have hsc_sum : Summable sc :=
      ((summable_tateZetaKernel_shift hq1 (u * (1 + t))).sub
        (summable_tateZetaKernel_shift hq1 (u * (1 + t))⁻¹)).sub
      ((summable_tateZetaKernel_shift hq1 u).sub
        (summable_tateZetaKernel_shift hq1 u⁻¹))
    have hck_sum : ∀ k : ℕ, 1 ≤ k → Summable (fun n : ℕ ↦
        (tateLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
          tateLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) := fun k hk ↦
      (summable_tateLiePos_shift hq1 u hk).add (summable_tateLieNeg_shift hq1 u k)
    have hsp_sum : Summable sp :=
      summable_sum fun k _ ↦ (hck_sum (k + 1) (by omega)).mul_right (t ^ (k + 1))
    have hsp_tsum : ∑' n : ℕ, sp n =
        (∑' n : ℕ, (tateLiePos 1 (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg 1 (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) * t +
        (∑' n : ℕ, (tateLiePos 2 (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg 2 (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) * t ^ 2 +
        (∑' n : ℕ, (tateLiePos 3 (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg 3 (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) * t ^ 3 +
        (∑' n : ℕ, (tateLiePos 4 (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg 4 (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) * t ^ 4 +
        (∑' n : ℕ, (tateLiePos 5 (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg 5 (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) * t ^ 5 := by
      dsimp only [sp]
      rw [Summable.tsum_finsetSum (fun k _ ↦ (hck_sum (k + 1) (by omega)).mul_right (t ^ (k + 1)))]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        tsum_mul_right, pow_one]
    have hdiff_Z : tateZeta (u * (1 + t)) q -
        (tateZeta u q + tateC 1 u q * t + tateC 2 u q * t ^ 2 + tateC 3 u q * t ^ 3 +
          tateC 4 u q * t ^ 4 + tateC 5 u q * t ^ 5) =
        (t ^ 6 * (tateZetaKernel u) ^ 6 * (tateZetaKernel u + 1) /
          (1 - tateZetaKernel u * t)) + ∑' n : ℕ, (sc n - sp n) := by
      unfold tateZeta tateC
      have htsum_sub := ((summable_tateZetaKernel_shift hq1 (u * (1 + t))).sub
        (summable_tateZetaKernel_shift hq1 (u * (1 + t))⁻¹)).tsum_sub
        ((summable_tateZetaKernel_shift hq1 u).sub
          (summable_tateZetaKernel_shift hq1 u⁻¹))
      have hlead_id : tateZetaKernel (u * (1 + t)) -
          (tateZetaKernel u + tateLiePos 1 (tateZetaKernel u) * t +
            tateLiePos 2 (tateZetaKernel u) * t ^ 2 + tateLiePos 3 (tateZetaKernel u) * t ^ 3 +
            tateLiePos 4 (tateZetaKernel u) * t ^ 4 + tateLiePos 5 (tateZetaKernel u) * t ^ 5) =
          t ^ 6 * (tateZetaKernel u) ^ 6 * (tateZetaKernel u + 1) /
            (1 - tateZetaKernel u * t) := by
        rw [tateZetaKernel_mul_one_add_eq (by simpa using hpos_ne 0) (hw_denom hwu_B).2.1]
        exact tateLiePos_taylor5 (hw_denom hwu_B).2.1
      have hsc_sp := hsc_sum.tsum_sub hsp_sum
      rw [hsc_sp, hsp_tsum]
      change (1 / 2 + tateZetaKernel (u * (1 + t)) + _) - _ = _
      linear_combination hlead_id - htsum_sub
    rw [hdiff_Z]
    have hM_bound : B * B ^ 6 * ‖t‖ ^ 6 ≤ M * ‖t‖ ^ 6 := by
      dsimp only [M]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 6)
      calc B * B ^ 6 = B ^ 7 := by ring
        _ ≤ B ^ 9 := pow_le_pow_right₀ hB1 (by omega)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (hremZ_pos hwu_B).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hwu_B (pow_nonneg hB_pos.le 6))
        (pow_nonneg (norm_nonneg t) 6)).trans hM_bound)
    · refine (IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_).trans hM_bound
      have hterm_eq : sc n - sp n =
          (t ^ 6 * (tateZetaKernel (q ^ (n + 1) * u)) ^ 6 *
              (tateZetaKernel (q ^ (n + 1) * u) + 1) /
            (1 - tateZetaKernel (q ^ (n + 1) * u) * t)) +
          (-t ^ 6 * tateZetaKernel (q ^ (n + 1) * u⁻¹) *
              (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) ^ 6 /
            (1 + (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * t)) := by
        dsimp only [sc, sp]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_one]
        have hp_arg : q ^ (n + 1) * (u * (1 + t)) = (q ^ (n + 1) * u) * (1 + t) := by ring
        have hn_arg : q ^ (n + 1) * (u * (1 + t))⁻¹ = (q ^ (n + 1) * u⁻¹) * (1 + t)⁻¹ := by
          rw [mul_inv]; ring
        rw [hp_arg, hn_arg, tateZetaKernel_mul_one_add_eq (hpos_ne (n + 1)) (hw_denom (hwn_B n)).2.1]
        have hneg_id := neg_tateZetaKernel_div_one_add_eq (z := q ^ (n + 1) * u⁻¹) (t := t)
          (hneg_ne (n + 1)) h1pt_ne0 (hw_denom (hwn'_B n)).2.2.2
        have hp_tay := tateLiePos_taylor5 (t := t) (hw_denom (hwn_B n)).2.1
        have hn_tay := tateLieNeg_taylor5 (t := t) (hw_denom (hwn'_B n)).2.2.2
        linear_combination hneg_id + hp_tay + hn_tay
      rw [hterm_eq]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (hremZ_pos (hwn_B n)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hwn_B n) (pow_nonneg hB_pos.le 6))
          (pow_nonneg (norm_nonneg t) 6))
      · exact (hremZ_neg (hwn'_B n)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hwn'_B n) (pow_nonneg hB_pos.le 6))
          (pow_nonneg (norm_nonneg t) 6))
  · -- Part 2: `tateShortX (u * (1 + t)) q` degree-4 Taylor bound:
    let scX : ℕ → K := fun n ↦
      (tateXKernel (q ^ (n + 1) * (u * (1 + t))) +
          tateXKernel (q ^ (n + 1) * (u * (1 + t))⁻¹)) -
        (tateXKernel (q ^ (n + 1) * u) + tateXKernel (q ^ (n + 1) * u⁻¹))
    let spX : ℕ → K := fun n ↦
      ∑ k ∈ Finset.range 4,
        (tateXLiePos (k + 1) (tateZetaKernel (q ^ (n + 1) * u)) +
          tateXLieNeg (k + 1) (tateZetaKernel (q ^ (n + 1) * u⁻¹))) * t ^ (k + 1)
    have hscX_sum : Summable scX :=
      ((summable_tateXKernel_shift hq1 (u * (1 + t))).add
        (summable_tateXKernel_shift hq1 (u * (1 + t))⁻¹)).sub
      ((summable_tateXKernel_shift hq1 u).add
        (summable_tateXKernel_shift hq1 u⁻¹))
    have hdk_sum : ∀ k : ℕ, 1 ≤ k → Summable (fun n : ℕ ↦
        (tateXLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
          tateXLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) := by
      intro k hk
      have hs1 := ((summable_tateLiePos_shift hq1 u (by omega : 1 ≤ k + 1)).add
        (summable_tateLieNeg_shift hq1 u (k + 1))).mul_left ((k + 1 : ℕ) : K)
      have hs2 := ((summable_tateLiePos_shift hq1 u hk).add
        (summable_tateLieNeg_shift hq1 u k)).mul_left ((k : ℕ) : K)
      refine (hs1.add hs2).congr fun n ↦ ?_
      unfold tateXLiePos tateXLieNeg; ring
    have hdk_tsum : ∀ k : ℕ, 1 ≤ k →
        tateXLiePos k (tateZetaKernel u) +
          (∑' n : ℕ, (tateXLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
            tateXLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) = tateD k u q := by
      intro k hk
      unfold tateD tateC
      have hs1 := (summable_tateLiePos_shift hq1 u (by omega : 1 ≤ k + 1)).add
        (summable_tateLieNeg_shift hq1 u (k + 1))
      have hs2 := (summable_tateLiePos_shift hq1 u hk).add
        (summable_tateLieNeg_shift hq1 u k)
      have hlin : (∑' n : ℕ, (tateXLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
            tateXLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) =
          ((k + 1 : ℕ) : K) * (∑' n : ℕ, (tateLiePos (k + 1) (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg (k + 1) (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) +
          ((k : ℕ) : K) * (∑' n : ℕ, (tateLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) := by
        rw [← tsum_mul_left, ← tsum_mul_left, ← (hs1.mul_left _).tsum_add (hs2.mul_left _)]
        refine tsum_congr fun n ↦ ?_
        unfold tateXLiePos tateXLieNeg; ring
      rw [hlin]
      unfold tateXLiePos
      ring
    have hspX_sum : Summable spX :=
      summable_sum fun k _ ↦ (hdk_sum (k + 1) (by omega)).mul_right (t ^ (k + 1))
    have hspX_tsum : ∑' n : ℕ, spX n =
        (tateD 1 u q - tateXLiePos 1 (tateZetaKernel u)) * t +
        (tateD 2 u q - tateXLiePos 2 (tateZetaKernel u)) * t ^ 2 +
        (tateD 3 u q - tateXLiePos 3 (tateZetaKernel u)) * t ^ 3 +
        (tateD 4 u q - tateXLiePos 4 (tateZetaKernel u)) * t ^ 4 := by
      dsimp only [spX]
      rw [Summable.tsum_finsetSum (fun k _ ↦ (hdk_sum (k + 1) (by omega)).mul_right (t ^ (k + 1)))]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        tsum_mul_right, pow_one]
      have hd1 := hdk_tsum 1 (by omega)
      have hd2 := hdk_tsum 2 (by omega)
      have hd3 := hdk_tsum 3 (by omega)
      have hd4 := hdk_tsum 4 (by omega)
      change _ * t + _ * t ^ 2 + _ * t ^ 3 +
          (∑' x : ℕ, (tateXLiePos 4 (tateZetaKernel (q ^ (x + 1) * u)) +
            tateXLieNeg 4 (tateZetaKernel (q ^ (x + 1) * u⁻¹)))) * t ^ 4 = _
      change _ * t + _ * t ^ 2 +
          (∑' x : ℕ, (tateXLiePos 3 (tateZetaKernel (q ^ (x + 1) * u)) +
            tateXLieNeg 3 (tateZetaKernel (q ^ (x + 1) * u⁻¹)))) * t ^ 3 + _ = _
      change _ * t +
          (∑' x : ℕ, (tateXLiePos 2 (tateZetaKernel (q ^ (x + 1) * u)) +
            tateXLieNeg 2 (tateZetaKernel (q ^ (x + 1) * u⁻¹)))) * t ^ 2 + _ + _ = _
      linear_combination hd1 * t + hd2 * t ^ 2 + hd3 * t ^ 3 + hd4 * t ^ 4
    have hdiff_X : tateShortX (u * (1 + t)) q -
        (tateShortX u q + tateD 1 u q * t + tateD 2 u q * t ^ 2 + tateD 3 u q * t ^ 3 +
          tateD 4 u q * t ^ 4) =
        (-t ^ 5 * (tateZetaKernel u) ^ 5 * (tateZetaKernel u + 1) *
            (5 * t * (tateZetaKernel u) ^ 2 + 4 * t * tateZetaKernel u -
              6 * tateZetaKernel u - 5) /
          (1 - tateZetaKernel u * t) ^ 2) + ∑' n : ℕ, (scX n - spX n) := by
      unfold tateShortX
      rw [tateX_eq_series (u * (1 + t)) q, tateX_eq_series u q]
      have htsum_sub := ((summable_tateXKernel_shift hq1 (u * (1 + t))).add
        (summable_tateXKernel_shift hq1 (u * (1 + t))⁻¹)).tsum_sub
        ((summable_tateXKernel_shift hq1 u).add
          (summable_tateXKernel_shift hq1 u⁻¹))
      have hlead_id : tateXKernel (u * (1 + t)) -
          (tateXKernel u + tateXLiePos 1 (tateZetaKernel u) * t +
            tateXLiePos 2 (tateZetaKernel u) * t ^ 2 +
            tateXLiePos 3 (tateZetaKernel u) * t ^ 3 +
            tateXLiePos 4 (tateZetaKernel u) * t ^ 4) =
          -t ^ 5 * (tateZetaKernel u) ^ 5 * (tateZetaKernel u + 1) *
              (5 * t * (tateZetaKernel u) ^ 2 + 4 * t * tateZetaKernel u -
                6 * tateZetaKernel u - 5) /
            (1 - tateZetaKernel u * t) ^ 2 := by
        have hu1 : (1 : K) - u ≠ 0 := by simpa using hpos_ne 0
        rw [tateXKernel_mul_one_add_eq hu1 (hw_denom hwu_B).2.1,
          tateXKernel_eq_zeta_mul_add_one hu1]
        exact tateXLiePos_taylor4 (hw_denom hwu_B).2.1
      have hsc_sp := hscX_sum.tsum_sub hspX_sum
      rw [hsc_sp, hspX_tsum]
      change (tateXKernel (u * (1 + t)) + _ - 2 * tateS 1 q + 1 / 12) - _ = _
      linear_combination hlead_id - htsum_sub
    rw [hdiff_X]
    have hM_bound : B * B ^ 7 * ‖t‖ ^ 5 ≤ M * ‖t‖ ^ 5 := by
      dsimp only [M]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 5)
      calc B * B ^ 7 = B ^ 8 := by ring
        _ ≤ B ^ 9 := pow_le_pow_right₀ hB1 (by omega)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (hremX_pos hwu_B).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hwu_B (pow_nonneg hB_pos.le 7))
        (pow_nonneg (norm_nonneg t) 5)).trans hM_bound)
    · refine (IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_).trans hM_bound
      have hterm_eq : scX n - spX n =
          (-t ^ 5 * (tateZetaKernel (q ^ (n + 1) * u)) ^ 5 *
              (tateZetaKernel (q ^ (n + 1) * u) + 1) *
              (5 * t * (tateZetaKernel (q ^ (n + 1) * u)) ^ 2 +
                4 * t * tateZetaKernel (q ^ (n + 1) * u) -
                6 * tateZetaKernel (q ^ (n + 1) * u) - 5) /
            (1 - tateZetaKernel (q ^ (n + 1) * u) * t) ^ 2) +
          (-t ^ 5 * tateZetaKernel (q ^ (n + 1) * u⁻¹) *
              (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) ^ 5 *
              (5 * t * (tateZetaKernel (q ^ (n + 1) * u⁻¹)) ^ 2 +
                6 * t * tateZetaKernel (q ^ (n + 1) * u⁻¹) + t +
                6 * tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) /
            (1 + (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * t) ^ 2) := by
        dsimp only [scX, spX]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_one]
        have hp_arg : q ^ (n + 1) * (u * (1 + t)) = (q ^ (n + 1) * u) * (1 + t) := by ring
        have hn_arg : q ^ (n + 1) * (u * (1 + t))⁻¹ = (q ^ (n + 1) * u⁻¹) * (1 + t)⁻¹ := by
          rw [mul_inv]; ring
        rw [hp_arg, hn_arg,
          tateXKernel_mul_one_add_eq (hpos_ne (n + 1)) (hw_denom (hwn_B n)).2.1,
          tateXKernel_div_one_add_eq (hneg_ne (n + 1)) h1pt_ne0 (hw_denom (hwn'_B n)).2.2.2,
          tateXKernel_eq_zeta_mul_add_one (hpos_ne (n + 1)),
          tateXKernel_eq_zeta_mul_add_one (hneg_ne (n + 1))]
        have hp_tay := tateXLiePos_taylor4 (t := t) (hw_denom (hwn_B n)).2.1
        have hn_tay := tateXLieNeg_taylor4 (t := t) (hw_denom (hwn'_B n)).2.2.2
        linear_combination hp_tay + hn_tay
      rw [hterm_eq]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (hremX_pos (hwn_B n)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hwn_B n) (pow_nonneg hB_pos.le 7))
          (pow_nonneg (norm_nonneg t) 5))
      · exact (hremX_neg (hwn'_B n)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hwn'_B n) (pow_nonneg hB_pos.le 7))
          (pow_nonneg (norm_nonneg t) 5))

/-- **Laurent–Eisenstein Expansion of `tateZeta (1 + t) q` and `tateShortX (1 + t) q` around `t = 0`**:
For `‖q‖ < 1` and every `t : K` with `0 < ‖t‖ ≤ 1 / 2`:
- `‖t * tateZeta (1 + t) q - (-1 - t / 2 + 2 s₁ t² - s₁ t³ + ((s₃ + 2 s₁)/3) t⁴ - ((s₃ + s₁)/2) t⁵ + (s₅/60 + 7 s₃/12 + 2 s₁/5) t⁶)‖ ≤ ‖t‖ ^ 7`,
- `‖t ^ 2 * tateShortX (1 + t) q - (1 + t + t² / 12 + s₃ t⁴ - s₃ t⁵ + (s₅/12 + 11 s₃/12) t⁶)‖ ≤ ‖t‖ ^ 7`. -/
theorem tateZeta_and_tateShortX_one_add_approx {q : K} (hq1 : ‖q‖ < 1) :
    ∀ {t : K}, t ≠ 0 → ‖t‖ ≤ 1 / 2 →
      ‖t * tateZeta (1 + t) q -
          (-1 - t / 2 + 2 * tateS 1 q * t ^ 2 - tateS 1 q * t ^ 3 +
            ((tateS 3 q + 2 * tateS 1 q) / 3) * t ^ 4 -
            ((tateS 3 q + tateS 1 q) / 2) * t ^ 5 +
            (tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5) * t ^ 6)‖ ≤ ‖t‖ ^ 7 ∧
      ‖t ^ 2 * tateShortX (1 + t) q -
          (1 + t + t ^ 2 / 12 + tateS 3 q * t ^ 4 - tateS 3 q * t ^ 5 +
            (tateS 5 q / 12 + 11 * tateS 3 q / 12) * t ^ 6)‖ ≤ ‖t‖ ^ 7 := by
  intro t ht0 ht_half
  have ht_lt1 : ‖t‖ < 1 := ht_half.trans_lt (by norm_num)
  have h1pt_norm : ‖(1 : K) + t‖ = 1 := ultrametric_norm_one_add_eq_one_of_lt ht_lt1
  have h1pt_ne0 : (1 : K) + t ≠ 0 := fun h0 ↦
    zero_ne_one (by rwa [h0, norm_zero] at h1pt_norm)
  have hqn_lt : ∀ n : ℕ, ‖q ^ (n + 1)‖ < 1 := fun n ↦ by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  have hqn_ne : ∀ n : ℕ, (1 : K) - q ^ (n + 1) ≠ 0 := fun n h0 ↦ by
    have hn := norm_one_sub_eq_one_of_lt_one (hqn_lt n)
    rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hwn_lt : ∀ n : ℕ, ‖tateZetaKernel (q ^ (n + 1))‖ < 1 := fun n ↦ by
    rw [norm_tateZetaKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one (hqn_lt n))]
    exact hqn_lt n
  have hwn1_eq : ∀ n : ℕ, ‖tateZetaKernel (q ^ (n + 1)) + 1‖ = 1 := fun n ↦ by
    rw [add_comm]; exact ultrametric_norm_one_add_eq_one_of_lt (hwn_lt n)
  have hden1 : ∀ n : ℕ, ‖(1 : K) - tateZetaKernel (q ^ (n + 1)) * t‖ = 1 ∧
      (1 : K) - tateZetaKernel (q ^ (n + 1)) * t ≠ 0 := fun n ↦ by
    have hlt : ‖tateZetaKernel (q ^ (n + 1)) * t‖ < 1 := by
      rw [norm_mul]
      calc ‖tateZetaKernel (q ^ (n + 1))‖ * ‖t‖
          ≤ ‖tateZetaKernel (q ^ (n + 1))‖ * 1 :=
            mul_le_mul_of_nonneg_left ht_lt1.le (norm_nonneg _)
        _ = ‖tateZetaKernel (q ^ (n + 1))‖ := mul_one _
        _ < 1 := hwn_lt n
    have hn := norm_one_sub_eq_one_of_lt_one hlt
    exact ⟨hn, fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hn)⟩
  have hden2 : ∀ n : ℕ, ‖(1 : K) + (tateZetaKernel (q ^ (n + 1)) + 1) * t‖ = 1 ∧
      (1 : K) + (tateZetaKernel (q ^ (n + 1)) + 1) * t ≠ 0 := fun n ↦ by
    have hlt : ‖(tateZetaKernel (q ^ (n + 1)) + 1) * t‖ < 1 := by
      rw [norm_mul, hwn1_eq n, one_mul]; exact ht_lt1
    have hn := ultrametric_norm_one_add_eq_one_of_lt hlt
    exact ⟨hn, fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hn)⟩
  -- Express Eulerian combinations at `v = q ^ (n + 1)` in terms of `w_n = tateZetaKernel (q ^ (n + 1))`:
  have heul_sum :
      (∑' n : ℕ, eulerianRat1 (q ^ (n + 1))) = tateS 1 q ∧
      (∑' n : ℕ, eulerianRat3 (q ^ (n + 1))) = tateS 3 q ∧
      (∑' n : ℕ, eulerianRat5 (q ^ (n + 1))) = tateS 5 q :=
    ⟨tsum_eulerianRat1_eq_tateS1 hq1, tsum_eulerianRat3_eq_tateS3 hq1,
      tsum_eulerianRat5_eq_tateS5 hq1⟩
  have hnat_pow_le1 : ∀ (c : ℕ) {v : K}, ‖v‖ < 1 → ∀ k : ℕ, ‖(c : K) * v ^ k‖ ≤ 1 := by
    intro c v hv k
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg v) hv.le) |>.trans
      (IsUltrametricDist.norm_natCast_le_one K c)
  have hsE1 : Summable (fun n : ℕ ↦ eulerianRat1 (q ^ (n + 1))) := by
    have hs := summable_tateXKernel_shift hq1 1
    simpa only [mul_one, eulerianRat1, tateXKernel] using hs
  have hsE3 : Summable (fun n : ℕ ↦ eulerianRat3 (q ^ (n + 1))) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
    refine squeeze_zero_norm (fun n ↦ ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp (tendsto_add_atTop_nat 1))
    dsimp only [Function.comp_def, eulerianRat3]
    rw [norm_div, norm_pow, norm_one_sub_eq_one_of_lt_one (hqn_lt n), one_pow, div_one,
      norm_mul, norm_pow]
    refine mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) _) ?_
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by simp))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hqn_lt n).le
    · simpa only [Nat.cast_ofNat, pow_one] using hnat_pow_le1 4 (hqn_lt n) 1
  have hsE5 : Summable (fun n : ℕ ↦ eulerianRat5 (q ^ (n + 1))) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
    refine squeeze_zero_norm (fun n ↦ ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp (tendsto_add_atTop_nat 1))
    dsimp only [Function.comp_def, eulerianRat5]
    rw [norm_div, norm_pow, norm_one_sub_eq_one_of_lt_one (hqn_lt n), one_pow, div_one,
      norm_mul, norm_pow]
    refine mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) _) ?_
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by simp))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ (by simpa only [Nat.cast_ofNat, pow_one] using hnat_pow_le1 26 (hqn_lt n) 1))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ (by simpa only [Nat.cast_ofNat] using hnat_pow_le1 66 (hqn_lt n) 2))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ (by simpa only [Nat.cast_ofNat] using hnat_pow_le1 26 (hqn_lt n) 3))
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hqn_lt n).le
  have hZ_eul : ∀ {v : K}, (1 : K) - v ≠ 0 →
      let w := tateZetaKernel v
      (tateLiePos 1 w + tateLieNeg 1 w = 2 * eulerianRat1 v) ∧
      (tateLiePos 2 w + tateLieNeg 2 w = -eulerianRat1 v) ∧
      (tateLiePos 3 w + tateLieNeg 3 w = (eulerianRat3 v + 2 * eulerianRat1 v) / 3) ∧
      (tateLiePos 4 w + tateLieNeg 4 w = -(eulerianRat3 v + eulerianRat1 v) / 2) ∧
      (tateLiePos 5 w + tateLieNeg 5 w =
        eulerianRat5 v / 60 + 7 * eulerianRat3 v / 12 + 2 * eulerianRat1 v / 5) ∧
      (2 * w * (w + 1) = 2 * eulerianRat1 v) ∧
      (tateXLiePos 1 w + tateXLieNeg 1 w = 0) ∧
      (tateXLiePos 2 w + tateXLieNeg 2 w = eulerianRat3 v) ∧
      (tateXLiePos 3 w + tateXLieNeg 3 w = -eulerianRat3 v) ∧
      (tateXLiePos 4 w + tateXLieNeg 4 w = eulerianRat5 v / 12 + 11 * eulerianRat3 v / 12) := by
    intro v hv1
    dsimp only
    have hv_den2 : ((1 : K) - v) ^ 2 ≠ 0 := pow_ne_zero 2 hv1
    have hv_den4 : ((1 : K) - v) ^ 4 ≠ 0 := pow_ne_zero 4 hv1
    have hv_den6 : ((1 : K) - v) ^ 6 ≠ 0 := pow_ne_zero 6 hv1
    unfold tateXLiePos tateXLieNeg tateLiePos tateLieNeg tateZetaKernel
      eulerianRat1 eulerianRat3 eulerianRat5
    push_cast
    norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply mul_right_cancel₀ hv_den2; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den4; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den4; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den6; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den6; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den2; field_simp [hv1]; ring
    · ring
    · apply mul_right_cancel₀ hv_den4; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den6; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den6; field_simp [hv1]; ring
  constructor
  · -- Part 1: `t * tateZeta (1 + t) q`
    have hlead : t * (1 / 2 + tateZetaKernel (1 + t)) = -1 - t / 2 := by
      have hden : (1 : K) - (1 + t) = -t := by ring
      unfold tateZetaKernel
      rw [hden]
      field_simp [ht0]
      ring
    let fZ : ℕ → K := fun n ↦
      tateZetaKernel (q ^ (n + 1) * (1 + t)) - tateZetaKernel (q ^ (n + 1) * (1 + t)⁻¹)
    let pZ : ℕ → K := fun n ↦
      2 * eulerianRat1 (q ^ (n + 1)) * t - eulerianRat1 (q ^ (n + 1)) * t ^ 2 +
        ((eulerianRat3 (q ^ (n + 1)) + 2 * eulerianRat1 (q ^ (n + 1))) / 3) * t ^ 3 -
        ((eulerianRat3 (q ^ (n + 1)) + eulerianRat1 (q ^ (n + 1))) / 2) * t ^ 4 +
        (eulerianRat5 (q ^ (n + 1)) / 60 + 7 * eulerianRat3 (q ^ (n + 1)) / 12 +
          2 * eulerianRat1 (q ^ (n + 1)) / 5) * t ^ 5
    have hfZ_sum : Summable fZ :=
      (summable_tateZetaKernel_shift hq1 (1 + t)).sub
        (summable_tateZetaKernel_shift hq1 (1 + t)⁻¹)
    have hpZ_sum : Summable pZ := by
      refine ((((((hsE1.mul_left 2).mul_right t).sub (hsE1.mul_right (t ^ 2))).add
        (((hsE3.add (hsE1.mul_left 2)).div_const 3).mul_right (t ^ 3))).sub
        (((hsE3.add hsE1).div_const 2).mul_right (t ^ 4))).add
        ((((hsE5.div_const 60).add ((hsE3.mul_left 7).div_const 12)).add
          ((hsE1.mul_left 2).div_const 5)).mul_right (t ^ 5)))
    have hpZ_tsum : t * (∑' n : ℕ, pZ n) =
        2 * tateS 1 q * t ^ 2 - tateS 1 q * t ^ 3 +
          ((tateS 3 q + 2 * tateS 1 q) / 3) * t ^ 4 -
          ((tateS 3 q + tateS 1 q) / 2) * t ^ 5 +
          (tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5) * t ^ 6 := by
      dsimp only [pZ]
      have h1 := ((hsE1.mul_left 2).mul_right t)
      have h2 := (hsE1.mul_right (t ^ 2))
      have h3 := (((hsE3.add (hsE1.mul_left 2)).div_const 3).mul_right (t ^ 3))
      have h4 := (((hsE3.add hsE1).div_const 2).mul_right (t ^ 4))
      have h5 := ((((hsE5.div_const 60).add ((hsE3.mul_left 7).div_const 12)).add
        ((hsE1.mul_left 2).div_const 5)).mul_right (t ^ 5))
      rw [((((h1.sub h2).add h3).sub h4).tsum_add h5),
        (((h1.sub h2).add h3).tsum_sub h4),
        ((h1.sub h2).tsum_add h3),
        (h1.tsum_sub h2)]
      simp only [tsum_mul_right, tsum_mul_left, tsum_div_const,
        hsE3.tsum_add (hsE1.mul_left 2), hsE3.tsum_add hsE1,
        ((hsE5.div_const 60).add ((hsE3.mul_left 7).div_const 12)).tsum_add
          ((hsE1.mul_left 2).div_const 5),
        (hsE5.div_const 60).tsum_add ((hsE3.mul_left 7).div_const 12),
        tsum_mul_left, tsum_div_const, heul_sum.1, heul_sum.2.1, heul_sum.2.2]
      ring
    have hid_Z : t * tateZeta (1 + t) q -
        (-1 - t / 2 + 2 * tateS 1 q * t ^ 2 - tateS 1 q * t ^ 3 +
          ((tateS 3 q + 2 * tateS 1 q) / 3) * t ^ 4 -
          ((tateS 3 q + tateS 1 q) / 2) * t ^ 5 +
          (tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5) * t ^ 6) =
        t * ∑' n : ℕ, (fZ n - pZ n) := by
      unfold tateZeta
      change t * (1 / 2 + tateZetaKernel (1 + t) + ∑' n : ℕ, fZ n) - _ = _
      have hsub := hfZ_sum.tsum_sub hpZ_sum
      rw [hsub]
      linear_combination hlead + hpZ_tsum
    rw [hid_Z, norm_mul, show (7 : ℕ) = 1 + 6 by rfl, pow_add, pow_one]
    refine mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_)
      (norm_nonneg t)
    obtain ⟨he1, he2, he3, he4, he5, _, _, _, _, _⟩ := hZ_eul (hqn_ne n)
    have hpt : fZ n - pZ n =
        (t ^ 6 * (tateZetaKernel (q ^ (n + 1))) ^ 6 * (tateZetaKernel (q ^ (n + 1)) + 1) /
          (1 - tateZetaKernel (q ^ (n + 1)) * t)) +
        (-t ^ 6 * tateZetaKernel (q ^ (n + 1)) * (tateZetaKernel (q ^ (n + 1)) + 1) ^ 6 /
          (1 + (tateZetaKernel (q ^ (n + 1)) + 1) * t)) := by
      dsimp only [fZ, pZ]
      rw [tateZetaKernel_mul_one_add_eq (hqn_ne n) (hden1 n).2]
      have hneg_id := neg_tateZetaKernel_div_one_add_eq (z := q ^ (n + 1)) (t := t)
        (hqn_ne n) h1pt_ne0 (hden2 n).2
      have hp_tay := tateLiePos_taylor5 (t := t) (hden1 n).2
      have hn_tay := tateLieNeg_taylor5 (t := t) (hden2 n).2
      linear_combination hneg_id + hp_tay + hn_tay +
        he1 * t + he2 * t ^ 2 + he3 * t ^ 3 + he4 * t ^ 4 + he5 * t ^ 5
    rw [hpt]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · simp only [norm_div, (hden1 n).1, div_one, norm_mul, norm_pow, hwn1_eq n, mul_one]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg t) 6)
        (pow_le_one₀ (norm_nonneg _) (hwn_lt n).le)
    · simp only [norm_div, (hden2 n).1, div_one, norm_mul, norm_neg, norm_pow, hwn1_eq n,
        one_pow, mul_one]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg t) 6) (hwn_lt n).le
  · -- Part 2: `t ^ 2 * tateShortX (1 + t) q`
    have hlead : t ^ 2 * tateXKernel (1 + t) = 1 + t := by
      have hden : (1 : K) - (1 + t) = -t := by ring
      unfold tateXKernel
      rw [hden]
      field_simp [ht0]
    let fX : ℕ → K := fun n ↦
      tateXKernel (q ^ (n + 1) * (1 + t)) + tateXKernel (q ^ (n + 1) * (1 + t)⁻¹)
    let pX : ℕ → K := fun n ↦
      2 * eulerianRat1 (q ^ (n + 1)) + eulerianRat3 (q ^ (n + 1)) * t ^ 2 -
        eulerianRat3 (q ^ (n + 1)) * t ^ 3 +
        (eulerianRat5 (q ^ (n + 1)) / 12 + 11 * eulerianRat3 (q ^ (n + 1)) / 12) * t ^ 4
    have hfX_sum : Summable fX :=
      (summable_tateXKernel_shift hq1 (1 + t)).add
        (summable_tateXKernel_shift hq1 (1 + t)⁻¹)
    have hpX_sum : Summable pX :=
      ((((hsE1.mul_left 2).add (hsE3.mul_right (t ^ 2))).sub (hsE3.mul_right (t ^ 3))).add
        (((hsE5.div_const 12).add ((hsE3.mul_left 11).div_const 12)).mul_right (t ^ 4)))
    have hpX_tsum : ∑' n : ℕ, pX n =
        2 * tateS 1 q + tateS 3 q * t ^ 2 - tateS 3 q * t ^ 3 +
          (tateS 5 q / 12 + 11 * tateS 3 q / 12) * t ^ 4 := by
      dsimp only [pX]
      have h1 := hsE1.mul_left 2
      have h2 := hsE3.mul_right (t ^ 2)
      have h3 := hsE3.mul_right (t ^ 3)
      have h4 := (((hsE5.div_const 12).add ((hsE3.mul_left 11).div_const 12)).mul_right (t ^ 4))
      rw [(((h1.add h2).sub h3).tsum_add h4),
        ((h1.add h2).tsum_sub h3),
        (h1.tsum_add h2)]
      simp only [tsum_mul_right, tsum_mul_left, tsum_div_const,
        (hsE5.div_const 12).tsum_add ((hsE3.mul_left 11).div_const 12),
        heul_sum.1, heul_sum.2.1, heul_sum.2.2]
    have hid_X : t ^ 2 * tateShortX (1 + t) q -
        (1 + t + t ^ 2 / 12 + tateS 3 q * t ^ 4 - tateS 3 q * t ^ 5 +
          (tateS 5 q / 12 + 11 * tateS 3 q / 12) * t ^ 6) =
        t ^ 2 * ∑' n : ℕ, (fX n - pX n) := by
      unfold tateShortX
      rw [tateX_eq_series (1 + t) q]
      change t ^ 2 * (tateXKernel (1 + t) + (∑' n : ℕ, fX n) - 2 * tateS 1 q + 1 / 12) - _ = _
      have hsub := hfX_sum.tsum_sub hpX_sum
      rw [hsub, hpX_tsum]
      linear_combination hlead
    rw [hid_X, norm_mul, norm_pow, show (7 : ℕ) = 2 + 5 by rfl, pow_add]
    refine mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_)
      (pow_nonneg (norm_nonneg t) 2)
    obtain ⟨_, _, _, _, _, he0, he1, he2, he3, he4⟩ := hZ_eul (hqn_ne n)
    have hpt : fX n - pX n =
        (-t ^ 5 * (tateZetaKernel (q ^ (n + 1))) ^ 5 * (tateZetaKernel (q ^ (n + 1)) + 1) *
            (5 * t * (tateZetaKernel (q ^ (n + 1))) ^ 2 +
              4 * t * tateZetaKernel (q ^ (n + 1)) -
              6 * tateZetaKernel (q ^ (n + 1)) - 5) /
          (1 - tateZetaKernel (q ^ (n + 1)) * t) ^ 2) +
        (-t ^ 5 * tateZetaKernel (q ^ (n + 1)) * (tateZetaKernel (q ^ (n + 1)) + 1) ^ 5 *
            (5 * t * (tateZetaKernel (q ^ (n + 1))) ^ 2 +
              6 * t * tateZetaKernel (q ^ (n + 1)) + t +
              6 * tateZetaKernel (q ^ (n + 1)) + 1) /
          (1 + (tateZetaKernel (q ^ (n + 1)) + 1) * t) ^ 2) := by
      dsimp only [fX, pX]
      rw [tateXKernel_mul_one_add_eq (hqn_ne n) (hden1 n).2,
        tateXKernel_div_one_add_eq (hqn_ne n) h1pt_ne0 (hden2 n).2]
      have hp_tay := tateXLiePos_taylor4 (t := t) (hden1 n).2
      have hn_tay := tateXLieNeg_taylor4 (t := t) (hden2 n).2
      linear_combination hp_tay + hn_tay + he0 + he1 * t + he2 * t ^ 2 + he3 * t ^ 3 + he4 * t ^ 4
    rw [hpt]
    have hwn_le1 : ‖tateZetaKernel (q ^ (n + 1))‖ ≤ 1 := (hwn_lt n).le
    have hterm_le1 : ∀ (c : ℕ) (k : ℕ),
        ‖(c : K) * t * (tateZetaKernel (q ^ (n + 1))) ^ k‖ ≤ 1 := fun c k ↦ by
      rw [norm_mul, norm_mul, norm_pow]
      calc ‖(c : K)‖ * ‖t‖ * ‖tateZetaKernel (q ^ (n + 1))‖ ^ k
          ≤ 1 * 1 * 1 := mul_le_mul
            (mul_le_mul (IsUltrametricDist.norm_natCast_le_one K c) ht_lt1.le
              (norm_nonneg t) zero_le_one)
            (pow_le_one₀ (norm_nonneg _) hwn_le1) (pow_nonneg (norm_nonneg _) k) (by norm_num)
        _ = 1 := by ring
    have h6w_le1 : ‖(6 : K) * tateZetaKernel (q ^ (n + 1))‖ ≤ 1 := by
      rw [norm_mul]
      calc ‖(6 : K)‖ * ‖tateZetaKernel (q ^ (n + 1))‖ ≤ 1 * 1 :=
            mul_le_mul (IsUltrametricDist.norm_natCast_le_one K 6) hwn_le1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hpoly1 : ‖(5 : K) * t * (tateZetaKernel (q ^ (n + 1))) ^ 2 +
        4 * t * tateZetaKernel (q ^ (n + 1)) - 6 * tateZetaKernel (q ^ (n + 1)) - 5‖ ≤ 1 := by
      simp only [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ?_ (by rw [norm_neg]; exact IsUltrametricDist.norm_natCast_le_one K 5))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ?_ (by rw [norm_neg]; exact h6w_le1))
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hterm_le1 5 2) (by simpa only [pow_one, Nat.cast_ofNat] using hterm_le1 4 1))
    have hpoly2 : ‖(5 : K) * t * (tateZetaKernel (q ^ (n + 1))) ^ 2 +
        6 * t * tateZetaKernel (q ^ (n + 1)) + t +
        6 * tateZetaKernel (q ^ (n + 1)) + 1‖ ≤ 1 := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by simp))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h6w_le1)
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ht_lt1.le)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hterm_le1 5 2) (by simpa only [pow_one, Nat.cast_ofNat] using hterm_le1 6 1))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · simp only [norm_div, (hden1 n).1, one_pow, div_one, norm_mul, norm_neg, norm_pow,
        hwn1_eq n, mul_one]
      calc ‖t‖ ^ 5 * ‖tateZetaKernel (q ^ (n + 1))‖ ^ 5 * _
          ≤ ‖t‖ ^ 5 * 1 * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hwn_le1)
              (pow_nonneg (norm_nonneg t) 5))
            hpoly1 (norm_nonneg _) (mul_nonneg (pow_nonneg (norm_nonneg t) 5) zero_le_one)
        _ = ‖t‖ ^ 5 := by ring
    · simp only [norm_div, (hden2 n).1, one_pow, div_one, norm_mul, norm_neg, norm_pow,
        hwn1_eq n, one_pow, mul_one]
      calc ‖t‖ ^ 5 * ‖tateZetaKernel (q ^ (n + 1))‖ * _
          ≤ ‖t‖ ^ 5 * 1 * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_left hwn_le1 (pow_nonneg (norm_nonneg t) 5))
            hpoly2 (norm_nonneg _) (mul_nonneg (pow_nonneg (norm_nonneg t) 5) zero_le_one)
        _ = ‖t‖ ^ 5 := by ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateShortA_eq {q : K} :
    tateShortA q = -5 * tateS 3 q - 1 / 48 := by
  unfold tateShortA
  rw [tateA4_eq_neg_five_mul_tateS]

theorem tateShortB_eq {q : K} (hq1 : ‖q‖ < 1) :
    tateShortB q = -7 * tateS 5 q / 12 + 1 / 864 := by
  have h12 := twelve_mul_tateA6_eq hq1
  have h4 := tateA4_eq_neg_five_mul_tateS q
  unfold tateShortB
  linear_combination (1 / 12 : K) * h12 - (1 / 12 : K) * h4

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
/-- Degree-2 `A_t ^ 2 - B_t = 0` coefficient extraction along `t = q ^ k`. -/
theorem ultrametric_sq_sub_deg2_coeff_zero {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (a₀ a₁ a₂ b₀ b₁ b₂ : K) (A B : K → K) (M : ℝ) (hM : 0 ≤ M)
    (heq : ∀ᶠ k : ℕ in atTop, (A (q ^ k)) ^ 2 - B (q ^ k) = 0)
    (hA : ∀ᶠ k : ℕ in atTop,
      ‖A (q ^ k) - (a₀ + a₁ * (q ^ k) + a₂ * (q ^ k) ^ 2)‖ ≤ M * ‖q ^ k‖ ^ 3)
    (hB : ∀ᶠ k : ℕ in atTop,
      ‖B (q ^ k) - (b₀ + b₁ * (q ^ k) + b₂ * (q ^ k) ^ 2)‖ ≤ M * ‖q ^ k‖ ^ 3) :
    a₀ ^ 2 - b₀ = 0 ∧
      2 * a₀ * a₁ - b₁ = 0 ∧
      (a₁ ^ 2 + 2 * a₀ * a₂) - b₂ = 0 := by
  have hnorm2_le : ‖(2 : K)‖ ≤ 2 := by
    simpa only [one_add_one_eq_two, norm_one] using norm_add_le (1 : K) 1
  let P_A : K → K := fun t ↦ a₀ + a₁ * t + a₂ * t ^ 2
  let P_B : K → K := fun t ↦ b₀ + b₁ * t + b₂ * t ^ 2
  let c : ℕ → K := fun j ↦
    if j = 0 then a₀ ^ 2 - b₀
    else if j = 1 then 2 * a₀ * a₁ - b₁
    else if j = 2 then (a₁ ^ 2 + 2 * a₀ * a₂) - b₂
    else 0
  let CA : ℝ := ‖a₀‖ + ‖a₁‖ + ‖a₂‖
  let CT : ℝ := ‖2 * a₁ * a₂‖ + ‖a₂ ^ 2‖
  let M_tot : ℝ := M * (2 * CA + M) + M + CT
  have hpow_lt1 : ∀ᶠ k : ℕ in atTop, ‖q ^ k‖ ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop 0] with k _
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1.le
  have hbound : ∀ᶠ k : ℕ in atTop,
      ‖∑ j ∈ Finset.range 3, c j * (q ^ k) ^ j‖ ≤ M_tot * ‖q ^ k‖ ^ 3 := by
    filter_upwards [heq, hA, hB, hpow_lt1] with k hk hAk hBk htk
    set t := q ^ k
    have hPA_le : ‖P_A t‖ ≤ CA := by
      dsimp only [P_A, CA]
      have h_a := norm_add_le (a₀ + a₁ * t) (a₂ * t ^ 2)
      have h_b := norm_add_le a₀ (a₁ * t)
      have hm1 : ‖a₁ * t‖ ≤ ‖a₁‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg a₁) htk
      have hm2 : ‖a₂ * t ^ 2‖ ≤ ‖a₂‖ := by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg a₂) (pow_le_one₀ (norm_nonneg t) htk)
      linarith
    have hAt_add : ‖A t + P_A t‖ ≤ 2 * CA + M := by
      have hsplit : A t + P_A t = (A t - P_A t) + 2 * P_A t := by ring
      rw [hsplit]
      have hadd := norm_add_le (A t - P_A t) (2 * P_A t)
      have h2P : ‖(2 : K) * P_A t‖ ≤ 2 * CA := by
        rw [norm_mul]
        exact mul_le_mul hnorm2_le hPA_le (norm_nonneg _) (by norm_num)
      have hMt : M * ‖t‖ ^ 3 ≤ M :=
        mul_le_of_le_one_right hM (pow_le_one₀ (norm_nonneg t) htk)
      linarith
    have hsq_diff : ‖(A t) ^ 2 - (P_A t) ^ 2‖ ≤ M * (2 * CA + M) * ‖t‖ ^ 3 := by
      have hfac : (A t) ^ 2 - (P_A t) ^ 2 = (A t - P_A t) * (A t + P_A t) := by ring
      rw [hfac, norm_mul]
      calc ‖A t - P_A t‖ * ‖A t + P_A t‖
          ≤ (M * ‖t‖ ^ 3) * (2 * CA + M) :=
            mul_le_mul hAk hAt_add (norm_nonneg _) (mul_nonneg hM (pow_nonneg (norm_nonneg t) 3))
        _ = M * (2 * CA + M) * ‖t‖ ^ 3 := by ring
    have hsum_id : (∑ j ∈ Finset.range 3, c j * t ^ j) =
        ((P_A t) ^ 2 - (A t) ^ 2) + (B t - P_B t) - t ^ 3 * (2 * a₁ * a₂ + a₂ ^ 2 * t) +
          ((A t) ^ 2 - B t) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp only [c, P_A, P_B]
      norm_num
      ring
    rw [hsum_id, hk, add_zero]
    have htail_le : ‖t ^ 3 * (2 * a₁ * a₂ + a₂ ^ 2 * t)‖ ≤ CT * ‖t‖ ^ 3 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 3)
      have h_a := norm_add_le (2 * a₁ * a₂) (a₂ ^ 2 * t)
      have hm : ‖a₂ ^ 2 * t‖ ≤ ‖a₂ ^ 2‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) htk
      dsimp only [CT]
      linarith
    have hsub := norm_sub_le
      (((P_A t) ^ 2 - (A t) ^ 2) + (B t - P_B t)) (t ^ 3 * (2 * a₁ * a₂ + a₂ ^ 2 * t))
    have hadd := norm_add_le ((P_A t) ^ 2 - (A t) ^ 2) (B t - P_B t)
    rw [norm_sub_rev (P_A t ^ 2) (A t ^ 2)] at hadd
    dsimp only [M_tot]
    linarith
  have hc0 := ultrametric_poly_coeff_zero hq0 hq1 2 c
    (fun t ↦ -(∑ j ∈ Finset.range 3, c j * t ^ j)) M_tot
    (Filter.Eventually.of_forall fun _ ↦ add_neg_cancel _)
    (by filter_upwards [hbound] with k hk; rwa [norm_neg])
  exact ⟨by simpa [c] using hc0 0 (by omega),
    by simpa [c] using hc0 1 (by omega),
    by simpa [c] using hc0 2 (by omega)⟩

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
/-- Degree-6 `A_t ^ 2 - B_t = 0` coefficient extraction along `t = q ^ k`. -/
theorem ultrametric_sq_sub_deg6_coeff_zero {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₀ b₁ b₂ b₃ b₄ b₅ b₆ : K) (A B : K → K) (M : ℝ) (hM : 0 ≤ M)
    (heq : ∀ᶠ k : ℕ in atTop, (A (q ^ k)) ^ 2 - B (q ^ k) = 0)
    (hA : ∀ᶠ k : ℕ in atTop,
      ‖A (q ^ k) - (a₀ + a₁ * (q ^ k) + a₂ * (q ^ k) ^ 2 + a₃ * (q ^ k) ^ 3 +
        a₄ * (q ^ k) ^ 4 + a₅ * (q ^ k) ^ 5 + a₆ * (q ^ k) ^ 6)‖ ≤ M * ‖q ^ k‖ ^ 7)
    (hB : ∀ᶠ k : ℕ in atTop,
      ‖B (q ^ k) - (b₀ + b₁ * (q ^ k) + b₂ * (q ^ k) ^ 2 + b₃ * (q ^ k) ^ 3 +
        b₄ * (q ^ k) ^ 4 + b₅ * (q ^ k) ^ 5 + b₆ * (q ^ k) ^ 6)‖ ≤ M * ‖q ^ k‖ ^ 7) :
    (a₂ ^ 2 + 2 * a₁ * a₃ + 2 * a₀ * a₄) - b₄ = 0 ∧
      (2 * a₂ * a₃ + 2 * a₁ * a₄ + 2 * a₀ * a₅) - b₅ = 0 ∧
      (a₃ ^ 2 + 2 * a₂ * a₄ + 2 * a₁ * a₅ + 2 * a₀ * a₆) - b₆ = 0 := by
  have hnorm2_le : ‖(2 : K)‖ ≤ 2 := by
    simpa only [one_add_one_eq_two, norm_one] using norm_add_le (1 : K) 1
  let P_A : K → K := fun t ↦
    a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5 + a₆ * t ^ 6
  let P_B : K → K := fun t ↦
    b₀ + b₁ * t + b₂ * t ^ 2 + b₃ * t ^ 3 + b₄ * t ^ 4 + b₅ * t ^ 5 + b₆ * t ^ 6
  let c : ℕ → K := fun j ↦
    if j = 0 then a₀ ^ 2 - b₀
    else if j = 1 then 2 * a₀ * a₁ - b₁
    else if j = 2 then (a₁ ^ 2 + 2 * a₀ * a₂) - b₂
    else if j = 3 then (2 * a₁ * a₂ + 2 * a₀ * a₃) - b₃
    else if j = 4 then (a₂ ^ 2 + 2 * a₁ * a₃ + 2 * a₀ * a₄) - b₄
    else if j = 5 then (2 * a₂ * a₃ + 2 * a₁ * a₄ + 2 * a₀ * a₅) - b₅
    else if j = 6 then (a₃ ^ 2 + 2 * a₂ * a₄ + 2 * a₁ * a₅ + 2 * a₀ * a₆) - b₆
    else 0
  let t7 : K := 2 * a₃ * a₄ + 2 * a₂ * a₅ + 2 * a₁ * a₆
  let t8 : K := a₄ ^ 2 + 2 * a₃ * a₅ + 2 * a₂ * a₆
  let t9 : K := 2 * a₄ * a₅ + 2 * a₃ * a₆
  let t10 : K := a₅ ^ 2 + 2 * a₄ * a₆
  let t11 : K := 2 * a₅ * a₆
  let t12 : K := a₆ ^ 2
  let CA : ℝ := ‖a₀‖ + ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖
  let CT : ℝ := ‖t7‖ + ‖t8‖ + ‖t9‖ + ‖t10‖ + ‖t11‖ + ‖t12‖
  let M_tot : ℝ := M * (2 * CA + M) + M + CT
  have hpow_lt1 : ∀ᶠ k : ℕ in atTop, ‖q ^ k‖ ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop 0] with k _
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1.le
  have hbound : ∀ᶠ k : ℕ in atTop,
      ‖∑ j ∈ Finset.range 7, c j * (q ^ k) ^ j‖ ≤ M_tot * ‖q ^ k‖ ^ 7 := by
    filter_upwards [heq, hA, hB, hpow_lt1] with k hk hAk hBk htk
    set t := q ^ k
    have htpow : ∀ m : ℕ, ‖t ^ m‖ ≤ 1 := fun m ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) htk
    have hPA_le : ‖P_A t‖ ≤ CA := by
      dsimp only [P_A, CA]
      have h1 : ∀ x y : K, ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le
      have hm : ∀ (w : K) (m : ℕ), ‖w * t ^ m‖ ≤ ‖w‖ := fun w m ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg w) (htpow m)
      have hma1 : ‖a₁ * t‖ ≤ ‖a₁‖ := by simpa only [pow_one] using hm a₁ 1
      linarith [h1 (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5) (a₆ * t ^ 6),
        h1 (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4) (a₅ * t ^ 5),
        h1 (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) (a₄ * t ^ 4),
        h1 (a₀ + a₁ * t + a₂ * t ^ 2) (a₃ * t ^ 3),
        h1 (a₀ + a₁ * t) (a₂ * t ^ 2),
        h1 a₀ (a₁ * t),
        hma1, hm a₂ 2, hm a₃ 3, hm a₄ 4, hm a₅ 5, hm a₆ 6]
    have hAt_add : ‖A t + P_A t‖ ≤ 2 * CA + M := by
      have hsplit : A t + P_A t = (A t - P_A t) + 2 * P_A t := by ring
      rw [hsplit]
      have hadd := norm_add_le (A t - P_A t) (2 * P_A t)
      have h2P : ‖(2 : K) * P_A t‖ ≤ 2 * CA := by
        rw [norm_mul]
        exact mul_le_mul hnorm2_le hPA_le (norm_nonneg _) (by norm_num)
      have hMt : M * ‖t‖ ^ 7 ≤ M :=
        mul_le_of_le_one_right hM (pow_le_one₀ (norm_nonneg t) htk)
      linarith
    have hsq_diff : ‖(A t) ^ 2 - (P_A t) ^ 2‖ ≤ M * (2 * CA + M) * ‖t‖ ^ 7 := by
      have hfac : (A t) ^ 2 - (P_A t) ^ 2 = (A t - P_A t) * (A t + P_A t) := by ring
      rw [hfac, norm_mul]
      calc ‖A t - P_A t‖ * ‖A t + P_A t‖
          ≤ (M * ‖t‖ ^ 7) * (2 * CA + M) :=
            mul_le_mul hAk hAt_add (norm_nonneg _) (mul_nonneg hM (pow_nonneg (norm_nonneg t) 7))
        _ = M * (2 * CA + M) * ‖t‖ ^ 7 := by ring
    have hsum_id : (∑ j ∈ Finset.range 7, c j * t ^ j) =
        ((P_A t) ^ 2 - (A t) ^ 2) + (B t - P_B t) -
          t ^ 7 * (t7 + t8 * t + t9 * t ^ 2 + t10 * t ^ 3 + t11 * t ^ 4 + t12 * t ^ 5) +
          ((A t) ^ 2 - B t) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp only [c, P_A, P_B, t7, t8, t9, t10, t11, t12]
      norm_num
      ring
    rw [hsum_id, hk, add_zero]
    have htail_le :
        ‖t ^ 7 * (t7 + t8 * t + t9 * t ^ 2 + t10 * t ^ 3 + t11 * t ^ 4 + t12 * t ^ 5)‖ ≤
          CT * ‖t‖ ^ 7 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 7)
      dsimp only [CT]
      have h1 : ∀ x y : K, ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le
      have hm : ∀ (w : K) (m : ℕ), ‖w * t ^ m‖ ≤ ‖w‖ := fun w m ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg w) (htpow m)
      have hm1 : ‖t8 * t‖ ≤ ‖t8‖ := by simpa only [pow_one] using hm t8 1
      linarith [h1 (t7 + t8 * t + t9 * t ^ 2 + t10 * t ^ 3 + t11 * t ^ 4) (t12 * t ^ 5),
        h1 (t7 + t8 * t + t9 * t ^ 2 + t10 * t ^ 3) (t11 * t ^ 4),
        h1 (t7 + t8 * t + t9 * t ^ 2) (t10 * t ^ 3),
        h1 (t7 + t8 * t) (t9 * t ^ 2),
        h1 t7 (t8 * t),
        hm1, hm t9 2, hm t10 3, hm t11 4, hm t12 5]
    have hsub := norm_sub_le
      (((P_A t) ^ 2 - (A t) ^ 2) + (B t - P_B t))
      (t ^ 7 * (t7 + t8 * t + t9 * t ^ 2 + t10 * t ^ 3 + t11 * t ^ 4 + t12 * t ^ 5))
    have hadd := norm_add_le ((P_A t) ^ 2 - (A t) ^ 2) (B t - P_B t)
    rw [norm_sub_rev (P_A t ^ 2) (A t ^ 2)] at hadd
    dsimp only [M_tot]
    linarith
  have hc0 := ultrametric_poly_coeff_zero hq0 hq1 6 c
    (fun t ↦ -(∑ j ∈ Finset.range 7, c j * t ^ j)) M_tot
    (Filter.Eventually.of_forall fun _ ↦ add_neg_cancel _)
    (by filter_upwards [hbound] with k hk; rwa [norm_neg])
  exact ⟨by simpa [c] using hc0 4 (by omega),
    by simpa [c] using hc0 5 (by omega),
    by simpa [c] using hc0 6 (by omega)⟩

omit [CompleteSpace K] [CharZero K] in
/-- Openness of `Kˣ \ q^ℤ` under multiplicative `(1 + T)`-perturbations (`‖T‖ ≤ η`). -/
theorem exists_mul_one_add_not_pow {u q : K} (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    ∃ η > (0 : ℝ), ∀ {T : K}, ‖T‖ ≤ η → ∀ m : ℤ, q ^ m * (u * (1 + T)) ≠ 1 := by
  obtain ⟨_, C₁, hC₁, hb₁⟩ := eventually_norm_tateZetaKernel_shift_le (w := u) hq1
  obtain ⟨_, C₂, hC₂, hb₂⟩ := eventually_norm_tateZetaKernel_shift_le (w := u⁻¹) hq1
  let B : ℝ := max (max C₁ C₂) (max 1 ‖tateZetaKernel u‖)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one
    ((le_max_left 1 _).trans (le_max_right _ _))
  refine ⟨1 / (2 * (B + 1)), by positivity, fun {T} hT m hm ↦ ?_⟩
  have hT_lt1 : ‖T‖ < 1 :=
    hT.trans_lt (by rw [div_lt_one (by positivity)]; linarith)
  rcases m with k | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast] at hm
    have hqk_ne : (1 : K) - q ^ k * u ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (by simpa only [zpow_natCast] using hu_not_pow k))
    have hw_le : ‖tateZetaKernel (q ^ k * u)‖ ≤ B := by
      cases k with
      | zero =>
        simpa only [pow_zero, one_mul] using
          (le_max_right 1 ‖tateZetaKernel u‖).trans (le_max_right _ _)
      | succ n =>
        have hbn := (hb₁ (n + 1) (by omega)).1
        have hC₁_nn : 0 ≤ C₁ := zero_le_one.trans hC₁
        have hleC₁ : ‖tateZetaKernel (q ^ (n + 1) * u)‖ ≤ C₁ :=
          hbn.trans (mul_le_of_le_one_right hC₁_nn (pow_le_one₀ (norm_nonneg q) hq1.le))
        exact hleC₁.trans ((le_max_left C₁ C₂).trans (le_max_left _ _))
    have hrel : (1 : K) - tateZetaKernel (q ^ k * u) * T =
        (1 - q ^ k * (u * (1 + T))) / (1 - q ^ k * u) := by
      unfold tateZetaKernel
      rw [div_mul_eq_mul_div, one_sub_div hqk_ne]
      congr 1; ring
    have hlt : ‖tateZetaKernel (q ^ k * u) * T‖ < 1 := by
      rw [norm_mul]
      calc ‖tateZetaKernel (q ^ k * u)‖ * ‖T‖
          ≤ B * (1 / (2 * (B + 1))) := mul_le_mul hw_le hT (norm_nonneg T) hB_pos.le
        _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
    have hne0 : (1 : K) - tateZetaKernel (q ^ k * u) * T ≠ 0 := fun h0 ↦
      zero_ne_one (by have hn := norm_one_sub_eq_one_of_lt_one hlt; rwa [h0, norm_zero] at hn)
    apply hne0; rw [hrel, hm, sub_self, zero_div]
  · rw [zpow_negSucc] at hm
    have hqn_inv_ne : (1 : K) - q ^ (n + 1) * u⁻¹ ≠ 0 := by
      intro h0
      apply hu_not_pow (Int.negSucc n)
      have h1 : q ^ (n + 1) = u := (mul_inv_eq_one₀ hu0).mp (sub_eq_zero.mp h0).symm
      rw [zpow_negSucc, h1, inv_mul_cancel₀ hu0]
    have hw_le : ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ ≤ B := by
      have hbn := (hb₂ (n + 1) (by omega)).1
      have hC₂_nn : 0 ≤ C₂ := zero_le_one.trans hC₂
      have hleC₂ : ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ ≤ C₂ :=
        hbn.trans (mul_le_of_le_one_right hC₂_nn (pow_le_one₀ (norm_nonneg q) hq1.le))
      exact hleC₂.trans ((le_max_right C₁ C₂).trans (le_max_left _ _))
    have h1pT_eq : (1 : K) + T = q ^ (n + 1) * u⁻¹ := by
      have hqn_ne : q ^ (n + 1) ≠ 0 := fun h0 ↦ by
        rw [h0, inv_zero, zero_mul] at hm; exact zero_ne_one hm
      apply mul_left_cancel₀ hu0
      apply mul_left_cancel₀ (inv_ne_zero hqn_ne)
      calc (q ^ (n + 1))⁻¹ * (u * (1 + T))
          = 1 := hm
        _ = ((q ^ (n + 1))⁻¹ * q ^ (n + 1)) * (u * u⁻¹) := by
            rw [inv_mul_cancel₀ hqn_ne, mul_inv_cancel₀ hu0, one_mul]
        _ = (q ^ (n + 1))⁻¹ * (u * (q ^ (n + 1) * u⁻¹)) := by ring
    have hrel : (1 : K) + (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * T =
        ((1 + T) - q ^ (n + 1) * u⁻¹) / (1 - q ^ (n + 1) * u⁻¹) := by
      unfold tateZetaKernel
      rw [add_mul, one_mul, div_mul_eq_mul_div, div_add' _ _ _ hqn_inv_ne,
        add_div' _ _ _ hqn_inv_ne]
      congr 1
      ring
    have hlt : ‖(tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * T‖ < 1 := by
      rw [norm_mul]
      have hw1 : ‖tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1‖ ≤ B + 1 :=
        (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      calc ‖tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1‖ * ‖T‖
          ≤ (B + 1) * (1 / (2 * (B + 1))) := mul_le_mul hw1 hT (norm_nonneg T) (by positivity)
        _ = 1 / 2 := by field_simp [show B + 1 ≠ 0 by positivity]
        _ < 1 := by norm_num
    have hne0 : (1 : K) + (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * T ≠ 0 := fun h0 ↦
      zero_ne_one (by
        have hn1 := ultrametric_norm_one_add_eq_one_of_lt hlt
        rwa [h0, norm_zero] at hn1)
    apply hne0; rw [hrel, h1pT_eq, sub_self, zero_div]

/-- **Simultaneous Extraction of `tateC 3 u q` and the Pointwise Short Weierstrass Cubic Equation
`y_s(u, q)² = x_s(u, q)³ + A_short(q) x_s(u, q) + B_short(q)`**:
Proved purely algebraically along the two discrete deformations `(u, 1 + q^k)` and
`(u (1 + q^k), 1 + q^k)` (`k → ∞`) with zero `s → 0` double limits and zero calculus. -/
theorem tateC_three_and_shortY_sq_eq_cubic {u q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    tateC 3 u q =
        2 * tateS 1 q / 3 - 5 * tateS 3 q / 3 + tateShortX u q ^ 2 +
          tateShortX u q / 3 - tateShortY u q - 5 / 144 ∧
      tateShortY u q ^ 2 =
        tateShortX u q ^ 3 + tateShortA q * tateShortX u q + tateShortB q := by
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  obtain ⟨δ, M, hδ_pos, hδ_half, hM_pos, happrox_u⟩ :=
    tateZeta_and_tateShortX_mul_one_add_approx hq0 hq1 hu0 hu_not_pow
  -- Eventually `‖q ^ k‖ ≤ δ / 3` so both `t = q ^ k` and `T₂ = 2 t + t²` have norm `≤ δ ≤ 1/2`
  -- and `1 + t`, `u * (1 + t)`, `u * (1 + t) ^ 2` avoid `q ^ ℤ`.
  have hpow_tend : Tendsto (fun k : ℕ ↦ ‖q‖ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1
  have hev_small : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ ‖q ^ k‖ < δ / 3 ∧ ‖q ^ k‖ < 1 - ‖q‖ := by
    have h1 : ∀ᶠ k : ℕ in atTop, ‖q‖ ^ k < δ / 3 :=
      hpow_tend.eventually (gt_mem_nhds (by positivity))
    have h2 : ∀ᶠ k : ℕ in atTop, ‖q‖ ^ k < 1 - ‖q‖ :=
      hpow_tend.eventually (gt_mem_nhds (sub_pos.mpr hq1))
    filter_upwards [Filter.eventually_ge_atTop 1, h1, h2] with k hk1 hkδ hkq
    rw [← norm_pow] at hkδ hkq
    exact ⟨hk1, hkδ, hkq⟩
  -- Helper: if `0 < ‖t‖ < 1 - ‖q‖`, then `1 + t ∉ q ^ ℤ`.
  have h1pt_not_pow : ∀ {t : K}, t ≠ 0 → ‖t‖ < 1 - ‖q‖ → ∀ m : ℤ, q ^ m * (1 + t) ≠ 1 := by
    intro t ht0 ht_gap m hm
    have hlt1 : ‖t‖ < 1 := ht_gap.trans (by linarith [norm_nonneg q])
    have hnorm1 : ‖(1 : K) + t‖ = 1 := ultrametric_norm_one_add_eq_one_of_lt hlt1
    have hqm_norm : ‖q ^ m‖ = 1 := by
      have hn := congrArg norm hm
      rwa [norm_mul, hnorm1, mul_one, norm_one] at hn
    have hm0 : m = 0 := by
      rcases m with k | n
      · cases k with
        | zero => rfl
        | succ k' =>
          rw [Int.ofNat_eq_natCast, zpow_natCast, norm_pow,
            pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.succ_ne_zero k')] at hqm_norm
          exact (hq1.ne hqm_norm).elim
      · rw [zpow_negSucc, norm_inv, norm_pow, inv_eq_one,
          pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.succ_ne_zero n)] at hqm_norm
        exact (hq1.ne hqm_norm).elim
    rw [hm0, zpow_zero, one_mul] at hm
    exact ht0 (add_left_cancel (hm.trans (add_zero 1).symm))
  obtain ⟨η, hη_pos, hu_shift⟩ := exists_mul_one_add_not_pow hq1 hu0 hu_not_pow
  have hev_η : ∀ᶠ k : ℕ in atTop, ‖q ^ k‖ < η / 3 := by
    have h1 : ∀ᶠ k : ℕ in atTop, ‖q‖ ^ k < η / 3 :=
      hpow_tend.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h1] with k hk
    rwa [← norm_pow] at hk
  set C₁ := tateC 1 u q
  set C₂ := tateC 2 u q
  set C₃ := tateC 3 u q
  set C₄ := tateC 4 u q
  set C₅ := tateC 5 u q
  set D₁ := tateD 1 u q
  set D₂ := tateD 2 u q
  set D₃ := tateD 3 u q
  set D₄ := tateD 4 u q
  set s₁ := tateS 1 q
  set s₃ := tateS 3 q
  set s₅ := tateS 5 q
  set xs := tateShortX u q
  set ys := tateShortY u q
  -- Equation 1: `(u, 1 + t)` multiplied by `t` / `t²`:
  let A₁ : K → K := fun t ↦ t * (tateZeta u q + tateZeta (1 + t) q - tateZeta (u * (1 + t)) q)
  let B₁ : K → K := fun t ↦
    t ^ 2 * (tateShortX u q + tateShortX (1 + t) q + tateShortX (u * (1 + t)) q)
  have hEq1 : ∀ᶠ k : ℕ in atTop, (A₁ (q ^ k)) ^ 2 - B₁ (q ^ k) = 0 := by
    filter_upwards [hev_small, hev_η] with k ⟨_, hkδ, hkq⟩ hkη
    set t := q ^ k
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht_lt1 : ‖t‖ < 1 := hkq.trans (by linarith [norm_nonneg q])
    have h1pt_ne0 : (1 : K) + t ≠ 0 := fun h0 ↦
      zero_ne_one (by
        have hn := ultrametric_norm_one_add_eq_one_of_lt ht_lt1
        rwa [h0, norm_zero] at hn)
    have hsq := tateZeta_add_sub_sq hq0 hq1 hu0 h1pt_ne0 hu_not_pow
      (h1pt_not_pow ht_ne0 hkq) (hu_shift (by linarith))
    dsimp only [A₁, B₁]
    linear_combination t ^ 2 * hsq
  have hA1_approx : ∀ᶠ k : ℕ in atTop,
      ‖A₁ (q ^ k) - ((-1 : K) + (-1 / 2 : K) * (q ^ k) + (2 * s₁ - C₁) * (q ^ k) ^ 2 +
        (-s₁ - C₂) * (q ^ k) ^ 3 + ((s₃ + 2 * s₁) / 3 - C₃) * (q ^ k) ^ 4 +
        (-(s₃ + s₁) / 2 - C₄) * (q ^ k) ^ 5 +
        (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - C₅) * (q ^ k) ^ 6)‖ ≤
        (1 + M) * ‖q ^ k‖ ^ 7 := by
    filter_upwards [hev_small] with k ⟨_, hkδ, _⟩
    set t := q ^ k
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht_δ : ‖t‖ ≤ δ := by linarith
    have ht_half : ‖t‖ ≤ 1 / 2 := ht_δ.trans hδ_half
    have hZ1 := (tateZeta_and_tateShortX_one_add_approx hq1 ht_ne0 ht_half).1
    have hZu := (happrox_u ht_δ).1
    have hid : A₁ t - ((-1 : K) + (-1 / 2 : K) * t + (2 * s₁ - C₁) * t ^ 2 +
        (-s₁ - C₂) * t ^ 3 + ((s₃ + 2 * s₁) / 3 - C₃) * t ^ 4 +
        (-(s₃ + s₁) / 2 - C₄) * t ^ 5 +
        (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - C₅) * t ^ 6) =
        (t * tateZeta (1 + t) q -
          (-1 - t / 2 + 2 * s₁ * t ^ 2 - s₁ * t ^ 3 + ((s₃ + 2 * s₁) / 3) * t ^ 4 -
            ((s₃ + s₁) / 2) * t ^ 5 + (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5) * t ^ 6)) -
        t * (tateZeta (u * (1 + t)) q -
          (tateZeta u q + C₁ * t + C₂ * t ^ 2 + C₃ * t ^ 3 + C₄ * t ^ 4 + C₅ * t ^ 5)) := by
      dsimp only [A₁]; ring
    rw [hid]
    calc ‖_ - t * _‖
        ≤ ‖t * tateZeta (1 + t) q - _‖ + ‖t * (tateZeta (u * (1 + t)) q - _)‖ := norm_sub_le _ _
      _ ≤ ‖t‖ ^ 7 + ‖t‖ * (M * ‖t‖ ^ 6) := by
          gcongr
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hZu (norm_nonneg t)
      _ = (1 + M) * ‖t‖ ^ 7 := by ring
  have hB1_approx : ∀ᶠ k : ℕ in atTop,
      ‖B₁ (q ^ k) - ((1 : K) + 1 * (q ^ k) + (2 * xs + 1 / 12) * (q ^ k) ^ 2 +
        D₁ * (q ^ k) ^ 3 + (D₂ + s₃) * (q ^ k) ^ 4 + (D₃ - s₃) * (q ^ k) ^ 5 +
        (D₄ + s₅ / 12 + 11 * s₃ / 12) * (q ^ k) ^ 6)‖ ≤
        (1 + M) * ‖q ^ k‖ ^ 7 := by
    filter_upwards [hev_small] with k ⟨_, hkδ, _⟩
    set t := q ^ k
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht_δ : ‖t‖ ≤ δ := by linarith
    have ht_half : ‖t‖ ≤ 1 / 2 := ht_δ.trans hδ_half
    have hX1 := (tateZeta_and_tateShortX_one_add_approx hq1 ht_ne0 ht_half).2
    have hXu := (happrox_u ht_δ).2
    have hid : B₁ t - ((1 : K) + 1 * t + (2 * xs + 1 / 12) * t ^ 2 +
        D₁ * t ^ 3 + (D₂ + s₃) * t ^ 4 + (D₃ - s₃) * t ^ 5 +
        (D₄ + s₅ / 12 + 11 * s₃ / 12) * t ^ 6) =
        (t ^ 2 * tateShortX (1 + t) q -
          (1 + t + t ^ 2 / 12 + s₃ * t ^ 4 - s₃ * t ^ 5 +
            (s₅ / 12 + 11 * s₃ / 12) * t ^ 6)) +
        t ^ 2 * (tateShortX (u * (1 + t)) q -
          (xs + D₁ * t + D₂ * t ^ 2 + D₃ * t ^ 3 + D₄ * t ^ 4)) := by
      dsimp only [B₁, xs]; ring
    rw [hid]
    calc ‖_ + t ^ 2 * _‖
        ≤ ‖t ^ 2 * tateShortX (1 + t) q - _‖ + ‖t ^ 2 * (tateShortX (u * (1 + t)) q - _)‖ :=
          norm_add_le _ _
      _ ≤ ‖t‖ ^ 7 + ‖t‖ ^ 2 * (M * ‖t‖ ^ 5) := by
          gcongr
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left hXu (pow_nonneg (norm_nonneg t) 2)
      _ = (1 + M) * ‖t‖ ^ 7 := by ring
  obtain ⟨h1_4, h1_5, h1_6⟩ := ultrametric_sq_sub_deg6_coeff_zero hq0 hq1
    (-1) (-1 / 2) (2 * s₁ - C₁) (-s₁ - C₂) ((s₃ + 2 * s₁) / 3 - C₃)
    (-(s₃ + s₁) / 2 - C₄) (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - C₅)
    1 1 (2 * xs + 1 / 12) D₁ (D₂ + s₃) (D₃ - s₃) (D₄ + s₅ / 12 + 11 * s₃ / 12)
    A₁ B₁ (1 + M) (by positivity) hEq1 hA1_approx hB1_approx
  -- Equation 2: `(u * (1 + t), 1 + t)` multiplied by `t` / `t²`, using `T₂ = 2 * t + t²`:
  let A₂ : K → K := fun t ↦
    t * (tateZeta (u * (1 + t)) q + tateZeta (1 + t) q -
      tateZeta (u * (1 + (2 * t + t ^ 2))) q)
  let B₂ : K → K := fun t ↦
    t ^ 2 * (tateShortX (u * (1 + t)) q + tateShortX (1 + t) q +
      tateShortX (u * (1 + (2 * t + t ^ 2))) q)
  have hEq2 : ∀ᶠ k : ℕ in atTop, (A₂ (q ^ k)) ^ 2 - B₂ (q ^ k) = 0 := by
    filter_upwards [hev_small, hev_η] with k ⟨_, hkδ, hkq⟩ hkη
    set t := q ^ k
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht_lt1 : ‖t‖ < 1 := hkq.trans (by linarith [norm_nonneg q])
    have h1pt_ne0 : (1 : K) + t ≠ 0 := fun h0 ↦
      zero_ne_one (by
        have hn := ultrametric_norm_one_add_eq_one_of_lt ht_lt1
        rwa [h0, norm_zero] at hn)
    have hT2_η : ‖(2 : K) * t + t ^ 2‖ ≤ η := by
      have ht2 : ‖t ^ 2‖ ≤ ‖t‖ := by
        rw [sq, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg t) ht_lt1.le
      have h2t : ‖(2 : K) * t‖ ≤ 2 * ‖t‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((IsUltrametricDist.norm_natCast_le_one K 2).trans (by norm_num)) (norm_nonneg t)
      linarith [norm_add_le ((2 : K) * t) (t ^ 2)]
    have hprod_eq : (u * (1 + t)) * (1 + t) = u * (1 + (2 * t + t ^ 2)) := by ring
    have hsq := tateZeta_add_sub_sq hq0 hq1 (mul_ne_zero hu0 h1pt_ne0) h1pt_ne0
      (hu_shift (by linarith)) (h1pt_not_pow ht_ne0 hkq)
      (by rw [hprod_eq]; exact hu_shift hT2_η)
    rw [hprod_eq] at hsq
    dsimp only [A₂, B₂]
    linear_combination t ^ 2 * hsq
  let K_tailA : ℝ := ‖C₃‖ + 33 * ‖C₄‖ + 211 * ‖C₅‖
  let K_tailB : ℝ := 9 * ‖D₃‖ + 89 * ‖D₄‖
  let M₂ : ℝ := 1 + 65 * M + K_tailA + K_tailB
  have hA2_approx : ∀ᶠ k : ℕ in atTop,
      ‖A₂ (q ^ k) - ((-1 : K) + (-1 / 2 : K) * (q ^ k) + (2 * s₁ - C₁) * (q ^ k) ^ 2 +
        (-s₁ - C₁ - 3 * C₂) * (q ^ k) ^ 3 +
        ((s₃ + 2 * s₁) / 3 - 4 * C₂ - 7 * C₃) * (q ^ k) ^ 4 +
        (-(s₃ + s₁) / 2 - C₂ - 12 * C₃ - 15 * C₄) * (q ^ k) ^ 5 +
        (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - 6 * C₃ - 32 * C₄ - 31 * C₅) *
          (q ^ k) ^ 6)‖ ≤ M₂ * ‖q ^ k‖ ^ 7 := by
    filter_upwards [hev_small] with k ⟨_, hkδ, hkq⟩
    set t := q ^ k
    set T₂ := (2 : K) * t + t ^ 2
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht_lt1 : ‖t‖ < 1 := hkq.trans (by linarith [norm_nonneg q])
    have ht_δ : ‖t‖ ≤ δ := by linarith
    have ht_half : ‖t‖ ≤ 1 / 2 := ht_δ.trans hδ_half
    have hT2_le_3t : ‖T₂‖ ≤ 2 * ‖t‖ := by
      dsimp only [T₂]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        calc ‖(2 : K)‖ * ‖t‖ ≤ 1 * ‖t‖ :=
              mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one K 2) (norm_nonneg t)
          _ ≤ 2 * ‖t‖ := by linarith [norm_nonneg t]
      · rw [norm_pow, sq]
        calc ‖t‖ * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right ht_lt1.le (norm_nonneg t)
          _ ≤ 2 * ‖t‖ := by linarith [norm_nonneg t]
    have hT2_δ : ‖T₂‖ ≤ δ := hT2_le_3t.trans (by linarith)
    have hZ1 := (tateZeta_and_tateShortX_one_add_approx hq1 ht_ne0 ht_half).1
    have hZu := (happrox_u ht_δ).1
    have hZu2 := (happrox_u hT2_δ).1
    let remT : K := C₃ + C₄ * (24 + 8 * t + t ^ 2) +
      C₅ * (80 + 80 * t + 40 * t ^ 2 + 10 * t ^ 3 + t ^ 4)
    have hid : A₂ t - ((-1 : K) + (-1 / 2 : K) * t + (2 * s₁ - C₁) * t ^ 2 +
        (-s₁ - C₁ - 3 * C₂) * t ^ 3 +
        ((s₃ + 2 * s₁) / 3 - 4 * C₂ - 7 * C₃) * t ^ 4 +
        (-(s₃ + s₁) / 2 - C₂ - 12 * C₃ - 15 * C₄) * t ^ 5 +
        (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - 6 * C₃ - 32 * C₄ - 31 * C₅) * t ^ 6) =
        (t * tateZeta (1 + t) q -
          (-1 - t / 2 + 2 * s₁ * t ^ 2 - s₁ * t ^ 3 + ((s₃ + 2 * s₁) / 3) * t ^ 4 -
            ((s₃ + s₁) / 2) * t ^ 5 + (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5) * t ^ 6)) +
        t * (tateZeta (u * (1 + t)) q -
          (tateZeta u q + C₁ * t + C₂ * t ^ 2 + C₃ * t ^ 3 + C₄ * t ^ 4 + C₅ * t ^ 5)) -
        t * (tateZeta (u * (1 + T₂)) q -
          (tateZeta u q + C₁ * T₂ + C₂ * T₂ ^ 2 + C₃ * T₂ ^ 3 + C₄ * T₂ ^ 4 + C₅ * T₂ ^ 5)) -
        t ^ 7 * remT := by
      dsimp only [A₂, T₂, remT]; ring
    have hremT_le : ‖t ^ 7 * remT‖ ≤ K_tailA * ‖t‖ ^ 7 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 7)
      dsimp only [remT, K_tailA]
      have htpow : ∀ m : ℕ, ‖t ^ m‖ ≤ 1 := fun m ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht_lt1.le
      have hnat1 : ∀ m : ℕ, ‖(m : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K
      have hc4 : ‖(24 : K) + 8 * t + t ^ 2‖ ≤ 33 := by
        calc ‖(24 : K) + 8 * t + t ^ 2‖
            ≤ ‖(24 : K) + 8 * t‖ + ‖t ^ 2‖ := norm_add_le _ _
          _ ≤ ‖(24 : K)‖ + ‖(8 : K) * t‖ + 1 :=
              add_le_add (norm_add_le _ _) (htpow 2)
          _ ≤ 1 + 1 * 1 + 1 := by
              rw [norm_mul]
              exact add_le_add
                (add_le_add (hnat1 24)
                  (mul_le_mul (hnat1 8) ht_lt1.le (norm_nonneg t) zero_le_one))
                le_rfl
          _ ≤ 33 := by norm_num
      have hc5 : ‖(80 : K) + 80 * t + 40 * t ^ 2 + 10 * t ^ 3 + t ^ 4‖ ≤ 211 := by
        have h_a := norm_add_le ((80 : K) + 80 * t + 40 * t ^ 2 + 10 * t ^ 3) (t ^ 4)
        have h_b := norm_add_le ((80 : K) + 80 * t + 40 * t ^ 2) (10 * t ^ 3)
        have h_c := norm_add_le ((80 : K) + 80 * t) (40 * t ^ 2)
        have h_d := norm_add_le (80 : K) (80 * t)
        have hm80 : ‖(80 : K) * t‖ ≤ 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg t) (hnat1 80)).trans ht_lt1.le
        have hm40 : ‖(40 : K) * t ^ 2‖ ≤ 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hnat1 40)).trans (htpow 2)
        have hm10 : ‖(10 : K) * t ^ 3‖ ≤ 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hnat1 10)).trans (htpow 3)
        have hm80_0 : ‖(80 : K)‖ ≤ 1 := hnat1 80
        linarith [htpow 4]
      calc ‖C₃ + C₄ * (24 + 8 * t + t ^ 2) +
              C₅ * (80 + 80 * t + 40 * t ^ 2 + 10 * t ^ 3 + t ^ 4)‖
          ≤ ‖C₃ + C₄ * (24 + 8 * t + t ^ 2)‖ +
              ‖C₅ * (80 + 80 * t + 40 * t ^ 2 + 10 * t ^ 3 + t ^ 4)‖ := norm_add_le _ _
        _ ≤ ‖C₃‖ + ‖C₄ * (24 + 8 * t + t ^ 2)‖ +
              ‖C₅ * (80 + 80 * t + 40 * t ^ 2 + 10 * t ^ 3 + t ^ 4)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖C₃‖ + ‖C₄‖ * 33 + ‖C₅‖ * 211 := by
            rw [norm_mul, norm_mul]; gcongr
        _ = ‖C₃‖ + 33 * ‖C₄‖ + 211 * ‖C₅‖ := by ring
    have hZu2_t : ‖t * (tateZeta (u * (1 + T₂)) q -
        (tateZeta u q + C₁ * T₂ + C₂ * T₂ ^ 2 + C₃ * T₂ ^ 3 + C₄ * T₂ ^ 4 + C₅ * T₂ ^ 5))‖ ≤
        64 * M * ‖t‖ ^ 7 := by
      rw [norm_mul]
      calc ‖t‖ * ‖tateZeta (u * (1 + T₂)) q - _‖
          ≤ ‖t‖ * (M * ‖T₂‖ ^ 6) := mul_le_mul_of_nonneg_left hZu2 (norm_nonneg t)
        _ ≤ ‖t‖ * (M * (2 * ‖t‖) ^ 6) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hT2_le_3t 6) hM_pos.le)
              (norm_nonneg t)
        _ = 64 * M * ‖t‖ ^ 7 := by ring
    have hZu_t : ‖t * (tateZeta (u * (1 + t)) q -
        (tateZeta u q + C₁ * t + C₂ * t ^ 2 + C₃ * t ^ 3 + C₄ * t ^ 4 + C₅ * t ^ 5))‖ ≤
        M * ‖t‖ ^ 7 := by
      rw [norm_mul]
      calc ‖t‖ * ‖tateZeta (u * (1 + t)) q - _‖
          ≤ ‖t‖ * (M * ‖t‖ ^ 6) := mul_le_mul_of_nonneg_left hZu (norm_nonneg t)
        _ = M * ‖t‖ ^ 7 := by ring
    have hK_nonneg : 0 ≤ K_tailB * ‖t‖ ^ 7 :=
      mul_nonneg (by dsimp only [K_tailB]; positivity) (pow_nonneg (norm_nonneg t) 7)
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) hremT_le).trans ?_
    refine (add_le_add (add_le_add (norm_add_le _ _) hZu2_t) le_rfl).trans ?_
    dsimp only [M₂, s₁, s₃, s₅] at hZ1 ⊢
    linarith
  have hB2_approx : ∀ᶠ k : ℕ in atTop,
      ‖B₂ (q ^ k) - ((1 : K) + 1 * (q ^ k) + (2 * xs + 1 / 12) * (q ^ k) ^ 2 +
        (3 * D₁) * (q ^ k) ^ 3 + (D₁ + 5 * D₂ + s₃) * (q ^ k) ^ 4 +
        (4 * D₂ + 9 * D₃ - s₃) * (q ^ k) ^ 5 +
        (D₂ + 12 * D₃ + 17 * D₄ + s₅ / 12 + 11 * s₃ / 12) * (q ^ k) ^ 6)‖ ≤
        M₂ * ‖q ^ k‖ ^ 7 := by
    filter_upwards [hev_small] with k ⟨_, hkδ, hkq⟩
    set t := q ^ k
    set T₂ := (2 : K) * t + t ^ 2
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht_lt1 : ‖t‖ < 1 := hkq.trans (by linarith [norm_nonneg q])
    have ht_δ : ‖t‖ ≤ δ := by linarith
    have ht_half : ‖t‖ ≤ 1 / 2 := ht_δ.trans hδ_half
    have hT2_le_2t : ‖T₂‖ ≤ 2 * ‖t‖ := by
      dsimp only [T₂]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        calc ‖(2 : K)‖ * ‖t‖ ≤ 1 * ‖t‖ :=
              mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one K 2) (norm_nonneg t)
          _ ≤ 2 * ‖t‖ := by linarith [norm_nonneg t]
      · rw [norm_pow, sq]
        calc ‖t‖ * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right ht_lt1.le (norm_nonneg t)
          _ ≤ 2 * ‖t‖ := by linarith [norm_nonneg t]
    have hT2_δ : ‖T₂‖ ≤ δ := hT2_le_2t.trans (by linarith)
    have hX1 := (tateZeta_and_tateShortX_one_add_approx hq1 ht_ne0 ht_half).2
    have hXu := (happrox_u ht_δ).2
    have hXu2 := (happrox_u hT2_δ).2
    let remX : K := D₃ * (6 + t) + D₄ * (32 + 24 * t + 8 * t ^ 2 + t ^ 3)
    have hid : B₂ t - ((1 : K) + 1 * t + (2 * xs + 1 / 12) * t ^ 2 +
        (3 * D₁) * t ^ 3 + (D₁ + 5 * D₂ + s₃) * t ^ 4 +
        (4 * D₂ + 9 * D₃ - s₃) * t ^ 5 +
        (D₂ + 12 * D₃ + 17 * D₄ + s₅ / 12 + 11 * s₃ / 12) * t ^ 6) =
        (t ^ 2 * tateShortX (1 + t) q -
          (1 + t + t ^ 2 / 12 + s₃ * t ^ 4 - s₃ * t ^ 5 +
            (s₅ / 12 + 11 * s₃ / 12) * t ^ 6)) +
        t ^ 2 * (tateShortX (u * (1 + t)) q -
          (xs + D₁ * t + D₂ * t ^ 2 + D₃ * t ^ 3 + D₄ * t ^ 4)) +
        t ^ 2 * (tateShortX (u * (1 + T₂)) q -
          (xs + D₁ * T₂ + D₂ * T₂ ^ 2 + D₃ * T₂ ^ 3 + D₄ * T₂ ^ 4)) +
        t ^ 7 * remX := by
      dsimp only [B₂, T₂, remX, xs]; ring
    have hremX_le : ‖t ^ 7 * remX‖ ≤ K_tailB * ‖t‖ ^ 7 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 7)
      dsimp only [remX, K_tailB]
      have htpow : ∀ m : ℕ, ‖t ^ m‖ ≤ 1 := fun m ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht_lt1.le
      have hnat1 : ∀ m : ℕ, ‖(m : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K
      have hd3 : ‖(6 : K) + t‖ ≤ 9 := by
        calc ‖(6 : K) + t‖ ≤ ‖(6 : K)‖ + ‖t‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add (hnat1 6) ht_lt1.le
          _ ≤ 9 := by norm_num
      have hd4 : ‖(32 : K) + 24 * t + 8 * t ^ 2 + t ^ 3‖ ≤ 89 := by
        have h_a := norm_add_le ((32 : K) + 24 * t + 8 * t ^ 2) (t ^ 3)
        have h_b := norm_add_le ((32 : K) + 24 * t) (8 * t ^ 2)
        have h_c := norm_add_le (32 : K) (24 * t)
        have hm24 : ‖(24 : K) * t‖ ≤ 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg t) (hnat1 24)).trans ht_lt1.le
        have hm8 : ‖(8 : K) * t ^ 2‖ ≤ 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hnat1 8)).trans (htpow 2)
        have hm32 : ‖(32 : K)‖ ≤ 1 := hnat1 32
        linarith [htpow 3]
      calc ‖D₃ * (6 + t) + D₄ * (32 + 24 * t + 8 * t ^ 2 + t ^ 3)‖
          ≤ ‖D₃ * (6 + t)‖ + ‖D₄ * (32 + 24 * t + 8 * t ^ 2 + t ^ 3)‖ := norm_add_le _ _
        _ ≤ ‖D₃‖ * 9 + ‖D₄‖ * 89 := by rw [norm_mul, norm_mul]; gcongr
        _ = 9 * ‖D₃‖ + 89 * ‖D₄‖ := by ring
    have hXu2_t : ‖t ^ 2 * (tateShortX (u * (1 + T₂)) q -
        (xs + D₁ * T₂ + D₂ * T₂ ^ 2 + D₃ * T₂ ^ 3 + D₄ * T₂ ^ 4))‖ ≤
        32 * M * ‖t‖ ^ 7 := by
      rw [norm_mul, norm_pow]
      calc ‖t‖ ^ 2 * ‖tateShortX (u * (1 + T₂)) q - _‖
          ≤ ‖t‖ ^ 2 * (M * ‖T₂‖ ^ 5) :=
            mul_le_mul_of_nonneg_left hXu2 (pow_nonneg (norm_nonneg t) 2)
        _ ≤ ‖t‖ ^ 2 * (M * (2 * ‖t‖) ^ 5) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hT2_le_2t 5) hM_pos.le)
              (pow_nonneg (norm_nonneg t) 2)
        _ = 32 * M * ‖t‖ ^ 7 := by ring
    have hXu_t : ‖t ^ 2 * (tateShortX (u * (1 + t)) q -
        (xs + D₁ * t + D₂ * t ^ 2 + D₃ * t ^ 3 + D₄ * t ^ 4))‖ ≤ M * ‖t‖ ^ 7 := by
      rw [norm_mul, norm_pow]
      calc ‖t‖ ^ 2 * ‖tateShortX (u * (1 + t)) q - _‖
          ≤ ‖t‖ ^ 2 * (M * ‖t‖ ^ 5) :=
            mul_le_mul_of_nonneg_left hXu (pow_nonneg (norm_nonneg t) 2)
        _ = M * ‖t‖ ^ 7 := by ring
    have hKA_nonneg : 0 ≤ K_tailA * ‖t‖ ^ 7 :=
      mul_nonneg (by dsimp only [K_tailA]; positivity) (pow_nonneg (norm_nonneg t) 7)
    have hM_nonneg : 0 ≤ M * ‖t‖ ^ 7 :=
      mul_nonneg hM_pos.le (pow_nonneg (norm_nonneg t) 7)
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) hremX_le).trans ?_
    refine (add_le_add (add_le_add (norm_add_le _ _) hXu2_t) le_rfl).trans ?_
    dsimp only [M₂, s₃, s₅] at hX1 ⊢
    linarith
  obtain ⟨_, _, h2_6⟩ := ultrametric_sq_sub_deg6_coeff_zero hq0 hq1
    (-1) (-1 / 2) (2 * s₁ - C₁) (-s₁ - C₁ - 3 * C₂) ((s₃ + 2 * s₁) / 3 - 4 * C₂ - 7 * C₃)
    (-(s₃ + s₁) / 2 - C₂ - 12 * C₃ - 15 * C₄)
    (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - 6 * C₃ - 32 * C₄ - 31 * C₅)
    1 1 (2 * xs + 1 / 12) (3 * D₁) (D₁ + 5 * D₂ + s₃) (4 * D₂ + 9 * D₃ - s₃)
    (D₂ + 12 * D₃ + 17 * D₄ + s₅ / 12 + 11 * s₃ / 12)
    A₂ B₂ M₂ (by dsimp only [M₂, K_tailA, K_tailB]; positivity) hEq2 hA2_approx hB2_approx
  have hC1 : C₁ = xs + 2 * s₁ - 1 / 12 := tateC_one_eq hu0 hu_not_pow
  have hC2 : C₂ = ys - xs / 2 + 1 / 24 - s₁ := tateC_two_eq hu0 hu_not_pow
  have hD2 : D₂ = 3 * C₃ + 2 * C₂ := by dsimp [D₂, C₃, C₂, tateD]
  have hD3 : D₃ = 4 * C₄ + 3 * C₃ := by dsimp [D₃, C₄, C₃, tateD]
  have hD4 : D₄ = 5 * C₅ + 4 * C₄ := by dsimp [D₄, C₅, C₄, tateD]
  have hA_eq : tateShortA q = -5 * s₃ - 1 / 48 := tateShortA_eq
  have hB_eq : tateShortB q = -7 * s₅ / 12 + 1 / 864 := tateShortB_eq hq1
  rw [hD2, hC1, hC2] at h1_4
  simp only [hD2, hD3, hD4, hC1, hC2] at h1_5 h1_6 h2_6
  constructor
  · linear_combination -h1_4
  · rw [hA_eq, hB_eq]
    linear_combination -(xs + 2 / 3) * h1_4 - (21 / 4) * h1_5 - (23 / 4) * h1_6 + (3 / 4) * h2_6

theorem tateShortY_sq_eq_cubic {u q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    tateShortY u q ^ 2 =
      tateShortX u q ^ 3 + tateShortA q * tateShortX u q + tateShortB q :=
  (tateC_three_and_shortY_sq_eq_cubic hq0 hq1 hu0 hu_not_pow).2

theorem tateShortCurve_nonsingular {u q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.Nonsingular
      (tateShortX u q) (tateShortY u q) := by
  have : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).IsElliptic :=
    shortTateCurve_isElliptic hq0 hq1
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  dsimp [shortWeierstrassCurve]
  linear_combination tateShortY_sq_eq_cubic hq0 hq1 hu0 hu_not_pow

/-- **First and Second `t`-Taylor Identities of `(u₁ (1 + t), u₂)` (`tateZeta_shift_coeffs`)**:
Along `(u₁ (1 + q^k), u₂)` with `u₁, u₂, u₁ u₂ ∉ q^ℤ`, setting
`S₁₂ = tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q`:
1. `S₁₂ * (tateShortX u₁ q - tateShortX (u₁ * u₂) q) = tateShortY u₁ q + tateShortY (u₁ * u₂) q`,
2. `-S₁₂ * (tateShortX u₁ q - tateShortX (u₁ * u₂) q - 2 * (tateShortY u₁ q - tateShortY (u₁ * u₂) q)) - 2 * (tateShortX u₁ q ^ 2 + tateShortX u₁ q * tateShortX (u₁ * u₂) q + tateShortX (u₁ * u₂) q ^ 2 + tateShortA q) + tateShortY u₁ q + tateShortY (u₁ * u₂) q = 0`. -/
theorem tateZeta_shift_coeffs {u₁ u₂ q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hu₁₂ : ∀ m : ℤ, q ^ m * (u₁ * u₂) ≠ 1) :
    let S₁₂ := tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q
    S₁₂ * (tateShortX u₁ q - tateShortX (u₁ * u₂) q) =
        tateShortY u₁ q + tateShortY (u₁ * u₂) q ∧
      -S₁₂ * (tateShortX u₁ q - tateShortX (u₁ * u₂) q -
          2 * (tateShortY u₁ q - tateShortY (u₁ * u₂) q)) -
        2 * (tateShortX u₁ q ^ 2 + tateShortX u₁ q * tateShortX (u₁ * u₂) q +
          tateShortX (u₁ * u₂) q ^ 2 + tateShortA q) +
        tateShortY u₁ q + tateShortY (u₁ * u₂) q = 0 := by
  dsimp only
  obtain ⟨δ₁, M₁, hδ₁_pos, _, hM₁_pos, hap₁⟩ :=
    tateZeta_and_tateShortX_mul_one_add_approx hq0 hq1 hu₁0 hu₁
  obtain ⟨δ₂, M₂, hδ₂_pos, _, hM₂_pos, hap₁₂⟩ :=
    tateZeta_and_tateShortX_mul_one_add_approx hq0 hq1 (mul_ne_zero hu₁0 hu₂0) hu₁₂
  obtain ⟨η₁, hη₁_pos, hsh₁⟩ := exists_mul_one_add_not_pow hq1 hu₁0 hu₁
  obtain ⟨η₂, hη₂_pos, hsh₁₂⟩ :=
    exists_mul_one_add_not_pow hq1 (mul_ne_zero hu₁0 hu₂0) hu₁₂
  let δ := min (min δ₁ δ₂) (min η₁ (min η₂ (1 / 2)))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min hη₁_pos (lt_min hη₂_pos (by norm_num)))
  have hev : ∀ᶠ k : ℕ in atTop, ‖q ^ k‖ < δ := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).eventually
      (gt_mem_nhds hδ_pos)
    filter_upwards [ht] with k hk; rwa [← norm_pow] at hk
  set S₁₂ := tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q
  let A : K → K := fun t ↦
    tateZeta (u₁ * (1 + t)) q + tateZeta u₂ q - tateZeta ((u₁ * u₂) * (1 + t)) q
  let B : K → K := fun t ↦
    tateShortX (u₁ * (1 + t)) q + tateShortX u₂ q + tateShortX ((u₁ * u₂) * (1 + t)) q
  have hEq : ∀ᶠ k : ℕ in atTop, (A (q ^ k)) ^ 2 - B (q ^ k) = 0 := by
    filter_upwards [hev] with k hk
    set t := q ^ k
    have ht_half : ‖t‖ < 1 / 2 := hk.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have ht_lt1 : ‖t‖ < 1 := ht_half.trans (by norm_num)
    have h1pt_ne0 : (1 : K) + t ≠ 0 := fun h0 ↦
      zero_ne_one (by have hn := ultrametric_norm_one_add_eq_one_of_lt ht_lt1; rwa [h0, norm_zero] at hn)
    have hη₁_le : ‖t‖ ≤ η₁ := hk.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hη₂_le : ‖t‖ ≤ η₂ := hk.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have hprod_eq : (u₁ * (1 + t)) * u₂ = (u₁ * u₂) * (1 + t) := by ring
    have hsq := tateZeta_add_sub_sq hq0 hq1 (mul_ne_zero hu₁0 h1pt_ne0) hu₂0
      (hsh₁ hη₁_le) hu₂ (by rw [hprod_eq]; exact hsh₁₂ hη₂_le)
    rw [hprod_eq] at hsq
    dsimp only [A, B]
    linear_combination hsq
  let KZ : ℝ := M₁ + M₂ + ‖tateC 3 u₁ q‖ + ‖tateC 4 u₁ q‖ + ‖tateC 5 u₁ q‖ +
    ‖tateC 3 (u₁ * u₂) q‖ + ‖tateC 4 (u₁ * u₂) q‖ + ‖tateC 5 (u₁ * u₂) q‖
  let KX : ℝ := M₁ + M₂ + ‖tateD 3 u₁ q‖ + ‖tateD 4 u₁ q‖ +
    ‖tateD 3 (u₁ * u₂) q‖ + ‖tateD 4 (u₁ * u₂) q‖
  let M_tot : ℝ := KZ + KX
  have hdeg2_Z : ∀ {w t : K} {Mw : ℝ}, 0 ≤ Mw → ‖t‖ ≤ 1 →
      ‖tateZeta (w * (1 + t)) q -
        (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2 + tateC 3 w q * t ^ 3 +
          tateC 4 w q * t ^ 4 + tateC 5 w q * t ^ 5)‖ ≤ Mw * ‖t‖ ^ 6 →
      ‖tateZeta (w * (1 + t)) q -
        (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2)‖ ≤
        (Mw + ‖tateC 3 w q‖ + ‖tateC 4 w q‖ + ‖tateC 5 w q‖) * ‖t‖ ^ 3 := by
    intro w t Mw hMw ht1 h6
    have hid : tateZeta (w * (1 + t)) q -
        (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2) =
        (tateZeta (w * (1 + t)) q -
          (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2 + tateC 3 w q * t ^ 3 +
            tateC 4 w q * t ^ 4 + tateC 5 w q * t ^ 5)) +
        t ^ 3 * (tateC 3 w q + tateC 4 w q * t + tateC 5 w q * t ^ 2) := by ring
    rw [hid]
    have ht_p : ∀ m : ℕ, ‖t‖ ^ m ≤ 1 := fun m ↦ pow_le_one₀ (norm_nonneg t) ht1
    have h6_3 : Mw * ‖t‖ ^ 6 ≤ Mw * ‖t‖ ^ 3 := by
      calc Mw * ‖t‖ ^ 6 = Mw * ‖t‖ ^ 3 * ‖t‖ ^ 3 := by ring
        _ ≤ Mw * ‖t‖ ^ 3 * 1 :=
            mul_le_mul_of_nonneg_left (ht_p 3) (mul_nonneg hMw (pow_nonneg (norm_nonneg t) 3))
        _ = Mw * ‖t‖ ^ 3 := mul_one _
    have htail : ‖t ^ 3 * (tateC 3 w q + tateC 4 w q * t + tateC 5 w q * t ^ 2)‖ ≤
        (‖tateC 3 w q‖ + ‖tateC 4 w q‖ + ‖tateC 5 w q‖) * ‖t‖ ^ 3 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 3)
      have h_a := norm_add_le (tateC 3 w q + tateC 4 w q * t) (tateC 5 w q * t ^ 2)
      have h_b := norm_add_le (tateC 3 w q) (tateC 4 w q * t)
      have hm4 : ‖tateC 4 w q * t‖ ≤ ‖tateC 4 w q‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht1
      have hm5 : ‖tateC 5 w q * t ^ 2‖ ≤ ‖tateC 5 w q‖ := by
        rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (ht_p 2)
      linarith
    calc ‖_ + t ^ 3 * _‖
        ≤ ‖tateZeta (w * (1 + t)) q - _‖ + ‖t ^ 3 * _‖ := norm_add_le _ _
      _ ≤ Mw * ‖t‖ ^ 3 + (‖tateC 3 w q‖ + ‖tateC 4 w q‖ + ‖tateC 5 w q‖) * ‖t‖ ^ 3 :=
          add_le_add (h6.trans h6_3) htail
      _ = (Mw + ‖tateC 3 w q‖ + ‖tateC 4 w q‖ + ‖tateC 5 w q‖) * ‖t‖ ^ 3 := by ring
  have hdeg2_X : ∀ {w t : K} {Mw : ℝ}, 0 ≤ Mw → ‖t‖ ≤ 1 →
      ‖tateShortX (w * (1 + t)) q -
        (tateShortX w q + tateD 1 w q * t + tateD 2 w q * t ^ 2 + tateD 3 w q * t ^ 3 +
          tateD 4 w q * t ^ 4)‖ ≤ Mw * ‖t‖ ^ 5 →
      ‖tateShortX (w * (1 + t)) q -
        (tateShortX w q + tateD 1 w q * t + tateD 2 w q * t ^ 2)‖ ≤
        (Mw + ‖tateD 3 w q‖ + ‖tateD 4 w q‖) * ‖t‖ ^ 3 := by
    intro w t Mw hMw ht1 h5
    have hid : tateShortX (w * (1 + t)) q -
        (tateShortX w q + tateD 1 w q * t + tateD 2 w q * t ^ 2) =
        (tateShortX (w * (1 + t)) q -
          (tateShortX w q + tateD 1 w q * t + tateD 2 w q * t ^ 2 + tateD 3 w q * t ^ 3 +
            tateD 4 w q * t ^ 4)) +
        t ^ 3 * (tateD 3 w q + tateD 4 w q * t) := by ring
    rw [hid]
    have ht_p : ∀ m : ℕ, ‖t‖ ^ m ≤ 1 := fun m ↦ pow_le_one₀ (norm_nonneg t) ht1
    have h5_3 : Mw * ‖t‖ ^ 5 ≤ Mw * ‖t‖ ^ 3 := by
      calc Mw * ‖t‖ ^ 5 = Mw * ‖t‖ ^ 3 * ‖t‖ ^ 2 := by ring
        _ ≤ Mw * ‖t‖ ^ 3 * 1 :=
            mul_le_mul_of_nonneg_left (ht_p 2) (mul_nonneg hMw (pow_nonneg (norm_nonneg t) 3))
        _ = Mw * ‖t‖ ^ 3 := mul_one _
    have htail : ‖t ^ 3 * (tateD 3 w q + tateD 4 w q * t)‖ ≤
        (‖tateD 3 w q‖ + ‖tateD 4 w q‖) * ‖t‖ ^ 3 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 3)
      have h_a := norm_add_le (tateD 3 w q) (tateD 4 w q * t)
      have hm4 : ‖tateD 4 w q * t‖ ≤ ‖tateD 4 w q‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht1
      linarith
    calc ‖_ + t ^ 3 * _‖
        ≤ ‖tateShortX (w * (1 + t)) q - _‖ + ‖t ^ 3 * _‖ := norm_add_le _ _
      _ ≤ Mw * ‖t‖ ^ 3 + (‖tateD 3 w q‖ + ‖tateD 4 w q‖) * ‖t‖ ^ 3 :=
          add_le_add (h5.trans h5_3) htail
      _ = (Mw + ‖tateD 3 w q‖ + ‖tateD 4 w q‖) * ‖t‖ ^ 3 := by ring
  have hA_approx : ∀ᶠ k : ℕ in atTop,
      ‖A (q ^ k) - (S₁₂ + (tateC 1 u₁ q - tateC 1 (u₁ * u₂) q) * (q ^ k) +
        (tateC 2 u₁ q - tateC 2 (u₁ * u₂) q) * (q ^ k) ^ 2)‖ ≤ M_tot * ‖q ^ k‖ ^ 3 := by
    filter_upwards [hev] with k hk
    set t := q ^ k
    have ht1 : ‖t‖ ≤ 1 := hk.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))) |>.trans (by norm_num)
    have hδ₁_le : ‖t‖ ≤ δ₁ := hk.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ₂_le : ‖t‖ ≤ δ₂ := hk.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hz1 := hdeg2_Z hM₁_pos.le ht1 (hap₁ hδ₁_le).1
    have hz2 := hdeg2_Z hM₂_pos.le ht1 (hap₁₂ hδ₂_le).1
    have hid : A t - (S₁₂ + (tateC 1 u₁ q - tateC 1 (u₁ * u₂) q) * t +
        (tateC 2 u₁ q - tateC 2 (u₁ * u₂) q) * t ^ 2) =
        (tateZeta (u₁ * (1 + t)) q -
          (tateZeta u₁ q + tateC 1 u₁ q * t + tateC 2 u₁ q * t ^ 2)) -
        (tateZeta ((u₁ * u₂) * (1 + t)) q -
          (tateZeta (u₁ * u₂) q + tateC 1 (u₁ * u₂) q * t +
            tateC 2 (u₁ * u₂) q * t ^ 2)) := by
      dsimp only [A, S₁₂]; ring
    rw [hid]
    have hsub := norm_sub_le
      (tateZeta (u₁ * (1 + t)) q - (tateZeta u₁ q + tateC 1 u₁ q * t + tateC 2 u₁ q * t ^ 2))
      (tateZeta ((u₁ * u₂) * (1 + t)) q -
        (tateZeta (u₁ * u₂) q + tateC 1 (u₁ * u₂) q * t + tateC 2 (u₁ * u₂) q * t ^ 2))
    have hKX_nn : 0 ≤ KX * ‖t‖ ^ 3 :=
      mul_nonneg (by dsimp only [KX]; positivity) (pow_nonneg (norm_nonneg t) 3)
    dsimp only [M_tot, KZ]
    linarith
  have hB_approx : ∀ᶠ k : ℕ in atTop,
      ‖B (q ^ k) - ((tateShortX u₁ q + tateShortX u₂ q + tateShortX (u₁ * u₂) q) +
        (tateD 1 u₁ q + tateD 1 (u₁ * u₂) q) * (q ^ k) +
        (tateD 2 u₁ q + tateD 2 (u₁ * u₂) q) * (q ^ k) ^ 2)‖ ≤ M_tot * ‖q ^ k‖ ^ 3 := by
    filter_upwards [hev] with k hk
    set t := q ^ k
    have ht1 : ‖t‖ ≤ 1 := hk.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))) |>.trans (by norm_num)
    have hδ₁_le : ‖t‖ ≤ δ₁ := hk.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ₂_le : ‖t‖ ≤ δ₂ := hk.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hx1 := hdeg2_X hM₁_pos.le ht1 (hap₁ hδ₁_le).2
    have hx2 := hdeg2_X hM₂_pos.le ht1 (hap₁₂ hδ₂_le).2
    have hid : B t - ((tateShortX u₁ q + tateShortX u₂ q + tateShortX (u₁ * u₂) q) +
        (tateD 1 u₁ q + tateD 1 (u₁ * u₂) q) * t +
        (tateD 2 u₁ q + tateD 2 (u₁ * u₂) q) * t ^ 2) =
        (tateShortX (u₁ * (1 + t)) q -
          (tateShortX u₁ q + tateD 1 u₁ q * t + tateD 2 u₁ q * t ^ 2)) +
        (tateShortX ((u₁ * u₂) * (1 + t)) q -
          (tateShortX (u₁ * u₂) q + tateD 1 (u₁ * u₂) q * t +
            tateD 2 (u₁ * u₂) q * t ^ 2)) := by
      dsimp only [B]; ring
    rw [hid]
    have hadd := norm_add_le
      (tateShortX (u₁ * (1 + t)) q -
        (tateShortX u₁ q + tateD 1 u₁ q * t + tateD 2 u₁ q * t ^ 2))
      (tateShortX ((u₁ * u₂) * (1 + t)) q -
        (tateShortX (u₁ * u₂) q + tateD 1 (u₁ * u₂) q * t + tateD 2 (u₁ * u₂) q * t ^ 2))
    have hKZ_nn : 0 ≤ KZ * ‖t‖ ^ 3 :=
      mul_nonneg (by dsimp only [KZ]; positivity) (pow_nonneg (norm_nonneg t) 3)
    dsimp only [M_tot, KX]
    linarith
  obtain ⟨_, hc1, hc2⟩ := ultrametric_sq_sub_deg2_coeff_zero hq0 hq1
    S₁₂ (tateC 1 u₁ q - tateC 1 (u₁ * u₂) q) (tateC 2 u₁ q - tateC 2 (u₁ * u₂) q)
    (tateShortX u₁ q + tateShortX u₂ q + tateShortX (u₁ * u₂) q)
    (tateD 1 u₁ q + tateD 1 (u₁ * u₂) q) (tateD 2 u₁ q + tateD 2 (u₁ * u₂) q)
    A B M_tot (by dsimp only [M_tot, KZ, KX]; positivity) hEq hA_approx hB_approx
  have hC1_1 := tateC_one_eq hu₁0 hu₁
  have hC2_1 := tateC_two_eq hu₁0 hu₁
  have hC3_1 := (tateC_three_and_shortY_sq_eq_cubic hq0 hq1 hu₁0 hu₁).1
  have hC1_12 := tateC_one_eq (mul_ne_zero hu₁0 hu₂0) hu₁₂
  have hC2_12 := tateC_two_eq (mul_ne_zero hu₁0 hu₂0) hu₁₂
  have hC3_12 := (tateC_three_and_shortY_sq_eq_cubic hq0 hq1 (mul_ne_zero hu₁0 hu₂0) hu₁₂).1
  have hD1_1 : tateD 1 u₁ q = 2 * tateC 2 u₁ q + tateC 1 u₁ q := by
    dsimp [tateD]; ring
  have hD2_1 : tateD 2 u₁ q = 3 * tateC 3 u₁ q + 2 * tateC 2 u₁ q := by
    dsimp [tateD]
  have hD1_12 : tateD 1 (u₁ * u₂) q = 2 * tateC 2 (u₁ * u₂) q + tateC 1 (u₁ * u₂) q := by
    dsimp [tateD]; ring
  have hD2_12 : tateD 2 (u₁ * u₂) q = 3 * tateC 3 (u₁ * u₂) q + 2 * tateC 2 (u₁ * u₂) q := by
    dsimp [tateD]
  have hA_eq : tateShortA q = -5 * tateS 3 q - 1 / 48 := tateShortA_eq
  rw [hD1_1, hD1_12, hC1_1, hC2_1, hC1_12, hC2_12] at hc1
  rw [hD2_1, hD2_12, hC1_1, hC2_1, hC3_1, hC1_12, hC2_12, hC3_12] at hc2
  constructor
  · linear_combination (1 / 2 : K) * hc1
  · rw [hA_eq]
    linear_combination hc2

/-- **Chord Slope Formula for Tate Short Coordinates (`tateZeta_chord_slope`)**:
`(Z(u₁) + Z(u₂) - Z(u₁ u₂)) * (x_s(u₁) - x_s(u₂)) = y_s(u₁) - y_s(u₂)`. -/
theorem tateZeta_chord_slope {u₁ u₂ q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hu₁₂ : ∀ m : ℤ, q ^ m * (u₁ * u₂) ≠ 1) :
    (tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q) *
        (tateShortX u₁ q - tateShortX u₂ q) =
      tateShortY u₁ q - tateShortY u₂ q := by
  have h12 := (tateZeta_shift_coeffs hq0 hq1 hu₁0 hu₂0 hu₁ hu₂ hu₁₂).1
  have hu₂₁ : ∀ m : ℤ, q ^ m * (u₂ * u₁) ≠ 1 := by simpa only [mul_comm] using hu₁₂
  have h21 := (tateZeta_shift_coeffs hq0 hq1 hu₂0 hu₁0 hu₂ hu₁ hu₂₁).1
  rw [mul_comm u₂ u₁] at h21
  linear_combination h12 - h21

/-- **Discriminant Non-Simultaneous-Zero Lemma**:
Because `shortWeierstrassCurve (tateShortA q) (tateShortB q)` is elliptic (`Δ ≠ 0`), no `x : K`
can satisfy both `x³ + A x + B = 0` and `3 x² + A = 0`. -/
theorem tateShort_not_double_root {x q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hcub : x ^ 3 + tateShortA q * x + tateShortB q = 0)
    (hder : 3 * x ^ 2 + tateShortA q = 0) : False := by
  have hΔ_ne : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).Δ ≠ 0 :=
    (shortTateCurve_isElliptic hq0 hq1).isUnit.ne_zero
  rw [shortWeierstrassCurve_Δ] at hΔ_ne
  apply hΔ_ne
  linear_combination
    -16 * ((4 * tateShortA q ^ 2 - 9 * tateShortB q * x + 6 * tateShortA q * x ^ 2) * hder +
      (27 * tateShortB q - 18 * tateShortA q * x) * hcub)

/-- **Injectivity of `tateShortX` up to `u ↦ q^m u^{\pm 1}` (`tateShortX_eq_of_eq`)**:
If `u₁, u₂ ∈ Kˣ \ q^ℤ` satisfy `tateShortX u₁ q = tateShortX u₂ q`, then either
`u₁ u₂⁻¹ ∈ q^ℤ` or `u₁ u₂ ∈ q^ℤ`. -/
theorem tateShortX_eq_of_eq {u₁ u₂ q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hx : tateShortX u₁ q = tateShortX u₂ q) :
    (∃ m : ℤ, q ^ m * (u₁ * u₂⁻¹) = 1) ∨ (∃ m : ℤ, q ^ m * (u₁ * u₂) = 1) := by
  by_contra hnone
  have hdiff : ∀ m : ℤ, q ^ m * (u₁ * u₂⁻¹) ≠ 1 := fun m hm ↦ hnone (Or.inl ⟨m, hm⟩)
  have hprod : ∀ m : ℤ, q ^ m * (u₁ * u₂) ≠ 1 := fun m hm ↦ hnone (Or.inr ⟨m, hm⟩)
  have hy_eq : tateShortY u₁ q = tateShortY u₂ q := by
    have hch := tateZeta_chord_slope hq0 hq1 hu₁0 hu₂0 hu₁ hu₂ hprod
    rw [hx, sub_self, mul_zero] at hch
    exact sub_eq_zero.mp hch.symm
  have hu₂_inv : ∀ m : ℤ, q ^ m * u₂⁻¹ ≠ 1 := by
    intro m hm
    apply hu₂ (-m)
    rw [zpow_neg]
    have h1 : q ^ m = u₂ := (mul_inv_eq_one₀ hu₂0).mp hm
    rw [h1, inv_mul_cancel₀ hu₂0]
  have hy_neg : tateShortY u₁ q = -tateShortY u₂ q := by
    have hch := tateZeta_chord_slope hq0 hq1 hu₁0 (inv_ne_zero hu₂0) hu₁ hu₂_inv hdiff
    rw [tateShortX_inv, ← hx, sub_self, mul_zero, tateShortY_inv hq1] at hch
    linear_combination -hch
  have hy₁0 : tateShortY u₁ q = 0 := by linear_combination (1 / 2 : K) * (hy_eq + hy_neg)
  have hsq := tateZeta_add_sub_sq hq0 hq1 hu₁0 hu₂0 hu₁ hu₂ hprod
  obtain ⟨hsh1, hsh2⟩ := tateZeta_shift_coeffs hq0 hq1 hu₁0 hu₂0 hu₁ hu₂ hprod
  rw [← hx] at hsq
  rw [hy₁0] at hsh1 hsh2
  have hder : 3 * tateShortX u₁ q ^ 2 + tateShortA q = 0 := by
    set S := tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q
    linear_combination (-1 / 2 : K) * hsh2 + ((2 * S - 1) / 2) * hsh1 +
      (tateShortX (u₁ * u₂) q - tateShortX u₁ q) * hsq
  have hcub : tateShortX u₁ q ^ 3 + tateShortA q * tateShortX u₁ q + tateShortB q = 0 := by
    have hc := tateShortY_sq_eq_cubic hq0 hq1 hu₁0 hu₁
    rw [hy₁0, zero_pow (by norm_num)] at hc
    exact hc.symm
  exact tateShort_not_double_root hq0 hq1 hcub hder

/-- **Tangent Slope Formula and Nonvanishing `y_s(u) ≠ 0` when `u² ∉ q^ℤ`**:
`2 * (2 Z(u) - Z(u²)) * y_s(u) = 3 x_s(u)² + A_short(q)` and `y_s(u) ≠ 0`. -/
theorem tateZeta_tangent_slope {u q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu : ∀ m : ℤ, q ^ m * u ≠ 1) (hu2 : ∀ m : ℤ, q ^ m * (u * u) ≠ 1) :
    2 * (2 * tateZeta u q - tateZeta (u * u) q) * tateShortY u q =
        3 * tateShortX u q ^ 2 + tateShortA q ∧
      tateShortY u q ≠ 0 := by
  have hsq := tateZeta_add_sub_sq hq0 hq1 hu0 hu0 hu hu hu2
  obtain ⟨hsh1, hsh2⟩ := tateZeta_shift_coeffs hq0 hq1 hu0 hu0 hu hu hu2
  have htan : 2 * (2 * tateZeta u q - tateZeta (u * u) q) * tateShortY u q =
      3 * tateShortX u q ^ 2 + tateShortA q := by
    set S := tateZeta u q + tateZeta u q - tateZeta (u * u) q
    have hS : 2 * tateZeta u q - tateZeta (u * u) q = S := by dsimp only [S]; ring
    rw [hS]
    linear_combination (1 / 2 : K) * hsh2 + ((1 - 2 * S) / 2) * hsh1 +
      (tateShortX u q - tateShortX (u * u) q) * hsq
  refine ⟨htan, fun hy0 ↦ ?_⟩
  rw [hy0, mul_zero] at htan
  have hcub : tateShortX u q ^ 3 + tateShortA q * tateShortX u q + tateShortB q = 0 := by
    have hc := tateShortY_sq_eq_cubic hq0 hq1 hu0 hu
    rw [hy0, zero_pow (by norm_num)] at hc
    exact hc.symm
  exact tateShort_not_double_root hq0 hq1 hcub htan.symm

/-- **Analytic Tate Point Map `Kˣ → E_short(q)(K)`**:
Sends `u ∈ q^ℤ` to `0` and `u ∈ Kˣ \ q^ℤ` to `(tateShortX u q, tateShortY u q)`. -/
def tateShortPoint [DecidableEq K] {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (u : Kˣ) :
    (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.Point := by
  classical
  exact if h : ∃ m : ℤ, q ^ m * (u : K) = 1 then 0
    else Affine.Point.some (tateShortX (u : K) q) (tateShortY (u : K) q)
      (tateShortCurve_nonsingular hq0 hq1 u.ne_zero (fun m hm ↦ h ⟨m, hm⟩))

theorem tateShortPoint_of_pow [DecidableEq K] {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {u : Kˣ} (h : ∃ m : ℤ, q ^ m * (u : K) = 1) :
    tateShortPoint hq0 hq1 u = 0 := by
  unfold tateShortPoint
  split_ifs
  rfl

theorem tateShortPoint_of_not_pow [DecidableEq K] {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {u : Kˣ} (h : ∀ m : ℤ, q ^ m * (u : K) ≠ 1) :
    tateShortPoint hq0 hq1 u =
      Affine.Point.some (tateShortX (u : K) q) (tateShortY (u : K) q)
        (tateShortCurve_nonsingular hq0 hq1 u.ne_zero h) := by
  unfold tateShortPoint
  split_ifs with hex
  · obtain ⟨m, hm⟩ := hex
    exact (h m hm).elim
  · rfl

theorem tateShortPoint_eq_zero_iff [DecidableEq K] {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (u : Kˣ) :
    tateShortPoint hq0 hq1 u = 0 ↔ ∃ m : ℤ, q ^ m * (u : K) = 1 := by
  unfold tateShortPoint
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · constructor
    · intro h0; nomatch h0
    · intro hm; exact (h hm).elim

theorem tateShortPoint_zpow_mul [DecidableEq K] {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (m : ℤ) (u : Kˣ) :
    tateShortPoint hq0 hq1 ((Units.mk0 q (norm_pos_iff.mp hq0)) ^ m * u) =
      tateShortPoint hq0 hq1 u := by
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hiff : (∃ k : ℤ, q ^ k * (((Units.mk0 q hq_ne0) ^ m * u : Kˣ) : K) = 1) ↔
      (∃ k : ℤ, q ^ k * (u : K) = 1) := by
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k + m, ?_⟩
      rwa [zpow_add₀ hq_ne0, mul_assoc]
    · rintro ⟨k, hk⟩
      refine ⟨k - m, ?_⟩
      rwa [sub_eq_add_neg, zpow_add₀ hq_ne0, mul_assoc, ← mul_assoc (q ^ (-m)),
        zpow_neg, inv_mul_cancel₀ (zpow_ne_zero m hq_ne0), one_mul]
  by_cases hu : ∃ k : ℤ, q ^ k * (u : K) = 1
  · rw [tateShortPoint_of_pow hq0 hq1 (hiff.mpr hu), tateShortPoint_of_pow hq0 hq1 hu]
  · have hu' : ∀ k : ℤ, q ^ k * (u : K) ≠ 1 := fun k hk ↦ hu ⟨k, hk⟩
    have hmu' : ∀ k : ℤ, q ^ k * (((Units.mk0 q hq_ne0) ^ m * u : Kˣ) : K) ≠ 1 :=
      fun k hk ↦ hu (hiff.mp ⟨k, hk⟩)
    rw [tateShortPoint_of_not_pow hq0 hq1 hmu', tateShortPoint_of_not_pow hq0 hq1 hu']
    simp only [Affine.Point.some.injEq, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    exact ⟨tateShortX_zpow_mul hq_ne0 hq1 m, tateShortY_zpow_mul hq_ne0 hq1 m⟩

theorem tateShortPoint_inv [DecidableEq K] {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (u : Kˣ) :
    tateShortPoint hq0 hq1 u⁻¹ = -tateShortPoint hq0 hq1 u := by
  have hiff : (∃ m : ℤ, q ^ m * ((u⁻¹ : Kˣ) : K) = 1) ↔ (∃ m : ℤ, q ^ m * (u : K) = 1) := by
    simp only [Units.val_inv_eq_inv_val]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [zpow_neg]
      have h1 : q ^ m = (u : K) := (mul_inv_eq_one₀ u.ne_zero).mp hm
      rw [h1, inv_mul_cancel₀ u.ne_zero]
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [zpow_neg]
      have h1 : q ^ m = (u : K)⁻¹ := (mul_eq_one_iff_eq_inv₀ u.ne_zero).mp hm
      rw [h1, inv_inv, mul_inv_cancel₀ u.ne_zero]
  by_cases hu : ∃ m : ℤ, q ^ m * (u : K) = 1
  · rw [tateShortPoint_of_pow hq0 hq1 (hiff.mpr hu), tateShortPoint_of_pow hq0 hq1 hu, neg_zero]
  · have hu' : ∀ m : ℤ, q ^ m * (u : K) ≠ 1 := fun m hm ↦ hu ⟨m, hm⟩
    have hinv' : ∀ m : ℤ, q ^ m * ((u⁻¹ : Kˣ) : K) ≠ 1 := fun m hm ↦ hu (hiff.mp ⟨m, hm⟩)
    rw [tateShortPoint_of_not_pow hq0 hq1 hinv', tateShortPoint_of_not_pow hq0 hq1 hu',
      Affine.Point.neg_some, Affine.Point.some.injEq]
    simp only [Units.val_inv_eq_inv_val]
    refine ⟨tateShortX_inv (u : K) q, ?_⟩
    rw [tateShortY_inv hq1]
    simp [Affine.negY, shortWeierstrassCurve]

/-- **Main Analytic-to-Algebraic Group Homomorphism Theorem (`tateShortPoint_mul`)**:
For every non-archimedean complete field `K` (`[CharZero K]`) and `0 < ‖q‖ < 1`,
`tateShortPoint hq0 hq1 : Kˣ → Multiplicative (E_short(q)(K))` is a group homomorphism with kernel
`q^ℤ`: `tateShortPoint (u₁ * u₂) = tateShortPoint u₁ + tateShortPoint u₂`. -/
theorem tateShortPoint_mul [DecidableEq K] {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (u₁ u₂ : Kˣ) :
    tateShortPoint hq0 hq1 (u₁ * u₂) =
      tateShortPoint hq0 hq1 u₁ + tateShortPoint hq0 hq1 u₂ := by
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  let qU : Kˣ := Units.mk0 q hq_ne0
  by_cases h1 : ∃ m : ℤ, q ^ m * (u₁ : K) = 1
  · obtain ⟨m, hm⟩ := h1
    have hu₁_eq : u₁ = qU ^ (-m) := Units.ext (by
      simp only [qU, zpow_neg, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      exact (mul_eq_one_iff_eq_inv₀ (zpow_ne_zero m hq_ne0)).mp (by rwa [mul_comm]))
    rw [tateShortPoint_of_pow hq0 hq1 ⟨m, hm⟩, zero_add, hu₁_eq, tateShortPoint_zpow_mul]
  · by_cases h2 : ∃ m : ℤ, q ^ m * (u₂ : K) = 1
    · obtain ⟨m, hm⟩ := h2
      have hu₂_eq : u₂ = qU ^ (-m) := Units.ext (by
        simp only [qU, zpow_neg, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_mk0]
        exact (mul_eq_one_iff_eq_inv₀ (zpow_ne_zero m hq_ne0)).mp (by rwa [mul_comm]))
      rw [tateShortPoint_of_pow hq0 hq1 ⟨m, hm⟩, add_zero, mul_comm u₁ u₂,
        hu₂_eq, tateShortPoint_zpow_mul]
    · by_cases h12 : ∃ m : ℤ, q ^ m * ((u₁ * u₂ : Kˣ) : K) = 1
      · rw [tateShortPoint_of_pow hq0 hq1 h12]
        obtain ⟨m, hm⟩ := h12
        have hu₂_eq : u₂ = qU ^ (-m) * u₁⁻¹ := Units.ext (by
          simp only [qU, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
            Units.val_mk0, zpow_neg]
          rw [Units.val_mul] at hm
          have hqm_ne : q ^ m ≠ 0 := zpow_ne_zero m hq_ne0
          apply mul_left_cancel₀ (mul_ne_zero hqm_ne u₁.ne_zero)
          calc q ^ m * (u₁ : K) * (u₂ : K)
              = 1 := by linear_combination hm
            _ = (q ^ m * (q ^ m)⁻¹) * ((u₁ : K) * (u₁ : K)⁻¹) := by
                rw [mul_inv_cancel₀ hqm_ne, mul_inv_cancel₀ u₁.ne_zero, one_mul]
            _ = q ^ m * (u₁ : K) * ((q ^ m)⁻¹ * (u₁ : K)⁻¹) := by ring)
        rw [hu₂_eq, tateShortPoint_zpow_mul, tateShortPoint_inv, add_neg_cancel]
      · have hu₁ : ∀ m : ℤ, q ^ m * (u₁ : K) ≠ 1 := fun m hm ↦ h1 ⟨m, hm⟩
        have hu₂ : ∀ m : ℤ, q ^ m * (u₂ : K) ≠ 1 := fun m hm ↦ h2 ⟨m, hm⟩
        have h12' : ∀ m : ℤ, q ^ m * ((u₁ * u₂ : Kˣ) : K) ≠ 1 := fun m hm ↦ h12 ⟨m, hm⟩
        have hu₁₂ : ∀ m : ℤ, q ^ m * ((u₁ : K) * (u₂ : K)) ≠ 1 :=
          fun m hm ↦ h12 ⟨m, by simpa only [Units.val_mul] using hm⟩
        have hP₁ := tateShortPoint_of_not_pow hq0 hq1 hu₁
        have hP₂ := tateShortPoint_of_not_pow hq0 hq1 hu₂
        have hP₁₂ := tateShortPoint_of_not_pow hq0 hq1 h12'
        by_cases hx : tateShortX (u₁ : K) q = tateShortX (u₂ : K) q
        · rcases tateShortX_eq_of_eq hq0 hq1 u₁.ne_zero u₂.ne_zero hu₁ hu₂ hx with
            ⟨m, hm⟩ | ⟨m, hm⟩
          · have hu₂_eq : u₂ = qU ^ m * u₁ := Units.ext (by
              simp only [qU, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
              rw [← mul_assoc] at hm
              exact ((mul_inv_eq_one₀ u₂.ne_zero).mp hm).symm)
            have hcomm : u₁ * (qU ^ m * u₁) = qU ^ m * (u₁ * u₁) := Units.ext (by
              simp only [qU, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
              ring)
            rw [hu₂_eq, hcomm, tateShortPoint_zpow_mul, tateShortPoint_zpow_mul]
            have hu11' : ∀ k : ℤ, q ^ k * ((u₁ * u₁ : Kˣ) : K) ≠ 1 := by
              intro k hk
              apply hu₁₂ (k - m)
              rw [hu₂_eq]
              simp only [qU, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0] at hk ⊢
              rw [sub_eq_add_neg, zpow_add₀ hq_ne0]
              calc (q ^ k * q ^ (-m)) * ((u₁ : K) * (q ^ m * (u₁ : K)))
                  = q ^ k * (q ^ (-m) * q ^ m) * ((u₁ : K) * (u₁ : K)) := by ring
                _ = q ^ k * ((u₁ : K) * (u₁ : K)) := by
                    rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero m hq_ne0), mul_one]
                _ = 1 := hk
            have hu11 : ∀ k : ℤ, q ^ k * ((u₁ : K) * (u₁ : K)) ≠ 1 := hu11'
            have hP₁₁ := tateShortPoint_of_not_pow hq0 hq1 hu11'
            obtain ⟨htan, hy_ne0⟩ := tateZeta_tangent_slope hq0 hq1 u₁.ne_zero hu₁ hu11
            have hy_ne_neg : tateShortY (u₁ : K) q ≠
                (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.negY
                  (tateShortX (u₁ : K) q) (tateShortY (u₁ : K) q) := by
              simp only [Affine.negY, shortWeierstrassCurve, zero_mul, sub_zero]
              intro heq
              apply hy_ne0
              linear_combination (1 / 2 : K) * heq
            rw [hP₁₁, hP₁, Affine.Point.add_self_of_Y_ne hy_ne_neg, Affine.Point.some.injEq]
            simp only [Units.val_mul]
            have h2y_ne0 : 2 * tateShortY (u₁ : K) q ≠ 0 := mul_ne_zero (by norm_num) hy_ne0
            have hsl : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.slope
                (tateShortX (u₁ : K) q) (tateShortX (u₁ : K) q)
                (tateShortY (u₁ : K) q) (tateShortY (u₁ : K) q) =
                2 * tateZeta (u₁ : K) q - tateZeta ((u₁ : K) * (u₁ : K)) q := by
              rw [Affine.slope_of_Y_ne rfl hy_ne_neg]
              dsimp [Affine.negY, shortWeierstrassCurve]
              have hden : tateShortY (u₁ : K) q -
                  (-tateShortY (u₁ : K) q - 0 * tateShortX (u₁ : K) q - 0) ≠ 0 := by
                intro h0; apply h2y_ne0; linear_combination h0
              rw [div_eq_iff hden]
              linear_combination -htan
            have hsq := tateZeta_add_sub_sq hq0 hq1 u₁.ne_zero u₁.ne_zero hu₁ hu₁ hu11
            have hsh1 := (tateZeta_shift_coeffs hq0 hq1 u₁.ne_zero u₁.ne_zero hu₁ hu₁ hu11).1
            rw [hsl]
            dsimp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, shortWeierstrassCurve]
            refine ⟨?_, ?_⟩
            · linear_combination -hsq
            · linear_combination -hsh1 +
                (2 * tateZeta (u₁ : K) q - tateZeta ((u₁ : K) * (u₁ : K)) q) * hsq
          · exact (hu₁₂ m hm).elim
        · rw [hP₁₂, hP₁, hP₂, Affine.Point.add_of_X_ne hx, Affine.Point.some.injEq]
          simp only [Units.val_mul]
          have hsub_ne : tateShortX (u₁ : K) q - tateShortX (u₂ : K) q ≠ 0 := sub_ne_zero.mpr hx
          have hch := tateZeta_chord_slope hq0 hq1 u₁.ne_zero u₂.ne_zero hu₁ hu₂ hu₁₂
          have hsl : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.slope
              (tateShortX (u₁ : K) q) (tateShortX (u₂ : K) q)
              (tateShortY (u₁ : K) q) (tateShortY (u₂ : K) q) =
              tateZeta (u₁ : K) q + tateZeta (u₂ : K) q -
                tateZeta ((u₁ : K) * (u₂ : K)) q := by
            rw [Affine.slope_of_X_ne hx, div_eq_iff hsub_ne]
            exact hch.symm
          have hsq := tateZeta_add_sub_sq hq0 hq1 u₁.ne_zero u₂.ne_zero hu₁ hu₂ hu₁₂
          have hsh1 := (tateZeta_shift_coeffs hq0 hq1 u₁.ne_zero u₂.ne_zero hu₁ hu₂ hu₁₂).1
          rw [hsl]
          dsimp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, shortWeierstrassCurve]
          refine ⟨?_, ?_⟩
          · linear_combination -hsq
          · linear_combination -hsh1 +
              (tateZeta (u₁ : K) q + tateZeta (u₂ : K) q -
                tateZeta ((u₁ : K) * (u₂ : K)) q) * hsq

end TateTaylorAndGroupLaw

/-! ### 4.2 Étale `μ_ℓ` and Multiplicative `⟨q⟩` Vélu Isogenies and Exact `E_q(K)[ℓ]` Classification -/

section LocalMuAndPeriodVeluIsogenies

open scoped BigOperators

section UniversalVeluOrbitSum

variable {K : Type*} [Field K] [DecidableEq K]

theorem oddOrderSubgroup_fiber_eq_pair {A B : K}
    {G : Finset (shortWeierstrassCurve A B).toAffine.Point}
    (hG : IsOddOrderFiniteSubgroup G) {a : K} (ha : a ∈ veluXCoordSet G) :
    ∃ (b : K) (hns : (shortWeierstrassCurve A B).toAffine.Nonsingular a b),
      let Q := Affine.Point.some a b hns
      Q ≠ -Q ∧
        {R ∈ G.erase 0 | shortPointX R = a} = ({Q, -Q} : Finset _) := by
  obtain ⟨Q, hQ_er, hQx⟩ := Finset.mem_image.mp ha
  have hQ_ne0 : Q ≠ 0 := (Finset.mem_erase.mp hQ_er).1
  have hQ_G : Q ∈ G := (Finset.mem_erase.mp hQ_er).2
  cases Q with
  | zero => exact (hQ_ne0 rfl).elim
  | some a' b hns =>
    dsimp only [shortPointX] at hQx
    subst hQx
    have hne_neg : Affine.Point.some a' b hns ≠ -Affine.Point.some a' b hns :=
      hG.ne_neg_of_ne_zero hQ_G hQ_ne0
    refine ⟨b, hns, hne_neg, ?_⟩
    ext R
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hR0, _⟩, hRx⟩
      cases R with
      | zero => exact (hR0 rfl).elim
      | some rx ry hnsR =>
        dsimp only [shortPointX] at hRx
        subst hRx
        exact shortPoint_eq_or_eq_neg_of_same_x hnsR hns
    · rintro (rfl | rfl)
      · exact ⟨⟨hQ_ne0, hQ_G⟩, rfl⟩
      · refine ⟨⟨?_, hG.neg_mem hQ_G⟩, ?_⟩
        · intro h0
          apply hQ_ne0
          simpa using congrArg Neg.neg h0
        · rw [Affine.Point.neg_some]
          rfl

theorem veluXCoordSet_card_mul_two_add_one {A B : K}
    {G : Finset (shortWeierstrassCurve A B).toAffine.Point}
    (hG : IsOddOrderFiniteSubgroup G) :
    2 * (veluXCoordSet G).card + 1 = G.card := by
  have hmaps : ∀ Q ∈ G.erase 0, shortPointX Q ∈ veluXCoordSet G :=
    fun Q hQ ↦ Finset.mem_image_of_mem shortPointX hQ
  have hcard_fb := Finset.card_eq_sum_card_fiberwise hmaps
  have hcard_er : (G.erase 0).card = ∑ a ∈ veluXCoordSet G, 2 := by
    rw [hcard_fb]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨b, hns, hne_neg, hfib⟩ := oddOrderSubgroup_fiber_eq_pair hG ha
    rw [hfib, Finset.card_pair hne_neg]
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at hcard_er
  have hG_er : (G.erase 0).card + 1 = G.card := Finset.card_erase_add_one hG.zero_mem
  omega

end UniversalVeluOrbitSum

section TatePrimeIsogeniesAndTorsion

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
/-- Degree-2 linear polynomial vanishing along `t = q ^ k` (`0 < ‖q‖ < 1`). -/
theorem ultrametric_deg2_zero {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (c₀ c₁ c₂ : K) (M : ℝ)
    (h : ∀ᶠ k : ℕ in atTop,
      ‖c₀ + c₁ * (q ^ k) + c₂ * (q ^ k) ^ 2‖ ≤ M * ‖q ^ k‖ ^ 3) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  let c : ℕ → K := fun j ↦
    if j = 0 then c₀ else if j = 1 then c₁ else if j = 2 then c₂ else 0
  let R : K → K := fun t ↦ -(c₀ + c₁ * t + c₂ * t ^ 2)
  have hall := ultrametric_poly_coeff_zero hq0 hq1 2 c R M
    (Filter.Eventually.of_forall fun k ↦ by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      dsimp only [c, R]; norm_num)
    (by
      filter_upwards [h] with k hk
      dsimp only [R]; rwa [norm_neg])
  exact ⟨by simpa [c] using hall 0 (by omega),
    by simpa [c] using hall 1 (by omega),
    by simpa [c] using hall 2 (by omega)⟩

omit [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem zeta_pow_ne_one_of_prime {F : Type*} [Field F] {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    {ζ : F} (hζ_pow : ζ ^ ℓ = 1) (hζ_ne1 : ζ ≠ 1) {k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < ℓ) :
    ζ ^ k ≠ 1 := by
  intro h1
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow hℓ.ne_zero] at hζ_pow; exact zero_ne_one hζ_pow
  have hcop : Nat.Coprime ℓ k :=
    (hℓ.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hk_lt)
  have hbez : ((Nat.gcd ℓ k : ℕ) : ℤ) = (ℓ : ℤ) * Nat.gcdA ℓ k + (k : ℤ) * Nat.gcdB ℓ k :=
    Nat.gcd_eq_gcd_ab ℓ k
  rw [hcop.gcd_eq_one] at hbez
  let ζU : Fˣ := Units.mk0 ζ hζ0
  have hpowℓ : ζU ^ (ℓ : ℤ) = 1 := by
    rw [zpow_natCast]; exact Units.ext (by simpa [ζU] using hζ_pow)
  have hpowk : ζU ^ (k : ℤ) = 1 := by
    rw [zpow_natCast]; exact Units.ext (by simpa [ζU] using h1)
  have hU1 : ζU = 1 := by
    calc ζU = ζU ^ (1 : ℤ) := (zpow_one ζU).symm
      _ = ζU ^ ((ℓ : ℤ) * Nat.gcdA ℓ k + (k : ℤ) * Nat.gcdB ℓ k) := by
          simpa using congrArg (fun m : ℤ ↦ ζU ^ m) hbez
      _ = (ζU ^ (ℓ : ℤ)) ^ Nat.gcdA ℓ k * (ζU ^ (k : ℤ)) ^ Nat.gcdB ℓ k := by
          rw [zpow_add, zpow_mul, zpow_mul]
      _ = 1 := by rw [hpowℓ, hpowk, one_zpow, one_zpow, one_mul]
  exact hζ_ne1 (congrArg Units.val hU1)

omit [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem zeta_pow_injOn_range {F : Type*} [Field F] {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    {ζ : F} (hζ_pow : ζ ^ ℓ = 1) (hζ_ne1 : ζ ≠ 1)
    {i j : ℕ} (hi : i < ℓ) (hj : j < ℓ) (hij : ζ ^ i = ζ ^ j) : i = j := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow hℓ.ne_zero] at hζ_pow; exact zero_ne_one hζ_pow
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : ζ ^ (j - i) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero i hζ0)
      rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one]
      exact hij.symm
    exact zeta_pow_ne_one_of_prime hℓ hζ_pow hζ_ne1 (by omega) (by omega) hsub
  · have hsub : ζ ^ (i - j) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero j hζ0)
      rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one]
      exact hij
    exact zeta_pow_ne_one_of_prime hℓ hζ_pow hζ_ne1 (by omega) (by omega) hsub

omit [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
/-- Cyclotomic factorization `∏_{k = 0}^{ℓ - 1} (1 - ζ^k X) = 1 - X^ℓ` over any field `F`! -/
theorem prod_one_sub_zeta_pow_mul_X {F : Type*} [Field F] [DecidableEq F]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {ζ : F} (hζ_pow : ζ ^ ℓ = 1) (hζ_ne1 : ζ ≠ 1) :
    (∏ k ∈ Finset.range ℓ, ((1 : F[X]) - C (ζ ^ k) * X)) = 1 - X ^ ℓ := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow hℓ.ne_zero] at hζ_pow; exact zero_ne_one hζ_pow
  set P : F[X] := ∏ k ∈ Finset.range ℓ, ((1 : F[X]) - C (ζ ^ k) * X)
  set Q : F[X] := 1 - X ^ ℓ
  have hP_deg : P.natDegree ≤ ℓ := by
    refine (Polynomial.natDegree_prod_le (Finset.range ℓ) _).trans ?_
    refine (Finset.sum_le_sum fun k _ ↦
      (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_C_mul_X_le _ 1 le_rfl))).trans ?_
    simp
  have hQ_deg : Q.natDegree ≤ ℓ :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by rw [natDegree_X_pow]))
  have hPQ_deg : (P - Q).natDegree ≤ ℓ := (natDegree_sub_le P Q).trans (max_le hP_deg hQ_deg)
  by_contra hne
  have hPQ_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset F := (Finset.range ℓ).image (fun k : ℕ ↦ (ζ ^ k)⁻¹)
  have h0_not_S : (0 : F) ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_range]
    rintro ⟨k, _, hk0⟩
    exact inv_ne_zero (pow_ne_zero k hζ0) hk0
  have hS_card : S.card = ℓ := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range ℓ
    · intro i hi j hj hij
      exact zeta_pow_injOn_range hℓ hζ_pow hζ_ne1
        (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (inv_injective hij)
  let R : Finset F := insert 0 S
  have hR_card : R.card = ℓ + 1 := by
    rw [Finset.card_insert_of_notMem h0_not_S, hS_card]
  have hR_sub : R ⊆ (P - Q).roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, mem_roots hPQ_ne, IsRoot.def, eval_sub, sub_eq_zero]
    rcases Finset.mem_insert.mp hr with rfl | hrS
    · dsimp only [P, Q]
      rw [eval_prod]
      simp [zero_pow hℓ.ne_zero]
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hrS
      have hP0 : P.eval ((ζ ^ k)⁻¹) = 0 := by
        dsimp only [P]
        rw [eval_prod]
        refine Finset.prod_eq_zero hk ?_
        simp [mul_inv_cancel₀ (pow_ne_zero k hζ0)]
      have hQ0 : Q.eval ((ζ ^ k)⁻¹) = 0 := by
        have h1 : ((ζ ^ k)⁻¹) ^ ℓ = 1 := by
          rw [inv_pow, ← pow_mul, mul_comm k ℓ, pow_mul, hζ_pow, one_pow, inv_one]
        simp [Q, h1]
      rw [hP0, hQ0]
  have hcard_le : R.card ≤ ℓ :=
    (Finset.card_le_card hR_sub).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' (P - Q)).trans hPQ_deg))
  omega

omit [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem derivative_finset_prod {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (f : ι → R[X]) :
    (∏ i ∈ s, f i).derivative =
      ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * (f i).derivative := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert (fun hm ↦ ha (Finset.mem_of_mem_erase hm))]
      ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
/-- Exact `μ_ℓ` orbit sum of `tateZetaKernel`:
for `v^ℓ ≠ 1`, `∑_{k = 0}^{ℓ - 1} (ζ^k v)/(1 - ζ^k v) = ℓ · v^ℓ / (1 - v^ℓ)`. -/
theorem sum_tateZetaKernel_zeta_mul [DecidableEq K]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {ζ : K} (hζ_pow : ζ ^ ℓ = 1) (hζ_ne1 : ζ ≠ 1)
    {v : K} (hv : v ^ ℓ ≠ 1) :
    (∑ k ∈ Finset.range ℓ, tateZetaKernel (ζ ^ k * v)) = (ℓ : K) * tateZetaKernel (v ^ ℓ) := by
  have h1mvℓ : (1 : K) - v ^ ℓ ≠ 0 := sub_ne_zero.mpr hv.symm
  have hpoly := prod_one_sub_zeta_pow_mul_X hℓ hζ_pow hζ_ne1
  have hev_prod : (∏ k ∈ Finset.range ℓ, ((1 : K) - ζ ^ k * v)) = 1 - v ^ ℓ := by
    have he := congrArg (fun p : K[X] ↦ p.eval v) hpoly
    simpa [eval_prod] using he
  have hfac_ne : ∀ k ∈ Finset.range ℓ, (1 : K) - ζ ^ k * v ≠ 0 := fun k hk h0 ↦
    h1mvℓ (hev_prod ▸ Finset.prod_eq_zero hk h0)
  have hderiv := congrArg Polynomial.derivative hpoly
  rw [derivative_finset_prod] at hderiv
  have hev_d := congrArg (fun p : K[X] ↦ p.eval v) hderiv
  have hlhs : (∑ i ∈ Finset.range ℓ,
      (∏ j ∈ (Finset.range ℓ).erase i, ((1 : K[X]) - C (ζ ^ j) * X)) *
        ((1 : K[X]) - C (ζ ^ i) * X).derivative).eval v =
      -(1 - v ^ ℓ) * ∑ i ∈ Finset.range ℓ, (ζ ^ i / (1 - ζ ^ i * v)) := by
    rw [eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hderiv_i : ((1 : K[X]) - C (ζ ^ i) * X).derivative = -C (ζ ^ i) := by
      rw [derivative_sub, derivative_one, derivative_C_mul_X, zero_sub]
    rw [hderiv_i, eval_mul, eval_neg, eval_C, eval_prod]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    have hmul_er := Finset.mul_prod_erase (Finset.range ℓ) (fun j ↦ (1 : K) - ζ ^ j * v) hi
    rw [hev_prod] at hmul_er
    have her_eq : (∏ j ∈ (Finset.range ℓ).erase i, ((1 : K) - ζ ^ j * v)) =
        (1 - v ^ ℓ) / (1 - ζ ^ i * v) := by
      rw [eq_div_iff (hfac_ne i hi), mul_comm]
      exact hmul_er
    rw [her_eq]
    ring
  have hrhs : ((1 : K[X]) - X ^ ℓ).derivative.eval v = -(ℓ : K) * v ^ (ℓ - 1) := by
    rw [derivative_sub, derivative_one, derivative_X_pow, zero_sub, eval_neg, eval_mul,
      eval_C, eval_pow, eval_X]
    ring
  rw [hlhs, hrhs] at hev_d
  have hmul_v := congrArg (fun x : K ↦ -(v * x) / (1 - v ^ ℓ)) hev_d
  have hlhs2 : -(v * (-(1 - v ^ ℓ) * ∑ i ∈ Finset.range ℓ, (ζ ^ i / (1 - ζ ^ i * v)))) /
      (1 - v ^ ℓ) = ∑ i ∈ Finset.range ℓ, tateZetaKernel (ζ ^ i * v) := by
    have h1 : -(v * (-(1 - v ^ ℓ) * ∑ i ∈ Finset.range ℓ, (ζ ^ i / (1 - ζ ^ i * v)))) /
        (1 - v ^ ℓ) = v * ∑ i ∈ Finset.range ℓ, (ζ ^ i / (1 - ζ ^ i * v)) := by
      field_simp [h1mvℓ]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold tateZetaKernel
    ring
  have hrhs2 : -(v * (-(ℓ : K) * v ^ (ℓ - 1))) / (1 - v ^ ℓ) =
      (ℓ : K) * tateZetaKernel (v ^ ℓ) := by
    have hv_pow : v * v ^ (ℓ - 1) = v ^ ℓ := by
      have hℓ1 : 1 ≤ ℓ := hℓ.one_lt.le
      rw [← pow_succ', Nat.sub_add_cancel hℓ1]
    unfold tateZetaKernel
    calc -(v * (-(ℓ : K) * v ^ (ℓ - 1))) / (1 - v ^ ℓ)
        = (ℓ : K) * (v * v ^ (ℓ - 1)) / (1 - v ^ ℓ) := by ring
      _ = (ℓ : K) * (v ^ ℓ / (1 - v ^ ℓ)) := by rw [hv_pow, mul_div_assoc]
  rwa [hlhs2, hrhs2] at hmul_v

/-- **Exact `μ_ℓ` Orbit Sum of `tateZeta`**:
For `‖q‖ < 1`, any prime `ℓ`, any nontrivial `ℓ`-th root of unity `ζ`, and any `v ∈ K` with
`v ≠ 0` and `∀ m : ℤ, (q ^ ℓ) ^ m * v ^ ℓ ≠ 1`,
`∑_{k = 0}^{ℓ - 1} tateZeta (ζ^k * v) q = ℓ * tateZeta (v^ℓ) (q^ℓ)`. -/
theorem sum_tateZeta_zeta_mul [DecidableEq K] {q : K} (hq1 : ‖q‖ < 1)
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {ζ : K} (hζ_pow : ζ ^ ℓ = 1) (hζ_ne1 : ζ ≠ 1)
    {v : K} (hv0 : v ≠ 0) (hv_not_pow : ∀ m : ℤ, (q ^ ℓ) ^ m * v ^ ℓ ≠ 1) :
    (∑ k ∈ Finset.range ℓ, tateZeta (ζ ^ k * v) q) =
      (ℓ : K) * tateZeta (v ^ ℓ) (q ^ ℓ) := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow hℓ.ne_zero] at hζ_pow; exact zero_ne_one hζ_pow
  have hvℓ_ne1 : v ^ ℓ ≠ 1 := by simpa using hv_not_pow 0
  have hζinv_pow : (ζ⁻¹) ^ ℓ = 1 := by rw [inv_pow, hζ_pow, inv_one]
  have hζinv_ne1 : ζ⁻¹ ≠ 1 := fun h ↦ hζ_ne1 (inv_eq_one.mp h)
  unfold tateZeta
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_tateZetaKernel_zeta_mul hℓ hζ_pow hζ_ne1 hvℓ_ne1,
    ← Summable.tsum_finsetSum (fun k _ ↦
      (summable_tateZetaKernel_shift hq1 (ζ ^ k * v)).sub
        (summable_tateZetaKernel_shift hq1 (ζ ^ k * v)⁻¹))]
  have htsum : (∑' n : ℕ, ∑ k ∈ Finset.range ℓ,
      (tateZetaKernel (q ^ (n + 1) * (ζ ^ k * v)) -
        tateZetaKernel (q ^ (n + 1) * (ζ ^ k * v)⁻¹))) =
      (ℓ : K) * ∑' n : ℕ, (tateZetaKernel ((q ^ ℓ) ^ (n + 1) * v ^ ℓ) -
        tateZetaKernel ((q ^ ℓ) ^ (n + 1) * (v ^ ℓ)⁻¹)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [Finset.sum_sub_distrib]
    have hpos_arg : ∀ k : ℕ, q ^ (n + 1) * (ζ ^ k * v) = ζ ^ k * (q ^ (n + 1) * v) :=
      fun _ ↦ by ring
    have hneg_arg : ∀ k : ℕ, q ^ (n + 1) * (ζ ^ k * v)⁻¹ = (ζ⁻¹) ^ k * (q ^ (n + 1) * v⁻¹) :=
      fun k ↦ by rw [mul_inv, inv_pow]; ring
    simp_rw [hpos_arg, hneg_arg]
    have hpos_ne1 : (q ^ (n + 1) * v) ^ ℓ ≠ 1 := by
      rw [mul_pow, ← pow_mul, mul_comm (n + 1) ℓ, pow_mul]
      simpa only [zpow_natCast] using hv_not_pow ((n + 1 : ℕ) : ℤ)
    have hneg_ne1 : (q ^ (n + 1) * v⁻¹) ^ ℓ ≠ 1 := by
      intro h1
      rw [mul_pow, inv_pow, ← pow_mul, mul_comm (n + 1) ℓ, pow_mul] at h1
      apply hv_not_pow (Int.negSucc n)
      rw [zpow_negSucc]
      have hvn0 : v ^ ℓ ≠ 0 := pow_ne_zero ℓ hv0
      have h2 := congrArg (fun x : K ↦ ((q ^ ℓ) ^ (n + 1))⁻¹ * (x * v ^ ℓ)) h1
      have hqℓ_ne0 : (q ^ ℓ) ^ (n + 1) ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at h1; exact zero_ne_one h1
      rw [mul_assoc, inv_mul_cancel₀ hvn0, mul_one, inv_mul_cancel₀ hqℓ_ne0, one_mul] at h2
      exact h2.symm
    rw [sum_tateZetaKernel_zeta_mul hℓ hζ_pow hζ_ne1 hpos_ne1,
      sum_tateZetaKernel_zeta_mul hℓ hζinv_pow hζinv_ne1 hneg_ne1]
    have hp1 : (q ^ (n + 1) * v) ^ ℓ = (q ^ ℓ) ^ (n + 1) * v ^ ℓ := by
      rw [mul_pow, ← pow_mul, mul_comm (n + 1) ℓ, pow_mul]
    have hp2 : (q ^ (n + 1) * v⁻¹) ^ ℓ = (q ^ ℓ) ^ (n + 1) * (v ^ ℓ)⁻¹ := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_comm (n + 1) ℓ, pow_mul]
    rw [hp1, hp2, mul_sub]
  rw [htsum]
  ring

omit [CharZero K] in
/-- Ultrametric series splitting modulo `ℓ > 0`:
`∑' m : ℕ, f m = ∑ k ∈ Finset.range ℓ, ∑' n : ℕ, f (ℓ * n + k)`. -/
theorem tsum_mod_split {f : ℕ → K} (hf : Summable f) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (∑' m : ℕ, f m) = ∑ k ∈ Finset.range ℓ, ∑' n : ℕ, f (ℓ * n + k) := by
  have hf_zero : Tendsto f atTop (𝓝 0) := by
    rwa [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop] at hf
  have hsub_sum : ∀ k : ℕ, Summable (fun n : ℕ ↦ f (ℓ * n + k)) := fun k ↦ by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
    refine hf_zero.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ ?_⟩)
    calc b ≤ 1 * n := by simpa using hn
      _ ≤ ℓ * n := Nat.mul_le_mul_right n hℓ
      _ ≤ ℓ * n + k := Nat.le_add_right _ _
  have hfin : ∀ N : ℕ,
      (∑ m ∈ Finset.range (ℓ * N), f m) =
        ∑ k ∈ Finset.range ℓ, ∑ n ∈ Finset.range N, f (ℓ * n + k) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_range_succ _ N).symm
  have hlim_lhs : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (ℓ * N), f m)
      atTop (𝓝 (∑' m : ℕ, f m)) :=
    hf.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦
      (by simpa using hn : b ≤ 1 * n).trans (Nat.mul_le_mul_right n hℓ)⟩)
  have hlim_rhs : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range ℓ, ∑ n ∈ Finset.range N, f (ℓ * n + k))
      atTop (𝓝 (∑ k ∈ Finset.range ℓ, ∑' n : ℕ, f (ℓ * n + k))) :=
    tendsto_finsetSum (Finset.range ℓ) fun k _ ↦ (hsub_sum k).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun N ↦ (hfin N).symm)

/-- **Exact Dual `⟨q⟩`-Orbit Sum of `tateZeta` on `E_short(q^ℓ)`**:
For `q ≠ 0`, `‖q‖ < 1`, and `1 ≤ ℓ`,
`∑_{k = 0}^{ℓ - 1} tateZeta (q^k * w) (q^ℓ) = tateZeta w q + ((ℓ : K) - 1) / 2`. -/
theorem sum_tateZeta_q_pow_mul {q : K} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (w : K) :
    (∑ k ∈ Finset.range ℓ, tateZeta (q ^ k * w) (q ^ ℓ)) =
      tateZeta w q + ((ℓ : K) - 1) / 2 := by
  have hqℓ1 : ‖q ^ ℓ‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 hℓ.ne'
  -- Positive series `g_pos m = tateZetaKernel (q ^ m * w)`:
  let g_pos : ℕ → K := fun m ↦ tateZetaKernel (q ^ m * w)
  have hg_pos_shift : Summable (fun m : ℕ ↦ g_pos (m + 1)) :=
    summable_tateZetaKernel_shift hq1 w
  have hg_pos_sum : Summable g_pos := (summable_nat_add_iff 1).mp hg_pos_shift
  have hpos_split : tateZetaKernel w + (∑' m : ℕ, tateZetaKernel (q ^ (m + 1) * w)) =
      ∑ k ∈ Finset.range ℓ,
        (tateZetaKernel (q ^ k * w) +
          ∑' n : ℕ, tateZetaKernel ((q ^ ℓ) ^ (n + 1) * (q ^ k * w))) := by
    have h0 : tateZetaKernel w + (∑' m : ℕ, tateZetaKernel (q ^ (m + 1) * w)) =
        ∑' m : ℕ, g_pos m := by
      have hp := tsum_eq_zero_add_of_summable (f := g_pos) hg_pos_shift
      simpa [g_pos] using hp.symm
    rw [h0, tsum_mod_split hg_pos_sum hℓ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub_shift : Summable (fun n : ℕ ↦ g_pos (ℓ * (n + 1) + k)) := by
      have heq : (fun n : ℕ ↦ g_pos (ℓ * (n + 1) + k)) =
          (fun n : ℕ ↦ tateZetaKernel ((q ^ ℓ) ^ (n + 1) * (q ^ k * w))) := by
        ext n; dsimp only [g_pos]; congr 1; rw [pow_add, pow_mul]; ring
      rw [heq]; exact summable_tateZetaKernel_shift hqℓ1 (q ^ k * w)
    rw [tsum_eq_zero_add_of_summable (f := fun n ↦ g_pos (ℓ * n + k)) hsub_shift]
    dsimp only [g_pos]
    rw [Nat.mul_zero, zero_add]
    congr 1
    refine tsum_congr fun n ↦ ?_
    congr 1; rw [pow_add, pow_mul]; ring
  -- Negative series `g_neg m = tateZetaKernel (q ^ (m + 1) * w⁻¹)`:
  let g_neg : ℕ → K := fun m ↦ tateZetaKernel (q ^ (m + 1) * w⁻¹)
  have hg_neg_sum : Summable g_neg := summable_tateZetaKernel_shift hq1 w⁻¹
  have hneg_split : (∑' m : ℕ, tateZetaKernel (q ^ (m + 1) * w⁻¹)) =
      ∑ k ∈ Finset.range ℓ, ∑' n : ℕ, tateZetaKernel ((q ^ ℓ) ^ (n + 1) * (q ^ k * w)⁻¹) := by
    change (∑' m : ℕ, g_neg m) = _
    rw [tsum_mod_split hg_neg_sum hℓ, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < ℓ := Finset.mem_range.mp hk
    refine tsum_congr fun n ↦ ?_
    dsimp only [g_neg]
    congr 1
    have hmul_succ : ℓ * (n + 1) = ℓ * n + ℓ := Nat.mul_succ ℓ n
    have hexp : ℓ * n + (ℓ - 1 - k) + 1 = ℓ * (n + 1) - k := by omega
    have hle : k ≤ ℓ * (n + 1) := by omega
    rw [hexp, mul_inv]
    apply mul_right_cancel₀ (show q ^ k ≠ 0 from pow_ne_zero k hq0)
    calc q ^ (ℓ * (n + 1) - k) * w⁻¹ * q ^ k
        = (q ^ (ℓ * (n + 1) - k) * q ^ k) * w⁻¹ := by ring
      _ = q ^ (ℓ * (n + 1)) * w⁻¹ := by rw [← pow_add, Nat.sub_add_cancel hle]
      _ = (q ^ ℓ) ^ (n + 1) * ((q ^ k)⁻¹ * q ^ k) * w⁻¹ := by
          rw [pow_mul, inv_mul_cancel₀ (pow_ne_zero k hq0), mul_one]
      _ = (q ^ ℓ) ^ (n + 1) * ((q ^ k)⁻¹ * w⁻¹) * q ^ k := by ring
  -- Combine both halves:
  unfold tateZeta
  have hsum_split :
      (∑ k ∈ Finset.range ℓ,
        ((1 / 2 : K) + tateZetaKernel (q ^ k * w) +
          ∑' n : ℕ, (tateZetaKernel ((q ^ ℓ) ^ (n + 1) * (q ^ k * w)) -
            tateZetaKernel ((q ^ ℓ) ^ (n + 1) * (q ^ k * w)⁻¹)))) =
      (∑ k ∈ Finset.range ℓ, (1 / 2 : K)) +
        (∑ k ∈ Finset.range ℓ,
          (tateZetaKernel (q ^ k * w) +
            ∑' n : ℕ, tateZetaKernel ((q ^ ℓ) ^ (n + 1) * (q ^ k * w)))) -
        (∑ k ∈ Finset.range ℓ,
          ∑' n : ℕ, tateZetaKernel ((q ^ ℓ) ^ (n + 1) * (q ^ k * w)⁻¹)) := by
    have hassoc : ∀ k : ℕ,
        (1 / 2 : K) + tateZetaKernel (q ^ k * w) +
          (∑' n : ℕ, (tateZetaKernel ((q ^ ℓ) ^ (n + 1) * (q ^ k * w)) -
            tateZetaKernel ((q ^ ℓ) ^ (n + 1) * (q ^ k * w)⁻¹))) =
        (1 / 2 : K) + (tateZetaKernel (q ^ k * w) +
          ∑' n : ℕ, tateZetaKernel ((q ^ ℓ) ^ (n + 1) * (q ^ k * w))) -
          ∑' n : ℕ, tateZetaKernel ((q ^ ℓ) ^ (n + 1) * (q ^ k * w)⁻¹) := fun k ↦ by
      rw [(summable_tateZetaKernel_shift hqℓ1 (q ^ k * w)).tsum_sub
        (summable_tateZetaKernel_shift hqℓ1 (q ^ k * w)⁻¹)]
      ring
    simp_rw [hassoc]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsum_split, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← hpos_split, ← hneg_split,
    (summable_tateZetaKernel_shift hq1 w).tsum_sub (summable_tateZetaKernel_shift hq1 w⁻¹)]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem choose_two_three_cast_identities (m : ℕ) :
    2 * ((m.choose 2 : ℕ) : K) = (m : K) * ((m : K) - 1) ∧
      6 * ((m.choose 3 : ℕ) : K) = (m : K) * ((m : K) - 1) * ((m : K) - 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hc2 : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
    have hc3 : (m + 1).choose 3 = m.choose 2 + m.choose 3 := Nat.choose_succ_succ m 2
    rw [hc2, hc3, Nat.choose_one_right]
    push_cast
    exact ⟨by linear_combination ih.1, by linear_combination 3 * ih.1 + ih.2⟩

omit [CompleteSpace K] [CharZero K] in
/-- Ultrametric degree-3 binomial approximation valid for all residue characteristics (including
`2` and `3`): for `‖t‖ ≤ 1` and all `m : ℕ`,
`‖(1 + t)^m - (1 + m t + C(m, 2) t² + C(m, 3) t³)‖ ≤ ‖t‖⁴`. -/
theorem norm_one_add_pow_sub_cubic_le (m : ℕ) {t : K} (ht : ‖t‖ ≤ 1) :
    ‖((1 : K) + t) ^ m -
      (1 + (m : K) * t + ((m.choose 2 : ℕ) : K) * t ^ 2 +
        ((m.choose 3 : ℕ) : K) * t ^ 3)‖ ≤ ‖t‖ ^ 4 := by
  have h1pt : ‖(1 : K) + t‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max 1 t).trans (by rw [norm_one]; exact max_le le_rfl ht)
  induction m with
  | zero => simp [pow_nonneg (norm_nonneg t) 4]
  | succ m ih =>
    have hc2 : (m + 1).choose 2 = m + m.choose 2 := by
      simpa [Nat.choose_one_right] using Nat.choose_succ_succ m 1
    have hc3 : (m + 1).choose 3 = m.choose 2 + m.choose 3 := Nat.choose_succ_succ m 2
    have hsplit : ((1 : K) + t) ^ (m + 1) -
        (1 + ((m + 1 : ℕ) : K) * t + (((m + 1).choose 2 : ℕ) : K) * t ^ 2 +
          (((m + 1).choose 3 : ℕ) : K) * t ^ 3) =
        ((1 : K) + t) * (((1 : K) + t) ^ m -
          (1 + (m : K) * t + ((m.choose 2 : ℕ) : K) * t ^ 2 +
            ((m.choose 3 : ℕ) : K) * t ^ 3)) +
        ((m.choose 3 : ℕ) : K) * t ^ 4 := by
      rw [pow_succ', hc2, hc3]
      push_cast
      ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_mul h1pt ih (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg t) 4)
        (IsUltrametricDist.norm_natCast_le_one K _))

/-- **`μ_ℓ` Orbit Sum at the Origin (`u = 1`)**:
For `0 < ‖q‖ < 1`, any prime `ℓ`, and any nontrivial `ℓ`-th root of unity `ζ`,
`∑_{k = 1}^{ℓ - 1} tateShortX (ζ^k) q = 2 ℓ² s₁(q^ℓ) - 2 ℓ s₁(q) - (ℓ² - ℓ) / 12`. -/
theorem sum_erase_zero_tateShortX_zeta {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {ζ : K} (hζ_pow : ζ ^ ℓ = 1) (hζ_ne1 : ζ ≠ 1) :
    (∑ k ∈ (Finset.range ℓ).erase 0, tateShortX (ζ ^ k) q) =
      2 * (ℓ : K) ^ 2 * tateS 1 (q ^ ℓ) - 2 * (ℓ : K) * tateS 1 q -
        ((ℓ : K) ^ 2 - (ℓ : K)) / 12 := by
  classical
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow hℓ.ne_zero] at hζ_pow; exact zero_ne_one hζ_pow
  have hqℓ0 : 0 < ‖q ^ ℓ‖ := by rw [norm_pow]; exact pow_pos hq0 ℓ
  have hqℓ1 : ‖q ^ ℓ‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 hℓ.ne_zero
  -- For each `1 ≤ k < ℓ`, `ζ ^ k ∉ q ^ ℤ`.
  have hζk_not_pow : ∀ k ∈ (Finset.range ℓ).erase 0, ∀ m : ℤ, q ^ m * ζ ^ k ≠ 1 := by
    intro k hk m hm
    have hk_ne0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hk_lt : k < ℓ := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    have hζk_ne1 : ζ ^ k ≠ 1 := zeta_pow_ne_one_of_prime hℓ hζ_pow hζ_ne1 (by omega) hk_lt
    have hζk_norm : ‖ζ ^ k‖ = 1 := by
      have hp : ‖ζ ^ k‖ ^ ℓ = 1 := by
        rw [← norm_pow, ← pow_mul, mul_comm k ℓ, pow_mul, hζ_pow, one_pow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hℓ.ne_zero).mp hp
    have hqm_norm : ‖q ^ m‖ = 1 := by
      have hn := congrArg norm hm
      rwa [norm_mul, hζk_norm, mul_one, norm_one] at hn
    rcases m with r | r
    · cases r with
      | zero =>
        rw [Int.ofNat_eq_natCast, Nat.cast_zero, zpow_zero, one_mul] at hm
        exact hζk_ne1 hm
      | succ r' =>
        rw [Int.ofNat_eq_natCast, zpow_natCast, norm_pow,
          pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.succ_ne_zero r')] at hqm_norm
        exact (hq1.ne hqm_norm).elim
    · rw [zpow_negSucc, norm_inv, norm_pow, inv_eq_one,
        pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.succ_ne_zero r)] at hqm_norm
      exact (hq1.ne hqm_norm).elim
  -- Uniform Taylor bounds on `(Finset.range ℓ).erase 0` via `Finset.inf'`.
  let S_idx := (Finset.range ℓ).erase 0
  have hS_ne : S_idx.Nonempty := ⟨1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hℓ.one_lt⟩⟩
  have hex_approx : ∀ k : S_idx, ∃ (δ M : ℝ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < M ∧
      ∀ {t : K}, ‖t‖ ≤ δ →
        ‖tateZeta (ζ ^ k.1 * (1 + t)) q -
          (tateZeta (ζ ^ k.1) q + tateC 1 (ζ ^ k.1) q * t +
            tateC 2 (ζ ^ k.1) q * t ^ 2)‖ ≤ M * ‖t‖ ^ 3 := by
    intro k
    obtain ⟨δ, M, hδ0, hδh, hM0, hap⟩ :=
      tateZeta_and_tateShortX_mul_one_add_approx hq0 hq1 (pow_ne_zero k.1 hζ0)
        (hζk_not_pow k.1 k.2)
    refine ⟨δ, M + ‖tateC 3 (ζ ^ k.1) q‖ + ‖tateC 4 (ζ ^ k.1) q‖ + ‖tateC 5 (ζ ^ k.1) q‖,
      hδ0, hδh, by positivity, fun {t} ht ↦ ?_⟩
    have ht1 : ‖t‖ ≤ 1 := ht.trans (by linarith)
    have hZ := (hap ht).1
    have hsplit : tateZeta (ζ ^ k.1 * (1 + t)) q -
        (tateZeta (ζ ^ k.1) q + tateC 1 (ζ ^ k.1) q * t + tateC 2 (ζ ^ k.1) q * t ^ 2) =
        (tateZeta (ζ ^ k.1 * (1 + t)) q -
          (tateZeta (ζ ^ k.1) q + tateC 1 (ζ ^ k.1) q * t + tateC 2 (ζ ^ k.1) q * t ^ 2 +
            tateC 3 (ζ ^ k.1) q * t ^ 3 + tateC 4 (ζ ^ k.1) q * t ^ 4 +
            tateC 5 (ζ ^ k.1) q * t ^ 5)) +
        t ^ 3 * (tateC 3 (ζ ^ k.1) q + tateC 4 (ζ ^ k.1) q * t +
          tateC 5 (ζ ^ k.1) q * t ^ 2) := by ring
    rw [hsplit]
    have ht2 : ‖t ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht1
    have htail : ‖t ^ 3 * (tateC 3 (ζ ^ k.1) q + tateC 4 (ζ ^ k.1) q * t +
        tateC 5 (ζ ^ k.1) q * t ^ 2)‖ ≤
        (‖tateC 3 (ζ ^ k.1) q‖ + ‖tateC 4 (ζ ^ k.1) q‖ + ‖tateC 5 (ζ ^ k.1) q‖) * ‖t‖ ^ 3 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 3)
      have ha := norm_add_le (tateC 3 (ζ ^ k.1) q + tateC 4 (ζ ^ k.1) q * t)
        (tateC 5 (ζ ^ k.1) q * t ^ 2)
      have hb := norm_add_le (tateC 3 (ζ ^ k.1) q) (tateC 4 (ζ ^ k.1) q * t)
      have h4 : ‖tateC 4 (ζ ^ k.1) q * t‖ ≤ ‖tateC 4 (ζ ^ k.1) q‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht1
      have h5 : ‖tateC 5 (ζ ^ k.1) q * t ^ 2‖ ≤ ‖tateC 5 (ζ ^ k.1) q‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht2
      linarith
    calc ‖_‖ ≤ M * ‖t‖ ^ 6 +
            (‖tateC 3 (ζ ^ k.1) q‖ + ‖tateC 4 (ζ ^ k.1) q‖ + ‖tateC 5 (ζ ^ k.1) q‖) * ‖t‖ ^ 3 :=
          (norm_add_le _ _).trans (add_le_add hZ htail)
      _ ≤ M * ‖t‖ ^ 3 +
            (‖tateC 3 (ζ ^ k.1) q‖ + ‖tateC 4 (ζ ^ k.1) q‖ + ‖tateC 5 (ζ ^ k.1) q‖) * ‖t‖ ^ 3 := by
          have ht63 : ‖t‖ ^ 6 ≤ ‖t‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg t) ht1 (by omega)
          linarith [mul_le_mul_of_nonneg_left ht63 hM0.le]
      _ = (M + ‖tateC 3 (ζ ^ k.1) q‖ + ‖tateC 4 (ζ ^ k.1) q‖ + ‖tateC 5 (ζ ^ k.1) q‖) *
            ‖t‖ ^ 3 := by ring
  choose δ_fn M_fn hδ0_fn _ hM0_fn hap_fn using hex_approx
  let δ₀ : ℝ := min (1 / 2) (S_idx.attach.inf' (Finset.attach_nonempty_iff.mpr hS_ne) δ_fn)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num)
    ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hδ0_fn k)
  let M_sum : ℝ := ∑ k ∈ S_idx.attach, M_fn k
  have hM_sum_nn : 0 ≤ M_sum := Finset.sum_nonneg fun k _ ↦ (hM0_fn k).le
  have hℓ_cast_ne0 : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hℓ_norm_pos : 0 < ‖(ℓ : K)‖ := norm_pos_iff.mpr hℓ_cast_ne0
  set SZ₀ : K := ∑ k ∈ S_idx, tateZeta (ζ ^ k) q
  set SC₁ : K := ∑ k ∈ S_idx, tateC 1 (ζ ^ k) q
  set SC₂ : K := ∑ k ∈ S_idx, tateC 2 (ζ ^ k) q
  set b₂ : K := ((ℓ.choose 2 : ℕ) : K)
  set b₃ : K := ((ℓ.choose 3 : ℕ) : K)
  have hb23 : 2 * b₂ = (ℓ : K) * ((ℓ : K) - 1) ∧
      6 * b₃ = (ℓ : K) * ((ℓ : K) - 1) * ((ℓ : K) - 2) :=
    choose_two_three_cast_identities ℓ
  have hpow_tend : Tendsto (fun m : ℕ ↦ ‖q‖ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1
  have hev_m : ∀ᶠ m : ℕ in atTop,
      1 ≤ m ∧ ‖q ^ m‖ < δ₀ ∧ ‖q ^ m‖ < ‖(ℓ : K)‖ := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      hpow_tend.eventually (gt_mem_nhds hδ₀_pos),
      hpow_tend.eventually (gt_mem_nhds hℓ_norm_pos)] with m hm1 h1 h2
    rw [← norm_pow] at h1 h2
    exact ⟨hm1, h1, h2⟩
  let C_Z1 : ℝ := 1 + ‖tateS 1 q‖ + ‖(tateS 3 q + 2 * tateS 1 q) / 3‖ +
    ‖(tateS 3 q + tateS 1 q) / 2‖ +
    ‖tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5‖
  let C_Zℓ : ℝ := 1 + ‖tateS 1 (q ^ ℓ)‖ + ‖(tateS 3 (q ^ ℓ) + 2 * tateS 1 (q ^ ℓ)) / 3‖ +
    ‖(tateS 3 (q ^ ℓ) + tateS 1 (q ^ ℓ)) / 2‖ +
    ‖tateS 5 (q ^ ℓ) / 60 + 7 * tateS 3 (q ^ ℓ) / 12 + 2 * tateS 1 (q ^ ℓ) / 5‖
  let C_P1 : ℝ := 1 + ‖(-1 / 2 : K)‖ + ‖2 * tateS 1 q‖
  let C_1 : ℝ := C_Z1 + C_P1 + C_Z1 + ‖2 * b₂ * tateS 1 q - b₃ / 2‖ + ‖2 * b₃ * tateS 1 q‖
  let C_2 : ℝ := M_sum + ‖SC₂‖ + ‖SZ₀‖ + ‖SC₁‖ + ‖b₂ * SC₁‖
  let C_3 : ℝ := C_Zℓ + ‖(1 / 2 : K)‖ + 2 * ‖2 * tateS 1 (q ^ ℓ)‖
  let c₁ : K := (ℓ : K) * SZ₀
  let c₂ : K := (ℓ : K) * SC₁ + b₂ * SZ₀ + 2 * (ℓ : K) * tateS 1 q - b₂ / 2 - b₃ -
    2 * (ℓ : K) ^ 3 * tateS 1 (q ^ ℓ) + (ℓ : K) * b₂ / 2
  have hdeg2 : ∀ᶠ m : ℕ in atTop,
      ‖(0 : K) + c₁ * (q ^ m) + c₂ * (q ^ m) ^ 2‖ ≤
        (C_1 + C_2 + C_3) * ‖q ^ m‖ ^ 3 := by
    filter_upwards [hev_m] with m ⟨_, hm_δ, hm_ℓ⟩
    set t := q ^ m
    have ht_ne0 : t ≠ 0 := pow_ne_zero m hq_ne0
    have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht_ne0
    have ht_half : ‖t‖ ≤ 1 / 2 := hm_δ.le.trans (min_le_left _ _)
    have ht_le1 : ‖t‖ ≤ 1 := ht_half.trans (by norm_num)
    have ht2_le1 : ‖t ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht_le1
    have ht3_le1 : ‖t ^ 3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht_le1
    set T := ((1 : K) + t) ^ ℓ - 1
    have hT_cub : ‖T - ((ℓ : K) * t + b₂ * t ^ 2 + b₃ * t ^ 3)‖ ≤ ‖t‖ ^ 4 := by
      have h1 := norm_one_add_pow_sub_cubic_le ℓ ht_le1
      convert h1 using 2
      dsimp only [T, b₂, b₃]; ring
    have hb2_le1 : ‖b₂‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _
    have hb3_le1 : ‖b₃‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _
    have hℓ_le1 : ‖(ℓ : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K ℓ
    have hT_quad : ‖T - ((ℓ : K) * t + b₂ * t ^ 2)‖ ≤ ‖t‖ ^ 3 := by
      have hsp : T - ((ℓ : K) * t + b₂ * t ^ 2) =
          (T - ((ℓ : K) * t + b₂ * t ^ 2 + b₃ * t ^ 3)) + b₃ * t ^ 3 := by ring
      rw [hsp]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact hT_cub.trans (pow_le_pow_of_le_one (norm_nonneg t) ht_le1 (by omega))
      · rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg t) 3) hb3_le1
    have hT_lin : ‖T - (ℓ : K) * t‖ ≤ ‖t‖ ^ 2 := by
      have hsp : T - (ℓ : K) * t =
          (T - ((ℓ : K) * t + b₂ * t ^ 2)) + b₂ * t ^ 2 := by ring
      rw [hsp]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact hT_quad.trans (pow_le_pow_of_le_one (norm_nonneg t) ht_le1 (by omega))
      · rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg t) 2) hb2_le1
    have hT_le_t : ‖T‖ ≤ ‖t‖ := by
      have hsp : T = (T - (ℓ : K) * t) + (ℓ : K) * t := by ring
      rw [hsp]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact hT_lin.trans ((pow_le_pow_of_le_one (norm_nonneg t) ht_le1
          (show 1 ≤ 2 by omega)).trans_eq (pow_one _))
      · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg t) hℓ_le1
    have hT_ne0 : T ≠ 0 := by
      intro hT0
      have h1 : ‖(ℓ : K)‖ * ‖t‖ ≤ ‖t‖ * ‖t‖ := by
        simpa [hT0, norm_neg, norm_mul, sq] using hT_lin
      exact not_le_of_gt hm_ℓ (le_of_mul_le_mul_right h1 ht_pos)
    have hT_half : ‖T‖ ≤ 1 / 2 := hT_le_t.trans ht_half
    have h1pT_eq : (1 : K) + T = (1 + t) ^ ℓ := by dsimp only [T]; ring
    have h1pt_ne0 : (1 : K) + t ≠ 0 := fun h0 ↦
      zero_ne_one (by
        have hn := ultrametric_norm_one_add_eq_one_of_lt (ht_half.trans_lt (by norm_num))
        rwa [h0, norm_zero] at hn)
    have hv_not_pow : ∀ r : ℤ, (q ^ ℓ) ^ r * (1 + t) ^ ℓ ≠ 1 := by
      intro r hr
      rw [← h1pT_eq] at hr
      have h1pT_norm : ‖(1 : K) + T‖ = 1 :=
        ultrametric_norm_one_add_eq_one_of_lt (hT_half.trans_lt (by norm_num))
      have hqr_norm : ‖(q ^ ℓ) ^ r‖ = 1 := by
        have hn := congrArg norm hr
        rwa [norm_mul, h1pT_norm, mul_one, norm_one] at hn
      have hr0 : r = 0 := by
        rcases r with j | j
        · cases j with
          | zero => rfl
          | succ j' =>
            rw [Int.ofNat_eq_natCast, zpow_natCast, norm_pow,
              pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero j')] at hqr_norm
            exact (hqℓ1.ne hqr_norm).elim
        · rw [zpow_negSucc, norm_inv, norm_pow, inv_eq_one,
            pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero j)] at hqr_norm
          exact (hqℓ1.ne hqr_norm).elim
      rw [hr0, zpow_zero, one_mul] at hr
      exact hT_ne0 (add_left_cancel (hr.trans (add_zero 1).symm))
    -- Exact `μ_ℓ` identity at `v = 1 + t`, multiplied by `T`:
    have hsum_Z := sum_tateZeta_zeta_mul hq1 hℓ hζ_pow hζ_ne1 h1pt_ne0 hv_not_pow
    have hsplit_0 := Finset.add_sum_erase (Finset.range ℓ)
      (fun k ↦ tateZeta (ζ ^ k * (1 + t)) q) (Finset.mem_range.mpr hℓ.pos)
    rw [pow_zero, one_mul] at hsplit_0
    rw [← hsplit_0, ← h1pT_eq] at hsum_Z
    have hzero_id : T * tateZeta (1 + t) q +
        T * (∑ k ∈ S_idx, tateZeta (ζ ^ k * (1 + t)) q) -
        (ℓ : K) * (T * tateZeta (1 + T) (q ^ ℓ)) = 0 := by
      linear_combination T * hsum_Z
    -- Piece 1 bound:
    set U_T : K := (ℓ : K) + b₂ * t + b₃ * t ^ 2
    set R_T : K := T / t - U_T
    have hRT : ‖R_T‖ ≤ ‖t‖ ^ 3 := by
      have hmul_t : t * R_T = T - ((ℓ : K) * t + b₂ * t ^ 2 + b₃ * t ^ 3) := by
        dsimp only [R_T, U_T]
        rw [mul_sub, mul_div_cancel₀ _ ht_ne0]
        ring
      have hn : ‖R_T‖ * ‖t‖ ≤ ‖t‖ ^ 3 * ‖t‖ := by
        rw [mul_comm, ← norm_mul, hmul_t]
        exact hT_cub.trans_eq (by ring)
      exact le_of_mul_le_mul_right hn ht_pos
    have hUT_le1 : ‖U_T‖ ≤ 1 := by
      dsimp only [U_T]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hℓ_le1 ?_)
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg t) hb2_le1).trans ht_le1
      · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hb3_le1).trans ht2_le1
    set P_Z1 : K := -1 - t / 2 + 2 * tateS 1 q * t ^ 2
    set R_Z1 : K := t * tateZeta (1 + t) q - P_Z1
    have hRZ1 : ‖R_Z1‖ ≤ C_Z1 * ‖t‖ ^ 3 := by
      have hL1 := (tateZeta_and_tateShortX_one_add_approx hq1 ht_ne0 ht_half).1
      have hsp : R_Z1 =
          (t * tateZeta (1 + t) q -
            (-1 - t / 2 + 2 * tateS 1 q * t ^ 2 - tateS 1 q * t ^ 3 +
              ((tateS 3 q + 2 * tateS 1 q) / 3) * t ^ 4 -
              ((tateS 3 q + tateS 1 q) / 2) * t ^ 5 +
              (tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5) * t ^ 6)) +
          t ^ 3 * (-tateS 1 q + ((tateS 3 q + 2 * tateS 1 q) / 3) * t -
            ((tateS 3 q + tateS 1 q) / 2) * t ^ 2 +
            (tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5) * t ^ 3) := by
        dsimp only [R_Z1, P_Z1]; ring
      rw [hsp]
      have hL1' : ‖t * tateZeta (1 + t) q -
          (-1 - t / 2 + 2 * tateS 1 q * t ^ 2 - tateS 1 q * t ^ 3 +
            ((tateS 3 q + 2 * tateS 1 q) / 3) * t ^ 4 -
            ((tateS 3 q + tateS 1 q) / 2) * t ^ 5 +
            (tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5) * t ^ 6)‖ ≤ ‖t‖ ^ 3 :=
        hL1.trans (pow_le_pow_of_le_one (norm_nonneg t) ht_le1 (by omega))
      have hrem : ‖-tateS 1 q + ((tateS 3 q + 2 * tateS 1 q) / 3) * t -
          ((tateS 3 q + tateS 1 q) / 2) * t ^ 2 +
          (tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5) * t ^ 3‖ ≤
          ‖tateS 1 q‖ + ‖(tateS 3 q + 2 * tateS 1 q) / 3‖ +
            ‖(tateS 3 q + tateS 1 q) / 2‖ +
            ‖tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5‖ := by
        have h_1 := norm_add_le
          (-tateS 1 q + ((tateS 3 q + 2 * tateS 1 q) / 3) * t -
            ((tateS 3 q + tateS 1 q) / 2) * t ^ 2)
          ((tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5) * t ^ 3)
        have h_2 := norm_sub_le
          (-tateS 1 q + ((tateS 3 q + 2 * tateS 1 q) / 3) * t)
          (((tateS 3 q + tateS 1 q) / 2) * t ^ 2)
        have h_3 := norm_add_le (-tateS 1 q) (((tateS 3 q + 2 * tateS 1 q) / 3) * t)
        rw [norm_neg] at h_3
        have hm1 : ‖((tateS 3 q + 2 * tateS 1 q) / 3) * t‖ ≤
            ‖(tateS 3 q + 2 * tateS 1 q) / 3‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht_le1
        have hm2 : ‖((tateS 3 q + tateS 1 q) / 2) * t ^ 2‖ ≤
            ‖(tateS 3 q + tateS 1 q) / 2‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht2_le1
        have hm3 : ‖(tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5) * t ^ 3‖ ≤
            ‖tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht3_le1
        linarith
      have hmul_rem : ‖t ^ 3 * (-tateS 1 q + ((tateS 3 q + 2 * tateS 1 q) / 3) * t -
          ((tateS 3 q + tateS 1 q) / 2) * t ^ 2 +
          (tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5) * t ^ 3)‖ ≤
          (‖tateS 1 q‖ + ‖(tateS 3 q + 2 * tateS 1 q) / 3‖ +
            ‖(tateS 3 q + tateS 1 q) / 2‖ +
            ‖tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5‖) * ‖t‖ ^ 3 := by
        rw [norm_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right hrem (pow_nonneg (norm_nonneg t) 3)
      refine (norm_add_le _ _).trans ?_
      dsimp only [C_Z1]
      linarith
    have hPZ1_le : ‖P_Z1‖ ≤ C_P1 := by
      have hp : P_Z1 = -1 + (-1 / 2 : K) * t + (2 * tateS 1 q) * t ^ 2 := by
        dsimp only [P_Z1]; ring
      rw [hp]
      have ha := norm_add_le (-1 + (-1 / 2 : K) * t) ((2 * tateS 1 q) * t ^ 2)
      have hb := norm_add_le (-1 : K) ((-1 / 2 : K) * t)
      rw [norm_neg, norm_one] at hb
      have hm1 : ‖(-1 / 2 : K) * t‖ ≤ ‖(-1 / 2 : K)‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht_le1
      have hm2 : ‖(2 * tateS 1 q) * t ^ 2‖ ≤ ‖2 * tateS 1 q‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht2_le1
      dsimp only [C_P1]; linarith
    have hPiece1 : ‖T * tateZeta (1 + t) q -
        (-(ℓ : K) + (-(ℓ : K) / 2 - b₂) * t +
          (2 * (ℓ : K) * tateS 1 q - b₂ / 2 - b₃) * t ^ 2)‖ ≤ C_1 * ‖t‖ ^ 3 := by
      have hid1 : T * tateZeta (1 + t) q -
          (-(ℓ : K) + (-(ℓ : K) / 2 - b₂) * t +
            (2 * (ℓ : K) * tateS 1 q - b₂ / 2 - b₃) * t ^ 2) =
          U_T * R_Z1 + R_T * P_Z1 + R_T * R_Z1 +
            t ^ 3 * ((2 * b₂ * tateS 1 q - b₃ / 2) + (2 * b₃ * tateS 1 q) * t) := by
        have hTt : T * tateZeta (1 + t) q = (T / t) * (t * tateZeta (1 + t) q) := by
          field_simp [ht_ne0]
        rw [hTt]
        dsimp only [R_T, R_Z1, U_T, P_Z1]
        ring
      rw [hid1]
      have h1 : ‖U_T * R_Z1‖ ≤ C_Z1 * ‖t‖ ^ 3 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hUT_le1).trans hRZ1
      have h2 : ‖R_T * P_Z1‖ ≤ C_P1 * ‖t‖ ^ 3 := by
        rw [norm_mul, mul_comm]
        exact mul_le_mul hPZ1_le hRT (norm_nonneg _) (by dsimp only [C_P1]; positivity)
      have h3 : ‖R_T * R_Z1‖ ≤ C_Z1 * ‖t‖ ^ 3 := by
        rw [norm_mul, mul_comm]
        have hRT1 : ‖R_T‖ ≤ 1 := hRT.trans (pow_le_one₀ (norm_nonneg t) ht_le1)
        exact (mul_le_of_le_one_right (norm_nonneg _) hRT1).trans hRZ1
      have h4 : ‖t ^ 3 * ((2 * b₂ * tateS 1 q - b₃ / 2) + (2 * b₃ * tateS 1 q) * t)‖ ≤
          (‖2 * b₂ * tateS 1 q - b₃ / 2‖ + ‖2 * b₃ * tateS 1 q‖) * ‖t‖ ^ 3 := by
        rw [norm_mul, norm_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 3)
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht_le1
      have ha := norm_add_le (U_T * R_Z1 + R_T * P_Z1 + R_T * R_Z1)
        (t ^ 3 * ((2 * b₂ * tateS 1 q - b₃ / 2) + (2 * b₃ * tateS 1 q) * t))
      have hb := norm_add_le (U_T * R_Z1 + R_T * P_Z1) (R_T * R_Z1)
      have hc := norm_add_le (U_T * R_Z1) (R_T * P_Z1)
      dsimp only [C_1]; linarith
    -- Piece 2 bound:
    set Z_S : K := ∑ k ∈ S_idx, tateZeta (ζ ^ k * (1 + t)) q
    set R_ZS : K := Z_S - (SZ₀ + SC₁ * t)
    have hRZS : ‖R_ZS‖ ≤ (M_sum + ‖SC₂‖) * ‖t‖ ^ 2 := by
      have hsp : R_ZS =
          (∑ k ∈ S_idx.attach,
            (tateZeta (ζ ^ k.1 * (1 + t)) q -
              (tateZeta (ζ ^ k.1) q + tateC 1 (ζ ^ k.1) q * t +
                tateC 2 (ζ ^ k.1) q * t ^ 2))) +
          SC₂ * t ^ 2 := by
        dsimp only [R_ZS, Z_S, SZ₀, SC₁, SC₂]
        rw [← Finset.sum_attach S_idx (fun k ↦ tateZeta (ζ ^ k * (1 + t)) q),
          ← Finset.sum_attach S_idx (fun k ↦ tateZeta (ζ ^ k) q),
          ← Finset.sum_attach S_idx (fun k ↦ tateC 1 (ζ ^ k) q),
          ← Finset.sum_attach S_idx (fun k ↦ tateC 2 (ζ ^ k) q)]
        simp only [Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        ring
      rw [hsp]
      have hsum_le : ‖∑ k ∈ S_idx.attach,
          (tateZeta (ζ ^ k.1 * (1 + t)) q -
            (tateZeta (ζ ^ k.1) q + tateC 1 (ζ ^ k.1) q * t +
              tateC 2 (ζ ^ k.1) q * t ^ 2))‖ ≤ M_sum * ‖t‖ ^ 2 := by
        calc ‖_‖ ≤ ∑ k ∈ S_idx.attach, ‖tateZeta (ζ ^ k.1 * (1 + t)) q -
              (tateZeta (ζ ^ k.1) q + tateC 1 (ζ ^ k.1) q * t +
                tateC 2 (ζ ^ k.1) q * t ^ 2)‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ S_idx.attach, M_fn k * ‖t‖ ^ 3 := Finset.sum_le_sum fun k hk ↦
              hap_fn k (hm_δ.le.trans ((min_le_right _ _).trans (Finset.inf'_le δ_fn hk)))
          _ = M_sum * ‖t‖ ^ 3 := (Finset.sum_mul _ _ _).symm
          _ ≤ M_sum * ‖t‖ ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (norm_nonneg t) ht_le1 (by omega)) hM_sum_nn
      have hsc2 : ‖SC₂ * t ^ 2‖ ≤ ‖SC₂‖ * ‖t‖ ^ 2 := by rw [norm_mul, norm_pow]
      refine (norm_add_le _ _).trans ?_
      linarith
    have hPiece2 : ‖T * Z_S -
        ((ℓ : K) * SZ₀ * t + ((ℓ : K) * SC₁ + b₂ * SZ₀) * t ^ 2)‖ ≤ C_2 * ‖t‖ ^ 3 := by
      set R_T2 : K := T - ((ℓ : K) * t + b₂ * t ^ 2)
      have hid2 : T * Z_S - ((ℓ : K) * SZ₀ * t + ((ℓ : K) * SC₁ + b₂ * SZ₀) * t ^ 2) =
          T * R_ZS + R_T2 * (SZ₀ + SC₁ * t) + (b₂ * SC₁) * t ^ 3 := by
        dsimp only [R_ZS, R_T2]; ring
      rw [hid2]
      have h1 : ‖T * R_ZS‖ ≤ (M_sum + ‖SC₂‖) * ‖t‖ ^ 3 := by
        rw [norm_mul]
        calc ‖T‖ * ‖R_ZS‖ ≤ ‖t‖ * ((M_sum + ‖SC₂‖) * ‖t‖ ^ 2) :=
              mul_le_mul hT_le_t hRZS (norm_nonneg _) (norm_nonneg t)
          _ = (M_sum + ‖SC₂‖) * ‖t‖ ^ 3 := by ring
      have h2 : ‖R_T2 * (SZ₀ + SC₁ * t)‖ ≤ (‖SZ₀‖ + ‖SC₁‖) * ‖t‖ ^ 3 := by
        rw [norm_mul, mul_comm]
        refine mul_le_mul ?_ hT_quad (norm_nonneg _) (by positivity)
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht_le1
      have h3 : ‖(b₂ * SC₁) * t ^ 3‖ = ‖b₂ * SC₁‖ * ‖t‖ ^ 3 := by rw [norm_mul, norm_pow]
      have ha := norm_add_le (T * R_ZS + R_T2 * (SZ₀ + SC₁ * t)) ((b₂ * SC₁) * t ^ 3)
      have hb := norm_add_le (T * R_ZS) (R_T2 * (SZ₀ + SC₁ * t))
      dsimp only [C_2]; linarith
    -- Piece 3 bound:
    set R_Zℓ : K := T * tateZeta (1 + T) (q ^ ℓ) - (-1 - T / 2 + 2 * tateS 1 (q ^ ℓ) * T ^ 2)
    have hT_le1 : ‖T‖ ≤ 1 := hT_le_t.trans ht_le1
    have hT2_le1 : ‖T ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg T) hT_le1
    have hT3_le1 : ‖T ^ 3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg T) hT_le1
    have hRZℓ : ‖R_Zℓ‖ ≤ C_Zℓ * ‖t‖ ^ 3 := by
      have hLℓ := (tateZeta_and_tateShortX_one_add_approx hqℓ1 hT_ne0 hT_half).1
      have hsp : R_Zℓ =
          (T * tateZeta (1 + T) (q ^ ℓ) -
            (-1 - T / 2 + 2 * tateS 1 (q ^ ℓ) * T ^ 2 - tateS 1 (q ^ ℓ) * T ^ 3 +
              ((tateS 3 (q ^ ℓ) + 2 * tateS 1 (q ^ ℓ)) / 3) * T ^ 4 -
              ((tateS 3 (q ^ ℓ) + tateS 1 (q ^ ℓ)) / 2) * T ^ 5 +
              (tateS 5 (q ^ ℓ) / 60 + 7 * tateS 3 (q ^ ℓ) / 12 +
                2 * tateS 1 (q ^ ℓ) / 5) * T ^ 6)) +
          T ^ 3 * (-tateS 1 (q ^ ℓ) +
            ((tateS 3 (q ^ ℓ) + 2 * tateS 1 (q ^ ℓ)) / 3) * T -
            ((tateS 3 (q ^ ℓ) + tateS 1 (q ^ ℓ)) / 2) * T ^ 2 +
            (tateS 5 (q ^ ℓ) / 60 + 7 * tateS 3 (q ^ ℓ) / 12 +
              2 * tateS 1 (q ^ ℓ) / 5) * T ^ 3) := by
        dsimp only [R_Zℓ]; ring
      have hLℓ' : ‖T * tateZeta (1 + T) (q ^ ℓ) -
          (-1 - T / 2 + 2 * tateS 1 (q ^ ℓ) * T ^ 2 - tateS 1 (q ^ ℓ) * T ^ 3 +
            ((tateS 3 (q ^ ℓ) + 2 * tateS 1 (q ^ ℓ)) / 3) * T ^ 4 -
            ((tateS 3 (q ^ ℓ) + tateS 1 (q ^ ℓ)) / 2) * T ^ 5 +
            (tateS 5 (q ^ ℓ) / 60 + 7 * tateS 3 (q ^ ℓ) / 12 +
              2 * tateS 1 (q ^ ℓ) / 5) * T ^ 6)‖ ≤ ‖T‖ ^ 3 :=
        hLℓ.trans (pow_le_pow_of_le_one (norm_nonneg T) hT_le1 (by omega))
      have hrem : ‖-tateS 1 (q ^ ℓ) +
          ((tateS 3 (q ^ ℓ) + 2 * tateS 1 (q ^ ℓ)) / 3) * T -
          ((tateS 3 (q ^ ℓ) + tateS 1 (q ^ ℓ)) / 2) * T ^ 2 +
          (tateS 5 (q ^ ℓ) / 60 + 7 * tateS 3 (q ^ ℓ) / 12 +
            2 * tateS 1 (q ^ ℓ) / 5) * T ^ 3‖ ≤
          ‖tateS 1 (q ^ ℓ)‖ + ‖(tateS 3 (q ^ ℓ) + 2 * tateS 1 (q ^ ℓ)) / 3‖ +
            ‖(tateS 3 (q ^ ℓ) + tateS 1 (q ^ ℓ)) / 2‖ +
            ‖tateS 5 (q ^ ℓ) / 60 + 7 * tateS 3 (q ^ ℓ) / 12 + 2 * tateS 1 (q ^ ℓ) / 5‖ := by
        have h_1 := norm_add_le
          (-tateS 1 (q ^ ℓ) + ((tateS 3 (q ^ ℓ) + 2 * tateS 1 (q ^ ℓ)) / 3) * T -
            ((tateS 3 (q ^ ℓ) + tateS 1 (q ^ ℓ)) / 2) * T ^ 2)
          ((tateS 5 (q ^ ℓ) / 60 + 7 * tateS 3 (q ^ ℓ) / 12 +
            2 * tateS 1 (q ^ ℓ) / 5) * T ^ 3)
        have h_2 := norm_sub_le
          (-tateS 1 (q ^ ℓ) + ((tateS 3 (q ^ ℓ) + 2 * tateS 1 (q ^ ℓ)) / 3) * T)
          (((tateS 3 (q ^ ℓ) + tateS 1 (q ^ ℓ)) / 2) * T ^ 2)
        have h_3 := norm_add_le (-tateS 1 (q ^ ℓ))
          (((tateS 3 (q ^ ℓ) + 2 * tateS 1 (q ^ ℓ)) / 3) * T)
        rw [norm_neg] at h_3
        have hm1 : ‖((tateS 3 (q ^ ℓ) + 2 * tateS 1 (q ^ ℓ)) / 3) * T‖ ≤
            ‖(tateS 3 (q ^ ℓ) + 2 * tateS 1 (q ^ ℓ)) / 3‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hT_le1
        have hm2 : ‖((tateS 3 (q ^ ℓ) + tateS 1 (q ^ ℓ)) / 2) * T ^ 2‖ ≤
            ‖(tateS 3 (q ^ ℓ) + tateS 1 (q ^ ℓ)) / 2‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hT2_le1
        have hm3 : ‖(tateS 5 (q ^ ℓ) / 60 + 7 * tateS 3 (q ^ ℓ) / 12 +
            2 * tateS 1 (q ^ ℓ) / 5) * T ^ 3‖ ≤
            ‖tateS 5 (q ^ ℓ) / 60 + 7 * tateS 3 (q ^ ℓ) / 12 +
              2 * tateS 1 (q ^ ℓ) / 5‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hT3_le1
        linarith
      have hmul_rem : ‖T ^ 3 * (-tateS 1 (q ^ ℓ) +
          ((tateS 3 (q ^ ℓ) + 2 * tateS 1 (q ^ ℓ)) / 3) * T -
          ((tateS 3 (q ^ ℓ) + tateS 1 (q ^ ℓ)) / 2) * T ^ 2 +
          (tateS 5 (q ^ ℓ) / 60 + 7 * tateS 3 (q ^ ℓ) / 12 +
            2 * tateS 1 (q ^ ℓ) / 5) * T ^ 3)‖ ≤
          (‖tateS 1 (q ^ ℓ)‖ + ‖(tateS 3 (q ^ ℓ) + 2 * tateS 1 (q ^ ℓ)) / 3‖ +
            ‖(tateS 3 (q ^ ℓ) + tateS 1 (q ^ ℓ)) / 2‖ +
            ‖tateS 5 (q ^ ℓ) / 60 + 7 * tateS 3 (q ^ ℓ) / 12 +
              2 * tateS 1 (q ^ ℓ) / 5‖) * ‖T‖ ^ 3 := by
        rw [norm_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right hrem (pow_nonneg (norm_nonneg T) 3)
      have hT3_t3 : ‖T‖ ^ 3 ≤ ‖t‖ ^ 3 := pow_le_pow_left₀ (norm_nonneg T) hT_le_t 3
      have hC_nn : 0 ≤ C_Zℓ := by dsimp only [C_Zℓ]; positivity
      calc ‖R_Zℓ‖ ≤ C_Zℓ * ‖T‖ ^ 3 := by
            rw [hsp]
            refine (norm_add_le _ _).trans ?_
            dsimp only [C_Zℓ]; linarith
        _ ≤ C_Zℓ * ‖t‖ ^ 3 := mul_le_mul_of_nonneg_left hT3_t3 hC_nn
    have hT2_diff : ‖T ^ 2 - (ℓ : K) ^ 2 * t ^ 2‖ ≤ 2 * ‖t‖ ^ 3 := by
      have hfac : T ^ 2 - (ℓ : K) ^ 2 * t ^ 2 =
          (T - (ℓ : K) * t) * (T + (ℓ : K) * t) := by ring
      rw [hfac, norm_mul]
      have hsum_t : ‖T + (ℓ : K) * t‖ ≤ 2 * ‖t‖ := by
        have ha := norm_add_le T ((ℓ : K) * t)
        have hb : ‖(ℓ : K) * t‖ ≤ ‖t‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg t) hℓ_le1
        linarith
      calc ‖T - (ℓ : K) * t‖ * ‖T + (ℓ : K) * t‖
          ≤ ‖t‖ ^ 2 * (2 * ‖t‖) := mul_le_mul hT_lin hsum_t (norm_nonneg _)
            (pow_nonneg (norm_nonneg t) 2)
        _ = 2 * ‖t‖ ^ 3 := by ring
    have hPiece3 : ‖-(ℓ : K) * (T * tateZeta (1 + T) (q ^ ℓ)) -
        ((ℓ : K) + ((ℓ : K) ^ 2 / 2) * t +
          ((ℓ : K) * b₂ / 2 - 2 * (ℓ : K) ^ 3 * tateS 1 (q ^ ℓ)) * t ^ 2)‖ ≤
        C_3 * ‖t‖ ^ 3 := by
      have hid3 : -(ℓ : K) * (T * tateZeta (1 + T) (q ^ ℓ)) -
          ((ℓ : K) + ((ℓ : K) ^ 2 / 2) * t +
            ((ℓ : K) * b₂ / 2 - 2 * (ℓ : K) ^ 3 * tateS 1 (q ^ ℓ)) * t ^ 2) =
          (ℓ : K) * (-R_Zℓ + (1 / 2 : K) * (T - ((ℓ : K) * t + b₂ * t ^ 2)) -
            (2 * tateS 1 (q ^ ℓ)) * (T ^ 2 - (ℓ : K) ^ 2 * t ^ 2)) := by
        dsimp only [R_Zℓ]; ring
      rw [hid3, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hℓ_le1).trans ?_
      have ha := norm_sub_le
        (-R_Zℓ + (1 / 2 : K) * (T - ((ℓ : K) * t + b₂ * t ^ 2)))
        ((2 * tateS 1 (q ^ ℓ)) * (T ^ 2 - (ℓ : K) ^ 2 * t ^ 2))
      have hb := norm_add_le (-R_Zℓ) ((1 / 2 : K) * (T - ((ℓ : K) * t + b₂ * t ^ 2)))
      rw [norm_neg] at hb
      have hm1 : ‖(1 / 2 : K) * (T - ((ℓ : K) * t + b₂ * t ^ 2))‖ ≤
          ‖(1 / 2 : K)‖ * ‖t‖ ^ 3 := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hT_quad (norm_nonneg _)
      have hm2 : ‖(2 * tateS 1 (q ^ ℓ)) * (T ^ 2 - (ℓ : K) ^ 2 * t ^ 2)‖ ≤
          2 * ‖2 * tateS 1 (q ^ ℓ)‖ * ‖t‖ ^ 3 := by
        rw [norm_mul]
        calc ‖2 * tateS 1 (q ^ ℓ)‖ * ‖T ^ 2 - (ℓ : K) ^ 2 * t ^ 2‖
            ≤ ‖2 * tateS 1 (q ^ ℓ)‖ * (2 * ‖t‖ ^ 3) :=
              mul_le_mul_of_nonneg_left hT2_diff (norm_nonneg _)
          _ = 2 * ‖2 * tateS 1 (q ^ ℓ)‖ * ‖t‖ ^ 3 := by ring
      dsimp only [C_3]; linarith
    -- Sum Pieces 1, 2, 3 and subtract `hzero_id = 0`:
    set E₁ := T * tateZeta (1 + t) q -
      (-(ℓ : K) + (-(ℓ : K) / 2 - b₂) * t +
        (2 * (ℓ : K) * tateS 1 q - b₂ / 2 - b₃) * t ^ 2)
    set E₂ := T * Z_S -
      ((ℓ : K) * SZ₀ * t + ((ℓ : K) * SC₁ + b₂ * SZ₀) * t ^ 2)
    set E₃ := -(ℓ : K) * (T * tateZeta (1 + T) (q ^ ℓ)) -
      ((ℓ : K) + ((ℓ : K) ^ 2 / 2) * t +
        ((ℓ : K) * b₂ / 2 - 2 * (ℓ : K) ^ 3 * tateS 1 (q ^ ℓ)) * t ^ 2)
    have hpoly_eq : (0 : K) + c₁ * t + c₂ * t ^ 2 = -(E₁ + E₂ + E₃) := by
      change T * tateZeta (1 + t) q + T * Z_S - (ℓ : K) * (T * tateZeta (1 + T) (q ^ ℓ)) = 0 at hzero_id
      dsimp only [c₁, c₂, E₁, E₂, E₃]
      linear_combination hzero_id + ((1 / 2 : K) * hb23.1) * t
    rw [hpoly_eq, norm_neg]
    have ha := norm_add_le (E₁ + E₂) E₃
    have hb := norm_add_le E₁ E₂
    linarith
  obtain ⟨_, hc₁, hc₂⟩ := ultrametric_deg2_zero hq0 hq1 0 c₁ c₂ (C_1 + C_2 + C_3) hdeg2
  have hSZ₀ : SZ₀ = 0 := (mul_eq_zero.mp hc₁).resolve_left hℓ_cast_ne0
  have hSC₁_mul : (ℓ : K) * SC₁ =
      2 * (ℓ : K) ^ 3 * tateS 1 (q ^ ℓ) - 2 * (ℓ : K) * tateS 1 q -
        (ℓ : K) * ((ℓ : K) ^ 2 - 1) / 12 := by
    have hrat : b₂ / 2 + b₃ - (ℓ : K) * b₂ / 2 = -((ℓ : K) * ((ℓ : K) ^ 2 - 1) / 12) := by
      linear_combination ((1 / 4 : K) - (ℓ : K) / 4) * hb23.1 + (1 / 6 : K) * hb23.2
    dsimp only [c₂] at hc₂
    rw [hSZ₀, mul_zero, add_zero] at hc₂
    linear_combination hc₂ + hrat
  have hSC₁ : SC₁ =
      2 * (ℓ : K) ^ 2 * tateS 1 (q ^ ℓ) - 2 * tateS 1 q - ((ℓ : K) ^ 2 - 1) / 12 := by
    apply mul_left_cancel₀ hℓ_cast_ne0
    linear_combination hSC₁_mul
  have hSC₁_expand : SC₁ =
      (∑ k ∈ S_idx, tateShortX (ζ ^ k) q) +
        ((ℓ : K) - 1) * (2 * tateS 1 q - 1 / 12) := by
    have hcard_S : (S_idx.card : K) = (ℓ : K) - 1 := by
      have hc : S_idx.card + 1 = ℓ := by
        simpa only [S_idx, Finset.card_range] using
          Finset.card_erase_add_one (Finset.mem_range.mpr hℓ.pos)
      have hcast : ((S_idx.card + 1 : ℕ) : K) = (ℓ : K) := congrArg Nat.cast hc
      push_cast at hcast
      linear_combination hcast
    dsimp only [SC₁]
    have hcongr : ∑ k ∈ S_idx, tateC 1 (ζ ^ k) q =
        ∑ k ∈ S_idx, (tateShortX (ζ ^ k) q + (2 * tateS 1 q - 1 / 12)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [tateC_one_eq (pow_ne_zero k hζ0) (hζk_not_pow k hk)]
        ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_S]
  linear_combination hSC₁ - hSC₁_expand

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem two_mul_tateC_two_add_tateC_one {u q : K} (hu0 : u ≠ 0)
    (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    2 * tateC 2 u q + tateC 1 u q = 2 * tateShortY u q := by
  rw [tateC_one_eq hu0 hu_not_pow, tateC_two_eq hu0 hu_not_pow]
  ring

/-- **Full `μ_ℓ` Orbit Sum of `(tateShortX, tateShortY)`**:
For `0 < ‖q‖ < 1`, any prime `ℓ`, any nontrivial `ℓ`-th root of unity `ζ`, and any `v ∈ K` with
`v ≠ 0` and `∀ m : ℤ, (q ^ ℓ) ^ m * v ^ ℓ ≠ 1`:
- `tateShortX v q + ∑_{k = 1}^{ℓ - 1} (tateShortX (ζ^k * v) q - tateShortX (ζ^k) q) = ℓ² * tateShortX (v^ℓ) (q^ℓ)`,
- `∑_{k = 0}^{ℓ - 1} tateShortY (ζ^k * v) q = ℓ³ * tateShortY (v^ℓ) (q^ℓ)`. -/
theorem mu_orbit_tateShortXY {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {ζ : K} (hζ_pow : ζ ^ ℓ = 1) (hζ_ne1 : ζ ≠ 1)
    {v : K} (hv0 : v ≠ 0) (hv_not_pow : ∀ m : ℤ, (q ^ ℓ) ^ m * v ^ ℓ ≠ 1) :
    tateShortX v q +
        (∑ k ∈ (Finset.range ℓ).erase 0, (tateShortX (ζ ^ k * v) q - tateShortX (ζ ^ k) q)) =
      (ℓ : K) ^ 2 * tateShortX (v ^ ℓ) (q ^ ℓ) ∧
    (∑ k ∈ Finset.range ℓ, tateShortY (ζ ^ k * v) q) =
      (ℓ : K) ^ 3 * tateShortY (v ^ ℓ) (q ^ ℓ) := by
  classical
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow hℓ.ne_zero] at hζ_pow; exact zero_ne_one hζ_pow
  have hqℓ0 : 0 < ‖q ^ ℓ‖ := by rw [norm_pow]; exact pow_pos hq0 ℓ
  have hqℓ1 : ‖q ^ ℓ‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 hℓ.ne_zero
  have hζv_not_pow : ∀ k : ℕ, ∀ m : ℤ, q ^ m * (ζ ^ k * v) ≠ 1 := by
    intro k m hm
    apply hv_not_pow m
    have hp := congrArg (fun x : K ↦ x ^ ℓ) hm
    rw [one_pow, mul_pow, mul_pow, ← pow_mul, mul_comm k ℓ, pow_mul, hζ_pow, one_pow, one_mul,
      ← zpow_natCast, ← zpow_mul, mul_comm m (ℓ : ℤ), zpow_mul, zpow_natCast] at hp
    exact hp
  let R_idx := Finset.range ℓ
  have hR_ne : R_idx.Nonempty := ⟨0, Finset.mem_range.mpr hℓ.pos⟩
  have hex_lhs : ∀ k : R_idx, ∃ (δ M : ℝ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < M ∧
      ∀ {t : K}, ‖t‖ ≤ δ →
        ‖tateZeta (ζ ^ k.1 * v * (1 + t)) q -
          (tateZeta (ζ ^ k.1 * v) q + tateC 1 (ζ ^ k.1 * v) q * t +
            tateC 2 (ζ ^ k.1 * v) q * t ^ 2)‖ ≤ M * ‖t‖ ^ 3 := by
    intro k
    obtain ⟨δ, M, hδ0, hδh, hM0, hap⟩ :=
      tateZeta_and_tateShortX_mul_one_add_approx hq0 hq1
        (mul_ne_zero (pow_ne_zero k.1 hζ0) hv0) (hζv_not_pow k.1)
    refine ⟨δ, M + ‖tateC 3 (ζ ^ k.1 * v) q‖ + ‖tateC 4 (ζ ^ k.1 * v) q‖ +
        ‖tateC 5 (ζ ^ k.1 * v) q‖, hδ0, hδh, by positivity, fun {t} ht ↦ ?_⟩
    have ht1 : ‖t‖ ≤ 1 := ht.trans (by linarith)
    have ht2 : ‖t ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht1
    have hZ := (hap ht).1
    have hsp : tateZeta (ζ ^ k.1 * v * (1 + t)) q -
        (tateZeta (ζ ^ k.1 * v) q + tateC 1 (ζ ^ k.1 * v) q * t +
          tateC 2 (ζ ^ k.1 * v) q * t ^ 2) =
        (tateZeta ((ζ ^ k.1 * v) * (1 + t)) q -
          (tateZeta (ζ ^ k.1 * v) q + tateC 1 (ζ ^ k.1 * v) q * t +
            tateC 2 (ζ ^ k.1 * v) q * t ^ 2 + tateC 3 (ζ ^ k.1 * v) q * t ^ 3 +
            tateC 4 (ζ ^ k.1 * v) q * t ^ 4 + tateC 5 (ζ ^ k.1 * v) q * t ^ 5)) +
        t ^ 3 * (tateC 3 (ζ ^ k.1 * v) q + tateC 4 (ζ ^ k.1 * v) q * t +
          tateC 5 (ζ ^ k.1 * v) q * t ^ 2) := by ring
    rw [hsp]
    have htail : ‖t ^ 3 * (tateC 3 (ζ ^ k.1 * v) q + tateC 4 (ζ ^ k.1 * v) q * t +
        tateC 5 (ζ ^ k.1 * v) q * t ^ 2)‖ ≤
        (‖tateC 3 (ζ ^ k.1 * v) q‖ + ‖tateC 4 (ζ ^ k.1 * v) q‖ +
          ‖tateC 5 (ζ ^ k.1 * v) q‖) * ‖t‖ ^ 3 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 3)
      have ha := norm_add_le (tateC 3 (ζ ^ k.1 * v) q + tateC 4 (ζ ^ k.1 * v) q * t)
        (tateC 5 (ζ ^ k.1 * v) q * t ^ 2)
      have hb := norm_add_le (tateC 3 (ζ ^ k.1 * v) q) (tateC 4 (ζ ^ k.1 * v) q * t)
      have h4 : ‖tateC 4 (ζ ^ k.1 * v) q * t‖ ≤ ‖tateC 4 (ζ ^ k.1 * v) q‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht1
      have h5 : ‖tateC 5 (ζ ^ k.1 * v) q * t ^ 2‖ ≤ ‖tateC 5 (ζ ^ k.1 * v) q‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht2
      linarith
    have ht63 : ‖t‖ ^ 6 ≤ ‖t‖ ^ 3 :=
      pow_le_pow_of_le_one (norm_nonneg t) ht1 (show 3 ≤ 6 by omega)
    have ha := norm_add_le
      (tateZeta ((ζ ^ k.1 * v) * (1 + t)) q -
        (tateZeta (ζ ^ k.1 * v) q + tateC 1 (ζ ^ k.1 * v) q * t +
          tateC 2 (ζ ^ k.1 * v) q * t ^ 2 + tateC 3 (ζ ^ k.1 * v) q * t ^ 3 +
          tateC 4 (ζ ^ k.1 * v) q * t ^ 4 + tateC 5 (ζ ^ k.1 * v) q * t ^ 5))
      (t ^ 3 * (tateC 3 (ζ ^ k.1 * v) q + tateC 4 (ζ ^ k.1 * v) q * t +
        tateC 5 (ζ ^ k.1 * v) q * t ^ 2))
    linarith [mul_le_mul_of_nonneg_left ht63 hM0.le]
  choose δ_fn M_fn hδ0_fn _ hM0_fn hap_fn using hex_lhs
  obtain ⟨δ_r, M_r, hδr0, _, hMr0, hap_r⟩ :=
    tateZeta_and_tateShortX_mul_one_add_approx hqℓ0 hqℓ1 (pow_ne_zero ℓ hv0) hv_not_pow
  obtain ⟨η, hη0, hη⟩ := exists_mul_one_add_not_pow hqℓ1 (pow_ne_zero ℓ hv0) hv_not_pow
  let δ₀ : ℝ := min (min (1 / 2) (min δ_r η))
    (R_idx.attach.inf' (Finset.attach_nonempty_iff.mpr hR_ne) δ_fn)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min (by norm_num) (lt_min hδr0 hη0))
    ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hδ0_fn k)
  let M_sum : ℝ := ∑ k ∈ R_idx.attach, M_fn k
  let M_rhs : ℝ := M_r + ‖tateC 3 (v ^ ℓ) (q ^ ℓ)‖ + ‖tateC 4 (v ^ ℓ) (q ^ ℓ)‖ +
    ‖tateC 5 (v ^ ℓ) (q ^ ℓ)‖
  set b₂ : K := ((ℓ.choose 2 : ℕ) : K)
  set b₃ : K := ((ℓ.choose 3 : ℕ) : K)
  have hb23 : 2 * b₂ = (ℓ : K) * ((ℓ : K) - 1) ∧
      6 * b₃ = (ℓ : K) * ((ℓ : K) - 1) * ((ℓ : K) - 2) :=
    choose_two_three_cast_identities ℓ
  set c₀ : K := (∑ k ∈ R_idx, tateZeta (ζ ^ k * v) q) - (ℓ : K) * tateZeta (v ^ ℓ) (q ^ ℓ)
  set c₁ : K := (∑ k ∈ R_idx, tateC 1 (ζ ^ k * v) q) -
    (ℓ : K) ^ 2 * tateC 1 (v ^ ℓ) (q ^ ℓ)
  set c₂ : K := (∑ k ∈ R_idx, tateC 2 (ζ ^ k * v) q) -
    ((ℓ : K) ^ 3 * tateC 2 (v ^ ℓ) (q ^ ℓ) + (ℓ : K) * b₂ * tateC 1 (v ^ ℓ) (q ^ ℓ))
  let C_tot : ℝ := M_sum + M_rhs + ‖tateC 1 (v ^ ℓ) (q ^ ℓ)‖ + 2 * ‖tateC 2 (v ^ ℓ) (q ^ ℓ)‖
  have hpow_tend : Tendsto (fun m : ℕ ↦ ‖q‖ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1
  have hdeg2 : ∀ᶠ m : ℕ in atTop,
      ‖c₀ + c₁ * (q ^ m) + c₂ * (q ^ m) ^ 2‖ ≤ C_tot * ‖q ^ m‖ ^ 3 := by
    filter_upwards [hpow_tend.eventually (gt_mem_nhds hδ₀_pos)] with m hm_δ
    rw [← norm_pow] at hm_δ
    set t := q ^ m
    have ht_half : ‖t‖ ≤ 1 / 2 := hm_δ.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have ht_le1 : ‖t‖ ≤ 1 := ht_half.trans (by norm_num)
    set T := ((1 : K) + t) ^ ℓ - 1
    have hT_cub : ‖T - ((ℓ : K) * t + b₂ * t ^ 2 + b₃ * t ^ 3)‖ ≤ ‖t‖ ^ 4 := by
      have h1 := norm_one_add_pow_sub_cubic_le ℓ ht_le1
      convert h1 using 2
      dsimp only [T, b₂, b₃]; ring
    have hb2_le1 : ‖b₂‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _
    have hb3_le1 : ‖b₃‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _
    have hℓ_le1 : ‖(ℓ : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K ℓ
    have hT_quad : ‖T - ((ℓ : K) * t + b₂ * t ^ 2)‖ ≤ ‖t‖ ^ 3 := by
      have hsp : T - ((ℓ : K) * t + b₂ * t ^ 2) =
          (T - ((ℓ : K) * t + b₂ * t ^ 2 + b₃ * t ^ 3)) + b₃ * t ^ 3 := by ring
      rw [hsp]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact hT_cub.trans (pow_le_pow_of_le_one (norm_nonneg t) ht_le1 (by omega))
      · rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg t) 3) hb3_le1
    have hT_lin : ‖T - (ℓ : K) * t‖ ≤ ‖t‖ ^ 2 := by
      have hsp : T - (ℓ : K) * t = (T - ((ℓ : K) * t + b₂ * t ^ 2)) + b₂ * t ^ 2 := by ring
      rw [hsp]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact hT_quad.trans (pow_le_pow_of_le_one (norm_nonneg t) ht_le1 (by omega))
      · rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg t) 2) hb2_le1
    have hT_le_t : ‖T‖ ≤ ‖t‖ := by
      have hsp : T = (T - (ℓ : K) * t) + (ℓ : K) * t := by ring
      rw [hsp]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact hT_lin.trans ((pow_le_pow_of_le_one (norm_nonneg t) ht_le1
          (show 1 ≤ 2 by omega)).trans_eq (pow_one _))
      · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg t) hℓ_le1
    have hT_δr : ‖T‖ ≤ δ_r :=
      hT_le_t.trans (hm_δ.le.trans ((min_le_left _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hT_η : ‖T‖ ≤ η :=
      hT_le_t.trans (hm_δ.le.trans ((min_le_left _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have h1pt_ne0 : (1 : K) + t ≠ 0 := fun h0 ↦
      zero_ne_one (by
        have hn := ultrametric_norm_one_add_eq_one_of_lt (ht_half.trans_lt (by norm_num))
        rwa [h0, norm_zero] at hn)
    have hvt_pow : (v * (1 + t)) ^ ℓ = v ^ ℓ * (1 + T) := by
      dsimp only [T]; rw [mul_pow]; ring
    have hvt_not_pow : ∀ r : ℤ, (q ^ ℓ) ^ r * (v * (1 + t)) ^ ℓ ≠ 1 := by
      rw [hvt_pow]; exact hη hT_η
    have hid_Z := sum_tateZeta_zeta_mul hq1 hℓ hζ_pow hζ_ne1 (mul_ne_zero hv0 h1pt_ne0) hvt_not_pow
    have harg_eq : ∀ k : ℕ, ζ ^ k * (v * (1 + t)) = ζ ^ k * v * (1 + t) := fun _ ↦ by ring
    simp_rw [harg_eq, hvt_pow] at hid_Z
    -- LHS approximation:
    have hlhs_ap : ‖(∑ k ∈ R_idx, tateZeta (ζ ^ k * v * (1 + t)) q) -
        ((∑ k ∈ R_idx, tateZeta (ζ ^ k * v) q) +
          (∑ k ∈ R_idx, tateC 1 (ζ ^ k * v) q) * t +
          (∑ k ∈ R_idx, tateC 2 (ζ ^ k * v) q) * t ^ 2)‖ ≤ M_sum * ‖t‖ ^ 3 := by
      have hsp : (∑ k ∈ R_idx, tateZeta (ζ ^ k * v * (1 + t)) q) -
          ((∑ k ∈ R_idx, tateZeta (ζ ^ k * v) q) +
            (∑ k ∈ R_idx, tateC 1 (ζ ^ k * v) q) * t +
            (∑ k ∈ R_idx, tateC 2 (ζ ^ k * v) q) * t ^ 2) =
          ∑ k ∈ R_idx.attach,
            (tateZeta (ζ ^ k.1 * v * (1 + t)) q -
              (tateZeta (ζ ^ k.1 * v) q + tateC 1 (ζ ^ k.1 * v) q * t +
                tateC 2 (ζ ^ k.1 * v) q * t ^ 2)) := by
        rw [← Finset.sum_attach R_idx (fun k ↦ tateZeta (ζ ^ k * v * (1 + t)) q),
          ← Finset.sum_attach R_idx (fun k ↦ tateZeta (ζ ^ k * v) q),
          ← Finset.sum_attach R_idx (fun k ↦ tateC 1 (ζ ^ k * v) q),
          ← Finset.sum_attach R_idx (fun k ↦ tateC 2 (ζ ^ k * v) q)]
        simp only [Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsp]
      calc ‖_‖ ≤ ∑ k ∈ R_idx.attach, ‖tateZeta (ζ ^ k.1 * v * (1 + t)) q -
            (tateZeta (ζ ^ k.1 * v) q + tateC 1 (ζ ^ k.1 * v) q * t +
              tateC 2 (ζ ^ k.1 * v) q * t ^ 2)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ R_idx.attach, M_fn k * ‖t‖ ^ 3 := Finset.sum_le_sum fun k hk ↦
            hap_fn k (hm_δ.le.trans ((min_le_right _ _).trans (Finset.inf'_le δ_fn hk)))
        _ = M_sum * ‖t‖ ^ 3 := (Finset.sum_mul _ _ _).symm
    -- RHS approximation:
    have hT_le1 : ‖T‖ ≤ 1 := hT_le_t.trans ht_le1
    have hT2_le1 : ‖T ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg T) hT_le1
    have hrhs_T : ‖tateZeta (v ^ ℓ * (1 + T)) (q ^ ℓ) -
        (tateZeta (v ^ ℓ) (q ^ ℓ) + tateC 1 (v ^ ℓ) (q ^ ℓ) * T +
          tateC 2 (v ^ ℓ) (q ^ ℓ) * T ^ 2)‖ ≤ M_rhs * ‖t‖ ^ 3 := by
      have hZr := (hap_r hT_δr).1
      have hsp : tateZeta (v ^ ℓ * (1 + T)) (q ^ ℓ) -
          (tateZeta (v ^ ℓ) (q ^ ℓ) + tateC 1 (v ^ ℓ) (q ^ ℓ) * T +
            tateC 2 (v ^ ℓ) (q ^ ℓ) * T ^ 2) =
          (tateZeta (v ^ ℓ * (1 + T)) (q ^ ℓ) -
            (tateZeta (v ^ ℓ) (q ^ ℓ) + tateC 1 (v ^ ℓ) (q ^ ℓ) * T +
              tateC 2 (v ^ ℓ) (q ^ ℓ) * T ^ 2 + tateC 3 (v ^ ℓ) (q ^ ℓ) * T ^ 3 +
              tateC 4 (v ^ ℓ) (q ^ ℓ) * T ^ 4 + tateC 5 (v ^ ℓ) (q ^ ℓ) * T ^ 5)) +
          T ^ 3 * (tateC 3 (v ^ ℓ) (q ^ ℓ) + tateC 4 (v ^ ℓ) (q ^ ℓ) * T +
            tateC 5 (v ^ ℓ) (q ^ ℓ) * T ^ 2) := by ring
      rw [hsp]
      have htail : ‖T ^ 3 * (tateC 3 (v ^ ℓ) (q ^ ℓ) + tateC 4 (v ^ ℓ) (q ^ ℓ) * T +
          tateC 5 (v ^ ℓ) (q ^ ℓ) * T ^ 2)‖ ≤
          (‖tateC 3 (v ^ ℓ) (q ^ ℓ)‖ + ‖tateC 4 (v ^ ℓ) (q ^ ℓ)‖ +
            ‖tateC 5 (v ^ ℓ) (q ^ ℓ)‖) * ‖T‖ ^ 3 := by
        rw [norm_mul, norm_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg T) 3)
        have ha := norm_add_le (tateC 3 (v ^ ℓ) (q ^ ℓ) + tateC 4 (v ^ ℓ) (q ^ ℓ) * T)
          (tateC 5 (v ^ ℓ) (q ^ ℓ) * T ^ 2)
        have hb := norm_add_le (tateC 3 (v ^ ℓ) (q ^ ℓ)) (tateC 4 (v ^ ℓ) (q ^ ℓ) * T)
        have h4 : ‖tateC 4 (v ^ ℓ) (q ^ ℓ) * T‖ ≤ ‖tateC 4 (v ^ ℓ) (q ^ ℓ)‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hT_le1
        have h5 : ‖tateC 5 (v ^ ℓ) (q ^ ℓ) * T ^ 2‖ ≤ ‖tateC 5 (v ^ ℓ) (q ^ ℓ)‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hT2_le1
        linarith
      have hT63 : ‖T‖ ^ 6 ≤ ‖T‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg T) hT_le1 (by omega)
      have hT3_t3 : ‖T‖ ^ 3 ≤ ‖t‖ ^ 3 := pow_le_pow_left₀ (norm_nonneg T) hT_le_t 3
      have hMr_nn : 0 ≤ M_rhs := by dsimp only [M_rhs]; positivity
      calc ‖_‖ ≤ M_rhs * ‖T‖ ^ 3 := by
            have ha := norm_add_le
              (tateZeta (v ^ ℓ * (1 + T)) (q ^ ℓ) -
                (tateZeta (v ^ ℓ) (q ^ ℓ) + tateC 1 (v ^ ℓ) (q ^ ℓ) * T +
                  tateC 2 (v ^ ℓ) (q ^ ℓ) * T ^ 2 + tateC 3 (v ^ ℓ) (q ^ ℓ) * T ^ 3 +
                  tateC 4 (v ^ ℓ) (q ^ ℓ) * T ^ 4 + tateC 5 (v ^ ℓ) (q ^ ℓ) * T ^ 5))
              (T ^ 3 * (tateC 3 (v ^ ℓ) (q ^ ℓ) + tateC 4 (v ^ ℓ) (q ^ ℓ) * T +
                tateC 5 (v ^ ℓ) (q ^ ℓ) * T ^ 2))
            dsimp only [M_rhs]; linarith [mul_le_mul_of_nonneg_left hT63 hMr0.le]
        _ ≤ M_rhs * ‖t‖ ^ 3 := mul_le_mul_of_nonneg_left hT3_t3 hMr_nn
    have hT2_diff : ‖T ^ 2 - (ℓ : K) ^ 2 * t ^ 2‖ ≤ 2 * ‖t‖ ^ 3 := by
      have hfac : T ^ 2 - (ℓ : K) ^ 2 * t ^ 2 = (T - (ℓ : K) * t) * (T + (ℓ : K) * t) := by ring
      rw [hfac, norm_mul]
      have hsum_t : ‖T + (ℓ : K) * t‖ ≤ 2 * ‖t‖ := by
        have ha := norm_add_le T ((ℓ : K) * t)
        have hb : ‖(ℓ : K) * t‖ ≤ ‖t‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg t) hℓ_le1
        linarith
      calc ‖T - (ℓ : K) * t‖ * ‖T + (ℓ : K) * t‖
          ≤ ‖t‖ ^ 2 * (2 * ‖t‖) :=
            mul_le_mul hT_lin hsum_t (norm_nonneg _) (pow_nonneg (norm_nonneg t) 2)
        _ = 2 * ‖t‖ ^ 3 := by ring
    have hrhs_ap : ‖(ℓ : K) * tateZeta (v ^ ℓ * (1 + T)) (q ^ ℓ) -
        ((ℓ : K) * tateZeta (v ^ ℓ) (q ^ ℓ) +
          ((ℓ : K) ^ 2 * tateC 1 (v ^ ℓ) (q ^ ℓ)) * t +
          ((ℓ : K) ^ 3 * tateC 2 (v ^ ℓ) (q ^ ℓ) +
            (ℓ : K) * b₂ * tateC 1 (v ^ ℓ) (q ^ ℓ)) * t ^ 2)‖ ≤
        (M_rhs + ‖tateC 1 (v ^ ℓ) (q ^ ℓ)‖ + 2 * ‖tateC 2 (v ^ ℓ) (q ^ ℓ)‖) * ‖t‖ ^ 3 := by
      have hid_r : (ℓ : K) * tateZeta (v ^ ℓ * (1 + T)) (q ^ ℓ) -
          ((ℓ : K) * tateZeta (v ^ ℓ) (q ^ ℓ) +
            ((ℓ : K) ^ 2 * tateC 1 (v ^ ℓ) (q ^ ℓ)) * t +
            ((ℓ : K) ^ 3 * tateC 2 (v ^ ℓ) (q ^ ℓ) +
              (ℓ : K) * b₂ * tateC 1 (v ^ ℓ) (q ^ ℓ)) * t ^ 2) =
          (ℓ : K) * ((tateZeta (v ^ ℓ * (1 + T)) (q ^ ℓ) -
              (tateZeta (v ^ ℓ) (q ^ ℓ) + tateC 1 (v ^ ℓ) (q ^ ℓ) * T +
                tateC 2 (v ^ ℓ) (q ^ ℓ) * T ^ 2)) +
            tateC 1 (v ^ ℓ) (q ^ ℓ) * (T - ((ℓ : K) * t + b₂ * t ^ 2)) +
            tateC 2 (v ^ ℓ) (q ^ ℓ) * (T ^ 2 - (ℓ : K) ^ 2 * t ^ 2)) := by ring
      rw [hid_r, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hℓ_le1).trans ?_
      have ha := norm_add_le
        ((tateZeta (v ^ ℓ * (1 + T)) (q ^ ℓ) -
          (tateZeta (v ^ ℓ) (q ^ ℓ) + tateC 1 (v ^ ℓ) (q ^ ℓ) * T +
            tateC 2 (v ^ ℓ) (q ^ ℓ) * T ^ 2)) +
          tateC 1 (v ^ ℓ) (q ^ ℓ) * (T - ((ℓ : K) * t + b₂ * t ^ 2)))
        (tateC 2 (v ^ ℓ) (q ^ ℓ) * (T ^ 2 - (ℓ : K) ^ 2 * t ^ 2))
      have hb := norm_add_le
        (tateZeta (v ^ ℓ * (1 + T)) (q ^ ℓ) -
          (tateZeta (v ^ ℓ) (q ^ ℓ) + tateC 1 (v ^ ℓ) (q ^ ℓ) * T +
            tateC 2 (v ^ ℓ) (q ^ ℓ) * T ^ 2))
        (tateC 1 (v ^ ℓ) (q ^ ℓ) * (T - ((ℓ : K) * t + b₂ * t ^ 2)))
      have hm1 : ‖tateC 1 (v ^ ℓ) (q ^ ℓ) * (T - ((ℓ : K) * t + b₂ * t ^ 2))‖ ≤
          ‖tateC 1 (v ^ ℓ) (q ^ ℓ)‖ * ‖t‖ ^ 3 := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left hT_quad (norm_nonneg _)
      have hm2 : ‖tateC 2 (v ^ ℓ) (q ^ ℓ) * (T ^ 2 - (ℓ : K) ^ 2 * t ^ 2)‖ ≤
          2 * ‖tateC 2 (v ^ ℓ) (q ^ ℓ)‖ * ‖t‖ ^ 3 := by
        rw [norm_mul]
        calc ‖tateC 2 (v ^ ℓ) (q ^ ℓ)‖ * ‖T ^ 2 - (ℓ : K) ^ 2 * t ^ 2‖
            ≤ ‖tateC 2 (v ^ ℓ) (q ^ ℓ)‖ * (2 * ‖t‖ ^ 3) :=
              mul_le_mul_of_nonneg_left hT2_diff (norm_nonneg _)
          _ = 2 * ‖tateC 2 (v ^ ℓ) (q ^ ℓ)‖ * ‖t‖ ^ 3 := by ring
      linarith
    have hdiff_eq : c₀ + c₁ * t + c₂ * t ^ 2 =
        ((ℓ : K) * tateZeta (v ^ ℓ * (1 + T)) (q ^ ℓ) -
          ((ℓ : K) * tateZeta (v ^ ℓ) (q ^ ℓ) +
            ((ℓ : K) ^ 2 * tateC 1 (v ^ ℓ) (q ^ ℓ)) * t +
            ((ℓ : K) ^ 3 * tateC 2 (v ^ ℓ) (q ^ ℓ) +
              (ℓ : K) * b₂ * tateC 1 (v ^ ℓ) (q ^ ℓ)) * t ^ 2)) -
        ((∑ k ∈ R_idx, tateZeta (ζ ^ k * v * (1 + t)) q) -
          ((∑ k ∈ R_idx, tateZeta (ζ ^ k * v) q) +
            (∑ k ∈ R_idx, tateC 1 (ζ ^ k * v) q) * t +
            (∑ k ∈ R_idx, tateC 2 (ζ ^ k * v) q) * t ^ 2)) := by
      dsimp only [c₀, c₁, c₂, R_idx]
      linear_combination hid_Z
    rw [hdiff_eq]
    refine (norm_sub_le _ _).trans ?_
    dsimp only [C_tot]; linarith
  obtain ⟨_, hc₁, hc₂⟩ := ultrametric_deg2_zero hq0 hq1 c₀ c₁ c₂ C_tot hdeg2
  constructor
  · have hsum_c1 : (∑ k ∈ R_idx, tateC 1 (ζ ^ k * v) q) =
        (∑ k ∈ R_idx, tateShortX (ζ ^ k * v) q) + (ℓ : K) * (2 * tateS 1 q - 1 / 12) := by
      have hcongr : ∑ k ∈ R_idx, tateC 1 (ζ ^ k * v) q =
          ∑ k ∈ R_idx, (tateShortX (ζ ^ k * v) q + (2 * tateS 1 q - 1 / 12)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [tateC_one_eq (mul_ne_zero (pow_ne_zero k hζ0) hv0) (hζv_not_pow k)]; ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hrhs_c1 : tateC 1 (v ^ ℓ) (q ^ ℓ) =
        tateShortX (v ^ ℓ) (q ^ ℓ) + 2 * tateS 1 (q ^ ℓ) - 1 / 12 :=
      tateC_one_eq (pow_ne_zero ℓ hv0) hv_not_pow
    have hsp0 := Finset.add_sum_erase (Finset.range ℓ)
      (fun k ↦ tateShortX (ζ ^ k * v) q) (Finset.mem_range.mpr hℓ.pos)
    rw [pow_zero, one_mul] at hsp0
    have hzeta_sum := sum_erase_zero_tateShortX_zeta hq0 hq1 hℓ hζ_pow hζ_ne1
    rw [Finset.sum_sub_distrib, hzeta_sum]
    dsimp only [c₁, R_idx] at hc₁ hsum_c1
    rw [hsum_c1, hrhs_c1, ← hsp0] at hc₁
    linear_combination hc₁
  · have h2y : 2 * (∑ k ∈ R_idx, tateShortY (ζ ^ k * v) q) =
        2 * (ℓ : K) ^ 3 * tateShortY (v ^ ℓ) (q ^ ℓ) := by
      have hlhs_y : 2 * (∑ k ∈ R_idx, tateC 2 (ζ ^ k * v) q) +
          (∑ k ∈ R_idx, tateC 1 (ζ ^ k * v) q) =
          2 * ∑ k ∈ R_idx, tateShortY (ζ ^ k * v) q := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦
          two_mul_tateC_two_add_tateC_one (mul_ne_zero (pow_ne_zero k hζ0) hv0) (hζv_not_pow k)
      have hrhs_y := two_mul_tateC_two_add_tateC_one (pow_ne_zero ℓ hv0) hv_not_pow
      dsimp only [c₁, c₂] at hc₁ hc₂
      linear_combination 2 * hc₂ + hc₁ - hlhs_y + (ℓ : K) ^ 3 * hrhs_y +
        ((ℓ : K) * tateC 1 (v ^ ℓ) (q ^ ℓ)) * hb23.1
    dsimp only [R_idx] at h2y
    linear_combination (1 / 2 : K) * h2y

/-- **`⟨q⟩` Orbit Sum at the Origin (`w = 1`) on `E_short(q^ℓ)`**:
For `0 < ‖q‖ < 1` and `2 ≤ ℓ`,
`∑_{k = 1}^{ℓ - 1} tateShortX (q^k) (q^ℓ) = 2 * tateS 1 q - 2 * ℓ * tateS 1 (q^ℓ) + (ℓ - 1) / 12`. -/
theorem sum_erase_zero_tateShortX_q_pow {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) :
    (∑ k ∈ (Finset.range ℓ).erase 0, tateShortX (q ^ k) (q ^ ℓ)) =
      2 * tateS 1 q - 2 * (ℓ : K) * tateS 1 (q ^ ℓ) + ((ℓ : K) - 1) / 12 := by
  classical
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hℓ_pos : 0 < ℓ := by omega
  have hqℓ0 : 0 < ‖q ^ ℓ‖ := by rw [norm_pow]; exact pow_pos hq0 ℓ
  have hqℓ1 : ‖q ^ ℓ‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  let S_idx := (Finset.range ℓ).erase 0
  have hS_ne : S_idx.Nonempty := ⟨1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hℓ2⟩⟩
  have hqk_not_pow : ∀ k ∈ S_idx, ∀ m : ℤ, (q ^ ℓ) ^ m * q ^ k ≠ 1 := by
    intro k hk m hm
    have hk_ne0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hk_lt : k < ℓ := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    rw [← zpow_natCast q ℓ, ← zpow_mul, ← zpow_natCast q k, ← zpow_add₀ hq_ne0] at hm
    have hn := congrArg norm hm
    rw [norm_one, norm_zpow] at hn
    have hexp0 : (ℓ : ℤ) * m + (k : ℤ) = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hgt1 : 1 < ‖q‖ ^ ((ℓ : ℤ) * m + (k : ℤ)) := by
          have hp : -((ℓ : ℤ) * m + (k : ℤ)) > 0 := by omega
          obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hp.le
          have hd0 : d ≠ 0 := by omega
          have heq : (ℓ : ℤ) * m + (k : ℤ) = -(d : ℤ) := by omega
          rw [heq, zpow_neg, zpow_natCast, one_lt_inv₀ (pow_pos hq0 d)]
          exact pow_lt_one₀ (norm_nonneg q) hq1 hd0
        exact hgt1.ne' hn
      · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hgt.le
        have hd0 : d ≠ 0 := by omega
        rw [hd, zpow_natCast] at hn
        exact (pow_lt_one₀ (norm_nonneg q) hq1 hd0).ne hn
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · have hm_le : m ≤ -1 := by omega
      have hmul_le : (ℓ : ℤ) * m ≤ (ℓ : ℤ) * (-1) :=
        Int.mul_le_mul_of_nonneg_left hm_le (by omega)
      omega
    · omega
    · have hm_ge : 1 ≤ m := by omega
      have hmul_ge : (ℓ : ℤ) * 1 ≤ (ℓ : ℤ) * m :=
        Int.mul_le_mul_of_nonneg_left hm_ge (by omega)
      omega
  have hex_ap : ∀ k : S_idx, ∃ (δ M : ℝ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < M ∧
      ∀ {t : K}, ‖t‖ ≤ δ →
        ‖tateZeta (q ^ k.1 * (1 + t)) (q ^ ℓ) -
          (tateZeta (q ^ k.1) (q ^ ℓ) + tateC 1 (q ^ k.1) (q ^ ℓ) * t)‖ ≤ M * ‖t‖ ^ 2 := by
    intro k
    obtain ⟨δ, M, hδ0, hδh, hM0, hap⟩ :=
      tateZeta_and_tateShortX_mul_one_add_approx hqℓ0 hqℓ1 (pow_ne_zero k.1 hq_ne0)
        (hqk_not_pow k.1 k.2)
    refine ⟨δ, M + ‖tateC 2 (q ^ k.1) (q ^ ℓ)‖ + ‖tateC 3 (q ^ k.1) (q ^ ℓ)‖ +
        ‖tateC 4 (q ^ k.1) (q ^ ℓ)‖ + ‖tateC 5 (q ^ k.1) (q ^ ℓ)‖,
      hδ0, hδh, by positivity, fun {t} ht ↦ ?_⟩
    have ht1 : ‖t‖ ≤ 1 := ht.trans (by linarith)
    have ht2 : ‖t ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht1
    have ht3 : ‖t ^ 3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht1
    have hZ := (hap ht).1
    have hsp : tateZeta (q ^ k.1 * (1 + t)) (q ^ ℓ) -
        (tateZeta (q ^ k.1) (q ^ ℓ) + tateC 1 (q ^ k.1) (q ^ ℓ) * t) =
        (tateZeta (q ^ k.1 * (1 + t)) (q ^ ℓ) -
          (tateZeta (q ^ k.1) (q ^ ℓ) + tateC 1 (q ^ k.1) (q ^ ℓ) * t +
            tateC 2 (q ^ k.1) (q ^ ℓ) * t ^ 2 + tateC 3 (q ^ k.1) (q ^ ℓ) * t ^ 3 +
            tateC 4 (q ^ k.1) (q ^ ℓ) * t ^ 4 + tateC 5 (q ^ k.1) (q ^ ℓ) * t ^ 5)) +
        t ^ 2 * (tateC 2 (q ^ k.1) (q ^ ℓ) + tateC 3 (q ^ k.1) (q ^ ℓ) * t +
          tateC 4 (q ^ k.1) (q ^ ℓ) * t ^ 2 + tateC 5 (q ^ k.1) (q ^ ℓ) * t ^ 3) := by ring
    rw [hsp]
    have htail : ‖t ^ 2 * (tateC 2 (q ^ k.1) (q ^ ℓ) + tateC 3 (q ^ k.1) (q ^ ℓ) * t +
        tateC 4 (q ^ k.1) (q ^ ℓ) * t ^ 2 + tateC 5 (q ^ k.1) (q ^ ℓ) * t ^ 3)‖ ≤
        (‖tateC 2 (q ^ k.1) (q ^ ℓ)‖ + ‖tateC 3 (q ^ k.1) (q ^ ℓ)‖ +
          ‖tateC 4 (q ^ k.1) (q ^ ℓ)‖ + ‖tateC 5 (q ^ k.1) (q ^ ℓ)‖) * ‖t‖ ^ 2 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 2)
      have ha := norm_add_le
        (tateC 2 (q ^ k.1) (q ^ ℓ) + tateC 3 (q ^ k.1) (q ^ ℓ) * t +
          tateC 4 (q ^ k.1) (q ^ ℓ) * t ^ 2)
        (tateC 5 (q ^ k.1) (q ^ ℓ) * t ^ 3)
      have hb := norm_add_le
        (tateC 2 (q ^ k.1) (q ^ ℓ) + tateC 3 (q ^ k.1) (q ^ ℓ) * t)
        (tateC 4 (q ^ k.1) (q ^ ℓ) * t ^ 2)
      have hc := norm_add_le (tateC 2 (q ^ k.1) (q ^ ℓ)) (tateC 3 (q ^ k.1) (q ^ ℓ) * t)
      have hm1 : ‖tateC 3 (q ^ k.1) (q ^ ℓ) * t‖ ≤ ‖tateC 3 (q ^ k.1) (q ^ ℓ)‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht1
      have hm2 : ‖tateC 4 (q ^ k.1) (q ^ ℓ) * t ^ 2‖ ≤ ‖tateC 4 (q ^ k.1) (q ^ ℓ)‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht2
      have hm3 : ‖tateC 5 (q ^ k.1) (q ^ ℓ) * t ^ 3‖ ≤ ‖tateC 5 (q ^ k.1) (q ^ ℓ)‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht3
      linarith
    have ht62 : ‖t‖ ^ 6 ≤ ‖t‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg t) ht1 (by omega)
    have ha := norm_add_le
      (tateZeta (q ^ k.1 * (1 + t)) (q ^ ℓ) -
        (tateZeta (q ^ k.1) (q ^ ℓ) + tateC 1 (q ^ k.1) (q ^ ℓ) * t +
          tateC 2 (q ^ k.1) (q ^ ℓ) * t ^ 2 + tateC 3 (q ^ k.1) (q ^ ℓ) * t ^ 3 +
          tateC 4 (q ^ k.1) (q ^ ℓ) * t ^ 4 + tateC 5 (q ^ k.1) (q ^ ℓ) * t ^ 5))
      (t ^ 2 * (tateC 2 (q ^ k.1) (q ^ ℓ) + tateC 3 (q ^ k.1) (q ^ ℓ) * t +
        tateC 4 (q ^ k.1) (q ^ ℓ) * t ^ 2 + tateC 5 (q ^ k.1) (q ^ ℓ) * t ^ 3))
    linarith [mul_le_mul_of_nonneg_left ht62 hM0.le]
  choose δ_fn M_fn hδ0_fn _ _ hap_fn using hex_ap
  let δ₀ : ℝ := min (1 / 2) (S_idx.attach.inf' (Finset.attach_nonempty_iff.mpr hS_ne) δ_fn)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num)
    ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hδ0_fn k)
  let M_sum : ℝ := ∑ k ∈ S_idx.attach, M_fn k
  let C_Z1 : ℝ := 1 + ‖tateS 1 q‖ + ‖(tateS 3 q + 2 * tateS 1 q) / 3‖ +
    ‖(tateS 3 q + tateS 1 q) / 2‖ +
    ‖tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5‖
  let C_Zℓ : ℝ := 1 + ‖tateS 1 (q ^ ℓ)‖ + ‖(tateS 3 (q ^ ℓ) + 2 * tateS 1 (q ^ ℓ)) / 3‖ +
    ‖(tateS 3 (q ^ ℓ) + tateS 1 (q ^ ℓ)) / 2‖ +
    ‖tateS 5 (q ^ ℓ) / 60 + 7 * tateS 3 (q ^ ℓ) / 12 + 2 * tateS 1 (q ^ ℓ) / 5‖
  set SZ_q : K := ∑ k ∈ S_idx, tateZeta (q ^ k) (q ^ ℓ)
  set SC1_q : K := ∑ k ∈ S_idx, tateC 1 (q ^ k) (q ^ ℓ)
  let c₁ : K := SZ_q - ((ℓ : K) - 1) / 2
  let c₂ : K := 2 * tateS 1 (q ^ ℓ) + SC1_q - 2 * tateS 1 q
  have hpow_tend : Tendsto (fun m : ℕ ↦ ‖q‖ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1
  have hdeg2 : ∀ᶠ m : ℕ in atTop,
      ‖(0 : K) + c₁ * (q ^ m) + c₂ * (q ^ m) ^ 2‖ ≤
        (C_Zℓ + M_sum + C_Z1) * ‖q ^ m‖ ^ 3 := by
    filter_upwards [hpow_tend.eventually (gt_mem_nhds hδ₀_pos)] with m hm_δ
    rw [← norm_pow] at hm_δ
    set t := q ^ m
    have ht_ne0 : t ≠ 0 := pow_ne_zero m hq_ne0
    have ht_half : ‖t‖ ≤ 1 / 2 := hm_δ.le.trans (min_le_left _ _)
    have ht_le1 : ‖t‖ ≤ 1 := ht_half.trans (by norm_num)
    have ht2_le1 : ‖t ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht_le1
    have ht3_le1 : ‖t ^ 3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht_le1
    have hid := sum_tateZeta_q_pow_mul hq_ne0 hq1 hℓ_pos (1 + t)
    have hsp0 := Finset.add_sum_erase (Finset.range ℓ)
      (fun k ↦ tateZeta (q ^ k * (1 + t)) (q ^ ℓ)) (Finset.mem_range.mpr hℓ_pos)
    rw [pow_zero, one_mul] at hsp0
    rw [← hsp0] at hid
    have hzero_id : t * tateZeta (1 + t) (q ^ ℓ) +
        t * (∑ k ∈ S_idx, tateZeta (q ^ k * (1 + t)) (q ^ ℓ)) -
        t * tateZeta (1 + t) q - (((ℓ : K) - 1) / 2) * t = 0 := by
      linear_combination t * hid
    have hlaur : ∀ {q' : K}, ‖q'‖ < 1 →
        ‖t * tateZeta (1 + t) q' - (-1 - t / 2 + 2 * tateS 1 q' * t ^ 2)‖ ≤
          (1 + ‖tateS 1 q'‖ + ‖(tateS 3 q' + 2 * tateS 1 q') / 3‖ +
            ‖(tateS 3 q' + tateS 1 q') / 2‖ +
            ‖tateS 5 q' / 60 + 7 * tateS 3 q' / 12 + 2 * tateS 1 q' / 5‖) * ‖t‖ ^ 3 := by
      intro q' hq'1
      have hL := (tateZeta_and_tateShortX_one_add_approx hq'1 ht_ne0 ht_half).1
      have hsp : t * tateZeta (1 + t) q' - (-1 - t / 2 + 2 * tateS 1 q' * t ^ 2) =
          (t * tateZeta (1 + t) q' -
            (-1 - t / 2 + 2 * tateS 1 q' * t ^ 2 - tateS 1 q' * t ^ 3 +
              ((tateS 3 q' + 2 * tateS 1 q') / 3) * t ^ 4 -
              ((tateS 3 q' + tateS 1 q') / 2) * t ^ 5 +
              (tateS 5 q' / 60 + 7 * tateS 3 q' / 12 + 2 * tateS 1 q' / 5) * t ^ 6)) +
          t ^ 3 * (-tateS 1 q' + ((tateS 3 q' + 2 * tateS 1 q') / 3) * t -
            ((tateS 3 q' + tateS 1 q') / 2) * t ^ 2 +
            (tateS 5 q' / 60 + 7 * tateS 3 q' / 12 + 2 * tateS 1 q' / 5) * t ^ 3) := by ring
      rw [hsp]
      have hL' : ‖t * tateZeta (1 + t) q' -
          (-1 - t / 2 + 2 * tateS 1 q' * t ^ 2 - tateS 1 q' * t ^ 3 +
            ((tateS 3 q' + 2 * tateS 1 q') / 3) * t ^ 4 -
            ((tateS 3 q' + tateS 1 q') / 2) * t ^ 5 +
            (tateS 5 q' / 60 + 7 * tateS 3 q' / 12 + 2 * tateS 1 q' / 5) * t ^ 6)‖ ≤ ‖t‖ ^ 3 :=
        hL.trans (pow_le_pow_of_le_one (norm_nonneg t) ht_le1 (by omega))
      have hrem : ‖-tateS 1 q' + ((tateS 3 q' + 2 * tateS 1 q') / 3) * t -
          ((tateS 3 q' + tateS 1 q') / 2) * t ^ 2 +
          (tateS 5 q' / 60 + 7 * tateS 3 q' / 12 + 2 * tateS 1 q' / 5) * t ^ 3‖ ≤
          ‖tateS 1 q'‖ + ‖(tateS 3 q' + 2 * tateS 1 q') / 3‖ +
            ‖(tateS 3 q' + tateS 1 q') / 2‖ +
            ‖tateS 5 q' / 60 + 7 * tateS 3 q' / 12 + 2 * tateS 1 q' / 5‖ := by
        have h_1 := norm_add_le
          (-tateS 1 q' + ((tateS 3 q' + 2 * tateS 1 q') / 3) * t -
            ((tateS 3 q' + tateS 1 q') / 2) * t ^ 2)
          ((tateS 5 q' / 60 + 7 * tateS 3 q' / 12 + 2 * tateS 1 q' / 5) * t ^ 3)
        have h_2 := norm_sub_le
          (-tateS 1 q' + ((tateS 3 q' + 2 * tateS 1 q') / 3) * t)
          (((tateS 3 q' + tateS 1 q') / 2) * t ^ 2)
        have h_3 := norm_add_le (-tateS 1 q') (((tateS 3 q' + 2 * tateS 1 q') / 3) * t)
        rw [norm_neg] at h_3
        have hm1 : ‖((tateS 3 q' + 2 * tateS 1 q') / 3) * t‖ ≤
            ‖(tateS 3 q' + 2 * tateS 1 q') / 3‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht_le1
        have hm2 : ‖((tateS 3 q' + tateS 1 q') / 2) * t ^ 2‖ ≤
            ‖(tateS 3 q' + tateS 1 q') / 2‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht2_le1
        have hm3 : ‖(tateS 5 q' / 60 + 7 * tateS 3 q' / 12 + 2 * tateS 1 q' / 5) * t ^ 3‖ ≤
            ‖tateS 5 q' / 60 + 7 * tateS 3 q' / 12 + 2 * tateS 1 q' / 5‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht3_le1
        linarith
      have hmul_rem : ‖t ^ 3 * (-tateS 1 q' + ((tateS 3 q' + 2 * tateS 1 q') / 3) * t -
          ((tateS 3 q' + tateS 1 q') / 2) * t ^ 2 +
          (tateS 5 q' / 60 + 7 * tateS 3 q' / 12 + 2 * tateS 1 q' / 5) * t ^ 3)‖ ≤
          (‖tateS 1 q'‖ + ‖(tateS 3 q' + 2 * tateS 1 q') / 3‖ +
            ‖(tateS 3 q' + tateS 1 q') / 2‖ +
            ‖tateS 5 q' / 60 + 7 * tateS 3 q' / 12 + 2 * tateS 1 q' / 5‖) * ‖t‖ ^ 3 := by
        rw [norm_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right hrem (pow_nonneg (norm_nonneg t) 3)
      have ha := norm_add_le
        (t * tateZeta (1 + t) q' -
          (-1 - t / 2 + 2 * tateS 1 q' * t ^ 2 - tateS 1 q' * t ^ 3 +
            ((tateS 3 q' + 2 * tateS 1 q') / 3) * t ^ 4 -
            ((tateS 3 q' + tateS 1 q') / 2) * t ^ 5 +
            (tateS 5 q' / 60 + 7 * tateS 3 q' / 12 + 2 * tateS 1 q' / 5) * t ^ 6))
        (t ^ 3 * (-tateS 1 q' + ((tateS 3 q' + 2 * tateS 1 q') / 3) * t -
          ((tateS 3 q' + tateS 1 q') / 2) * t ^ 2 +
          (tateS 5 q' / 60 + 7 * tateS 3 q' / 12 + 2 * tateS 1 q' / 5) * t ^ 3))
      linarith
    have hP1 : ‖t * tateZeta (1 + t) (q ^ ℓ) -
        (-1 - t / 2 + 2 * tateS 1 (q ^ ℓ) * t ^ 2)‖ ≤ C_Zℓ * ‖t‖ ^ 3 := hlaur hqℓ1
    have hP3 : ‖t * tateZeta (1 + t) q -
        (-1 - t / 2 + 2 * tateS 1 q * t ^ 2)‖ ≤ C_Z1 * ‖t‖ ^ 3 := hlaur hq1
    have hP2 : ‖t * (∑ k ∈ S_idx, tateZeta (q ^ k * (1 + t)) (q ^ ℓ)) -
        (SZ_q * t + SC1_q * t ^ 2)‖ ≤ M_sum * ‖t‖ ^ 3 := by
      have hsp : t * (∑ k ∈ S_idx, tateZeta (q ^ k * (1 + t)) (q ^ ℓ)) -
          (SZ_q * t + SC1_q * t ^ 2) =
          t * ∑ k ∈ S_idx.attach,
            (tateZeta (q ^ k.1 * (1 + t)) (q ^ ℓ) -
              (tateZeta (q ^ k.1) (q ^ ℓ) + tateC 1 (q ^ k.1) (q ^ ℓ) * t)) := by
        dsimp only [SZ_q, SC1_q]
        rw [← Finset.sum_attach S_idx (fun k ↦ tateZeta (q ^ k * (1 + t)) (q ^ ℓ)),
          ← Finset.sum_attach S_idx (fun k ↦ tateZeta (q ^ k) (q ^ ℓ)),
          ← Finset.sum_attach S_idx (fun k ↦ tateC 1 (q ^ k) (q ^ ℓ))]
        have h1 : t * (∑ k ∈ S_idx.attach, tateZeta (q ^ k.1 * (1 + t)) (q ^ ℓ)) -
            ((∑ k ∈ S_idx.attach, tateZeta (q ^ k.1) (q ^ ℓ)) * t +
              (∑ k ∈ S_idx.attach, tateC 1 (q ^ k.1) (q ^ ℓ)) * t ^ 2) =
            t * ((∑ k ∈ S_idx.attach, tateZeta (q ^ k.1 * (1 + t)) (q ^ ℓ)) -
              (∑ k ∈ S_idx.attach, tateZeta (q ^ k.1) (q ^ ℓ)) -
              (∑ k ∈ S_idx.attach, tateC 1 (q ^ k.1) (q ^ ℓ)) * t) := by ring
        rw [h1, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsp, norm_mul]
      calc ‖t‖ * ‖_‖ ≤ ‖t‖ * ∑ k ∈ S_idx.attach, ‖tateZeta (q ^ k.1 * (1 + t)) (q ^ ℓ) -
              (tateZeta (q ^ k.1) (q ^ ℓ) + tateC 1 (q ^ k.1) (q ^ ℓ) * t)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg t)
        _ ≤ ‖t‖ * ∑ k ∈ S_idx.attach, M_fn k * ‖t‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦
              hap_fn k (hm_δ.le.trans ((min_le_right _ _).trans (Finset.inf'_le δ_fn hk))))
              (norm_nonneg t)
        _ = M_sum * ‖t‖ ^ 3 := by rw [← Finset.sum_mul]; ring
    set E₁ := t * tateZeta (1 + t) (q ^ ℓ) - (-1 - t / 2 + 2 * tateS 1 (q ^ ℓ) * t ^ 2)
    set E₂ := t * (∑ k ∈ S_idx, tateZeta (q ^ k * (1 + t)) (q ^ ℓ)) - (SZ_q * t + SC1_q * t ^ 2)
    set E₃ := t * tateZeta (1 + t) q - (-1 - t / 2 + 2 * tateS 1 q * t ^ 2)
    have hpoly_eq : (0 : K) + c₁ * t + c₂ * t ^ 2 = -(E₁ + E₂ - E₃) := by
      dsimp only [c₁, c₂, E₁, E₂, E₃]
      linear_combination hzero_id
    rw [hpoly_eq, norm_neg]
    have ha := norm_sub_le (E₁ + E₂) E₃
    have hb := norm_add_le E₁ E₂
    linarith
  obtain ⟨_, _, hc₂⟩ := ultrametric_deg2_zero hq0 hq1 0 c₁ c₂ (C_Zℓ + M_sum + C_Z1) hdeg2
  have hcard_S : (S_idx.card : K) = (ℓ : K) - 1 := by
    have hc : S_idx.card + 1 = ℓ := by
      simpa only [S_idx, Finset.card_range] using
        Finset.card_erase_add_one (Finset.mem_range.mpr hℓ_pos)
    have hcast : ((S_idx.card + 1 : ℕ) : K) = (ℓ : K) := congrArg Nat.cast hc
    push_cast at hcast
    linear_combination hcast
  have hSC1_exp : SC1_q =
      (∑ k ∈ S_idx, tateShortX (q ^ k) (q ^ ℓ)) +
        ((ℓ : K) - 1) * (2 * tateS 1 (q ^ ℓ) - 1 / 12) := by
    dsimp only [SC1_q]
    have hcongr : ∑ k ∈ S_idx, tateC 1 (q ^ k) (q ^ ℓ) =
        ∑ k ∈ S_idx, (tateShortX (q ^ k) (q ^ ℓ) + (2 * tateS 1 (q ^ ℓ) - 1 / 12)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [tateC_one_eq (pow_ne_zero k hq_ne0) (hqk_not_pow k hk)]; ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_S]
  dsimp only [c₂] at hc₂
  linear_combination hc₂ - hSC1_exp

/-- **Full Dual `⟨q⟩` Orbit Sum of `(tateShortX, tateShortY)` from `E_short(q^ℓ)` to `E_short(q)`**:
For `0 < ‖q‖ < 1`, `2 ≤ ℓ`, and any `w ∈ K` with `w ≠ 0` and `∀ m : ℤ, q ^ m * w ≠ 1`:
- `tateShortX w (q^ℓ) + ∑_{k = 1}^{ℓ - 1} (tateShortX (q^k * w) (q^ℓ) - tateShortX (q^k) (q^ℓ)) = tateShortX w q`,
- `∑_{k = 0}^{ℓ - 1} tateShortY (q^k * w) (q^ℓ) = tateShortY w q`. -/
theorem period_orbit_tateShortXY {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) {w : K} (hw0 : w ≠ 0) (hw_not_pow : ∀ m : ℤ, q ^ m * w ≠ 1) :
    tateShortX w (q ^ ℓ) +
        (∑ k ∈ (Finset.range ℓ).erase 0,
          (tateShortX (q ^ k * w) (q ^ ℓ) - tateShortX (q ^ k) (q ^ ℓ))) =
      tateShortX w q ∧
    (∑ k ∈ Finset.range ℓ, tateShortY (q ^ k * w) (q ^ ℓ)) = tateShortY w q := by
  classical
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hℓ_pos : 0 < ℓ := by omega
  have hqℓ0 : 0 < ‖q ^ ℓ‖ := by rw [norm_pow]; exact pow_pos hq0 ℓ
  have hqℓ1 : ‖q ^ ℓ‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  have hqkw_not_pow : ∀ k : ℕ, ∀ m : ℤ, (q ^ ℓ) ^ m * (q ^ k * w) ≠ 1 := by
    intro k m hm
    apply hw_not_pow ((ℓ : ℤ) * m + (k : ℤ))
    rw [zpow_add₀ hq_ne0, zpow_mul, zpow_natCast, zpow_natCast, mul_assoc]
    exact hm
  let R_idx := Finset.range ℓ
  have hR_ne : R_idx.Nonempty := ⟨0, Finset.mem_range.mpr hℓ_pos⟩
  have hex_lhs : ∀ k : R_idx, ∃ (δ M : ℝ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < M ∧
      ∀ {t : K}, ‖t‖ ≤ δ →
        ‖tateZeta (q ^ k.1 * w * (1 + t)) (q ^ ℓ) -
          (tateZeta (q ^ k.1 * w) (q ^ ℓ) + tateC 1 (q ^ k.1 * w) (q ^ ℓ) * t +
            tateC 2 (q ^ k.1 * w) (q ^ ℓ) * t ^ 2)‖ ≤ M * ‖t‖ ^ 3 := by
    intro k
    obtain ⟨δ, M, hδ0, hδh, hM0, hap⟩ :=
      tateZeta_and_tateShortX_mul_one_add_approx hqℓ0 hqℓ1
        (mul_ne_zero (pow_ne_zero k.1 hq_ne0) hw0) (hqkw_not_pow k.1)
    refine ⟨δ, M + ‖tateC 3 (q ^ k.1 * w) (q ^ ℓ)‖ + ‖tateC 4 (q ^ k.1 * w) (q ^ ℓ)‖ +
        ‖tateC 5 (q ^ k.1 * w) (q ^ ℓ)‖, hδ0, hδh, by positivity, fun {t} ht ↦ ?_⟩
    have ht1 : ‖t‖ ≤ 1 := ht.trans (by linarith)
    have ht2 : ‖t ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht1
    have hZ := (hap ht).1
    have hsp : tateZeta (q ^ k.1 * w * (1 + t)) (q ^ ℓ) -
        (tateZeta (q ^ k.1 * w) (q ^ ℓ) + tateC 1 (q ^ k.1 * w) (q ^ ℓ) * t +
          tateC 2 (q ^ k.1 * w) (q ^ ℓ) * t ^ 2) =
        (tateZeta ((q ^ k.1 * w) * (1 + t)) (q ^ ℓ) -
          (tateZeta (q ^ k.1 * w) (q ^ ℓ) + tateC 1 (q ^ k.1 * w) (q ^ ℓ) * t +
            tateC 2 (q ^ k.1 * w) (q ^ ℓ) * t ^ 2 + tateC 3 (q ^ k.1 * w) (q ^ ℓ) * t ^ 3 +
            tateC 4 (q ^ k.1 * w) (q ^ ℓ) * t ^ 4 + tateC 5 (q ^ k.1 * w) (q ^ ℓ) * t ^ 5)) +
        t ^ 3 * (tateC 3 (q ^ k.1 * w) (q ^ ℓ) + tateC 4 (q ^ k.1 * w) (q ^ ℓ) * t +
          tateC 5 (q ^ k.1 * w) (q ^ ℓ) * t ^ 2) := by ring
    rw [hsp]
    have htail : ‖t ^ 3 * (tateC 3 (q ^ k.1 * w) (q ^ ℓ) + tateC 4 (q ^ k.1 * w) (q ^ ℓ) * t +
        tateC 5 (q ^ k.1 * w) (q ^ ℓ) * t ^ 2)‖ ≤
        (‖tateC 3 (q ^ k.1 * w) (q ^ ℓ)‖ + ‖tateC 4 (q ^ k.1 * w) (q ^ ℓ)‖ +
          ‖tateC 5 (q ^ k.1 * w) (q ^ ℓ)‖) * ‖t‖ ^ 3 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 3)
      have ha := norm_add_le (tateC 3 (q ^ k.1 * w) (q ^ ℓ) + tateC 4 (q ^ k.1 * w) (q ^ ℓ) * t)
        (tateC 5 (q ^ k.1 * w) (q ^ ℓ) * t ^ 2)
      have hb := norm_add_le (tateC 3 (q ^ k.1 * w) (q ^ ℓ)) (tateC 4 (q ^ k.1 * w) (q ^ ℓ) * t)
      have h4 : ‖tateC 4 (q ^ k.1 * w) (q ^ ℓ) * t‖ ≤ ‖tateC 4 (q ^ k.1 * w) (q ^ ℓ)‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht1
      have h5 : ‖tateC 5 (q ^ k.1 * w) (q ^ ℓ) * t ^ 2‖ ≤ ‖tateC 5 (q ^ k.1 * w) (q ^ ℓ)‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht2
      linarith
    have ht63 : ‖t‖ ^ 6 ≤ ‖t‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg t) ht1 (by omega)
    have ha := norm_add_le
      (tateZeta ((q ^ k.1 * w) * (1 + t)) (q ^ ℓ) -
        (tateZeta (q ^ k.1 * w) (q ^ ℓ) + tateC 1 (q ^ k.1 * w) (q ^ ℓ) * t +
          tateC 2 (q ^ k.1 * w) (q ^ ℓ) * t ^ 2 + tateC 3 (q ^ k.1 * w) (q ^ ℓ) * t ^ 3 +
          tateC 4 (q ^ k.1 * w) (q ^ ℓ) * t ^ 4 + tateC 5 (q ^ k.1 * w) (q ^ ℓ) * t ^ 5))
      (t ^ 3 * (tateC 3 (q ^ k.1 * w) (q ^ ℓ) + tateC 4 (q ^ k.1 * w) (q ^ ℓ) * t +
        tateC 5 (q ^ k.1 * w) (q ^ ℓ) * t ^ 2))
    linarith [mul_le_mul_of_nonneg_left ht63 hM0.le]
  choose δ_fn M_fn hδ0_fn _ _ hap_fn using hex_lhs
  obtain ⟨δ_r, M_r, hδr0, _, hMr0, hap_r⟩ :=
    tateZeta_and_tateShortX_mul_one_add_approx hq0 hq1 hw0 hw_not_pow
  let δ₀ : ℝ := min (min (1 / 2) δ_r)
    (R_idx.attach.inf' (Finset.attach_nonempty_iff.mpr hR_ne) δ_fn)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min (by norm_num) hδr0)
    ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hδ0_fn k)
  let M_sum : ℝ := ∑ k ∈ R_idx.attach, M_fn k
  let M_rhs : ℝ := M_r + ‖tateC 3 w q‖ + ‖tateC 4 w q‖ + ‖tateC 5 w q‖
  set c₀ : K := (∑ k ∈ R_idx, tateZeta (q ^ k * w) (q ^ ℓ)) - (tateZeta w q + ((ℓ : K) - 1) / 2)
  set c₁ : K := (∑ k ∈ R_idx, tateC 1 (q ^ k * w) (q ^ ℓ)) - tateC 1 w q
  set c₂ : K := (∑ k ∈ R_idx, tateC 2 (q ^ k * w) (q ^ ℓ)) - tateC 2 w q
  have hpow_tend : Tendsto (fun m : ℕ ↦ ‖q‖ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1
  have hdeg2 : ∀ᶠ m : ℕ in atTop,
      ‖c₀ + c₁ * (q ^ m) + c₂ * (q ^ m) ^ 2‖ ≤ (M_sum + M_rhs) * ‖q ^ m‖ ^ 3 := by
    filter_upwards [hpow_tend.eventually (gt_mem_nhds hδ₀_pos)] with m hm_δ
    rw [← norm_pow] at hm_δ
    set t := q ^ m
    have ht_le1 : ‖t‖ ≤ 1 :=
      (hm_δ.le.trans ((min_le_left _ _).trans (min_le_left _ _))).trans (by norm_num)
    have ht2_le1 : ‖t ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht_le1
    have ht_δr : ‖t‖ ≤ δ_r := hm_δ.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hid_Z := sum_tateZeta_q_pow_mul hq_ne0 hq1 hℓ_pos (w * (1 + t))
    have harg_eq : ∀ k : ℕ, q ^ k * (w * (1 + t)) = q ^ k * w * (1 + t) := fun _ ↦ by ring
    simp_rw [harg_eq] at hid_Z
    have hlhs_ap : ‖(∑ k ∈ R_idx, tateZeta (q ^ k * w * (1 + t)) (q ^ ℓ)) -
        ((∑ k ∈ R_idx, tateZeta (q ^ k * w) (q ^ ℓ)) +
          (∑ k ∈ R_idx, tateC 1 (q ^ k * w) (q ^ ℓ)) * t +
          (∑ k ∈ R_idx, tateC 2 (q ^ k * w) (q ^ ℓ)) * t ^ 2)‖ ≤ M_sum * ‖t‖ ^ 3 := by
      have hsp : (∑ k ∈ R_idx, tateZeta (q ^ k * w * (1 + t)) (q ^ ℓ)) -
          ((∑ k ∈ R_idx, tateZeta (q ^ k * w) (q ^ ℓ)) +
            (∑ k ∈ R_idx, tateC 1 (q ^ k * w) (q ^ ℓ)) * t +
            (∑ k ∈ R_idx, tateC 2 (q ^ k * w) (q ^ ℓ)) * t ^ 2) =
          ∑ k ∈ R_idx.attach,
            (tateZeta (q ^ k.1 * w * (1 + t)) (q ^ ℓ) -
              (tateZeta (q ^ k.1 * w) (q ^ ℓ) + tateC 1 (q ^ k.1 * w) (q ^ ℓ) * t +
                tateC 2 (q ^ k.1 * w) (q ^ ℓ) * t ^ 2)) := by
        rw [← Finset.sum_attach R_idx (fun k ↦ tateZeta (q ^ k * w * (1 + t)) (q ^ ℓ)),
          ← Finset.sum_attach R_idx (fun k ↦ tateZeta (q ^ k * w) (q ^ ℓ)),
          ← Finset.sum_attach R_idx (fun k ↦ tateC 1 (q ^ k * w) (q ^ ℓ)),
          ← Finset.sum_attach R_idx (fun k ↦ tateC 2 (q ^ k * w) (q ^ ℓ))]
        simp only [Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsp]
      calc ‖_‖ ≤ ∑ k ∈ R_idx.attach, ‖tateZeta (q ^ k.1 * w * (1 + t)) (q ^ ℓ) -
            (tateZeta (q ^ k.1 * w) (q ^ ℓ) + tateC 1 (q ^ k.1 * w) (q ^ ℓ) * t +
              tateC 2 (q ^ k.1 * w) (q ^ ℓ) * t ^ 2)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ R_idx.attach, M_fn k * ‖t‖ ^ 3 := Finset.sum_le_sum fun k hk ↦
            hap_fn k (hm_δ.le.trans ((min_le_right _ _).trans (Finset.inf'_le δ_fn hk)))
        _ = M_sum * ‖t‖ ^ 3 := (Finset.sum_mul _ _ _).symm
    have hrhs_ap : ‖tateZeta (w * (1 + t)) q -
        (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2)‖ ≤ M_rhs * ‖t‖ ^ 3 := by
      have hZr := (hap_r ht_δr).1
      have hsp : tateZeta (w * (1 + t)) q -
          (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2) =
          (tateZeta (w * (1 + t)) q -
            (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2 +
              tateC 3 w q * t ^ 3 + tateC 4 w q * t ^ 4 + tateC 5 w q * t ^ 5)) +
          t ^ 3 * (tateC 3 w q + tateC 4 w q * t + tateC 5 w q * t ^ 2) := by ring
      rw [hsp]
      have htail : ‖t ^ 3 * (tateC 3 w q + tateC 4 w q * t + tateC 5 w q * t ^ 2)‖ ≤
          (‖tateC 3 w q‖ + ‖tateC 4 w q‖ + ‖tateC 5 w q‖) * ‖t‖ ^ 3 := by
        rw [norm_mul, norm_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 3)
        have ha := norm_add_le (tateC 3 w q + tateC 4 w q * t) (tateC 5 w q * t ^ 2)
        have hb := norm_add_le (tateC 3 w q) (tateC 4 w q * t)
        have h4 : ‖tateC 4 w q * t‖ ≤ ‖tateC 4 w q‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht_le1
        have h5 : ‖tateC 5 w q * t ^ 2‖ ≤ ‖tateC 5 w q‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht2_le1
        linarith
      have ht63 : ‖t‖ ^ 6 ≤ ‖t‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg t) ht_le1 (by omega)
      have ha := norm_add_le
        (tateZeta (w * (1 + t)) q -
          (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2 +
            tateC 3 w q * t ^ 3 + tateC 4 w q * t ^ 4 + tateC 5 w q * t ^ 5))
        (t ^ 3 * (tateC 3 w q + tateC 4 w q * t + tateC 5 w q * t ^ 2))
      dsimp only [M_rhs]; linarith [mul_le_mul_of_nonneg_left ht63 hMr0.le]
    have hdiff_eq : c₀ + c₁ * t + c₂ * t ^ 2 =
        (tateZeta (w * (1 + t)) q -
          (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2)) -
        ((∑ k ∈ R_idx, tateZeta (q ^ k * w * (1 + t)) (q ^ ℓ)) -
          ((∑ k ∈ R_idx, tateZeta (q ^ k * w) (q ^ ℓ)) +
            (∑ k ∈ R_idx, tateC 1 (q ^ k * w) (q ^ ℓ)) * t +
            (∑ k ∈ R_idx, tateC 2 (q ^ k * w) (q ^ ℓ)) * t ^ 2)) := by
      dsimp only [c₀, c₁, c₂, R_idx]
      linear_combination hid_Z
    rw [hdiff_eq]
    refine (norm_sub_le _ _).trans ?_
    linarith
  obtain ⟨_, hc₁, hc₂⟩ := ultrametric_deg2_zero hq0 hq1 c₀ c₁ c₂ (M_sum + M_rhs) hdeg2
  constructor
  · have hsum_c1 : (∑ k ∈ R_idx, tateC 1 (q ^ k * w) (q ^ ℓ)) =
        (∑ k ∈ R_idx, tateShortX (q ^ k * w) (q ^ ℓ)) +
          (ℓ : K) * (2 * tateS 1 (q ^ ℓ) - 1 / 12) := by
      have hcongr : ∑ k ∈ R_idx, tateC 1 (q ^ k * w) (q ^ ℓ) =
          ∑ k ∈ R_idx, (tateShortX (q ^ k * w) (q ^ ℓ) + (2 * tateS 1 (q ^ ℓ) - 1 / 12)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [tateC_one_eq (mul_ne_zero (pow_ne_zero k hq_ne0) hw0) (hqkw_not_pow k)]; ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hrhs_c1 : tateC 1 w q = tateShortX w q + 2 * tateS 1 q - 1 / 12 :=
      tateC_one_eq hw0 hw_not_pow
    have hsp0 := Finset.add_sum_erase (Finset.range ℓ)
      (fun k ↦ tateShortX (q ^ k * w) (q ^ ℓ)) (Finset.mem_range.mpr hℓ_pos)
    rw [pow_zero, one_mul] at hsp0
    have hq_sum := sum_erase_zero_tateShortX_q_pow hq0 hq1 hℓ2
    rw [Finset.sum_sub_distrib, hq_sum]
    dsimp only [c₁, R_idx] at hc₁ hsum_c1
    rw [hsum_c1, hrhs_c1, ← hsp0] at hc₁
    linear_combination hc₁
  · have h2y : 2 * (∑ k ∈ R_idx, tateShortY (q ^ k * w) (q ^ ℓ)) = 2 * tateShortY w q := by
      have hlhs_y : 2 * (∑ k ∈ R_idx, tateC 2 (q ^ k * w) (q ^ ℓ)) +
          (∑ k ∈ R_idx, tateC 1 (q ^ k * w) (q ^ ℓ)) =
          2 * ∑ k ∈ R_idx, tateShortY (q ^ k * w) (q ^ ℓ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦
          two_mul_tateC_two_add_tateC_one (mul_ne_zero (pow_ne_zero k hq_ne0) hw0) (hqkw_not_pow k)
      have hrhs_y := two_mul_tateC_two_add_tateC_one hw0 hw_not_pow
      dsimp only [c₁, c₂] at hc₁ hc₂
      linear_combination 2 * hc₂ + hc₁ - hlhs_y + hrhs_y
    dsimp only [R_idx] at h2y
    linear_combination (1 / 2 : K) * h2y

/-- Cyclic odd-prime Tate subgroup `G = { tateShortPoint (g^k) : 0 ≤ k < ℓ }` attached to any
`g ∈ Kˣ` of order `ℓ` modulo `q'^ℤ`. -/
def cyclicTateSubgroup [DecidableEq K] {q' : K} (hq'0 : 0 < ‖q'‖) (hq'1 : ‖q'‖ < 1)
    (ℓ : ℕ) (g : Kˣ) :
    Finset ((shortWeierstrassCurve (tateShortA q') (tateShortB q')).toAffine.Point) :=
  (Finset.range ℓ).image (fun k : ℕ ↦ tateShortPoint hq'0 hq'1 (g ^ k))

/-- Unified odd-order subgroup and Vélu orbit-sum bridge for any cyclic prime-order Tate subgroup
(covering both `G_μ` on `E_short(q)` and `G_q` on `E_short(q^ℓ)`). -/
theorem cyclicTateSubgroup_props [DecidableEq K] {q' : K} (hq'0 : 0 < ‖q'‖) (hq'1 : ‖q'‖ < 1)
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓ_odd : 2 < ℓ) {g : Kˣ}
    (hg_pow : tateShortPoint hq'0 hq'1 (g ^ ℓ) = 0)
    (hg_prim : ∀ {k : ℕ}, 1 ≤ k → k < ℓ → tateShortPoint hq'0 hq'1 (g ^ k) ≠ 0) :
    let G := cyclicTateSubgroup hq'0 hq'1 ℓ g
    IsOddOrderFiniteSubgroup G ∧
      G.card = ℓ ∧
      (veluXCoordSet G).card = (ℓ - 1) / 2 ∧
      (∀ {u : Kˣ}, (∀ k < ℓ, ∀ m : ℤ, q' ^ m * ((g : K) ^ k * (u : K)) ≠ 1) →
        tateShortX (u : K) q' ∉ veluXCoordSet G ∧
          veluX (veluXCoordSet G) (tateShortA q') (tateShortB q') (tateShortX (u : K) q') =
            tateShortX (u : K) q' +
              ∑ k ∈ (Finset.range ℓ).erase 0,
                (tateShortX ((g : K) ^ k * (u : K)) q' - tateShortX ((g : K) ^ k) q') ∧
          veluY (veluXCoordSet G) (tateShortA q') (tateShortB q')
              (tateShortX (u : K) q') (tateShortY (u : K) q') =
            ∑ k ∈ Finset.range ℓ, tateShortY ((g : K) ^ k * (u : K)) q') := by
  dsimp only
  set G := cyclicTateSubgroup hq'0 hq'1 ℓ g
  let φ : ℕ → (shortWeierstrassCurve (tateShortA q') (tateShortB q')).toAffine.Point :=
    fun k ↦ tateShortPoint hq'0 hq'1 (g ^ k)
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]; rw [pow_zero]; exact (tateShortPoint_eq_zero_iff hq'0 hq'1 1).mpr ⟨0, by simp⟩
  have hφ_add : ∀ a b : ℕ, φ (a + b) = φ a + φ b := fun a b ↦ by
    dsimp only [φ]; rw [pow_add, tateShortPoint_mul]
  have hφ_mul_ℓ : ∀ d : ℕ, φ (ℓ * d) = 0 := by
    intro d
    induction d with
    | zero => simp [hφ0]
    | succ d ih =>
      rw [Nat.mul_succ, hφ_add, ih, zero_add]
      exact hg_pow
  have hφ_mod : ∀ n : ℕ, φ n = φ (n % ℓ) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n ℓ]
    rw [hφ_add, hφ_mul_ℓ, zero_add]
  have hφ_inj : Set.InjOn φ (Finset.range ℓ) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : φ (j - i) = 0 := by
        have h1 : φ i + φ (j - i) = φ i + 0 := by
          rw [← hφ_add, Nat.add_sub_of_le hlt.le, add_zero, hij]
        exact add_left_cancel h1
      exact hg_prim (by omega) (by omega) hsub
    · have hsub : φ (i - j) = 0 := by
        have h1 : φ j + φ (i - j) = φ j + 0 := by
          rw [← hφ_add, Nat.add_sub_of_le hgt.le, add_zero, hij.symm]
        exact add_left_cancel h1
      exact hg_prim (by omega) (by omega) hsub
  have hG_card : G.card = ℓ := by
    dsimp only [G, cyclicTateSubgroup]
    rw [Finset.card_image_of_injOn hφ_inj, Finset.card_range]
  have hG_sub : IsOddOrderFiniteSubgroup G := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hφ0]
      exact Finset.mem_image_of_mem φ (Finset.mem_range.mpr hℓ.pos)
    · intro P hP
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hP
      change -φ k ∈ G
      have hk_lt : k < ℓ := Finset.mem_range.mp hk
      by_cases hk0 : k = 0
      · rw [hk0, hφ0, neg_zero, ← hφ0]
        exact Finset.mem_image_of_mem φ (Finset.mem_range.mpr hℓ.pos)
      · have hneg : -φ k = φ (ℓ - k) := by
          apply add_left_cancel (a := φ k)
          rw [add_neg_cancel, ← hφ_add, Nat.add_sub_of_le hk_lt.le]
          simpa only [Nat.mul_one] using (hφ_mul_ℓ 1).symm
        rw [hneg]
        exact Finset.mem_image_of_mem φ (Finset.mem_range.mpr (by omega))
    · intro P Q hP hQ
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hQ
      change φ i + φ j ∈ G
      rw [← hφ_add, hφ_mod]
      exact Finset.mem_image_of_mem φ (Finset.mem_range.mpr (Nat.mod_lt _ hℓ.pos))
    · intro Q hQ hQ0 hneg
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hQ
      change φ k ≠ 0 at hQ0
      change φ k = -φ k at hneg
      have hk_lt : k < ℓ := Finset.mem_range.mp hk
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        exact hQ0 (hk0 ▸ hφ0)
      have h2k : φ ((2 * k) % ℓ) = 0 := by
        rw [← hφ_mod, two_mul, hφ_add]
        exact add_eq_zero_iff_eq_neg.mpr hneg
      have hmod_ne0 : (2 * k) % ℓ ≠ 0 := by
        intro hdiv
        rcases hℓ.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hdiv) with h2 | hk_dvd
        · exact not_le_of_gt hℓ_odd (Nat.le_of_dvd (by omega) h2)
        · exact not_le_of_gt hk_lt (Nat.le_of_dvd (by omega) hk_dvd)
      exact hg_prim (by omega) (Nat.mod_lt _ hℓ.pos) h2k
  have hS_card : (veluXCoordSet G).card = (ℓ - 1) / 2 := by
    have h2 := veluXCoordSet_card_mul_two_add_one hG_sub
    rw [hG_card] at h2
    omega
  refine ⟨hG_sub, hG_card, hS_card, fun {u} hu_not_pow ↦ ?_⟩
  have hu0_not_pow : ∀ m : ℤ, q' ^ m * (u : K) ≠ 1 := by
    simpa only [pow_zero, one_mul] using hu_not_pow 0 hℓ.pos
  have hgk_not_pow : ∀ {k : ℕ}, 1 ≤ k → k < ℓ → ∀ m : ℤ, q' ^ m * ((g : K) ^ k) ≠ 1 := by
    intro k hk1 hk_lt m hm
    apply hg_prim hk1 hk_lt
    exact (tateShortPoint_eq_zero_iff hq'0 hq'1 (g ^ k)).mpr
      ⟨m, by simpa only [Units.val_pow_eq_pow_val] using hm⟩
  have hx_not_S : tateShortX (u : K) q' ∉ veluXCoordSet G := by
    intro hxS
    obtain ⟨Q, hQ_er, hQx⟩ := Finset.mem_image.mp hxS
    obtain ⟨hQ0, hQG⟩ := Finset.mem_erase.mp hQ_er
    obtain ⟨k, hk_r, rfl⟩ := Finset.mem_image.mp hQG
    change φ k ≠ 0 at hQ0
    change shortPointX (φ k) = tateShortX (u : K) q' at hQx
    have hk_lt : k < ℓ := Finset.mem_range.mp hk_r
    have hk1 : 1 ≤ k := by
      by_contra h0; exact hQ0 ((show k = 0 by omega) ▸ hφ0)
    have hφk_some : φ k = Affine.Point.some (tateShortX ((g : K) ^ k) q')
        (tateShortY ((g : K) ^ k) q')
        (tateShortCurve_nonsingular hq'0 hq'1 (pow_ne_zero k g.ne_zero)
          (hgk_not_pow hk1 hk_lt)) := by
      dsimp only [φ]
      simpa only [Units.val_pow_eq_pow_val] using
        tateShortPoint_of_not_pow hq'0 hq'1 (u := g ^ k)
          (by simpa only [Units.val_pow_eq_pow_val] using hgk_not_pow hk1 hk_lt)
    rw [hφk_some] at hQx
    dsimp only [shortPointX] at hQx
    rcases tateShortX_eq_of_eq hq'0 hq'1 (pow_ne_zero k g.ne_zero) u.ne_zero
      (hgk_not_pow hk1 hk_lt) hu0_not_pow hQx with ⟨m, hm⟩ | ⟨m, hm⟩
    · obtain ⟨r, hr⟩ := (tateShortPoint_eq_zero_iff hq'0 hq'1 (g ^ ℓ)).mp hg_pow
      simp only [Units.val_pow_eq_pow_val] at hr
      apply hu_not_pow (ℓ - k) (by omega) (r - m)
      have hq'0_ne : q' ≠ 0 := norm_pos_iff.mp hq'0
      have hu_eq : (u : K) = q' ^ m * (g : K) ^ k := by
        have h1 : (q' ^ m * ((g : K) ^ k * (u : K)⁻¹)) * (u : K) = 1 * (u : K) :=
          congrArg (· * (u : K)) hm
        rw [mul_assoc, mul_assoc, inv_mul_cancel₀ u.ne_zero, mul_one, one_mul] at h1
        exact h1.symm
      rw [hu_eq, sub_eq_add_neg, zpow_add₀ hq'0_ne]
      calc (q' ^ r * q' ^ (-m)) * ((g : K) ^ (ℓ - k) * (q' ^ m * (g : K) ^ k))
          = q' ^ r * (q' ^ (-m) * q' ^ m) * ((g : K) ^ (ℓ - k) * (g : K) ^ k) := by ring
        _ = q' ^ r * 1 * (g : K) ^ ℓ := by
            rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero m hq'0_ne),
              ← pow_add, Nat.sub_add_cancel hk_lt.le]
        _ = 1 := by rw [mul_one, hr]
    · exact hu_not_pow k hk_lt m (by linear_combination hm)
  have hP_ns := tateShortCurve_nonsingular hq'0 hq'1 u.ne_zero hu0_not_pow
  have hP_eq : tateShortPoint hq'0 hq'1 u =
      Affine.Point.some (tateShortX (u : K) q') (tateShortY (u : K) q') hP_ns :=
    tateShortPoint_of_not_pow hq'0 hq'1 hu0_not_pow
  obtain ⟨hvX, hvY⟩ := veluX_and_veluY_eq_group_sum hG_sub hP_ns hx_not_S
  have her_eq : G.erase 0 = ((Finset.range ℓ).erase 0).image φ := by
    ext Q
    simp only [G, cyclicTateSubgroup, Finset.mem_erase, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hQ0, k, hk_lt, rfl⟩
      refine ⟨k, ⟨?_, hk_lt⟩, rfl⟩
      rintro rfl; exact hQ0 hφ0
    · rintro ⟨k, ⟨hk0, hk_lt⟩, rfl⟩
      exact ⟨hg_prim (by omega) hk_lt, k, hk_lt, rfl⟩
  have hφ_inj_er : Set.InjOn φ ((Finset.range ℓ).erase 0) :=
    hφ_inj.mono (Finset.erase_subset 0 (Finset.range ℓ))
  refine ⟨hx_not_S, ?_, ?_⟩
  · rw [hvX, her_eq, Finset.sum_image hφ_inj_er]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hk_lt : k < ℓ := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    have hPQ : Affine.Point.some (tateShortX (u : K) q') (tateShortY (u : K) q') hP_ns + φ k =
        tateShortPoint hq'0 hq'1 (g ^ k * u) := by
      dsimp only [φ]
      rw [← hP_eq, ← tateShortPoint_mul, mul_comm]
    rw [hPQ]
    have h1 := tateShortPoint_of_not_pow hq'0 hq'1 (u := g ^ k * u)
      (by simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using hu_not_pow k hk_lt)
    have h2 := tateShortPoint_of_not_pow hq'0 hq'1 (u := g ^ k)
      (by simpa only [Units.val_pow_eq_pow_val] using hgk_not_pow (by omega) hk_lt)
    dsimp only [φ]
    rw [h1, h2]
    simp only [shortPointX, Units.val_mul, Units.val_pow_eq_pow_val]
  · rw [hvY]
    change ∑ Q ∈ (Finset.range ℓ).image φ, _ = _
    rw [Finset.sum_image hφ_inj]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < ℓ := Finset.mem_range.mp hk
    have hPQ : Affine.Point.some (tateShortX (u : K) q') (tateShortY (u : K) q') hP_ns + φ k =
        tateShortPoint hq'0 hq'1 (g ^ k * u) := by
      dsimp only [φ]
      rw [← hP_eq, ← tateShortPoint_mul, mul_comm]
    rw [hPQ]
    have h1 := tateShortPoint_of_not_pow hq'0 hq'1 (u := g ^ k * u)
      (by simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using hu_not_pow k hk_lt)
    rw [h1]
    simp only [shortPointY, Units.val_mul, Units.val_pow_eq_pow_val]

/-- Asymptotic norm growth `‖tateShortX (1 + T) q'‖ = (‖T‖ ^ 2)⁻¹` for small nonzero `T`,
valid in all residue characteristics (including `2` and `3`). -/
theorem norm_tateShortX_one_add_eq_inv_sq {q' : K} (hq'1 : ‖q'‖ < 1) :
    ∃ δ_x > (0 : ℝ), δ_x ≤ 1 / 2 ∧
      ∀ {T : K}, T ≠ 0 → ‖T‖ ≤ δ_x → ‖tateShortX (1 + T) q'‖ = (‖T‖ ^ 2)⁻¹ := by
  let C_x : ℝ := 1 + ‖(1 / 12 : K)‖ + ‖tateS 3 q'‖ + ‖tateS 3 q'‖ +
    ‖tateS 5 q' / 12 + 11 * tateS 3 q' / 12‖ + 1
  have hCx_pos : 0 < C_x := by dsimp only [C_x]; positivity
  let δ_x : ℝ := min (1 / 2) ((1 / 2) / C_x)
  refine ⟨δ_x, lt_min (by norm_num) (div_pos (by norm_num) hCx_pos), min_le_left _ _,
    fun {T} hT0 hTδ ↦ ?_⟩
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  have hT_half : ‖T‖ ≤ 1 / 2 := hTδ.trans (min_le_left _ _)
  have hT1 : ‖T‖ ≤ 1 := hT_half.trans (by norm_num)
  have hLX := (tateZeta_and_tateShortX_one_add_approx hq'1 hT0 hT_half).2
  have hdiff : ‖T ^ 2 * tateShortX (1 + T) q' - 1‖ < 1 := by
    have hsp : T ^ 2 * tateShortX (1 + T) q' - 1 =
        (T ^ 2 * tateShortX (1 + T) q' -
          (1 + T + T ^ 2 / 12 + tateS 3 q' * T ^ 4 - tateS 3 q' * T ^ 5 +
            (tateS 5 q' / 12 + 11 * tateS 3 q' / 12) * T ^ 6)) +
        T * (1 + (1 / 12 : K) * T + tateS 3 q' * T ^ 3 - tateS 3 q' * T ^ 4 +
          (tateS 5 q' / 12 + 11 * tateS 3 q' / 12) * T ^ 5) := by ring
    have hLX' : ‖T ^ 2 * tateShortX (1 + T) q' -
        (1 + T + T ^ 2 / 12 + tateS 3 q' * T ^ 4 - tateS 3 q' * T ^ 5 +
          (tateS 5 q' / 12 + 11 * tateS 3 q' / 12) * T ^ 6)‖ ≤ ‖T‖ :=
      hLX.trans (by simpa only [pow_one] using
        pow_le_pow_of_le_one (norm_nonneg T) hT1 (show 1 ≤ 7 by omega))
    have hp_le : ∀ k : ℕ, ‖T ^ k‖ ≤ 1 := fun k ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg T) hT1
    have hrem : ‖(1 : K) + (1 / 12 : K) * T + tateS 3 q' * T ^ 3 - tateS 3 q' * T ^ 4 +
        (tateS 5 q' / 12 + 11 * tateS 3 q' / 12) * T ^ 5‖ ≤
        1 + ‖(1 / 12 : K)‖ + ‖tateS 3 q'‖ + ‖tateS 3 q'‖ +
          ‖tateS 5 q' / 12 + 11 * tateS 3 q' / 12‖ := by
      have h1 := norm_add_le
        ((1 : K) + (1 / 12 : K) * T + tateS 3 q' * T ^ 3 - tateS 3 q' * T ^ 4)
        ((tateS 5 q' / 12 + 11 * tateS 3 q' / 12) * T ^ 5)
      have h2 := norm_sub_le
        ((1 : K) + (1 / 12 : K) * T + tateS 3 q' * T ^ 3)
        (tateS 3 q' * T ^ 4)
      have h3 := norm_add_le ((1 : K) + (1 / 12 : K) * T) (tateS 3 q' * T ^ 3)
      have h4 := norm_add_le (1 : K) ((1 / 12 : K) * T)
      rw [norm_one] at h4
      have hm1 : ‖(1 / 12 : K) * T‖ ≤ ‖(1 / 12 : K)‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hT1
      have hm2 : ‖tateS 3 q' * T ^ 3‖ ≤ ‖tateS 3 q'‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hp_le 3)
      have hm3 : ‖tateS 3 q' * T ^ 4‖ ≤ ‖tateS 3 q'‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hp_le 4)
      have hm4 : ‖(tateS 5 q' / 12 + 11 * tateS 3 q' / 12) * T ^ 5‖ ≤
          ‖tateS 5 q' / 12 + 11 * tateS 3 q' / 12‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hp_le 5)
      linarith
    have hmul : ‖T * ((1 : K) + (1 / 12 : K) * T + tateS 3 q' * T ^ 3 - tateS 3 q' * T ^ 4 +
        (tateS 5 q' / 12 + 11 * tateS 3 q' / 12) * T ^ 5)‖ ≤
        (1 + ‖(1 / 12 : K)‖ + ‖tateS 3 q'‖ + ‖tateS 3 q'‖ +
          ‖tateS 5 q' / 12 + 11 * tateS 3 q' / 12‖) * ‖T‖ := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hrem (norm_nonneg T)
    have htot : ‖T ^ 2 * tateShortX (1 + T) q' - 1‖ ≤ C_x * ‖T‖ := by
      rw [hsp]
      refine (norm_add_le _ _).trans ?_
      dsimp only [C_x]; linarith
    have hCxT : C_x * ‖T‖ ≤ 1 / 2 := by
      calc C_x * ‖T‖ ≤ C_x * ((1 / 2) / C_x) :=
            mul_le_mul_of_nonneg_left (hTδ.trans (min_le_right _ _)) hCx_pos.le
        _ = 1 / 2 := mul_div_cancel₀ (1 / 2) hCx_pos.ne'
    linarith
  have hn1 : ‖T ^ 2 * tateShortX (1 + T) q'‖ = 1 := by
    have heq : T ^ 2 * tateShortX (1 + T) q' = 1 + (T ^ 2 * tateShortX (1 + T) q' - 1) := by ring
    rw [heq]
    exact ultrametric_norm_one_add_eq_one_of_lt hdiff
  rw [norm_mul, norm_pow] at hn1
  exact eq_inv_of_mul_eq_one_right hn1

/-- **Exact Vélu Invariants and Discriminant of the Étale `μ_ℓ` Subgroup on `E_short(q)`**:
Over any characteristic-zero algebraically closed complete ultrametric field `K` (`[CharZero K]`,
`0 < ‖q‖ < 1`), for every odd prime `ℓ` (`2 < ℓ`) and primitive `ℓ`-th root of unity `ζ ∈ Kˣ`, the
cyclic `μ_ℓ` Tate subgroup `G_μ = cyclicTateSubgroup hq0 hq1 ℓ ζ` has Vélu invariants:
- `veluA (veluXCoordSet G_μ) (tateShortA q) = (ℓ : K) ^ 4 * tateShortA (q ^ ℓ)`,
- `veluB (veluXCoordSet G_μ) (tateShortA q) (tateShortB q) = (ℓ : K) ^ 6 * tateShortB (q ^ ℓ)`,
- `veluDelta (veluXCoordSet G_μ) (tateShortA q) (tateShortB q) = (ℓ : K) ^ 12 * (shortWeierstrassCurve (tateShortA (q ^ ℓ)) (tateShortB (q ^ ℓ))).Δ`. -/
theorem veluA_B_Delta_muSubgroup [DecidableEq K] [IsAlgClosed K]
    {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓ_odd : 2 < ℓ)
    {ζ : Kˣ} (hζ_pow : (ζ : K) ^ ℓ = 1) (hζ_ne1 : (ζ : K) ≠ 1) :
    let G_μ := cyclicTateSubgroup hq0 hq1 ℓ ζ
    let S_μ := veluXCoordSet G_μ
    veluA S_μ (tateShortA q) = (ℓ : K) ^ 4 * tateShortA (q ^ ℓ) ∧
      veluB S_μ (tateShortA q) (tateShortB q) = (ℓ : K) ^ 6 * tateShortB (q ^ ℓ) ∧
      veluDelta S_μ (tateShortA q) (tateShortB q) =
        (ℓ : K) ^ 12 * (shortWeierstrassCurve (tateShortA (q ^ ℓ)) (tateShortB (q ^ ℓ))).Δ := by
  dsimp only
  set G_μ := cyclicTateSubgroup hq0 hq1 ℓ ζ
  set S_μ := veluXCoordSet G_μ
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hqℓ0 : 0 < ‖q ^ ℓ‖ := by rw [norm_pow]; exact pow_pos hq0 ℓ
  have hqℓ1 : ‖q ^ ℓ‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 hℓ.ne_zero
  have hζ_tate0 : tateShortPoint hq0 hq1 (ζ ^ ℓ) = 0 :=
    (tateShortPoint_eq_zero_iff hq0 hq1 (ζ ^ ℓ)).mpr
      ⟨0, by simp [Units.val_pow_eq_pow_val, hζ_pow]⟩
  have hζ_prim : ∀ {k : ℕ}, 1 ≤ k → k < ℓ → tateShortPoint hq0 hq1 (ζ ^ k) ≠ 0 := by
    intro k hk1 hk_lt h0
    obtain ⟨m, hm⟩ := (tateShortPoint_eq_zero_iff hq0 hq1 (ζ ^ k)).mp h0
    simp only [Units.val_pow_eq_pow_val] at hm
    have hζk_ne1 : (ζ : K) ^ k ≠ 1 := zeta_pow_ne_one_of_prime hℓ hζ_pow hζ_ne1 hk1 hk_lt
    have hζk_norm : ‖(ζ : K) ^ k‖ = 1 := by
      have hp : ‖(ζ : K) ^ k‖ ^ ℓ = 1 := by
        rw [← norm_pow, ← pow_mul, mul_comm k ℓ, pow_mul, hζ_pow, one_pow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hℓ.ne_zero).mp hp
    have hqm_norm : ‖q ^ m‖ = 1 := by
      have hn := congrArg norm hm
      rwa [norm_mul, hζk_norm, mul_one, norm_one] at hn
    rcases m with r | r
    · cases r with
      | zero => rw [Int.ofNat_eq_natCast, Nat.cast_zero, zpow_zero, one_mul] at hm; exact hζk_ne1 hm
      | succ r' =>
        rw [Int.ofNat_eq_natCast, zpow_natCast, norm_pow,
          pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.succ_ne_zero r')] at hqm_norm
        exact hq1.ne hqm_norm
    · rw [zpow_negSucc, norm_inv, norm_pow, inv_eq_one,
        pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.succ_ne_zero r)] at hqm_norm
      exact hq1.ne hqm_norm
  obtain ⟨hG_odd, _, _, hG_velu⟩ :=
    cyclicTateSubgroup_props hq0 hq1 hℓ hℓ_odd hζ_tate0 hζ_prim
  obtain ⟨δ_x, hδx_pos, hδx_half, hnorm_x'⟩ := norm_tateShortX_one_add_eq_inv_sq hqℓ1
  have hℓ_cast_ne0 : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hℓ_norm_pos : 0 < ‖(ℓ : K)‖ := norm_pos_iff.mpr hℓ_cast_ne0
  have hpow_tend : Tendsto (fun m : ℕ ↦ ‖q‖ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1
  have hev : ∀ᶠ m : ℕ in atTop,
      ‖q ^ m‖ < δ_x ∧ ‖q ^ m‖ < ‖(ℓ : K)‖ := by
    filter_upwards [hpow_tend.eventually (gt_mem_nhds hδx_pos),
      hpow_tend.eventually (gt_mem_nhds hℓ_norm_pos)] with m h1 h2
    rw [← norm_pow] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
  have hrel_at : ∀ m ≥ M₀,
      let t := q ^ m
      let T := ((1 : K) + t) ^ ℓ - 1
      let x' := tateShortX (1 + T) (q ^ ℓ)
      ‖x'‖ = ((‖(ℓ : K)‖ * ‖q‖ ^ m) ^ 2)⁻¹ ∧
        (veluA S_μ (tateShortA q) - (ℓ : K) ^ 4 * tateShortA (q ^ ℓ)) *
            ((ℓ : K) ^ 2 * x') +
          (veluB S_μ (tateShortA q) (tateShortB q) -
            (ℓ : K) ^ 6 * tateShortB (q ^ ℓ)) = 0 := by
    intro m hm
    obtain ⟨hm_δx, hm_ℓ⟩ := hM₀ m hm
    dsimp only
    set t := q ^ m
    have ht_ne0 : t ≠ 0 := pow_ne_zero m hq_ne0
    have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht_ne0
    have ht_half : ‖t‖ ≤ 1 / 2 := hm_δx.le.trans hδx_half
    have ht_le1 : ‖t‖ ≤ 1 := ht_half.trans (by norm_num)
    set T := ((1 : K) + t) ^ ℓ - 1
    set b₂ : K := ((ℓ.choose 2 : ℕ) : K)
    set b₃ : K := ((ℓ.choose 3 : ℕ) : K)
    have hT_cub : ‖T - ((ℓ : K) * t + b₂ * t ^ 2 + b₃ * t ^ 3)‖ ≤ ‖t‖ ^ 4 := by
      have h1 := norm_one_add_pow_sub_cubic_le ℓ ht_le1
      convert h1 using 2
      dsimp only [T, b₂, b₃]; ring
    have hT_lin : ‖T - (ℓ : K) * t‖ ≤ ‖t‖ ^ 2 := by
      have hsp : T - (ℓ : K) * t =
          (T - ((ℓ : K) * t + b₂ * t ^ 2 + b₃ * t ^ 3)) + (b₂ * t ^ 2 + b₃ * t ^ 3) := by ring
      rw [hsp]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact hT_cub.trans (pow_le_pow_of_le_one (norm_nonneg t) ht_le1 (by omega))
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg t) 2)
            (IsUltrametricDist.norm_natCast_le_one K _)
        · rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg t) 3)
            (IsUltrametricDist.norm_natCast_le_one K _)).trans
              (pow_le_pow_of_le_one (norm_nonneg t) ht_le1 (by omega))
    have hT_norm : ‖T‖ = ‖(ℓ : K)‖ * ‖q‖ ^ m := by
      have hlt : ‖T - (ℓ : K) * t‖ < ‖(ℓ : K) * t‖ := by
        rw [norm_mul]; rw [sq] at hT_lin
        exact hT_lin.trans_lt (mul_lt_mul_of_pos_right hm_ℓ ht_pos)
      have heq : T = (ℓ : K) * t + (T - (ℓ : K) * t) := by ring
      have hn : ‖T‖ = ‖(ℓ : K) * t‖ := by
        rw [heq]
        have hdiv : (ℓ : K) * t + (T - (ℓ : K) * t) =
            ((ℓ : K) * t) * (1 + (T - (ℓ : K) * t) / ((ℓ : K) * t)) := by
          field_simp [mul_ne_zero hℓ_cast_ne0 ht_ne0]
        rw [hdiv, norm_mul,
          ultrametric_norm_one_add_eq_one_of_lt (by
            rw [norm_div, div_lt_one (norm_pos_iff.mpr (mul_ne_zero hℓ_cast_ne0 ht_ne0))]
            exact hlt),
          mul_one]
      rwa [norm_mul, norm_pow] at hn
    have hT_ne0 : T ≠ 0 := norm_pos_iff.mp (by rw [hT_norm]; exact mul_pos hℓ_norm_pos (pow_pos hq0 m))
    have hT_δx : ‖T‖ ≤ δ_x := by
      rw [hT_norm, ← norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg t)
        (IsUltrametricDist.norm_natCast_le_one K ℓ)).trans hm_δx.le
    have h1pt_ne0 : (1 : K) + t ≠ 0 := fun h0 ↦
      zero_ne_one (by
        have hn := ultrametric_norm_one_add_eq_one_of_lt (ht_half.trans_lt (by norm_num))
        rwa [h0, norm_zero] at hn)
    have h1pT_eq : (1 : K) + T = (1 + t) ^ ℓ := by dsimp only [T]; ring
    have hv_not_pow : ∀ r : ℤ, (q ^ ℓ) ^ r * (1 + t) ^ ℓ ≠ 1 := by
      intro r hr
      rw [← h1pT_eq] at hr
      have h1pT_norm : ‖(1 : K) + T‖ = 1 :=
        ultrametric_norm_one_add_eq_one_of_lt ((hT_δx.trans hδx_half).trans_lt (by norm_num))
      have hqr_norm : ‖(q ^ ℓ) ^ r‖ = 1 := by
        have hn := congrArg norm hr
        rwa [norm_mul, h1pT_norm, mul_one, norm_one] at hn
      have hr0 : r = 0 := by
        rcases r with j | j
        · cases j with
          | zero => rfl
          | succ j' =>
            rw [Int.ofNat_eq_natCast, zpow_natCast, norm_pow,
              pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero j')] at hqr_norm
            exact (hqℓ1.ne hqr_norm).elim
        · rw [zpow_negSucc, norm_inv, norm_pow, inv_eq_one,
            pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero j)] at hqr_norm
          exact (hqℓ1.ne hqr_norm).elim
      rw [hr0, zpow_zero, one_mul] at hr
      exact hT_ne0 (add_left_cancel (hr.trans (add_zero 1).symm))
    have hζv_not_pow : ∀ k < ℓ, ∀ r : ℤ, q ^ r * ((ζ : K) ^ k * (1 + t)) ≠ 1 := by
      intro k _ r hr
      apply hv_not_pow r
      have hp := congrArg (fun x : K ↦ x ^ ℓ) hr
      rw [one_pow, mul_pow, mul_pow, ← pow_mul, mul_comm k ℓ, pow_mul, hζ_pow, one_pow,
        one_mul, ← zpow_natCast, ← zpow_mul, mul_comm r (ℓ : ℤ), zpow_mul, zpow_natCast] at hp
      exact hp
    let u_t : Kˣ := Units.mk0 (1 + t) h1pt_ne0
    obtain ⟨hx_not_S, hvX, hvY⟩ := hG_velu (u := u_t) (by simpa [u_t] using hζv_not_pow)
    dsimp only [u_t, Units.val_mk0] at hx_not_S hvX hvY
    obtain ⟨hmuX, hmuY⟩ := mu_orbit_tateShortXY hq0 hq1 hℓ hζ_pow hζ_ne1 h1pt_ne0 hv_not_pow
    rw [hmuX, ← h1pT_eq] at hvX
    rw [hmuY, ← h1pT_eq] at hvY
    have hns_t := tateShortCurve_nonsingular hq0 hq1 h1pt_ne0
      (by simpa only [pow_zero, one_mul] using hζv_not_pow 0 hℓ.pos)
    have hvelu_cub := velu_point_curve_equation_of_isAlgClosed hG_odd hns_t hx_not_S
    change (veluY S_μ (tateShortA q) (tateShortB q) (tateShortX (1 + t) q)
        (tateShortY (1 + t) q)) ^ 2 =
      (veluX S_μ (tateShortA q) (tateShortB q) (tateShortX (1 + t) q)) ^ 3 +
        veluA S_μ (tateShortA q) *
          veluX S_μ (tateShortA q) (tateShortB q) (tateShortX (1 + t) q) +
        veluB S_μ (tateShortA q) (tateShortB q) at hvelu_cub
    change veluX S_μ (tateShortA q) (tateShortB q) (tateShortX (1 + t) q) = _ at hvX
    change veluY S_μ (tateShortA q) (tateShortB q) (tateShortX (1 + t) q)
      (tateShortY (1 + t) q) = _ at hvY
    have htate_cub := tateShortY_sq_eq_cubic hqℓ0 hqℓ1
      (show (1 : K) + T ≠ 0 by rw [h1pT_eq]; exact pow_ne_zero ℓ h1pt_ne0)
      (by simpa only [← h1pT_eq] using hv_not_pow)
    rw [hvX, hvY] at hvelu_cub
    refine ⟨by rw [hnorm_x' hT_ne0 hT_δx, hT_norm], ?_⟩
    linear_combination -hvelu_cub + (ℓ : K) ^ 6 * htate_cub
  obtain ⟨hn0, hlin0⟩ := hrel_at M₀ le_rfl
  obtain ⟨hn1, hlin1⟩ := hrel_at (M₀ + 1) (Nat.le_add_right M₀ 1)
  set x₀' := tateShortX (1 + (((1 : K) + q ^ M₀) ^ ℓ - 1)) (q ^ ℓ)
  set x₁' := tateShortX (1 + (((1 : K) + q ^ (M₀ + 1)) ^ ℓ - 1)) (q ^ ℓ)
  have hx'_ne : (ℓ : K) ^ 2 * x₀' ≠ (ℓ : K) ^ 2 * x₁' := by
    intro heq
    have hx_eq : x₀' = x₁' := mul_left_cancel₀ (pow_ne_zero 2 hℓ_cast_ne0) heq
    have hnorm_eq : ‖x₀'‖ = ‖x₁'‖ := congrArg norm hx_eq
    change ‖x₀'‖ = _ at hn0
    change ‖x₁'‖ = _ at hn1
    rw [hn0, hn1, inv_inj] at hnorm_eq
    have hpos0 : 0 < ‖(ℓ : K)‖ * ‖q‖ ^ M₀ := mul_pos hℓ_norm_pos (pow_pos hq0 M₀)
    have hpos1 : 0 < ‖(ℓ : K)‖ * ‖q‖ ^ (M₀ + 1) := mul_pos hℓ_norm_pos (pow_pos hq0 (M₀ + 1))
    have hbase_eq : ‖(ℓ : K)‖ * ‖q‖ ^ M₀ = ‖(ℓ : K)‖ * ‖q‖ ^ (M₀ + 1) := by
      nlinarith [sq_nonneg (‖(ℓ : K)‖ * ‖q‖ ^ M₀ - ‖(ℓ : K)‖ * ‖q‖ ^ (M₀ + 1))]
    rw [pow_succ, ← mul_assoc] at hbase_eq
    have hq_eq1 : 1 = ‖q‖ :=
      mul_left_cancel₀ hpos0.ne' (by simpa only [mul_one] using hbase_eq)
    exact hq1.ne hq_eq1.symm
  have hA_eq : veluA S_μ (tateShortA q) = (ℓ : K) ^ 4 * tateShortA (q ^ ℓ) := by
    have hdiff : (veluA S_μ (tateShortA q) - (ℓ : K) ^ 4 * tateShortA (q ^ ℓ)) *
        ((ℓ : K) ^ 2 * x₀' - (ℓ : K) ^ 2 * x₁') = 0 := by
      linear_combination hlin0 - hlin1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hx'_ne))
  have hB_eq : veluB S_μ (tateShortA q) (tateShortB q) =
      (ℓ : K) ^ 6 * tateShortB (q ^ ℓ) := by
    rw [hA_eq, sub_self, zero_mul, zero_add] at hlin0
    exact sub_eq_zero.mp hlin0
  refine ⟨hA_eq, hB_eq, ?_⟩
  unfold veluDelta
  rw [hA_eq, hB_eq, shortWeierstrassCurve_Δ]
  ring

/-- Unreduced chord-and-tangent scalar-multiplication polynomials `(U_k, V_k, W_k, Z_k)` on
`shortWeierstrassCurve A B : y² = x³ + A x + B`, representing
`k • (x, y) = (U_k(x) / V_k(x), y * W_k(x) / Z_k(x))` whenever intermediate multiples avoid
vertical chords with `x`. -/
def shortMulPolys {R : Type*} [CommRing R] (A B : R) :
    ℕ → R[X] × R[X] × R[X] × R[X]
  | 0 => (0, 1, 0, 1)
  | 1 => (X, 1, 1, 1)
  | 2 =>
    let E : R[X] := X ^ 3 + C A * X + C B
    let S : R[X] := C 3 * X ^ 2 + C A
    let U₂ : R[X] := S ^ 2 - C 8 * X * E
    let V₂ : R[X] := C 4 * E
    let W₂ : R[X] := S * (C 4 * X * E - U₂) - C 8 * E ^ 2
    let Z₂ : R[X] := C 8 * E ^ 2
    (U₂, V₂, W₂, Z₂)
  | k + 3 =>
    let P := shortMulPolys A B (k + 2)
    let U := P.1
    let V := P.2.1
    let W := P.2.2.1
    let Z := P.2.2.2
    let E : R[X] := X ^ 3 + C A * X + C B
    let Ak : R[X] := (W - Z) * V
    let Bk : R[X] := Z * (U - X * V)
    let U' : R[X] := E * Ak ^ 2 * V - (U + X * V) * Bk ^ 2
    let V' : R[X] := V * Bk ^ 2
    let W' : R[X] := Ak * (X * V' - U') - Bk * V'
    let Z' : R[X] := Bk * V'
    (U', V', W', Z')

theorem shortMulPolys_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A B : R) : ∀ k : ℕ,
    shortMulPolys (φ A) (φ B) k =
      ((shortMulPolys A B k).1.map φ,
       (shortMulPolys A B k).2.1.map φ,
       (shortMulPolys A B k).2.2.1.map φ,
       (shortMulPolys A B k).2.2.2.map φ)
  | 0 => by simp [shortMulPolys]
  | 1 => by simp [shortMulPolys]
  | 2 => by simp [shortMulPolys, map_ofNat]
  | k + 3 => by
    have ih := shortMulPolys_map φ A B (k + 2)
    simp only [shortMulPolys, ih]
    simp

theorem shortMulPolys_eval_nsmul {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    {A B x y : F} (hns : (shortWeierstrassCurve A B).toAffine.Nonsingular x y) :
    ∀ {k : ℕ}, 1 ≤ k →
      (2 ≤ k → y ≠ 0) →
      (∀ j : ℕ, 2 ≤ j → j < k → shortPointX (j • Affine.Point.some x y hns) ≠ x) →
      (shortMulPolys A B k).2.1.eval x ≠ 0 ∧
        (shortMulPolys A B k).2.2.2.eval x ≠ 0 ∧
        ∃ hns_k : (shortWeierstrassCurve A B).toAffine.Nonsingular
            ((shortMulPolys A B k).1.eval x / (shortMulPolys A B k).2.1.eval x)
            (y * (shortMulPolys A B k).2.2.1.eval x / (shortMulPolys A B k).2.2.2.eval x),
          k • Affine.Point.some x y hns =
            Affine.Point.some
              ((shortMulPolys A B k).1.eval x / (shortMulPolys A B k).2.1.eval x)
              (y * (shortMulPolys A B k).2.2.1.eval x / (shortMulPolys A B k).2.2.2.eval x)
              hns_k
  | 0, hk, _, _ => by omega
  | 1, _, _, _ => by
    dsimp only [shortMulPolys]
    refine ⟨by simp, by simp, ?_⟩
    have hns1 : (shortWeierstrassCurve A B).toAffine.Nonsingular
        (X.eval x / (1 : F[X]).eval x) (y * (1 : F[X]).eval x / (1 : F[X]).eval x) := by
      simpa using hns
    refine ⟨hns1, ?_⟩
    simp
  | 2, _, hy2, _ => by
    have hy : y ≠ 0 := hy2 le_rfl
    have hcurve : y ^ 2 = x ^ 3 + A * x + B := shortCurve_eq_of_affine hns.1
    have he_ne0 : x ^ 3 + A * x + B ≠ 0 := by rw [← hcurve]; exact pow_ne_zero 2 hy
    have hV2 : (shortMulPolys A B 2).2.1.eval x ≠ 0 := by
      simp only [shortMulPolys, eval_mul, eval_add, eval_pow, eval_C, eval_X]
      exact mul_ne_zero (by norm_num) he_ne0
    have hZ2 : (shortMulPolys A B 2).2.2.2.eval x ≠ 0 := by
      simp only [shortMulPolys, eval_mul, eval_add, eval_pow, eval_C, eval_X]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 he_ne0)
    have hy_neg : y ≠ (shortWeierstrassCurve A B).toAffine.negY x y := by
      simp only [Affine.negY, shortWeierstrassCurve]
      intro heq
      have h2y : (2 : F) * y = 0 := by linear_combination heq
      exact hy ((mul_eq_zero.mp h2y).resolve_left (by norm_num))
    have hsl : (shortWeierstrassCurve A B).toAffine.slope x x y y =
        (3 * x ^ 2 + A) / (2 * y) := by
      rw [Affine.slope_of_Y_ne rfl hy_neg]
      simp only [Affine.negY, shortWeierstrassCurve]
      ring
    have hx2 : (shortWeierstrassCurve A B).toAffine.addX x x
        ((shortWeierstrassCurve A B).toAffine.slope x x y y) =
        (shortMulPolys A B 2).1.eval x / (shortMulPolys A B 2).2.1.eval x := by
      rw [hsl, Affine.addX]
      dsimp only [shortWeierstrassCurve, shortMulPolys]
      simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_X]
      change ((3 * x ^ 2 + A) / (2 * y)) ^ 2 + 0 * _ - 0 - x - x =
        ((3 * x ^ 2 + A) ^ 2 - 8 * x * (x ^ 3 + A * x + B)) / (4 * (x ^ 3 + A * x + B))
      rw [← hcurve]
      field_simp [hy]
      ring
    have hy2_eq : (shortWeierstrassCurve A B).toAffine.addY x x y
        ((shortWeierstrassCurve A B).toAffine.slope x x y y) =
        y * (shortMulPolys A B 2).2.2.1.eval x / (shortMulPolys A B 2).2.2.2.eval x := by
      rw [hsl, Affine.addY, Affine.negAddY, Affine.negY, Affine.addX]
      dsimp only [shortWeierstrassCurve, shortMulPolys]
      simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_X]
      change -(((3 * x ^ 2 + A) / (2 * y)) *
          (((3 * x ^ 2 + A) / (2 * y)) ^ 2 + 0 * _ - 0 - x - x - x) + y) - 0 * _ - 0 =
        y * ((3 * x ^ 2 + A) * (4 * x * (x ^ 3 + A * x + B) -
          ((3 * x ^ 2 + A) ^ 2 - 8 * x * (x ^ 3 + A * x + B))) -
          8 * (x ^ 3 + A * x + B) ^ 2) / (8 * (x ^ 3 + A * x + B) ^ 2)
      rw [← hcurve]
      field_simp [hy]
      ring
    refine ⟨hV2, hZ2, ?_⟩
    rcases hsum : Affine.Point.some x y hns + Affine.Point.some x y hns with _ | ⟨x₂, y₂, hns₂⟩
    · rw [Affine.Point.add_self_of_Y_ne hy_neg] at hsum; nomatch hsum
    · have hinj : (shortWeierstrassCurve A B).toAffine.addX x x
          ((shortWeierstrassCurve A B).toAffine.slope x x y y) = x₂ ∧
        (shortWeierstrassCurve A B).toAffine.addY x x y
          ((shortWeierstrassCurve A B).toAffine.slope x x y y) = y₂ := by
        rw [Affine.Point.add_self_of_Y_ne hy_neg, Affine.Point.some.injEq] at hsum
        exact hsum
      have hx2' : x₂ = (shortMulPolys A B 2).1.eval x / (shortMulPolys A B 2).2.1.eval x :=
        hinj.1.symm.trans hx2
      have hy2' : y₂ = y * (shortMulPolys A B 2).2.2.1.eval x /
          (shortMulPolys A B 2).2.2.2.eval x :=
        hinj.2.symm.trans hy2_eq
      subst hx2'; subst hy2'
      exact ⟨hns₂, (two_nsmul _).trans hsum⟩
  | k + 3, _, hy2, hdistinct => by
    have hy : y ≠ 0 := hy2 (by omega)
    have hcurve : y ^ 2 = x ^ 3 + A * x + B := shortCurve_eq_of_affine hns.1
    obtain ⟨hVk, hZk, hns_k, hkP⟩ :=
      shortMulPolys_eval_nsmul hns (k := k + 2) (by omega) (fun _ ↦ hy)
        (fun j hj2 hjlt ↦ hdistinct j hj2 (by omega))
    set U := (shortMulPolys A B (k + 2)).1
    set V := (shortMulPolys A B (k + 2)).2.1
    set W := (shortMulPolys A B (k + 2)).2.2.1
    set Z := (shortMulPolys A B (k + 2)).2.2.2
    set u := U.eval x
    set v := V.eval x
    set w := W.eval x
    set z := Z.eval x
    set x_k := u / v
    set y_k := y * w / z
    have hxk_ne : x ≠ x_k := by
      have hd := hdistinct (k + 2) (by omega) (by omega)
      rw [hkP] at hd
      exact fun heq ↦ hd heq.symm
    have huv_ne : u - x * v ≠ 0 := by
      intro h0
      apply hxk_ne
      dsimp only [x_k]
      rw [eq_div_iff hVk]
      linear_combination -h0
    have hbk_ne : z * (u - x * v) ≠ 0 := mul_ne_zero hZk huv_ne
    have hV' : (shortMulPolys A B (k + 3)).2.1.eval x ≠ 0 := by
      change (V * (Z * (U - X * V)) ^ 2).eval x ≠ 0
      simp only [eval_mul, eval_pow, eval_sub, eval_X]
      exact mul_ne_zero hVk (pow_ne_zero 2 hbk_ne)
    have hZ' : (shortMulPolys A B (k + 3)).2.2.2.eval x ≠ 0 := by
      change ((Z * (U - X * V)) * (V * (Z * (U - X * V)) ^ 2)).eval x ≠ 0
      simp only [eval_mul, eval_pow, eval_sub, eval_X]
      exact mul_ne_zero hbk_ne (mul_ne_zero hVk (pow_ne_zero 2 hbk_ne))
    have hsl : (shortWeierstrassCurve A B).toAffine.slope x x_k y y_k =
        y * ((w - z) * v) / (z * (u - x * v)) := by
      rw [Affine.slope_of_X_ne hxk_ne]
      have hdx : x - x_k = -(u - x * v) / v := by
        dsimp only [x_k]; field_simp [hVk]; ring
      have hdy : y - y_k = -(y * (w - z)) / z := by
        dsimp only [y_k]; field_simp [hZk]; ring
      rw [hdx, hdy]
      field_simp [hVk, hZk, huv_ne]
    have hx' : (shortWeierstrassCurve A B).toAffine.addX x x_k
        ((shortWeierstrassCurve A B).toAffine.slope x x_k y y_k) =
        (shortMulPolys A B (k + 3)).1.eval x / (shortMulPolys A B (k + 3)).2.1.eval x := by
      rw [eq_div_iff hV', hsl, Affine.addX]
      change ((y * ((w - z) * v) / (z * (u - x * v))) ^ 2 + 0 * _ - 0 - x - x_k) *
          (V * (Z * (U - X * V)) ^ 2).eval x =
        ((X ^ 3 + C A * X + C B) * ((W - Z) * V) ^ 2 * V -
          (U + X * V) * (Z * (U - X * V)) ^ 2).eval x
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      change ((y * ((w - z) * v) / (z * (u - x * v))) ^ 2 + 0 * _ - 0 - x - u / v) *
          (v * (z * (u - x * v)) ^ 2) =
        (x ^ 3 + A * x + B) * ((w - z) * v) ^ 2 * v - (u + x * v) * (z * (u - x * v)) ^ 2
      rw [← hcurve]
      set b_k := z * (u - x * v) with hb_def
      have hclear : ((y * ((w - z) * v) / b_k) ^ 2 + 0 * (y * ((w - z) * v) / b_k) - 0 - x - u / v) *
          (v * b_k ^ 2) =
          y ^ 2 * ((w - z) * v) ^ 2 * v - (x * v + u) * b_k ^ 2 := by
        field_simp [hVk, hbk_ne]
        ring
      rw [hclear, hb_def]
      ring
    have hy' : (shortWeierstrassCurve A B).toAffine.addY x x_k y
        ((shortWeierstrassCurve A B).toAffine.slope x x_k y y_k) =
        y * (shortMulPolys A B (k + 3)).2.2.1.eval x /
          (shortMulPolys A B (k + 3)).2.2.2.eval x := by
      rw [eq_div_iff hZ', hsl, Affine.addY, Affine.negAddY, Affine.negY, Affine.addX]
      change (-((y * ((w - z) * v) / (z * (u - x * v))) *
          ((y * ((w - z) * v) / (z * (u - x * v))) ^ 2 + 0 * _ - 0 - x - x_k - x) + y) -
          0 * _ - 0) * ((Z * (U - X * V)) * (V * (Z * (U - X * V)) ^ 2)).eval x =
        y * (((W - Z) * V) * (X * (V * (Z * (U - X * V)) ^ 2) -
          ((X ^ 3 + C A * X + C B) * ((W - Z) * V) ^ 2 * V -
            (U + X * V) * (Z * (U - X * V)) ^ 2)) -
          (Z * (U - X * V)) * (V * (Z * (U - X * V)) ^ 2)).eval x
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      change (-((y * ((w - z) * v) / (z * (u - x * v))) *
          ((y * ((w - z) * v) / (z * (u - x * v))) ^ 2 + 0 * _ - 0 - x - u / v - x) + y) -
          0 * _ - 0) * ((z * (u - x * v)) * (v * (z * (u - x * v)) ^ 2)) =
        y * (((w - z) * v) * (x * (v * (z * (u - x * v)) ^ 2) -
          ((x ^ 3 + A * x + B) * ((w - z) * v) ^ 2 * v - (u + x * v) * (z * (u - x * v)) ^ 2)) -
          (z * (u - x * v)) * (v * (z * (u - x * v)) ^ 2))
      rw [← hcurve]
      set b_k := z * (u - x * v) with hb_def
      set L := y * ((w - z) * v) / b_k
      have hclear : (-(L * (L ^ 2 + 0 * L - 0 - x - u / v - x) + y) -
          0 * (L ^ 2 + 0 * L - 0 - x - u / v) - 0) * (b_k * (v * b_k ^ 2)) =
          y * (((w - z) * v) * (x * (v * b_k ^ 2) -
            (y ^ 2 * ((w - z) * v) ^ 2 * v - (u + x * v) * b_k ^ 2)) -
            b_k * (v * b_k ^ 2)) := by
        dsimp only [L]
        field_simp [hVk, hbk_ne]
        ring
      exact hclear
    refine ⟨hV', hZ', ?_⟩
    have hstep : (k + 3 : ℕ) • Affine.Point.some x y hns =
        Affine.Point.some x y hns + Affine.Point.some x_k y_k hns_k := by
      rw [show k + 3 = 1 + (k + 2) by omega, add_nsmul, one_nsmul, hkP]
    rcases hsum : Affine.Point.some x y hns + Affine.Point.some x_k y_k hns_k with
      _ | ⟨x₃, y₃, hns₃⟩
    · rw [Affine.Point.add_of_X_ne hxk_ne] at hsum; nomatch hsum
    · have hinj : (shortWeierstrassCurve A B).toAffine.addX x x_k
          ((shortWeierstrassCurve A B).toAffine.slope x x_k y y_k) = x₃ ∧
        (shortWeierstrassCurve A B).toAffine.addY x x_k y
          ((shortWeierstrassCurve A B).toAffine.slope x x_k y y_k) = y₃ := by
        rw [Affine.Point.add_of_X_ne hxk_ne, Affine.Point.some.injEq] at hsum
        exact hsum
      have hx3' : x₃ = (shortMulPolys A B (k + 3)).1.eval x /
          (shortMulPolys A B (k + 3)).2.1.eval x :=
        hinj.1.symm.trans hx'
      have hy3' : y₃ = y * (shortMulPolys A B (k + 3)).2.2.1.eval x /
          (shortMulPolys A B (k + 3)).2.2.2.eval x :=
        hinj.2.symm.trans hy'
      subst hx3'; subst hy3'
      exact ⟨hns₃, hstep.trans hsum⟩

/-- Every nonzero prime-order torsion point `P = (x₀, y₀)` (`ℓ` odd prime) on
`shortWeierstrassCurve A B` is a root of `(shortMulPolys A B ℓ).2.1` while not a root of
`(shortMulPolys A B ℓ).1`. -/
theorem shortMulPolys_eval_prime_torsion {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    {A B x₀ y₀ : F} (hns₀ : (shortWeierstrassCurve A B).toAffine.Nonsingular x₀ y₀)
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓ_odd : 2 < ℓ)
    (htors : ℓ • Affine.Point.some x₀ y₀ hns₀ = 0) :
    (shortMulPolys A B ℓ).2.1.eval x₀ = 0 ∧
      (shortMulPolys A B ℓ).1.eval x₀ ≠ 0 := by
  let P₀ := Affine.Point.some x₀ y₀ hns₀
  have hP₀_ne : P₀ ≠ 0 := by simp [P₀]
  have hj_ne0 : ∀ j : ℕ, 1 ≤ j → j < ℓ → j • P₀ ≠ 0 := by
    intro j hj1 hjlt hj0
    have hcop : Nat.Coprime j ℓ :=
      (hℓ.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hjlt)).symm
    have hbez : (1 : ℤ) = (j : ℤ) * Nat.gcdA j ℓ + (ℓ : ℤ) * Nat.gcdB j ℓ := by
      have hg := Nat.gcd_eq_gcd_ab j ℓ
      rwa [hcop.gcd_eq_one, Nat.cast_one] at hg
    have h1P : (1 : ℤ) • P₀ = 0 := by
      rw [hbez, add_zsmul, mul_comm (j : ℤ), mul_comm (ℓ : ℤ), mul_zsmul, mul_zsmul,
        natCast_zsmul, natCast_zsmul, hj0, htors, smul_zero, smul_zero, add_zero]
    rw [one_zsmul] at h1P
    exact hP₀_ne h1P
  have hy₀_ne : y₀ ≠ 0 := by
    intro hy0
    apply hj_ne0 2 (by omega) hℓ_odd
    dsimp only [P₀]
    rw [two_nsmul]
    have hneg_eq : y₀ = (shortWeierstrassCurve A B).toAffine.negY x₀ y₀ := by
      simp [Affine.negY, shortWeierstrassCurve, hy0]
    exact Affine.Point.add_of_Y_eq rfl hneg_eq
  have hdist : ∀ j : ℕ, 2 ≤ j → j < ℓ - 1 → shortPointX (j • P₀) ≠ x₀ := by
    intro j hj2 hjlt hx_eq
    have hjP_ne : j • P₀ ≠ 0 := hj_ne0 j (by omega) (by omega)
    cases hjp : j • P₀ with
    | zero => exact hjP_ne hjp
    | some x_j y_j hns_j =>
      rw [hjp] at hx_eq
      change x_j = x₀ at hx_eq
      have hns_j' : (shortWeierstrassCurve A B).toAffine.Nonsingular x₀ y_j := hx_eq ▸ hns_j
      have hjp' : j • P₀ = Affine.Point.some x₀ y_j hns_j' := by
        cases hx_eq; exact hjp
      rcases shortPoint_eq_or_eq_neg_of_same_x hns₀ hns_j' with heq | hneg
      · apply hj_ne0 (j - 1) (by omega) (by omega)
        have hsum : (j - 1) • P₀ + P₀ = P₀ := by
          calc (j - 1) • P₀ + P₀ = (j - 1 + 1) • P₀ := by rw [add_nsmul, one_nsmul]
            _ = j • P₀ := by rw [Nat.sub_add_cancel (by omega)]
            _ = P₀ := hjp'.trans heq.symm
        exact add_right_cancel (hsum.trans (zero_add P₀).symm)
      · apply hj_ne0 (j + 1) (by omega) (by omega)
        have hneg' : P₀ = -Affine.Point.some x₀ y_j hns_j' := hneg
        rw [add_nsmul, one_nsmul, hjp', hneg', add_neg_cancel]
  obtain ⟨hVm1, hZm1, hns_m1, hm1P⟩ :=
    shortMulPolys_eval_nsmul hns₀ (k := ℓ - 1) (by omega) (fun _ ↦ hy₀_ne) hdist
  have hm1_eq_neg : (ℓ - 1) • P₀ = -P₀ := by
    apply eq_neg_of_add_eq_zero_left
    calc (ℓ - 1) • P₀ + P₀ = (ℓ - 1 + 1) • P₀ := by rw [add_nsmul, one_nsmul]
      _ = ℓ • P₀ := by rw [Nat.sub_add_cancel (by omega)]
      _ = 0 := htors
  have hm1P' : Affine.Point.some
      ((shortMulPolys A B (ℓ - 1)).1.eval x₀ / (shortMulPolys A B (ℓ - 1)).2.1.eval x₀)
      (y₀ * (shortMulPolys A B (ℓ - 1)).2.2.1.eval x₀ /
        (shortMulPolys A B (ℓ - 1)).2.2.2.eval x₀) hns_m1 =
      -Affine.Point.some x₀ y₀ hns₀ := hm1P.symm.trans hm1_eq_neg
  rw [Affine.Point.neg_some] at hm1P'
  have hinj := Affine.Point.some.inj hm1P'
  have hx_m1 : (shortMulPolys A B (ℓ - 1)).1.eval x₀ /
      (shortMulPolys A B (ℓ - 1)).2.1.eval x₀ = x₀ := hinj.1
  have hy_m1 : y₀ * (shortMulPolys A B (ℓ - 1)).2.2.1.eval x₀ /
      (shortMulPolys A B (ℓ - 1)).2.2.2.eval x₀ = -y₀ := by
    simpa [Affine.negY, shortWeierstrassCurve] using hinj.2
  set U := (shortMulPolys A B (ℓ - 1)).1
  set V := (shortMulPolys A B (ℓ - 1)).2.1
  set W := (shortMulPolys A B (ℓ - 1)).2.2.1
  set Z := (shortMulPolys A B (ℓ - 1)).2.2.2
  have huv0 : U.eval x₀ - x₀ * V.eval x₀ = 0 := by
    have h1 := (div_eq_iff hVm1).mp hx_m1
    linear_combination h1
  have hwz : W.eval x₀ - Z.eval x₀ = -(2 : F) * Z.eval x₀ := by
    have h1 := (div_eq_iff hZm1).mp hy_m1
    have h2 : y₀ * (W.eval x₀ + Z.eval x₀) = 0 := by linear_combination h1
    have h3 : W.eval x₀ + Z.eval x₀ = 0 := (mul_eq_zero.mp h2).resolve_left hy₀_ne
    linear_combination h3
  have hℓ_split : ℓ = (ℓ - 3) + 3 := by omega
  have hm1_split : ℓ - 1 = (ℓ - 3) + 2 := by omega
  have hcurve : y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B := shortCurve_eq_of_affine hns₀.1
  rw [hℓ_split]
  dsimp only [shortMulPolys]
  rw [← hm1_split]
  change (V * (Z * (U - X * V)) ^ 2).eval x₀ = 0 ∧
    ((X ^ 3 + C A * X + C B) * ((W - Z) * V) ^ 2 * V -
      (U + X * V) * (Z * (U - X * V)) ^ 2).eval x₀ ≠ 0
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  refine ⟨by rw [huv0, mul_zero, zero_pow (by norm_num), mul_zero], ?_⟩
  rw [huv0, mul_zero, zero_pow (by norm_num), mul_zero, sub_zero, ← hcurve, hwz]
  have hprod : y₀ ^ 2 * (-(2 : F) * Z.eval x₀ * V.eval x₀) ^ 2 * V.eval x₀ =
      (4 : F) * y₀ ^ 2 * Z.eval x₀ ^ 2 * V.eval x₀ ^ 3 := by ring
  rw [hprod]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy₀_ne)) (pow_ne_zero 2 hZm1))
    (pow_ne_zero 3 hVm1)

/-- Degree-`d` homogenized composition `∑_{i = 0}^d Q_i P^i S^{d - i}` representing
`S(x)^d Q(P(x) / S(x))`. -/
def homogPoly {R : Type*} [CommRing R] (Q P S : R[X]) (d : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (d + 1), C (Q.coeff i) * P ^ i * S ^ (d - i)

theorem homogPoly_eval {F : Type*} [Field F] (Q P S : F[X]) {d : ℕ} (hd : Q.natDegree ≤ d)
    {x : F} (hS : S.eval x ≠ 0) :
    (homogPoly Q P S d).eval x = (S.eval x) ^ d * Q.eval (P.eval x / S.eval x) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
  unfold homogPoly
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [eval_mul, eval_pow, eval_C]
  have hpow : (S.eval x) ^ d = (S.eval x) ^ i * (S.eval x) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi_le]
  rw [hpow, div_pow]
  have hSi : (S.eval x) ^ i ≠ 0 := pow_ne_zero i hS
  field_simp [hSi]

theorem int_mul_add_eq_zero_of_lt {ℓ b : ℕ} {m : ℤ} (hb : b < ℓ)
    (h : m * (ℓ : ℤ) + (b : ℤ) = 0) : m = 0 ∧ b = 0 := by
  have h0 : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg b
  have hlt : (b : ℤ) < (ℓ : ℤ) := by exact_mod_cast hb
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with hneg | rfl | hpos
    · have hm_le : m ≤ -1 := by omega
      have hmul : m * (ℓ : ℤ) ≤ -1 * (ℓ : ℤ) :=
        Int.mul_le_mul_of_nonneg_right hm_le (by omega)
      omega
    · rfl
    · have hm_ge : 1 ≤ m := by omega
      have hmul : 1 * (ℓ : ℤ) ≤ m * (ℓ : ℤ) :=
        Int.mul_le_mul_of_nonneg_right hm_ge (by omega)
      omega
  rw [hm0, zero_mul, zero_add] at h
  exact ⟨hm0, Int.ofNat_eq_zero.mp h⟩

omit [CompleteSpace K] in
theorem norm_one_add_pow_sub_one_eq {t : K} {k : ℕ} (hk : 1 ≤ k)
    (ht_pos : 0 < ‖t‖) (ht_le1 : ‖t‖ ≤ 1) (ht_lt_k : ‖t‖ < ‖(k : K)‖) :
    ‖((1 : K) + t) ^ k - 1‖ = ‖(k : K)‖ * ‖t‖ := by
  have hk_ne0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlin : ‖((1 : K) + t) ^ k - 1 - (k : K) * t‖ ≤ ‖t‖ ^ 2 := by
    have h1 := norm_one_sub_pow_sub_linear_le k (x := -t) (by simpa only [norm_neg] using ht_le1)
    have heq : ((1 : K) - -t) ^ k - ((1 : K) - (k : K) * -t) =
        ((1 : K) + t) ^ k - 1 - (k : K) * t := by ring
    rwa [heq, norm_neg] at h1
  have hlt : ‖((1 : K) + t) ^ k - 1 - (k : K) * t‖ < ‖(k : K) * t‖ := by
    rw [norm_mul, sq] at *
    exact hlin.trans_lt (mul_lt_mul_of_pos_right ht_lt_k ht_pos)
  have hsp : ((1 : K) + t) ^ k - 1 =
      (k : K) * t + (((1 : K) + t) ^ k - 1 - (k : K) * t) := by ring
  rw [hsp, ultrametric_norm_add_eq_left_of_lt hlt, norm_mul]

/-- Canonical `ℓ`-torsion grid homomorphism `(Fin 2 → ZMod ℓ) →+ E_short(q)(K)` sending
`v ↦ tateShortPoint (ζ^(v 0).val * q_rt^(v 1).val)` for `ζ^ℓ = 1` and `q_rt^ℓ = q`. -/
def tateShortTorsionGridHom [DecidableEq K] {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {ℓ : ℕ} [NeZero ℓ] {ζ q_rt : Kˣ}
    (hζ_pow : (ζ : K) ^ ℓ = 1) (hq_rt : (q_rt : K) ^ ℓ = q) :
    (Fin 2 → ZMod ℓ) →+ (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.Point where
  toFun v := tateShortPoint hq0 hq1 (ζ ^ (v 0).val * q_rt ^ (v 1).val)
  map_zero' := by
    simp only [Pi.zero_apply, ZMod.val_zero, pow_zero, mul_one]
    exact (tateShortPoint_eq_zero_iff hq0 hq1 1).mpr ⟨0, by simp⟩
  map_add' v w := by
    have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
    let q_U : Kˣ := Units.mk0 q hq_ne0
    have hζ_u : ζ ^ ℓ = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hζ_pow)
    have hqrt_u : q_rt ^ ℓ = q_U := Units.ext (by simpa [q_U, Units.val_pow_eq_pow_val] using hq_rt)
    rw [← tateShortPoint_mul]
    have h0 : (v 0).val + (w 0).val = ((v + w) 0).val + ℓ * (((v 0).val + (w 0).val) / ℓ) := by
      have hm := (Nat.mod_add_div ((v 0).val + (w 0).val) ℓ).symm
      rwa [← ZMod.val_add (v 0) (w 0)] at hm
    have h1 : (v 1).val + (w 1).val = ((v + w) 1).val + ℓ * (((v 1).val + (w 1).val) / ℓ) := by
      have hm := (Nat.mod_add_div ((v 1).val + (w 1).val) ℓ).symm
      rwa [← ZMod.val_add (v 1) (w 1)] at hm
    set d₀ := ((v 0).val + (w 0).val) / ℓ
    set d₁ := ((v 1).val + (w 1).val) / ℓ
    have hprod : (ζ ^ ((v + w) 0).val * q_rt ^ ((v + w) 1).val) =
        q_U ^ (-(d₁ : ℤ)) * ((ζ ^ (v 0).val * q_rt ^ (v 1).val) *
          (ζ ^ (w 0).val * q_rt ^ (w 1).val)) := by
      have hmul : (ζ ^ (v 0).val * q_rt ^ (v 1).val) * (ζ ^ (w 0).val * q_rt ^ (w 1).val) =
          ζ ^ ((v 0).val + (w 0).val) * q_rt ^ ((v 1).val + (w 1).val) := by
        rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
      rw [hmul, h0, h1, pow_add, pow_mul, hζ_u, one_pow, mul_one,
        pow_add, pow_mul, hqrt_u]
      have hqpow : q_U ^ (-(d₁ : ℤ)) * (ζ ^ ((v + w) 0).val * (q_rt ^ ((v + w) 1).val * q_U ^ d₁)) =
          (q_U ^ (-(d₁ : ℤ)) * q_U ^ (d₁ : ℤ)) *
            (ζ ^ ((v + w) 0).val * q_rt ^ ((v + w) 1).val) := by
        rw [zpow_natCast]
        simp only [mul_assoc, mul_left_comm, mul_comm]
      rw [hqpow, zpow_neg, inv_mul_cancel, one_mul]
    rw [hprod]
    exact tateShortPoint_zpow_mul hq0 hq1 (-(d₁ : ℤ)) _

/-- **Complete Odd-Prime `ℓ`-Torsion Classification on `E_short(q)` (`# E_short(q)(K)[ℓ] = ℓ²`)**:
Over any characteristic-zero algebraically closed complete ultrametric field `K` (`[CharZero K]`,
`0 < ‖q‖ < 1`), for every odd prime `ℓ` (`2 < ℓ`), primitive `ℓ`-th root of unity `ζ ∈ Kˣ`, and
`ℓ`-th root `q_rt ∈ Kˣ` of `q`, `tateShortTorsionGridHom` restricts to an additive group isomorphism
`(Fin 2 → ZMod ℓ) ≃+ {P : E_short(q)(K) // ℓ • P = 0}`, and `(shortMulPolys (tateShortA q) (tateShortB q) ℓ).2.1 ≠ 0`. -/
theorem tateShort_torsion_eq_grid_of_isAlgClosed [DecidableEq K] [IsAlgClosed K]
    {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hℓ_odd : 2 < ℓ)
    {ζ q_rt : Kˣ} (hζ_pow : (ζ : K) ^ ℓ = 1) (hζ_ne1 : (ζ : K) ≠ 1)
    (hq_rt : (q_rt : K) ^ ℓ = q) :
    (shortMulPolys (tateShortA q) (tateShortB q) ℓ).2.1 ≠ 0 ∧
      (∀ v : Fin 2 → ZMod ℓ,
        ℓ • tateShortTorsionGridHom hq0 hq1 hζ_pow hq_rt v = 0) ∧
      Function.Injective (tateShortTorsionGridHom hq0 hq1 hζ_pow hq_rt) ∧
      (∀ P : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.Point,
        ℓ • P = 0 → ∃ v : Fin 2 → ZMod ℓ,
          tateShortTorsionGridHom hq0 hq1 hζ_pow hq_rt v = P) := by
  have hℓ : Nat.Prime ℓ := Fact.out
  set Φ := tateShortTorsionGridHom hq0 hq1 hζ_pow hq_rt
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hΦ_tors : ∀ v : Fin 2 → ZMod ℓ, ℓ • Φ v = 0 := by
    intro v
    rw [← map_nsmul]
    have hv0 : ℓ • v = 0 := by
      ext i
      simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hv0, map_zero]
  have hζ_norm : ‖(ζ : K)‖ = 1 := by
    have hp : ‖(ζ : K)‖ ^ ℓ = 1 := by rw [← norm_pow, hζ_pow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hℓ.ne_zero).mp hp
  have hqrt_norm_pow : ‖(q_rt : K)‖ ^ ℓ = ‖q‖ := by rw [← norm_pow, hq_rt]
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv0
    obtain ⟨m, hm⟩ := (tateShortPoint_eq_zero_iff hq0 hq1 _).mp hv0
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hm
    have hnorm_m : ‖q‖ ^ (m * (ℓ : ℤ) + ((v 1).val : ℤ)) = 1 := by
      have hn := congrArg (fun x : K ↦ ‖x‖ ^ ℓ) hm
      rw [norm_one, one_pow, norm_mul, norm_mul, norm_zpow, norm_pow, norm_pow,
        hζ_norm, one_pow, one_mul, mul_pow, ← zpow_natCast (‖q‖ ^ m) ℓ, ← zpow_mul,
        pow_right_comm, hqrt_norm_pow, ← zpow_natCast ‖q‖ (v 1).val,
        ← zpow_add₀ hq0.ne'] at hn
      exact hn
    have hexp0 : m * (ℓ : ℤ) + ((v 1).val : ℤ) = 0 := by
      by_contra hne
      rcases lt_trichotomy (m * (ℓ : ℤ) + ((v 1).val : ℤ)) 0 with hlt | heq | hgt
      · obtain ⟨k, hk⟩ := Int.eq_negSucc_of_lt_zero hlt
        rw [hk, zpow_negSucc, inv_eq_one,
          pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.succ_ne_zero k)] at hnorm_m
        exact hq1.ne hnorm_m
      · exact hne heq
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hgt.le
        have hk_ne0 : k ≠ 0 := by omega
        rw [hk, zpow_natCast,
          pow_eq_one_iff_of_nonneg (norm_nonneg q) hk_ne0] at hnorm_m
        exact hq1.ne hnorm_m
    obtain ⟨hm0, hv1_val0⟩ := int_mul_add_eq_zero_of_lt (ZMod.val_lt (v 1)) hexp0
    rw [hm0, zpow_zero, one_mul, hv1_val0, pow_zero, mul_one] at hm
    have hv0_lt : (v 0).val < ℓ := ZMod.val_lt (v 0)
    have hv0_val0 : (v 0).val = 0 := by
      by_contra hne0
      exact zeta_pow_ne_one_of_prime hℓ hζ_pow hζ_ne1 (by omega) hv0_lt hm
    ext i
    fin_cases i
    · exact (ZMod.val_eq_zero (v 0)).mp hv0_val0
    · exact (ZMod.val_eq_zero (v 1)).mp hv1_val0
  -- Composite Vélu denominator Ψ_comp of degree ≤ (ℓ² - 1) / 2
  have hqℓ0 : 0 < ‖q ^ ℓ‖ := by rw [norm_pow]; exact pow_pos hq0 ℓ
  have hqℓ1 : ‖q ^ ℓ‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 hℓ.ne_zero
  let q_U : Kˣ := Units.mk0 q hq_ne0
  set G_μ := cyclicTateSubgroup hq0 hq1 ℓ ζ
  set S_μ := veluXCoordSet G_μ
  set G_q := cyclicTateSubgroup hqℓ0 hqℓ1 ℓ q_U
  set S_q := veluXCoordSet G_q
  have hζ_tate0 : tateShortPoint hq0 hq1 (ζ ^ ℓ) = 0 :=
    (tateShortPoint_eq_zero_iff hq0 hq1 (ζ ^ ℓ)).mpr
      ⟨0, by simp [Units.val_pow_eq_pow_val, hζ_pow]⟩
  have hζ_prim : ∀ {k : ℕ}, 1 ≤ k → k < ℓ → tateShortPoint hq0 hq1 (ζ ^ k) ≠ 0 := by
    intro k hk1 hk_lt h0
    have hv : Fin 2 → ZMod ℓ := ![((k : ℕ) : ZMod ℓ), 0]
    have hval_k : (((k : ℕ) : ZMod ℓ)).val = k := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
    have hΦv : Φ ![((k : ℕ) : ZMod ℓ), 0] = 0 := by
      change tateShortPoint hq0 hq1 (ζ ^ (((k : ℕ) : ZMod ℓ)).val * q_rt ^ (0 : ZMod ℓ).val) = 0
      rwa [hval_k, ZMod.val_zero, pow_zero, mul_one]
    have heq0 := hΦ_inj (hΦv.trans (map_zero Φ).symm)
    have hk0 : ((k : ℕ) : ZMod ℓ) = 0 := congrFun heq0 0
    have := congrArg ZMod.val hk0
    rw [hval_k, ZMod.val_zero] at this
    omega
  have hq_tate0 : tateShortPoint hqℓ0 hqℓ1 (q_U ^ ℓ) = 0 :=
    (tateShortPoint_eq_zero_iff hqℓ0 hqℓ1 (q_U ^ ℓ)).mpr
      ⟨-1, by
        simp only [q_U, Units.val_pow_eq_pow_val, Units.val_mk0, zpow_neg_one]
        exact inv_mul_cancel₀ (pow_ne_zero ℓ hq_ne0)⟩
  have hq_prim : ∀ {k : ℕ}, 1 ≤ k → k < ℓ → tateShortPoint hqℓ0 hqℓ1 (q_U ^ k) ≠ 0 := by
    intro k hk1 hk_lt h0
    obtain ⟨m, hm⟩ := (tateShortPoint_eq_zero_iff hqℓ0 hqℓ1 (q_U ^ k)).mp h0
    simp only [q_U, Units.val_pow_eq_pow_val, Units.val_mk0] at hm
    have hn := congrArg norm hm
    rw [norm_one, norm_mul, norm_zpow, norm_pow, norm_pow, ← zpow_natCast ‖q‖ ℓ,
      ← zpow_mul, ← zpow_natCast ‖q‖ k, ← zpow_add₀ hq0.ne'] at hn
    have hexp0 : (ℓ : ℤ) * m + (k : ℤ) = 0 := by
      by_contra hne
      rcases lt_trichotomy ((ℓ : ℤ) * m + (k : ℤ)) 0 with hlt | heq | hgt
      · obtain ⟨r, hr⟩ := Int.eq_negSucc_of_lt_zero hlt
        rw [hr, zpow_negSucc, inv_eq_one,
          pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.succ_ne_zero r)] at hn
        exact hq1.ne hn
      · exact hne heq
      · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hgt.le
        rw [hr, zpow_natCast,
          pow_eq_one_iff_of_nonneg (norm_nonneg q) (by omega)] at hn
        exact hq1.ne hn
    have hexp0' : m * (ℓ : ℤ) + (k : ℤ) = 0 := by rw [mul_comm]; exact hexp0
    obtain ⟨_, hk0⟩ := int_mul_add_eq_zero_of_lt hk_lt hexp0'
    omega
  obtain ⟨_, _, hSμ_card, hGμ_velu⟩ :=
    cyclicTateSubgroup_props hq0 hq1 hℓ hℓ_odd hζ_tate0 hζ_prim
  obtain ⟨_, _, hSq_card, hGq_velu⟩ :=
    cyclicTateSubgroup_props hqℓ0 hqℓ1 hℓ hℓ_odd hq_tate0 hq_prim
  have hℓ_odd_mod : ℓ % 2 = 1 := hℓ.eq_two_or_odd.resolve_left (by omega)
  have hℓ_cast_ne0 : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  set c_inv : K := ((ℓ : K) ^ 2)⁻¹
  have hc_inv_ne0 : c_inv ≠ 0 := inv_ne_zero (pow_ne_zero 2 hℓ_cast_ne0)
  set N_μ := veluNumPoly S_μ (tateShortA q) (tateShortB q)
  set D_μ := veluDenPoly S_μ
  set N_q := veluNumPoly S_q (tateShortA (q ^ ℓ)) (tateShortB (q ^ ℓ))
  set D_q := veluDenPoly S_q
  set P_μ : K[X] := C c_inv * N_μ
  set R_μ : K[X] := D_μ ^ 2
  set Ψ_comp : K[X] := D_μ * ∏ a' ∈ S_q, (P_μ - C a' * R_μ)
  set H_comp : K[X] := homogPoly N_q P_μ R_μ ℓ
  obtain ⟨hNμ_mon, hNμ_deg⟩ := veluNumPoly_monic_and_natDegree S_μ (tateShortA q) (tateShortB q)
  obtain ⟨hNq_mon, hNq_deg⟩ :=
    veluNumPoly_monic_and_natDegree S_q (tateShortA (q ^ ℓ)) (tateShortB (q ^ ℓ))
  have hNμ_deg_ℓ : N_μ.natDegree = ℓ := by rw [hNμ_deg, hSμ_card]; omega
  have hNq_deg_ℓ : N_q.natDegree = ℓ := by rw [hNq_deg, hSq_card]; omega
  have hDμ_mon : D_μ.Monic := veluDenPoly_monic S_μ
  have hDμ_deg : D_μ.natDegree = (ℓ - 1) / 2 := (veluDenPoly_natDegree S_μ).trans hSμ_card
  have hRμ_deg : R_μ.natDegree = ℓ - 1 := by
    rw [show R_μ = D_μ ^ 2 from rfl, hDμ_mon.natDegree_pow 2, hDμ_deg]
    omega
  have hPμ_deg : P_μ.natDegree = ℓ := by
    rw [show P_μ = C c_inv * N_μ from rfl, Polynomial.natDegree_C_mul hc_inv_ne0, hNμ_deg_ℓ]
  have hfac_deg : ∀ a' : K, (P_μ - C a' * R_μ).natDegree = ℓ := by
    intro a'
    rw [← hPμ_deg]
    apply Polynomial.natDegree_sub_eq_left_of_natDegree_lt
    rw [hPμ_deg]
    calc (C a' * R_μ).natDegree ≤ R_μ.natDegree := Polynomial.natDegree_C_mul_le a' R_μ
      _ = ℓ - 1 := hRμ_deg
      _ < ℓ := by omega
  have hΨ_ne0 : Ψ_comp ≠ 0 := by
    refine mul_ne_zero hDμ_mon.ne_zero (Finset.prod_ne_zero_iff.mpr fun a' _ ↦ ?_)
    intro h0
    have hd := hfac_deg a'
    rw [h0, natDegree_zero] at hd
    omega
  have hΨ_deg : Ψ_comp.natDegree ≤ (ℓ ^ 2 - 1) / 2 := by
    have h1 : Ψ_comp.natDegree ≤ D_μ.natDegree +
        (∏ a' ∈ S_q, (P_μ - C a' * R_μ)).natDegree := Polynomial.natDegree_mul_le
    have h2 : (∏ a' ∈ S_q, (P_μ - C a' * R_μ)).natDegree ≤
        ∑ a' ∈ S_q, (P_μ - C a' * R_μ).natDegree :=
      Polynomial.natDegree_prod_le S_q (fun a' ↦ P_μ - C a' * R_μ)
    have h3 : (∑ a' ∈ S_q, (P_μ - C a' * R_μ).natDegree) = ((ℓ - 1) / 2) * ℓ := by
      rw [Finset.sum_congr rfl fun a' _ ↦ hfac_deg a', Finset.sum_const, hSq_card, smul_eq_mul]
    have h4 : (ℓ - 1) / 2 + ((ℓ - 1) / 2) * ℓ = (ℓ ^ 2 - 1) / 2 := by
      set k := (ℓ - 1) / 2
      have hℓk : ℓ = 2 * k + 1 := by omega
      have hsq : ℓ ^ 2 - 1 = 2 * (k + k * (2 * k + 1)) := by
        rw [hℓk]
        have : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
        rw [this, Nat.add_sub_cancel]
        ring
      rw [hsq, hℓk, Nat.mul_div_right _ (by omega : 0 < 2)]
    omega
  -- Compare U_ℓ / V_ℓ with H_comp / Ψ_comp² along u_m = 1 + q^m for large m
  set U_ℓ := (shortMulPolys (tateShortA q) (tateShortB q) ℓ).1
  set V_ℓ := (shortMulPolys (tateShortA q) (tateShortB q) ℓ).2.1
  obtain ⟨δ_x0, hδx0_pos, hδx0_half, hnorm_x0⟩ := norm_tateShortX_one_add_eq_inv_sq hq1
  have hfac_cast_ne0 : (((2 * ℓ).factorial : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_norm_pos : 0 < ‖(((2 * ℓ).factorial : ℕ) : K)‖ :=
    norm_pos_iff.mpr hfac_cast_ne0
  have hpow_tend : Tendsto (fun m : ℕ ↦ ‖q‖ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1
  have hev_m : ∀ᶠ m : ℕ in atTop,
      1 ≤ m ∧ ‖q ^ m‖ < δ_x0 ∧ ‖q ^ m‖ < ‖(((2 * ℓ).factorial : ℕ) : K)‖ := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      hpow_tend.eventually (gt_mem_nhds hδx0_pos),
      hpow_tend.eventually (gt_mem_nhds hfac_norm_pos)] with m hm1 h1 h2
    rw [← norm_pow] at h1 h2
    exact ⟨hm1, h1, h2⟩
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hev_m
  have hk_norm_ge : ∀ {k : ℕ}, 1 ≤ k → k ≤ 2 * ℓ →
      ‖(((2 * ℓ).factorial : ℕ) : K)‖ ≤ ‖(k : K)‖ := by
    intro k hk1 hk_le
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (by omega) hk_le
    rw [hc, Nat.cast_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K c)
  have hat_m : ∀ m ≥ M₁,
      let x_m := tateShortX (1 + q ^ m) q
      ‖x_m‖ = ((‖q‖ ^ m) ^ 2)⁻¹ ∧
        V_ℓ.eval x_m ≠ 0 ∧
        (U_ℓ * Ψ_comp ^ 2 - V_ℓ * H_comp).eval x_m = 0 := by
    intro m hm
    obtain ⟨hm1, hm_δ, hm_fac⟩ := hM₁ m hm
    dsimp only
    set t := q ^ m
    have ht_ne0 : t ≠ 0 := pow_ne_zero m hq_ne0
    have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht_ne0
    have ht_half : ‖t‖ ≤ 1 / 2 := hm_δ.le.trans hδx0_half
    have ht_lt1 : ‖t‖ < 1 := ht_half.trans_lt (by norm_num)
    have ht_le1 : ‖t‖ ≤ 1 := ht_lt1.le
    have h1pt_norm : ‖(1 : K) + t‖ = 1 := ultrametric_norm_one_add_eq_one_of_lt ht_lt1
    have h1pt_ne0 : (1 : K) + t ≠ 0 := norm_pos_iff.mp (by rw [h1pt_norm]; exact zero_lt_one)
    have hk_not_pow : ∀ {k : ℕ}, 1 ≤ k → k ≤ 2 * ℓ →
        ∀ r : ℤ, q ^ r * ((1 : K) + t) ^ k ≠ 1 := by
      intro k hk1 hk_le r hr
      have htk_norm : ‖((1 : K) + t) ^ k‖ = 1 := by rw [norm_pow, h1pt_norm, one_pow]
      have hqr_norm : ‖q ^ r‖ = 1 := by
        have hn := congrArg norm hr
        rwa [norm_mul, htk_norm, mul_one, norm_one] at hn
      have hr0 : r = 0 := by
        rcases r with j | j
        · cases j with
          | zero => rfl
          | succ j' =>
            rw [Int.ofNat_eq_natCast, zpow_natCast, norm_pow,
              pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.succ_ne_zero j')] at hqr_norm
            exact (hq1.ne hqr_norm).elim
        · rw [zpow_negSucc, norm_inv, norm_pow, inv_eq_one,
            pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.succ_ne_zero j)] at hqr_norm
          exact (hq1.ne hqr_norm).elim
      rw [hr0, zpow_zero, one_mul] at hr
      have hdiff0 : ((1 : K) + t) ^ k - 1 = 0 := sub_eq_zero.mpr hr
      have hn_diff := norm_one_add_pow_sub_one_eq hk1 ht_pos ht_le1
        (hm_fac.trans_le (hk_norm_ge hk1 hk_le))
      rw [hdiff0, norm_zero] at hn_diff
      have hk_pos : 0 < ‖(k : K)‖ :=
        lt_of_lt_of_le hfac_norm_pos (hk_norm_ge hk1 hk_le)
      exact (mul_pos hk_pos ht_pos).ne hn_diff
    have h1_not_pow : ∀ r : ℤ, q ^ r * ((1 : K) + t) ≠ 1 := by
      simpa only [pow_one] using hk_not_pow (k := 1) le_rfl (by omega)
    let u_m : Kˣ := Units.mk0 (1 + t) h1pt_ne0
    have hns_m := tateShortCurve_nonsingular hq0 hq1 h1pt_ne0 h1_not_pow
    have hPm_eq : tateShortPoint hq0 hq1 u_m =
        Affine.Point.some (tateShortX (1 + t) q) (tateShortY (1 + t) q) hns_m := by
      simpa [u_m] using tateShortPoint_of_not_pow hq0 hq1 (u := u_m)
        (by simpa [u_m] using h1_not_pow)
    have hnsmul_u : ∀ j : ℕ, j • Affine.Point.some (tateShortX (1 + t) q) (tateShortY (1 + t) q) hns_m =
        tateShortPoint hq0 hq1 (u_m ^ j) := by
      intro j
      rw [← hPm_eq]
      induction j with
      | zero =>
        simp only [zero_nsmul, pow_zero]
        exact ((tateShortPoint_eq_zero_iff hq0 hq1 1).mpr ⟨0, by simp⟩).symm
      | succ j ih =>
        rw [succ_nsmul, ih, pow_succ, tateShortPoint_mul]
    have hym_ne0 : tateShortY (1 + t) q ≠ 0 := by
      intro hy0
      have h2zero : (2 : ℕ) • Affine.Point.some (tateShortX (1 + t) q) (tateShortY (1 + t) q) hns_m = 0 := by
        rw [two_nsmul]
        have hneg : tateShortY (1 + t) q =
            (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.negY
              (tateShortX (1 + t) q) (tateShortY (1 + t) q) := by
          simp [Affine.negY, shortWeierstrassCurve, hy0]
        exact Affine.Point.add_of_Y_eq rfl hneg
      rw [hnsmul_u 2] at h2zero
      obtain ⟨r, hr⟩ := (tateShortPoint_eq_zero_iff hq0 hq1 (u_m ^ 2)).mp h2zero
      exact hk_not_pow (k := 2) (by omega) (by omega) r (by simpa [u_m] using hr)
    have hdist_m : ∀ j : ℕ, 2 ≤ j → j < ℓ →
        shortPointX (j • Affine.Point.some (tateShortX (1 + t) q) (tateShortY (1 + t) q) hns_m) ≠
          tateShortX (1 + t) q := by
      intro j hj2 hjlt hxeq
      have hns_j := tateShortCurve_nonsingular hq0 hq1 (pow_ne_zero j h1pt_ne0)
        (hk_not_pow (by omega) (by omega))
      have hjP : j • Affine.Point.some (tateShortX (1 + t) q) (tateShortY (1 + t) q) hns_m =
          Affine.Point.some (tateShortX ((1 + t) ^ j) q) (tateShortY ((1 + t) ^ j) q) hns_j := by
        rw [hnsmul_u j]
        simpa [u_m, Units.val_pow_eq_pow_val] using
          tateShortPoint_of_not_pow hq0 hq1 (u := u_m ^ j)
            (by simpa [u_m, Units.val_pow_eq_pow_val] using hk_not_pow (k := j) (by omega) (by omega))
      rw [hjP] at hxeq
      change tateShortX ((1 + t) ^ j) q = tateShortX (1 + t) q at hxeq
      rcases tateShortX_eq_of_eq hq0 hq1 (pow_ne_zero j h1pt_ne0) h1pt_ne0
        (hk_not_pow (by omega) (by omega)) h1_not_pow hxeq with
        ⟨r, hr⟩ | ⟨r, hr⟩
      · have hsub_pow : ((1 : K) + t) ^ j * ((1 : K) + t)⁻¹ = ((1 : K) + t) ^ (j - 1) := by
          have hj_eq : j = (j - 1) + 1 := by omega
          conv_lhs => rw [hj_eq, pow_succ]
          rw [mul_assoc, mul_inv_cancel₀ h1pt_ne0, mul_one]
        rw [hsub_pow] at hr
        exact hk_not_pow (k := j - 1) (by omega) (by omega) r hr
      · rw [← pow_succ] at hr
        exact hk_not_pow (k := j + 1) (by omega) (by omega) r hr
    obtain ⟨hVℓ_m, _, hns_ℓm, hℓPm⟩ :=
      shortMulPolys_eval_nsmul hns_m hℓ.one_lt.le (fun _ ↦ hym_ne0) hdist_m
    have hns_powℓ := tateShortCurve_nonsingular hq0 hq1 (pow_ne_zero ℓ h1pt_ne0)
      (hk_not_pow hℓ.one_lt.le (by omega))
    have hℓPm_tate : ℓ • Affine.Point.some (tateShortX (1 + t) q) (tateShortY (1 + t) q) hns_m =
        Affine.Point.some (tateShortX ((1 + t) ^ ℓ) q) (tateShortY ((1 + t) ^ ℓ) q) hns_powℓ := by
      rw [hnsmul_u ℓ]
      simpa [u_m, Units.val_pow_eq_pow_val] using
        tateShortPoint_of_not_pow hq0 hq1 (u := u_m ^ ℓ)
          (by simpa [u_m, Units.val_pow_eq_pow_val] using
            hk_not_pow (k := ℓ) hℓ.one_lt.le (by omega))
    have hx_ℓ_mul : U_ℓ.eval (tateShortX (1 + t) q) / V_ℓ.eval (tateShortX (1 + t) q) =
        tateShortX ((1 + t) ^ ℓ) q :=
      (Affine.Point.some.inj (hℓPm.symm.trans hℓPm_tate)).1
    -- Now evaluate the composite Vélu map at x_m = tateShortX (1 + t) q
    set x_m := tateShortX (1 + t) q
    have hζu_not_pow : ∀ k < ℓ, ∀ r : ℤ, q ^ r * ((ζ : K) ^ k * (1 + t)) ≠ 1 := by
      intro k _ r hr
      apply hk_not_pow (k := ℓ) hℓ.one_lt.le (by omega) (ℓ * r)
      have hp := congrArg (fun z : K ↦ z ^ ℓ) hr
      rw [one_pow, mul_pow, mul_pow, ← pow_mul, mul_comm k ℓ, pow_mul, hζ_pow, one_pow,
        one_mul, ← zpow_natCast (q ^ r) ℓ, ← zpow_mul, mul_comm r (ℓ : ℤ)] at hp
      exact hp
    obtain ⟨hxm_not_Sμ, hvX_μ, _⟩ :=
      hGμ_velu (u := u_m) (by simpa [u_m] using hζu_not_pow)
    dsimp only [u_m, Units.val_mk0] at hxm_not_Sμ hvX_μ
    have hw_not_pow_qℓ : ∀ r : ℤ, (q ^ ℓ) ^ r * ((1 + t) ^ ℓ) ≠ 1 := by
      intro r hr
      apply hk_not_pow (k := ℓ) hℓ.one_lt.le (by omega) ((ℓ : ℤ) * r)
      rwa [zpow_mul, zpow_natCast]
    obtain ⟨hmuX, _⟩ := mu_orbit_tateShortXY hq0 hq1 hℓ hζ_pow hζ_ne1 h1pt_ne0 hw_not_pow_qℓ
    have hvX_μ_eq : veluX S_μ (tateShortA q) (tateShortB q) x_m =
        (ℓ : K) ^ 2 * tateShortX ((1 + t) ^ ℓ) (q ^ ℓ) := hvX_μ.trans hmuX
    have hDμ_xm : D_μ.eval x_m ≠ 0 := veluDenPoly_eval_ne_zero hxm_not_Sμ
    have hRμ_xm : R_μ.eval x_m ≠ 0 := by
      change (D_μ ^ 2).eval x_m ≠ 0; rw [eval_pow]; exact pow_ne_zero 2 hDμ_xm
    have hx'_eq : P_μ.eval x_m / R_μ.eval x_m = tateShortX ((1 + t) ^ ℓ) (q ^ ℓ) := by
      have hnum := veluNumPoly_eval (tateShortA q) (tateShortB q) hxm_not_Sμ
      change N_μ.eval x_m = (D_μ.eval x_m) ^ 2 * veluX S_μ (tateShortA q) (tateShortB q) x_m at hnum
      rw [hvX_μ_eq] at hnum
      change (C c_inv * N_μ).eval x_m / (D_μ ^ 2).eval x_m = _
      rw [eval_mul, eval_C, eval_pow, hnum]
      dsimp only [c_inv]
      field_simp [hℓ_cast_ne0, hDμ_xm]
    let w_m : Kˣ := Units.mk0 ((1 + t) ^ ℓ) (pow_ne_zero ℓ h1pt_ne0)
    have hqw_not_pow : ∀ k < ℓ, ∀ r : ℤ, (q ^ ℓ) ^ r * ((q_U : K) ^ k * (w_m : K)) ≠ 1 := by
      intro k _ r hr
      dsimp only [q_U, w_m, Units.val_mk0] at hr
      apply hk_not_pow (k := ℓ) hℓ.one_lt.le (by omega) ((ℓ : ℤ) * r + (k : ℤ))
      rw [zpow_add₀ hq_ne0, zpow_mul, zpow_natCast, zpow_natCast, mul_assoc]
      exact hr
    obtain ⟨hx'm_not_Sq, hvX_q, _⟩ := hGq_velu (u := w_m) hqw_not_pow
    dsimp only [q_U, w_m, Units.val_mk0] at hx'm_not_Sq hvX_q
    obtain ⟨hperX, _⟩ := period_orbit_tateShortXY hq0 hq1 hℓ.two_le
      (pow_ne_zero ℓ h1pt_ne0) (hk_not_pow hℓ.one_lt.le (by omega))
    have hvX_q_eq : veluX S_q (tateShortA (q ^ ℓ)) (tateShortB (q ^ ℓ))
        (tateShortX ((1 + t) ^ ℓ) (q ^ ℓ)) = tateShortX ((1 + t) ^ ℓ) q :=
      hvX_q.trans hperX
    set x'_m := tateShortX ((1 + t) ^ ℓ) (q ^ ℓ)
    have hDq_x'm : D_q.eval x'_m ≠ 0 := veluDenPoly_eval_ne_zero hx'm_not_Sq
    have hNq_eval := veluNumPoly_eval (tateShortA (q ^ ℓ)) (tateShortB (q ^ ℓ)) hx'm_not_Sq
    change N_q.eval x'_m =
      (D_q.eval x'_m) ^ 2 * veluX S_q (tateShortA (q ^ ℓ)) (tateShortB (q ^ ℓ)) x'_m at hNq_eval
    rw [hvX_q_eq] at hNq_eval
    have hH_eval : H_comp.eval x_m = (R_μ.eval x_m) ^ ℓ * N_q.eval x'_m := by
      rw [show H_comp = homogPoly N_q P_μ R_μ ℓ from rfl,
        homogPoly_eval N_q P_μ R_μ hNq_deg_ℓ.le hRμ_xm, hx'_eq]
    have hΨ_sq_eval : (Ψ_comp.eval x_m) ^ 2 = (R_μ.eval x_m) ^ ℓ * (D_q.eval x'_m) ^ 2 := by
      have hprod_eval : (∏ a' ∈ S_q, (P_μ - C a' * R_μ)).eval x_m =
          (R_μ.eval x_m) ^ S_q.card * D_q.eval x'_m := by
        rw [eval_prod, veluDenPoly_eval]
        have hconst : (R_μ.eval x_m) ^ S_q.card = ∏ _a' ∈ S_q, R_μ.eval x_m := by
          rw [Finset.prod_const]
        rw [hconst, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a' _ ↦ ?_
        simp only [eval_sub, eval_mul, eval_C, ← hx'_eq]
        field_simp [hRμ_xm]
      have hΨ_eval : Ψ_comp.eval x_m =
          D_μ.eval x_m * ((R_μ.eval x_m) ^ S_q.card * D_q.eval x'_m) := by
        change (D_μ * ∏ a' ∈ S_q, (P_μ - C a' * R_μ)).eval x_m = _
        rw [eval_mul, hprod_eval]
      rw [hΨ_eval, mul_pow, mul_pow, show (D_μ.eval x_m) ^ 2 = R_μ.eval x_m by
        change _ = (D_μ ^ 2).eval x_m; rw [eval_pow],
        ← mul_assoc, ← pow_mul, hSq_card]
      have hexp : 1 + (ℓ - 1) / 2 * 2 = ℓ := by omega
      congr 1
      calc R_μ.eval x_m * (R_μ.eval x_m) ^ ((ℓ - 1) / 2 * 2)
          = (R_μ.eval x_m) ^ 1 * (R_μ.eval x_m) ^ ((ℓ - 1) / 2 * 2) := by rw [pow_one]
        _ = (R_μ.eval x_m) ^ (1 + (ℓ - 1) / 2 * 2) := (pow_add _ _ _).symm
        _ = (R_μ.eval x_m) ^ ℓ := by rw [hexp]
    have hΨ_xm_ne0 : Ψ_comp.eval x_m ≠ 0 := by
      intro h0
      have hsq0 : (Ψ_comp.eval x_m) ^ 2 = 0 := by rw [h0, zero_pow (by norm_num)]
      rw [hΨ_sq_eval] at hsq0
      exact mul_ne_zero (pow_ne_zero ℓ hRμ_xm) (pow_ne_zero 2 hDq_x'm) hsq0
    have hx_ℓ_comp : H_comp.eval x_m / (Ψ_comp.eval x_m) ^ 2 = tateShortX ((1 + t) ^ ℓ) q := by
      rw [hH_eval, hΨ_sq_eval, hNq_eval]
      have hrℓ : (R_μ.eval x_m) ^ ℓ ≠ 0 := pow_ne_zero ℓ hRμ_xm
      have hdq2 : (D_q.eval x'_m) ^ 2 ≠ 0 := pow_ne_zero 2 hDq_x'm
      field_simp [hrℓ, hdq2]
    have heq_rat : U_ℓ.eval x_m / V_ℓ.eval x_m = H_comp.eval x_m / (Ψ_comp.eval x_m) ^ 2 :=
      hx_ℓ_mul.trans hx_ℓ_comp.symm
    have hpoly_xm : (U_ℓ * Ψ_comp ^ 2 - V_ℓ * H_comp).eval x_m = 0 := by
      simp only [eval_sub, eval_mul, eval_pow]
      have hcross := (div_eq_div_iff hVℓ_m (pow_ne_zero 2 hΨ_xm_ne0)).mp heq_rat
      linear_combination hcross
    exact ⟨by simpa only [x_m, t, norm_pow] using hnorm_x0 ht_ne0 hm_δ.le, hVℓ_m, hpoly_xm⟩
  have hVℓ_ne0 : V_ℓ ≠ 0 := by
    intro h0
    obtain ⟨_, hVm, _⟩ := hat_m M₁ le_rfl
    rw [h0, eval_zero] at hVm
    exact hVm rfl
  have hpoly_eq : U_ℓ * Ψ_comp ^ 2 - V_ℓ * H_comp = 0 := by
    by_contra hF_ne0
    set F := U_ℓ * Ψ_comp ^ 2 - V_ℓ * H_comp
    let N_deg := F.natDegree + 1
    let f_seq : ℕ → K := fun i ↦ tateShortX (1 + q ^ (M₁ + i)) q
    have hf_inj : Set.InjOn f_seq (Finset.range N_deg) := by
      intro i _ j _ hij
      by_contra hne
      have hni := (hat_m (M₁ + i) (Nat.le_add_right M₁ i)).1
      have hnj := (hat_m (M₁ + j) (Nat.le_add_right M₁ j)).1
      change ‖f_seq i‖ = _ at hni
      change ‖f_seq j‖ = _ at hnj
      have hnorm_eq : ((‖q‖ ^ (M₁ + i)) ^ 2)⁻¹ = ((‖q‖ ^ (M₁ + j)) ^ 2)⁻¹ :=
        hni.symm.trans ((congrArg norm hij).trans hnj)
      rw [inv_inj, ← pow_mul, ← pow_mul] at hnorm_eq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstrict : ‖q‖ ^ ((M₁ + j) * 2) < ‖q‖ ^ ((M₁ + i) * 2) :=
          pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)
        exact hstrict.ne hnorm_eq.symm
      · have hstrict : ‖q‖ ^ ((M₁ + i) * 2) < ‖q‖ ^ ((M₁ + j) * 2) :=
          pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)
        exact hstrict.ne hnorm_eq
    have hsub_roots : (Finset.range N_deg).image f_seq ⊆ F.roots.toFinset := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hF_ne0]
      exact (hat_m (M₁ + i) (Nat.le_add_right M₁ i)).2.2
    have hcard_le : N_deg ≤ F.natDegree := by
      calc N_deg = ((Finset.range N_deg).image f_seq).card := by
            rw [Finset.card_image_of_injOn hf_inj, Finset.card_range]
        _ ≤ F.roots.toFinset.card := Finset.card_le_card hsub_roots
        _ ≤ Multiset.card F.roots := Multiset.toFinset_card_le _
        _ ≤ F.natDegree := Polynomial.card_roots' F
    dsimp only [N_deg] at hcard_le
    omega
  -- Every nonzero ℓ-torsion point has x-coordinate in Ψ_comp.roots.toFinset
  have hroot_of_torsion : ∀ {x₀ y₀ : K}
      (hns₀ : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.Nonsingular x₀ y₀),
      ℓ • Affine.Point.some x₀ y₀ hns₀ = 0 →
      x₀ ∈ Ψ_comp.roots.toFinset := by
    intro x₀ y₀ hns₀ htors
    obtain ⟨hV0, hU0_ne⟩ := shortMulPolys_eval_prime_torsion hns₀ hℓ hℓ_odd htors
    change V_ℓ.eval x₀ = 0 at hV0
    change U_ℓ.eval x₀ ≠ 0 at hU0_ne
    have hev0 := congrArg (fun P : K[X] ↦ P.eval x₀) hpoly_eq
    simp only [eval_sub, eval_mul, eval_pow, eval_zero, hV0, zero_mul, sub_zero] at hev0
    have hΨ0 : Ψ_comp.eval x₀ = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev0).resolve_left hU0_ne)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hΨ_ne0]
    exact hΨ0
  refine ⟨hVℓ_ne0, hΦ_tors, hΦ_inj, ?_⟩
  intro P₀ hP₀_tors
  by_contra hnot_mem
  let G_grid := Finset.univ.image Φ
  have hP₀_not_grid : P₀ ∉ G_grid := by
    intro hm
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hm
    exact hnot_mem ⟨v, hv⟩
  have hgrid_card : G_grid.card = ℓ ^ 2 := by
    dsimp only [G_grid]
    rw [Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_fin, ZMod.card]
  have h0_mem_grid : (0 : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.Point) ∈
      G_grid :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, map_zero Φ⟩
  let H_set := insert P₀ G_grid
  have hH_card : H_set.card = ℓ ^ 2 + 1 := by
    rw [Finset.card_insert_of_notMem hP₀_not_grid, hgrid_card]
  have h0_mem_H : (0 : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.Point) ∈
      H_set := Finset.mem_insert_of_mem h0_mem_grid
  let H_nz := H_set.erase 0
  have hHnz_card : H_nz.card = ℓ ^ 2 := by
    rw [Finset.card_erase_of_mem h0_mem_H, hH_card, Nat.add_sub_cancel]
  have hHnz_tors : ∀ P ∈ H_nz, ℓ • P = 0 := by
    intro P hP
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hP) with rfl | hgrid
    · exact hP₀_tors
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hgrid
      exact hΦ_tors v
  have himg_sub : H_nz.image shortPointX ⊆ Ψ_comp.roots.toFinset := by
    intro a ha
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp ha
    have hP_ne0 : P ≠ 0 := Finset.ne_of_mem_erase hP
    cases P with
    | zero => exact (hP_ne0 rfl).elim
    | some x y hns => exact hroot_of_torsion hns (hHnz_tors _ hP)
  have hfiber_le : ∀ a ∈ H_nz.image shortPointX,
      ({P ∈ H_nz | shortPointX P = a}).card ≤ 2 := by
    intro a ha
    obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.mp ha
    have hP₁_ne0 : P₁ ≠ 0 := Finset.ne_of_mem_erase hP₁
    cases P₁ with
    | zero => exact (hP₁_ne0 rfl).elim
    | some x₁ y₁ hns₁ =>
      have hsub_pair : ({P ∈ H_nz | shortPointX P = shortPointX (Affine.Point.some x₁ y₁ hns₁)}) ⊆
          {Affine.Point.some x₁ y₁ hns₁, -Affine.Point.some x₁ y₁ hns₁} := by
        intro P₂ hP₂
        rw [Finset.mem_filter] at hP₂
        have hP₂_ne0 : P₂ ≠ 0 := Finset.ne_of_mem_erase hP₂.1
        cases P₂ with
        | zero => exact (hP₂_ne0 rfl).elim
        | some x₂ y₂ hns₂ =>
          have hx_eq : x₂ = x₁ := hP₂.2
          subst hx_eq
          rcases shortPoint_eq_or_eq_neg_of_same_x hns₁ hns₂ with heq | hneg
          · rw [← heq]; exact Finset.mem_insert_self _ _
          · have hneg' : Affine.Point.some x₂ y₂ hns₂ = -Affine.Point.some x₂ y₁ hns₁ := by
              rw [hneg, neg_neg]
            rw [hneg']
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.card_le_card hsub_pair).trans Finset.card_le_two
  have hcard_bound : H_nz.card ≤ 2 * ((ℓ ^ 2 - 1) / 2) := by
    calc H_nz.card ≤ 2 * (H_nz.image shortPointX).card := by
          simpa only [mul_comm 2] using Finset.card_le_mul_card_image H_nz 2 hfiber_le
      _ ≤ 2 * Ψ_comp.roots.toFinset.card :=
          Nat.mul_le_mul_left 2 (Finset.card_le_card himg_sub)
      _ ≤ 2 * Multiset.card Ψ_comp.roots :=
          Nat.mul_le_mul_left 2 (Multiset.toFinset_card_le _)
      _ ≤ 2 * Ψ_comp.natDegree :=
          Nat.mul_le_mul_left 2 (Polynomial.card_roots' Ψ_comp)
      _ ≤ 2 * ((ℓ ^ 2 - 1) / 2) :=
          Nat.mul_le_mul_left 2 hΨ_deg
  rw [hHnz_card] at hcard_bound
  have h2div : 2 * ((ℓ ^ 2 - 1) / 2) = ℓ ^ 2 - 1 := by
    set k := (ℓ - 1) / 2
    have hℓk : ℓ = 2 * k + 1 := by omega
    have hsq : ℓ ^ 2 - 1 = 2 * (2 * k ^ 2 + 2 * k) := by
      rw [hℓk]
      have : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
      rw [this, Nat.add_sub_cancel]
      ring
    rw [hsq, Nat.mul_div_right _ (by omega : 0 < 2)]
  have hℓ2_pos : 1 ≤ ℓ ^ 2 := by nlinarith
  omega

end TatePrimeIsogeniesAndTorsion

end LocalMuAndPeriodVeluIsogenies

end RoquetteTateAndLocalMuQuotient

/-! ## Section 5: Global Multiplicative `SL₂(𝔽_ℓ)` and `GL₂(𝔽_ℓ)` Open-Image Theorems -/

section GlobalMultiplicativeOpenImage

open scoped MatrixGroups
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith.Local

/-! ### 5.1 Isometric Ring Homomorphism Functoriality of Short Tate Coordinates -/

section IsometricFunctoriality

section TwoFields

variable {K L : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
  [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [CharZero L]

theorem map_tateShortA (i : K →+* L) (hi : Isometry i) {q : K} (hq : ‖q‖ < 1) :
    i (tateShortA q) = tateShortA (i q) := by
  unfold tateShortA tateA4
  simp [map_lambertSeries i hi _ hq, map_ofNat]

theorem map_tateShortB (i : K →+* L) (hi : Isometry i) {q : K} (hq : ‖q‖ < 1) :
    i (tateShortB q) = tateShortB (i q) := by
  unfold tateShortB tateA6 tateA4
  simp [map_lambertSeries i hi _ hq, map_ofNat]

theorem map_tateX_isometry (i : K →+* L) (hi : Isometry i) {q : K} (hq : ‖q‖ < 1) (u : K) :
    i (tateX u q) = tateX (i u) (i q) := by
  unfold tateX bilateralTateSum tateS
  have hs := (((summable_tateXKernel_shift hq u).add
    (summable_tateXKernel_inv_shift hq u⁻¹)).hasSum.map i hi.continuous).tsum_eq
  rw [map_sub, map_add, ← hs, map_mul, map_ofNat, map_lambertSeries i hi _ hq]
  congr 2
  · simp [tateXKernel]
  · congr 1
    ext n
    simp [tateXKernel]

theorem map_tateY_isometry (i : K →+* L) (hi : Isometry i) {q : K} (hq : ‖q‖ < 1) (u : K) :
    i (tateY u q) = tateY (i u) (i q) := by
  unfold tateY bilateralTateSum tateS
  have hs := (((summable_tateYKernel_shift hq u).add
    (summable_tateYKernel_inv_shift hq u⁻¹)).hasSum.map i hi.continuous).tsum_eq
  rw [map_add, map_add, ← hs, map_lambertSeries i hi _ hq]
  congr 2
  · simp [tateYKernel]
  · congr 1
    ext n
    simp [tateYKernel]

theorem map_tateShortX_isometry (i : K →+* L) (hi : Isometry i) {q : K} (hq : ‖q‖ < 1) (u : K) :
    i (tateShortX u q) = tateShortX (i u) (i q) := by
  unfold tateShortX
  simp [map_tateX_isometry i hi hq u, map_ofNat]

theorem map_tateShortY_isometry (i : K →+* L) (hi : Isometry i) {q : K} (hq : ‖q‖ < 1) (u : K) :
    i (tateShortY u q) = tateShortY (i u) (i q) := by
  unfold tateShortY
  simp [map_tateY_isometry i hi hq u, map_tateX_isometry i hi hq u, map_ofNat]

end TwoFields

/-- Coordinatewise action of a field automorphism `i : F ≃+* F` fixing `(A, B)` on
`(shortWeierstrassCurve A B).toAffine.Point`. -/
def shortPointAutMap {F : Type*} [Field F] {A B : F} (i : F ≃+* F)
    (hA : i A = A) (hB : i B = B) :
    (shortWeierstrassCurve A B).toAffine.Point →
      (shortWeierstrassCurve A B).toAffine.Point
  | 0 => 0
  | .some x y hns => .some (i x) (i y) (by
      rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff] at hns ⊢
      dsimp only [shortWeierstrassCurve] at hns ⊢
      refine ⟨?_, ?_⟩
      · have he := congrArg i hns.1
        simpa only [map_add, map_sub, map_mul, map_pow, map_zero, hA, hB] using he
      · rcases hns.2 with hx | hy
        · left
          intro h0
          apply hx
          apply i.injective
          simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, hA] using h0
        · right
          intro h0
          apply hy
          apply i.injective
          simpa only [map_add, map_mul, map_ofNat, map_zero] using h0)

theorem shortPointAutMap_tateShortPoint {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] [DecidableEq K] {q : K}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (i : K ≃+* K) (hi : Isometry i.toRingHom)
    (hq_fix : i q = q) (u : Kˣ) :
    shortPointAutMap i
        ((map_tateShortA i.toRingHom hi hq1).trans (congrArg tateShortA hq_fix))
        ((map_tateShortB i.toRingHom hi hq1).trans (congrArg tateShortB hq_fix))
        (tateShortPoint hq0 hq1 u) =
      tateShortPoint hq0 hq1 (Units.map i.toMonoidHom u) := by
  have hcoe : ((Units.map i.toMonoidHom u : Kˣ) : K) = i (u : K) := rfl
  have hiff : (∃ m : ℤ, q ^ m * (u : K) = 1) ↔
      (∃ m : ℤ, q ^ m * ((Units.map i.toMonoidHom u : Kˣ) : K) = 1) := by
    rw [hcoe]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h1 := congrArg i hm
      simpa only [map_one, map_mul, map_zpow₀, hq_fix] using h1
    · rintro ⟨m, hm⟩
      refine ⟨m, i.injective ?_⟩
      simpa only [map_one, map_mul, map_zpow₀, hq_fix] using hm
  by_cases hpow : ∃ m : ℤ, q ^ m * (u : K) = 1
  · rw [tateShortPoint_of_pow hq0 hq1 hpow, tateShortPoint_of_pow hq0 hq1 (hiff.mp hpow)]
    rfl
  · have hnp1 : ∀ m : ℤ, q ^ m * (u : K) ≠ 1 := fun m hm ↦ hpow ⟨m, hm⟩
    have hnp2 : ∀ m : ℤ, q ^ m * ((Units.map i.toMonoidHom u : Kˣ) : K) ≠ 1 :=
      fun m hm ↦ hpow (hiff.mpr ⟨m, hm⟩)
    rw [tateShortPoint_of_not_pow hq0 hq1 hnp1, tateShortPoint_of_not_pow hq0 hq1 hnp2]
    dsimp only [shortPointAutMap]
    rw [Affine.Point.some.injEq, hcoe]
    have hq_rh : i.toRingHom q = q := hq_fix
    refine ⟨?_, ?_⟩
    · exact (map_tateShortX_isometry i.toRingHom hi hq1 (u : K)).trans (by rw [hq_rh]; rfl)
    · exact (map_tateShortY_isometry i.toRingHom hi hq1 (u : K)).trans (by rw [hq_rh]; rfl)

end IsometricFunctoriality

/-! ### 5.2 Pure Homothety Between `E_short(q)` and Short Weierstrass Curves & Vélu Scaling -/

section HomothetyAndVeluBounds

theorem shortHomothety_smul {F : Type*} [Field F] {A B A_s B_s : F} (u : Fˣ)
    (hA : A_s = (u : F) ^ 4 * A) (hB : B_s = (u : F) ^ 6 * B) :
    (⟨u⁻¹, 0, 0, 0⟩ : VariableChange F) • shortWeierstrassCurve A B =
      shortWeierstrassCurve A_s B_s := by
  ext <;>
    simp [shortWeierstrassCurve, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆, hA, hB]

/-- Pure homothety group isomorphism `(x_s, y_s) ↦ (u⁻² x_s, u⁻³ y_s)` from
`shortWeierstrassCurve (u⁴ A) (u⁶ B)` to `shortWeierstrassCurve A B`. -/
def shortHomothetyEquiv {F : Type*} [Field F] [DecidableEq F] (u : Fˣ) {A B A_s B_s : F}
    (hA : A_s = (u : F) ^ 4 * A) (hB : B_s = (u : F) ^ 6 * B) :
    (shortWeierstrassCurve A_s B_s).toAffine.Point ≃+
      (shortWeierstrassCurve A B).toAffine.Point :=
  (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine
    (shortHomothety_smul u hA hB).symm)).trans
    (variableChangePointEquiv (⟨u⁻¹, 0, 0, 0⟩ : VariableChange F) (shortWeierstrassCurve A B))

theorem shortHomothetyEquiv_shortPointX {F : Type*} [Field F] [DecidableEq F] (u : Fˣ)
    {A B A_s B_s : F} (hA : A_s = (u : F) ^ 4 * A) (hB : B_s = (u : F) ^ 6 * B)
    (P : (shortWeierstrassCurve A_s B_s).toAffine.Point) :
    shortPointX (shortHomothetyEquiv u hA hB P) = ((u⁻¹ : Fˣ) : F) ^ 2 * shortPointX P := by
  cases P with
  | zero => simp [shortHomothetyEquiv, affineCurveEqPointEquiv, variableChangePointEquiv,
      variableChangePointFun, shortPointX]
  | some x y hns =>
    simp [shortHomothetyEquiv, affineCurveEqPointEquiv, variableChangePointEquiv,
      variableChangePointFun, variableChangeX, shortPointX]

theorem shortHomothetyEquiv_aut {F : Type*} [Field F] [DecidableEq F] (u : Fˣ)
    {A B A_s B_s : F} (hA : A_s = (u : F) ^ 4 * A) (hB : B_s = (u : F) ^ 6 * B)
    (i : F ≃+* F) (hAi : i A = A) (hBi : i B = B) (hAsi : i A_s = A_s) (hBsi : i B_s = B_s)
    (hu_fix : i (u : F) = (u : F))
    (P : (shortWeierstrassCurve A_s B_s).toAffine.Point) :
    shortPointAutMap i hAi hBi (shortHomothetyEquiv u hA hB P) =
      shortHomothetyEquiv u hA hB (shortPointAutMap i hAsi hBsi P) := by
  cases P with
  | zero => rfl
  | some x y hns =>
    dsimp only [shortHomothetyEquiv, AddEquiv.trans_apply, affineCurveEqPointEquiv,
      variableChangePointEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, variableChangePointFun,
      shortPointAutMap]
    rw [Affine.Point.some.injEq]
    simp [variableChangeX, variableChangeY, Units.val_inv_eq_inv_val, map_inv₀, hu_fix]

theorem tateShortA_B_eq_homothety {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] {A B : K}
    [hEll : (shortWeierstrassCurve A B).IsElliptic]
    (hJ : 1 < ‖(shortWeierstrassCurve A B).j‖) (u : Kˣ)
    (hu : (u : K) ^ 2 = tateScalingSq (shortWeierstrassCurve A B) hJ) :
    tateShortA (tatePeriodOf hJ) = (u : K) ^ 4 * A ∧
      tateShortB (tatePeriodOf hJ) = (u : K) ^ 6 * B := by
  set q := tatePeriodOf hJ
  have hsmul : tateVariableChange (shortWeierstrassCurve A B) u • tateWeierstrassCurve q =
      shortWeierstrassCurve A B :=
    tateVariableChange_smul_eq (shortWeierstrassCurve A B) hJ u hu
  have hu0 : (u : K) ≠ 0 := u.ne_zero
  have ha4 := congrArg (fun W ↦ (u : K) ^ 4 * W.a₄) hsmul.symm
  have ha6 := congrArg (fun W ↦ (u : K) ^ 6 * W.a₆) hsmul.symm
  simp only [WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆,
    tateVariableChange, WeierstrassCurve.b₂, tateWeierstrassCurve, shortWeierstrassCurve,
    Units.val_inv_eq_inv_val] at ha4 ha6
  refine ⟨?_, ?_⟩
  · unfold tateShortA
    rw [ha4]; field_simp [hu0]; ring
  · unfold tateShortB
    rw [ha6]; field_simp [hu0]; ring

/-- Homothety scaling of `veluDelta`: scaling `S` by `λ`, `A` by `λ²`, and `B` by `λ³` scales
`veluDelta` by `λ⁶` whenever `λ ≠ 0`. -/
theorem veluDelta_homothety {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (A B : F) {lam : F} (hlam : lam ≠ 0) :
    veluDelta (S.image (fun a ↦ lam * a)) (lam ^ 2 * A) (lam ^ 3 * B) =
      lam ^ 6 * veluDelta S A B := by
  have hinj : Function.Injective (fun a : F ↦ lam * a) := mul_right_injective₀ hlam
  have hsumV : veluSumV (S.image (fun a ↦ lam * a)) (lam ^ 2 * A) =
      lam ^ 2 * veluSumV S A := by
    unfold veluSumV
    rw [Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    unfold veluVx; ring
  have hsumW : veluSumW (S.image (fun a ↦ lam * a)) (lam ^ 2 * A) (lam ^ 3 * B) =
      lam ^ 3 * veluSumW S A B := by
    unfold veluSumW
    rw [Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    unfold veluUx veluVx; ring
  unfold veluDelta veluA veluB
  rw [hsumV, hsumW]
  ring

theorem ultrametric_norm_veluDelta_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    (S : Finset K) {A B : K} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hS : ∀ a ∈ S, ‖a‖ ≤ 1) :
    ‖veluDelta S A B‖ ≤ 1 := by
  have hnat : ∀ n : ℕ, ‖(n : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K
  have hadd1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x + y‖ ≤ 1 := fun hx hy ↦
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  have hsub1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := fun hx hy ↦ by
    rw [sub_eq_add_neg]; exact hadd1 hx (by rwa [norm_neg])
  have hmul1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x * y‖ ≤ 1 := fun {x y} hx hy ↦ by
    rw [norm_mul]
    calc ‖x‖ * ‖y‖ ≤ 1 * 1 := mul_le_mul hx hy (norm_nonneg y) zero_le_one
      _ = 1 := one_mul 1
  have hpow1 : ∀ {x : K} (n : ℕ), ‖x‖ ≤ 1 → ‖x ^ n‖ ≤ 1 := fun n hx ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have hVx : ∀ a ∈ S, ‖veluVx A a‖ ≤ 1 := fun a ha ↦ by
    unfold veluVx
    exact hadd1 (hmul1 (by exact_mod_cast hnat 6) (hpow1 2 (hS a ha)))
      (hmul1 (by exact_mod_cast hnat 2) hA)
  have hWx : ∀ a ∈ S, ‖veluUx A B a + a * veluVx A a‖ ≤ 1 := fun a ha ↦ by
    have ha1 := hS a ha
    have hU : ‖veluUx A B a‖ ≤ 1 := by
      unfold veluUx
      exact hmul1 (by exact_mod_cast hnat 4)
        (hadd1 (hadd1 (hpow1 3 ha1) (hmul1 hA ha1)) hB)
    exact hadd1 hU (hmul1 ha1 (hVx a ha))
  have hsumV : ‖veluSumV S A‖ ≤ 1 :=
    ultrametric_norm_sum_le S (fun a ↦ veluVx A a) zero_le_one hVx
  have hsumW : ‖veluSumW S A B‖ ≤ 1 :=
    ultrametric_norm_sum_le S (fun a ↦ veluUx A B a + a * veluVx A a) zero_le_one hWx
  have hvA : ‖veluA S A‖ ≤ 1 := by
    unfold veluA
    exact hsub1 hA (hmul1 (by exact_mod_cast hnat 5) hsumV)
  have hvB : ‖veluB S A B‖ ≤ 1 := by
    unfold veluB
    exact hsub1 hB (hmul1 (by exact_mod_cast hnat 7) hsumW)
  unfold veluDelta
  have hn16 : ‖(-16 : K)‖ ≤ 1 := by
    rw [norm_neg]; exact_mod_cast hnat 16
  exact hmul1 hn16
    (hadd1 (hmul1 (by exact_mod_cast hnat 4) (hpow1 3 hvA))
      (hmul1 (by exact_mod_cast hnat 27) (hpow1 2 hvB)))

theorem ultrametric_norm_pow_six_mul_veluDelta_le_one {K : Type*} [NormedField K]
    [IsUltrametricDist K] [DecidableEq K] (S : Finset K) {A B c : K} (hc : c ≠ 0)
    (hc1 : ‖c‖ ≤ 1) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hS : ∀ a ∈ S, ‖c * a‖ ≤ 1) :
    ‖c ^ 6 * veluDelta S A B‖ ≤ 1 := by
  rw [← veluDelta_homothety S A B hc]
  refine ultrametric_norm_veluDelta_le_one _ ?_ ?_ ?_
  · rw [norm_mul, norm_pow]
    calc ‖c‖ ^ 2 * ‖A‖ ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (norm_nonneg c) hc1) hA (norm_nonneg A) zero_le_one
      _ = 1 := one_mul 1
  · rw [norm_mul, norm_pow]
    calc ‖c‖ ^ 3 * ‖B‖ ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (norm_nonneg c) hc1) hB (norm_nonneg B) zero_le_one
      _ = 1 := one_mul 1
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hS a ha

theorem archimedean_norm_veluDelta_le (S : Finset ℂ) {A B : ℂ} {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hcard : S.card ≤ ℓ)
    (hS : ∀ a ∈ S, ‖a‖ ≤ 80000 * (max (1 : ℝ) (max ‖A‖ ‖B‖)) ^ 2 * (ℓ : ℝ) ^ 4) :
    let M := max (1 : ℝ) (max ‖A‖ ‖B‖)
    let R₀ := 80000 * M ^ 2
    ‖veluDelta S A B‖ ≤ 16000000 * R₀ ^ 6 * (ℓ : ℝ) ^ 27 := by
  dsimp only
  set M := max (1 : ℝ) (max ‖A‖ ‖B‖)
  set R₀ := 80000 * M ^ 2
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMA : ‖A‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMB : ‖B‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hR₀_ge_M : M ≤ R₀ := by dsimp only [R₀]; nlinarith
  have hR₀_ge1 : 1 ≤ R₀ := hM1.trans hR₀_ge_M
  have hR₀_le_sq : R₀ ≤ R₀ ^ 2 := by nlinarith
  have hR₀2_le_cube : R₀ ^ 2 ≤ R₀ ^ 3 := by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ R₀) 2]
  have hR₀_le_cube : R₀ ≤ R₀ ^ 3 := hR₀_le_sq.trans hR₀2_le_cube
  have hℓ_r1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hcard_le : (S.card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hcard
  have hVx : ∀ a ∈ S, ‖veluVx A a‖ ≤ 8 * R₀ ^ 2 * (ℓ : ℝ) ^ 8 := by
    intro a ha
    have ha_le : ‖a‖ ≤ R₀ * (ℓ : ℝ) ^ 4 := hS a ha
    have h1 : ‖6 * a ^ 2 + 2 * A‖ ≤ 6 * ‖a‖ ^ 2 + 2 * ‖A‖ := by
      calc ‖6 * a ^ 2 + 2 * A‖ ≤ ‖6 * a ^ 2‖ + ‖2 * A‖ := norm_add_le _ _
        _ = 6 * ‖a‖ ^ 2 + 2 * ‖A‖ := by
          simp only [norm_mul, norm_pow, Complex.norm_ofNat]
    have h2 : ‖a‖ ^ 2 ≤ R₀ ^ 2 * (ℓ : ℝ) ^ 8 := by
      calc ‖a‖ ^ 2 ≤ (R₀ * (ℓ : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg a) ha_le 2
        _ = R₀ ^ 2 * (ℓ : ℝ) ^ 8 := by ring
    have hM_le : M ≤ R₀ ^ 2 * (ℓ : ℝ) ^ 8 := by
      have hℓ8 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 8 := one_le_pow₀ hℓ_r1
      calc M ≤ R₀ ^ 2 * 1 := by linarith [hR₀_ge_M, hR₀_le_sq]
        _ ≤ R₀ ^ 2 * (ℓ : ℝ) ^ 8 := mul_le_mul_of_nonneg_left hℓ8 (by positivity)
    unfold veluVx
    linarith
  have hWx : ∀ a ∈ S, ‖veluUx A B a + a * veluVx A a‖ ≤ 20 * R₀ ^ 3 * (ℓ : ℝ) ^ 12 := by
    intro a ha
    have ha_le : ‖a‖ ≤ R₀ * (ℓ : ℝ) ^ 4 := hS a ha
    have hrew : veluUx A B a + a * veluVx A a = 10 * a ^ 3 + 6 * A * a + 4 * B := by
      unfold veluUx veluVx; ring
    rw [hrew]
    have h1 : ‖10 * a ^ 3 + 6 * A * a + 4 * B‖ ≤ 10 * ‖a‖ ^ 3 + 6 * ‖A‖ * ‖a‖ + 4 * ‖B‖ := by
      calc ‖10 * a ^ 3 + 6 * A * a + 4 * B‖
          ≤ ‖10 * a ^ 3 + 6 * A * a‖ + ‖4 * B‖ := norm_add_le _ _
        _ ≤ ‖10 * a ^ 3‖ + ‖6 * A * a‖ + ‖4 * B‖ := by
          linarith [norm_add_le (10 * a ^ 3) (6 * A * a)]
        _ = 10 * ‖a‖ ^ 3 + 6 * ‖A‖ * ‖a‖ + 4 * ‖B‖ := by
          simp only [norm_mul, norm_pow, Complex.norm_ofNat, mul_assoc]
    have ha3 : ‖a‖ ^ 3 ≤ R₀ ^ 3 * (ℓ : ℝ) ^ 12 := by
      calc ‖a‖ ^ 3 ≤ (R₀ * (ℓ : ℝ) ^ 4) ^ 3 := pow_le_pow_left₀ (norm_nonneg a) ha_le 3
        _ = R₀ ^ 3 * (ℓ : ℝ) ^ 12 := by ring
    have hAa : ‖A‖ * ‖a‖ ≤ R₀ ^ 3 * (ℓ : ℝ) ^ 12 := by
      have hℓ4_12 : (ℓ : ℝ) ^ 4 ≤ (ℓ : ℝ) ^ 12 :=
        pow_le_pow_right₀ hℓ_r1 (by omega)
      calc ‖A‖ * ‖a‖ ≤ R₀ * (R₀ * (ℓ : ℝ) ^ 4) :=
            mul_le_mul (hMA.trans hR₀_ge_M) ha_le (norm_nonneg a) (by positivity)
        _ = R₀ ^ 2 * (ℓ : ℝ) ^ 4 := by ring
        _ ≤ R₀ ^ 3 * (ℓ : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hR₀2_le_cube (by positivity)
        _ ≤ R₀ ^ 3 * (ℓ : ℝ) ^ 12 := mul_le_mul_of_nonneg_left hℓ4_12 (by positivity)
    have hB_le : ‖B‖ ≤ R₀ ^ 3 * (ℓ : ℝ) ^ 12 := by
      have hℓ12 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 12 := one_le_pow₀ hℓ_r1
      calc ‖B‖ ≤ R₀ ^ 3 * 1 := by linarith [hMB, hR₀_ge_M, hR₀_le_cube]
        _ ≤ R₀ ^ 3 * (ℓ : ℝ) ^ 12 := mul_le_mul_of_nonneg_left hℓ12 (by positivity)
    linarith
  have hsumV : ‖veluSumV S A‖ ≤ 8 * R₀ ^ 2 * (ℓ : ℝ) ^ 9 := by
    unfold veluSumV
    calc ‖∑ a ∈ S, veluVx A a‖ ≤ ∑ a ∈ S, ‖veluVx A a‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ S, (8 * R₀ ^ 2 * (ℓ : ℝ) ^ 8) := Finset.sum_le_sum hVx
      _ = (S.card : ℝ) * (8 * R₀ ^ 2 * (ℓ : ℝ) ^ 8) := by simp
      _ ≤ (ℓ : ℝ) * (8 * R₀ ^ 2 * (ℓ : ℝ) ^ 8) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 8 * R₀ ^ 2 * (ℓ : ℝ) ^ 9 := by ring
  have hsumW : ‖veluSumW S A B‖ ≤ 20 * R₀ ^ 3 * (ℓ : ℝ) ^ 13 := by
    unfold veluSumW
    calc ‖∑ a ∈ S, (veluUx A B a + a * veluVx A a)‖
        ≤ ∑ a ∈ S, ‖veluUx A B a + a * veluVx A a‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ S, (20 * R₀ ^ 3 * (ℓ : ℝ) ^ 12) := Finset.sum_le_sum hWx
      _ = (S.card : ℝ) * (20 * R₀ ^ 3 * (ℓ : ℝ) ^ 12) := by simp
      _ ≤ (ℓ : ℝ) * (20 * R₀ ^ 3 * (ℓ : ℝ) ^ 12) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 20 * R₀ ^ 3 * (ℓ : ℝ) ^ 13 := by ring
  have hvA : ‖veluA S A‖ ≤ 41 * R₀ ^ 2 * (ℓ : ℝ) ^ 9 := by
    unfold veluA
    have h1 : ‖A - 5 * veluSumV S A‖ ≤ ‖A‖ + 5 * ‖veluSumV S A‖ := by
      calc ‖A - 5 * veluSumV S A‖ ≤ ‖A‖ + ‖5 * veluSumV S A‖ := norm_sub_le _ _
        _ = ‖A‖ + 5 * ‖veluSumV S A‖ := by rw [norm_mul, Complex.norm_ofNat]
    have hM_le : ‖A‖ ≤ R₀ ^ 2 * (ℓ : ℝ) ^ 9 := by
      have hℓ9 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 9 := one_le_pow₀ hℓ_r1
      calc ‖A‖ ≤ R₀ ^ 2 * 1 := by linarith [hMA, hR₀_ge_M, hR₀_le_sq]
        _ ≤ R₀ ^ 2 * (ℓ : ℝ) ^ 9 := mul_le_mul_of_nonneg_left hℓ9 (by positivity)
    linarith
  have hvB : ‖veluB S A B‖ ≤ 141 * R₀ ^ 3 * (ℓ : ℝ) ^ 13 := by
    unfold veluB
    have h1 : ‖B - 7 * veluSumW S A B‖ ≤ ‖B‖ + 7 * ‖veluSumW S A B‖ := by
      calc ‖B - 7 * veluSumW S A B‖ ≤ ‖B‖ + ‖7 * veluSumW S A B‖ := norm_sub_le _ _
        _ = ‖B‖ + 7 * ‖veluSumW S A B‖ := by rw [norm_mul, Complex.norm_ofNat]
    have hM_le : ‖B‖ ≤ R₀ ^ 3 * (ℓ : ℝ) ^ 13 := by
      have hℓ13 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 13 := one_le_pow₀ hℓ_r1
      calc ‖B‖ ≤ R₀ ^ 3 * 1 := by linarith [hMB, hR₀_ge_M, hR₀_le_cube]
        _ ≤ R₀ ^ 3 * (ℓ : ℝ) ^ 13 := mul_le_mul_of_nonneg_left hℓ13 (by positivity)
    linarith
  unfold veluDelta
  have h1 : ‖-16 * (4 * veluA S A ^ 3 + 27 * veluB S A B ^ 2)‖ ≤
      64 * ‖veluA S A‖ ^ 3 + 432 * ‖veluB S A B‖ ^ 2 := by
    rw [norm_mul, norm_neg, Complex.norm_ofNat]
    have h2 : ‖4 * veluA S A ^ 3 + 27 * veluB S A B ^ 2‖ ≤
        4 * ‖veluA S A‖ ^ 3 + 27 * ‖veluB S A B‖ ^ 2 := by
      calc ‖4 * veluA S A ^ 3 + 27 * veluB S A B ^ 2‖
          ≤ ‖4 * veluA S A ^ 3‖ + ‖27 * veluB S A B ^ 2‖ := norm_add_le _ _
        _ = 4 * ‖veluA S A‖ ^ 3 + 27 * ‖veluB S A B‖ ^ 2 := by
          simp only [norm_mul, norm_pow, Complex.norm_ofNat]
    linarith
  have hvA3 : ‖veluA S A‖ ^ 3 ≤ 68921 * R₀ ^ 6 * (ℓ : ℝ) ^ 27 := by
    calc ‖veluA S A‖ ^ 3 ≤ (41 * R₀ ^ 2 * (ℓ : ℝ) ^ 9) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) hvA 3
      _ = 68921 * R₀ ^ 6 * (ℓ : ℝ) ^ 27 := by ring
  have hvB2 : ‖veluB S A B‖ ^ 2 ≤ 19881 * R₀ ^ 6 * (ℓ : ℝ) ^ 27 := by
    have hℓ26_27 : (ℓ : ℝ) ^ 26 ≤ (ℓ : ℝ) ^ 27 := pow_le_pow_right₀ hℓ_r1 (by omega)
    calc ‖veluB S A B‖ ^ 2 ≤ (141 * R₀ ^ 3 * (ℓ : ℝ) ^ 13) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hvB 2
      _ = 19881 * R₀ ^ 6 * (ℓ : ℝ) ^ 26 := by ring
      _ ≤ 19881 * R₀ ^ 6 * (ℓ : ℝ) ^ 27 :=
          mul_le_mul_of_nonneg_left hℓ26_27 (by positivity)
  have hR6_pos : 0 ≤ R₀ ^ 6 * (ℓ : ℝ) ^ 27 := by positivity
  linarith

/-- Fundamental product-formula inequality for nonzero integers at a prime `p`:
`1 ≤ |(N : ℝ)| * ‖(N : ℂ_[p])‖`. -/
theorem one_le_abs_mul_padicComplex_norm_of_ne_zero (p : ℕ) [hp : Fact p.Prime]
    {N : ℤ} (hN : N ≠ 0) :
    1 ≤ |(N : ℝ)| * ‖(N : ℂ_[p])‖ := by
  have hnat : ∀ m : ℕ, 1 ≤ m → (1 : ℝ) ≤ (m : ℝ) * ‖(m : ℂ_[p])‖ := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm1
      by_cases hdvd : p ∣ m
      · obtain ⟨m', rfl⟩ := hdvd
        have hp_gt1 : 1 < p := hp.out.one_lt
        have hm'1 : 1 ≤ m' := by
          rcases Nat.eq_zero_or_pos m' with rfl | hpos
          · rw [mul_zero] at hm1; omega
          · exact hpos
        have hm'_lt : m' < p * m' := by nlinarith
        have hih := ih m' hm'_lt hm'1
        rw [Nat.cast_mul, Nat.cast_mul, norm_mul, padicComplex_norm_self p]
        have hp_ne0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        calc (1 : ℝ) ≤ (m' : ℝ) * ‖(m' : ℂ_[p])‖ := hih
          _ = ((p : ℝ) * (m' : ℝ)) * ((p : ℝ)⁻¹ * ‖(m' : ℂ_[p])‖) := by
            field_simp [hp_ne0]
      · have hcop : Nat.Coprime p m := hp.out.coprime_iff_not_dvd.mpr hdvd
        have hnorm1 : ‖(m : ℂ_[p])‖ = 1 :=
          ultrametric_norm_natCast_eq_one_of_coprime (padicComplex_norm_lt_one p) hcop
        rw [hnorm1, mul_one]
        exact_mod_cast hm1
  set m := N.natAbs
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hN)
  have habs : |(N : ℝ)| = (m : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hnorm_eq : ‖(N : ℂ_[p])‖ = ‖(m : ℂ_[p])‖ := by
    rcases Int.natAbs_eq N with hpos | hneg
    · rw [hpos, Int.cast_natCast]
    · rw [hneg, Int.cast_neg, norm_neg, Int.cast_natCast]
  rw [habs, hnorm_eq]
  exact hnat m hm1

end HomothetyAndVeluBounds

/-! ### 5.3 Elementary Kummer Automorphism Lemma and Quadratic Unramified Valuation Check -/

section LocalKummerTransvection

theorem monic_dvd_prod_X_sub_C {L ι : Type*} [Field L] [DecidableEq ι]
    (S : Finset ι) (r : ι → L) {P : L[X]} (hP : P.Monic)
    (hdvd : P ∣ ∏ k ∈ S, (X - C (r k))) :
    ∃ T ⊆ S, P = ∏ k ∈ T, (X - C (r k)) := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    have hdeg : P.natDegree = 0 := by
      have hle := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
      rw [natDegree_one] at hle
      omega
    refine ⟨∅, Finset.Subset.refl _, ?_⟩
    rw [Finset.prod_empty, Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    have hlc : P.coeff 0 = 1 := by
      have h1 := hP.leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg] at h1
    rw [hlc, C_1]
  | @insert k₀ S' hk₀ ih =>
    rw [Finset.prod_insert hk₀] at hdvd
    by_cases hroot : P.eval (r k₀) = 0
    · obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      have hlin_mon : (X - C (r k₀)).Monic := Polynomial.monic_X_sub_C (r k₀)
      have hQ_mon : Q.Monic := by
        have hlc : P.leadingCoeff = 1 := hP.leadingCoeff
        rw [hPQ, Polynomial.leadingCoeff_mul, hlin_mon.leadingCoeff, one_mul] at hlc
        exact hlc
      have hQ_dvd : Q ∣ ∏ k ∈ S', (X - C (r k)) :=
        (mul_dvd_mul_iff_left hlin_mon.ne_zero).mp (hPQ ▸ hdvd)
      obtain ⟨T', hT'_sub, rfl⟩ := ih hQ_mon hQ_dvd
      refine ⟨insert k₀ T', Finset.insert_subset_insert k₀ hT'_sub, ?_⟩
      rw [hPQ, Finset.prod_insert (fun hm ↦ hk₀ (hT'_sub hm))]
    · set c₀ := P.eval (r k₀)
      have hsub_root : (P - C c₀).eval (r k₀) = 0 := by simp [c₀]
      obtain ⟨B, hB⟩ := Polynomial.dvd_iff_isRoot.mpr hsub_root
      set P_rest := ∏ k ∈ S', (X - C (r k))
      have hbez : P_rest = (C c₀⁻¹ * P_rest) * P +
          (-C c₀⁻¹ * B) * ((X - C (r k₀)) * P_rest) := by
        have hP_eq : P = (X - C (r k₀)) * B + C c₀ := by
          linear_combination hB
        have hcc : C c₀⁻¹ * C c₀ = (1 : L[X]) := by
          rw [← C_mul, inv_mul_cancel₀ hroot, C_1]
        calc P_rest = (C c₀⁻¹ * C c₀) * P_rest := by rw [hcc, one_mul]
          _ = (C c₀⁻¹ * P_rest) * ((X - C (r k₀)) * B + C c₀) +
                (-C c₀⁻¹ * B) * ((X - C (r k₀)) * P_rest) := by ring
          _ = (C c₀⁻¹ * P_rest) * P +
                (-C c₀⁻¹ * B) * ((X - C (r k₀)) * P_rest) := by rw [← hP_eq]
      have hP_dvd_S' : P ∣ P_rest := by
        rw [hbez]
        exact dvd_add (dvd_mul_left P _) (hdvd.mul_left _)
      obtain ⟨T', hT'_sub, hPT'⟩ := ih hP hP_dvd_S'
      exact ⟨T', hT'_sub.trans (Finset.subset_insert k₀ S'), hPT'⟩

/-- **Elementary Prime Kummer Conjugacy Theorem**:
Over any field `E` containing a primitive `ℓ`-th root of unity `ζ` (`ℓ` prime) and any
algebraically closed normal extension `L / E`, if `y ∈ L` satisfies `y ^ ℓ = algebraMap E L a`
and `¬ ∃ α : E, α ^ ℓ = a`, then `∃ g : Gal(L / E), g y = algebraMap E L ζ * y`. -/
theorem exists_kummer_algEquiv_of_no_root {E L : Type*} [Field E] [Field L]
    [Algebra E L] [Normal E L] [IsAlgClosed L] {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    {ζ a : E} (hζ_pow : ζ ^ ℓ = 1) (hζ_ne1 : ζ ≠ 1)
    {y : L} (hy_pow : y ^ ℓ = algebraMap E L a)
    (hno_root : ¬ ∃ α : E, α ^ ℓ = a) :
    ∃ g : Gal(L / E), g y = algebraMap E L ζ * y := by
  classical
  have ha_ne0 : a ≠ 0 := by
    rintro rfl
    exact hno_root ⟨0, zero_pow hℓ.ne_zero⟩
  have hy_ne0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ.ne_zero] at hy_pow
    exact ha_ne0 ((map_eq_zero_iff (algebraMap E L) (algebraMap E L).injective).mp hy_pow.symm)
  set ζ_L : L := algebraMap E L ζ
  have hζL_pow : ζ_L ^ ℓ = 1 := by simp [ζ_L, ← map_pow, hζ_pow]
  have hζL_ne1 : ζ_L ≠ 1 := fun h1 ↦
    hζ_ne1 ((algebraMap E L).injective (by simpa [ζ_L] using h1))
  have hζ_ne0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow hℓ.ne_zero] at hζ_pow; exact zero_ne_one hζ_pow
  -- Factorization X^ℓ - C (algebraMap E L a) = ∏ k ∈ range ℓ, (X - C (ζ_L^k * y))
  have hXpow_split : ∀ z : L, z ^ ℓ = algebraMap E L a →
      (X ^ ℓ - C (algebraMap E L a) : L[X]) =
        ∏ k ∈ Finset.range ℓ, (X - C (ζ_L ^ k * z)) := by
    intro z hz_pow
    have hz_ne0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hℓ.ne_zero] at hz_pow
      exact ha_ne0 ((map_eq_zero_iff (algebraMap E L) (algebraMap E L).injective).mp hz_pow.symm)
    set Q_prod : L[X] := ∏ k ∈ Finset.range ℓ, (X - C (ζ_L ^ k * z))
    have hQ_mon : Q_prod.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _
    have hQ_deg : Q_prod.natDegree = ℓ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ ↦ Polynomial.monic_X_sub_C _)]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one]
    set D : L[X] := (X ^ ℓ - C (algebraMap E L a)) - Q_prod
    by_contra hne
    have hD_ne0 : D ≠ 0 := sub_ne_zero.mpr hne
    have hD_deg_lt : D.natDegree < ℓ := by
      have hX_mon : (X ^ ℓ - C (algebraMap E L a) : L[X]).Monic :=
        Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero
      have hX_deg : (X ^ ℓ - C (algebraMap E L a) : L[X]).natDegree = ℓ :=
        Polynomial.natDegree_X_pow_sub_C
      by_contra hge
      have hle : D.natDegree ≤ ℓ := by
        calc D.natDegree ≤ max (X ^ ℓ - C (algebraMap E L a)).natDegree Q_prod.natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ = ℓ := by rw [hX_deg, hQ_deg, max_self]
      have hd_eq : D.natDegree = ℓ := by omega
      have hlc0 : D.leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, hd_eq]
        dsimp only [D]
        rw [Polynomial.coeff_sub]
        have hc1 : (X ^ ℓ - C (algebraMap E L a) : L[X]).coeff ℓ = 1 := by
          have h1 := hX_mon.leadingCoeff
          rwa [Polynomial.leadingCoeff, hX_deg] at h1
        have hc2 : Q_prod.coeff ℓ = 1 := by
          have h1 := hQ_mon.leadingCoeff
          rwa [Polynomial.leadingCoeff, hQ_deg] at h1
        rw [hc1, hc2, sub_self]
      exact hD_ne0 (Polynomial.leadingCoeff_eq_zero.mp hlc0)
    let r_seq : ℕ → L := fun k ↦ ζ_L ^ k * z
    have hr_inj : Set.InjOn r_seq (Finset.range ℓ) := by
      intro i hi j hj hij
      exact zeta_pow_injOn_range hℓ hζL_pow hζL_ne1
        (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (mul_right_cancel₀ hz_ne0 hij)
    have hsub_roots : (Finset.range ℓ).image r_seq ⊆ D.roots.toFinset := by
      intro w hw
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hD_ne0, Polynomial.IsRoot.def]
      dsimp only [D, Q_prod, r_seq]
      rw [eval_sub, eval_sub, eval_pow, eval_X, eval_C, mul_pow, ← pow_mul, mul_comm k ℓ,
        pow_mul, hζL_pow, one_pow, one_mul, hz_pow, sub_self, eval_prod,
        Finset.prod_eq_zero hk (by simp), sub_zero]
    have hcard_contrad : ℓ ≤ D.natDegree := by
      calc ℓ = ((Finset.range ℓ).image r_seq).card := by
            rw [Finset.card_image_of_injOn hr_inj, Finset.card_range]
        _ ≤ D.roots.toFinset.card := Finset.card_le_card hsub_roots
        _ ≤ Multiset.card D.roots := Multiset.toFinset_card_le _
        _ ≤ D.natDegree := Polynomial.card_roots' D
    omega
  -- Any z ∈ L with z^ℓ = algebraMap E L a has minpoly E z = X^ℓ - C a
  have hminpoly_eq : ∀ z : L, z ^ ℓ = algebraMap E L a →
      minpoly E z = X ^ ℓ - C a := by
    intro z hz_pow
    have hz_ne0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hℓ.ne_zero] at hz_pow
      exact ha_ne0 ((map_eq_zero_iff (algebraMap E L) (algebraMap E L).injective).mp hz_pow.symm)
    have hz_int : IsIntegral E z :=
      ⟨X ^ ℓ - C a, Polynomial.monic_X_pow_sub_C a hℓ.ne_zero, by
        simp [Polynomial.eval₂_eq_eval_map, hz_pow]⟩
    set f := minpoly E z
    have hf_mon : f.Monic := minpoly.monic hz_int
    have hf_pos : 0 < f.natDegree := minpoly.natDegree_pos hz_int
    have hf_dvd : f ∣ (X ^ ℓ - C a : E[X]) :=
      minpoly.dvd E z (by simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hz_pow])
    have hfL_dvd : f.map (algebraMap E L) ∣
        ∏ k ∈ Finset.range ℓ, (X - C (ζ_L ^ k * z)) := by
      rw [← hXpow_split z hz_pow]
      have hm := Polynomial.map_dvd (algebraMap E L) hf_dvd
      simpa using hm
    obtain ⟨T, hT_sub, hfL_eq⟩ :=
      monic_dvd_prod_X_sub_C (Finset.range ℓ) (fun k ↦ ζ_L ^ k * z)
        (hf_mon.map (algebraMap E L)) hfL_dvd
    set d := f.natDegree
    have hd_eq_card : d = T.card := by
      have hd1 : (f.map (algebraMap E L)).natDegree = d :=
        hf_mon.natDegree_map (algebraMap E L)
      rw [hfL_eq, Polynomial.natDegree_prod_of_monic _ _ (fun k _ ↦ Polynomial.monic_X_sub_C _)] at hd1
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at hd1
      exact hd1.symm
    have hd_le_ℓ : d ≤ ℓ := by
      rw [hd_eq_card]
      exact (Finset.card_le_card hT_sub).trans (by simp)
    have hd_eq_ℓ : d = ℓ := by
      by_contra hd_ne
      have hd_lt : d < ℓ := lt_of_le_of_ne hd_le_ℓ hd_ne
      have hev0 := congrArg (fun P : L[X] ↦ P.eval 0) hfL_eq
      have hlhs0 : (f.map (algebraMap E L)).eval 0 = algebraMap E L (f.coeff 0) := by
        simp [Polynomial.eval_map]
      have hrhs0 : (∏ k ∈ T, (X - C (ζ_L ^ k * z) : L[X])).eval 0 =
          algebraMap E L ((-1 : E) ^ T.card * ∏ k ∈ T, ζ ^ k) * z ^ T.card := by
        rw [eval_prod]
        have hterm : ∀ k : ℕ, ((X - C (ζ_L ^ k * z) : L[X]).eval 0) =
            (algebraMap E L (-1) * ζ_L ^ k) * z := fun k ↦ by simp
        simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const]
        simp only [ζ_L, map_mul, map_pow, map_neg, map_one, map_prod]
      rw [hlhs0, hrhs0, ← hd_eq_card] at hev0
      set c_E : E := (-1 : E) ^ d * ∏ k ∈ T, ζ ^ k
      have hcE_ne0 : c_E ≠ 0 :=
        mul_ne_zero (pow_ne_zero d (by norm_num))
          (Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero k hζ_ne0)
      have hzd : z ^ d = algebraMap E L (f.coeff 0 * c_E⁻¹) := by
        rw [map_mul, map_inv₀, hev0]
        have hcL_ne0 : algebraMap E L c_E ≠ 0 :=
          (map_ne_zero_iff (algebraMap E L) (algebraMap E L).injective).mpr hcE_ne0
        field_simp [hcL_ne0]
      have hcop : Nat.Coprime d ℓ :=
        (hℓ.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hf_pos hd_lt)).symm
      have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d ℓ + (ℓ : ℤ) * Nat.gcdB d ℓ := by
        have hg := Nat.gcd_eq_gcd_ab d ℓ
        rwa [hcop.gcd_eq_one, Nat.cast_one] at hg
      let α : E := (f.coeff 0 * c_E⁻¹) ^ Nat.gcdA d ℓ * a ^ Nat.gcdB d ℓ
      have hz_eq_α : z = algebraMap E L α := by
        calc z = z ^ (1 : ℤ) := (zpow_one z).symm
          _ = z ^ ((d : ℤ) * Nat.gcdA d ℓ + (ℓ : ℤ) * Nat.gcdB d ℓ) := by rw [← hbez]
          _ = (z ^ (d : ℤ)) ^ Nat.gcdA d ℓ * (z ^ (ℓ : ℤ)) ^ Nat.gcdB d ℓ := by
              rw [zpow_add₀ hz_ne0, zpow_mul, zpow_mul]
          _ = (z ^ d) ^ Nat.gcdA d ℓ * (z ^ ℓ) ^ Nat.gcdB d ℓ := by
              rw [zpow_natCast, zpow_natCast]
          _ = algebraMap E L α := by
              rw [hzd, hz_pow]
              simp only [α, map_mul, map_zpow₀]
      apply hno_root
      refine ⟨α, (algebraMap E L).injective ?_⟩
      rw [map_pow, ← hz_eq_α, hz_pow]
    obtain ⟨Q_E, hQE⟩ := hf_dvd
    have hX_mon : (X ^ ℓ - C a : E[X]).Monic := Polynomial.monic_X_pow_sub_C a hℓ.ne_zero
    have hX_deg : (X ^ ℓ - C a : E[X]).natDegree = ℓ := Polynomial.natDegree_X_pow_sub_C
    have hQE_mon : Q_E.Monic := by
      have hlc : (X ^ ℓ - C a : E[X]).leadingCoeff = 1 := hX_mon.leadingCoeff
      rw [hQE, Polynomial.leadingCoeff_mul, hf_mon.leadingCoeff, one_mul] at hlc
      exact hlc
    have hQE_deg0 : Q_E.natDegree = 0 := by
      have hd_sum := hf_mon.natDegree_mul hQE_mon
      rw [← hQE, hX_deg, show f.natDegree = ℓ from hd_eq_ℓ] at hd_sum
      omega
    have hQE_eq1 : Q_E = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hQE_deg0]
      have hlc : Q_E.coeff 0 = 1 := by
        have h1 := hQE_mon.leadingCoeff
        rwa [Polynomial.leadingCoeff, hQE_deg0] at h1
      rw [hlc, C_1]
    rw [hQE_eq1, mul_one] at hQE
    exact hQE.symm
  have hy'_pow : (ζ_L * y) ^ ℓ = algebraMap E L a := by
    rw [mul_pow, hζL_pow, one_mul, hy_pow]
  have hconj : IsConjRoot E (ζ_L * y) y := by
    rw [isConjRoot_def, hminpoly_eq (ζ_L * y) hy'_pow, hminpoly_eq y hy_pow]
  exact hconj.exists_algEquiv

/-- Over the quadratic-over-unramified local extension `E_loc = (unram p)⟮u_qpbar⟯ ⊂ Qpbar p`
(`u_qpbar² ∈ ℚ_[p]`), no nonzero `q_W ∈ ℚ_[p]` has an `ℓ`-th root in `E_loc` whenever `ℓ` is an odd
prime (`2 < ℓ`) not dividing `q_W.valuation`. -/
theorem no_prime_root_of_period_in_quadratic_unram {p : ℕ} [hp : Fact p.Prime]
    {s_W q_W : ℚ_[p]} (hq_W_ne0 : q_W ≠ 0) {u_qpbar : Qpbar p}
    (hu_sq : u_qpbar ^ 2 = algebraMap ℚ_[p] (Qpbar p) s_W)
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓ_odd : 2 < ℓ)
    (hnot_dvd : ¬ (ℓ : ℤ) ∣ q_W.valuation) :
    let E_loc : IntermediateField (unram p) (Qpbar p) :=
      IntermediateField.adjoin (unram p) ({u_qpbar} : Set (Qpbar p))
    ¬ ∃ α : E_loc, α ^ ℓ =
      algebraMap (unram p) E_loc (algebraMap ℚ_[p] (unram p) q_W) := by
  dsimp only
  set F₀ := unram p
  let E_loc : IntermediateField F₀ (Qpbar p) :=
    IntermediateField.adjoin F₀ ({u_qpbar} : Set (Qpbar p))
  rintro ⟨α, hα⟩
  let P₂ : F₀[X] := X ^ 2 - C (algebraMap ℚ_[p] F₀ s_W)
  have hP₂_mon : P₂.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hP₂_deg : P₂.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
  have hu_root : Polynomial.aeval u_qpbar P₂ = 0 := by
    simp only [P₂, map_sub, map_pow, aeval_X, aeval_C]
    rw [hu_sq, ← IsScalarTower.algebraMap_apply ℚ_[p] F₀ (Qpbar p), sub_self]
  have hu_int : IsIntegral F₀ u_qpbar := ⟨P₂, hP₂_mon, hu_root⟩
  have : FiniteDimensional F₀ E_loc := IntermediateField.adjoin.finiteDimensional hu_int
  set d_loc := Module.finrank F₀ E_loc
  have hd_pos : 0 < d_loc := Module.finrank_pos
  have hd_le2 : d_loc ≤ 2 := by
    have hfin : d_loc = (minpoly F₀ u_qpbar).natDegree :=
      IntermediateField.adjoin.finrank hu_int
    rw [hfin, ← hP₂_deg]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd F₀ u_qpbar hu_root) hP₂_mon.ne_zero
  set q_F₀ : F₀ := algebraMap ℚ_[p] F₀ q_W
  have hqF₀_ne0 : q_F₀ ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℚ_[p] F₀) (algebraMap ℚ_[p] F₀).injective).mpr hq_W_ne0
  have hnorm_eq : (Algebra.norm F₀ α) ^ ℓ = q_F₀ ^ d_loc := by
    rw [← map_pow, hα, Algebra.norm_algebraMap]
  set β : F₀ := Algebra.norm F₀ α
  have hβ_ne0 : β ≠ 0 := by
    intro h0
    rw [h0, zero_pow hℓ.ne_zero] at hnorm_eq
    exact pow_ne_zero d_loc hqF₀_ne0 hnorm_eq.symm
  obtain ⟨m, hm⟩ := unramNorm_unram p β hβ_ne0
  have hnorm_lhs : ‖β ^ ℓ‖ = (p : ℝ) ^ (m * (ℓ : ℤ)) := by
    rw [norm_pow, hm, ← zpow_natCast ((p : ℝ) ^ m) ℓ, ← zpow_mul]
  have hnorm_rhs : ‖q_F₀ ^ d_loc‖ = (p : ℝ) ^ ((-q_W.valuation) * (d_loc : ℤ)) := by
    rw [norm_pow, norm_algebraMap', Padic.norm_eq_zpow_neg_valuation hq_W_ne0,
      ← zpow_natCast ((p : ℝ) ^ (-q_W.valuation)) d_loc, ← zpow_mul]
  rw [hnorm_eq] at hnorm_lhs
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hexp_eq : m * (ℓ : ℤ) = (-q_W.valuation) * (d_loc : ℤ) :=
    (zpow_right_inj₀ (by positivity) hp_gt1.ne').mp (hnorm_lhs.symm.trans hnorm_rhs)
  have hd_cases : d_loc = 1 ∨ d_loc = 2 := by omega
  rcases hd_cases with hd1 | hd2
  · apply hnot_dvd
    refine ⟨-m, ?_⟩
    rw [hd1] at hexp_eq
    push_cast at hexp_eq
    linarith
  · have hdvd2 : (ℓ : ℤ) ∣ 2 * q_W.valuation := by
      refine ⟨-m, ?_⟩
      rw [hd2] at hexp_eq
      push_cast at hexp_eq
      linarith
    have hcop2 : IsCoprime (ℓ : ℤ) (2 : ℤ) :=
      Nat.Coprime.isCoprime
        (hℓ.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by norm_num) hℓ_odd))
    exact hnot_dvd (hcop2.dvd_of_dvd_mul_left hdvd2)

end LocalKummerTransvection

/-! ### 5.4 Canonical `ℓ`-Torsion Galois Representation and Main `SL₂(𝔽_ℓ)` / `GL₂(𝔽_ℓ)` Open-Image Theorems -/

section GlobalTorsionAndOpenImage

/-- `ℓ`-torsion subgroup `{P ∈ W(F) | ℓ • P = 0}` of an affine Weierstrass curve over a field `F`. -/
def torsionAddSubgroup {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) (ℓ : ℕ) : AddSubgroup W.Point where
  carrier := {P | ℓ • P = 0}
  zero_mem' := smul_zero ℓ
  add_mem' {P Q} hP hQ := by
    change ℓ • P = 0 at hP
    change ℓ • Q = 0 at hQ
    change ℓ • (P + Q) = 0
    rw [smul_add, hP, hQ, add_zero]
  neg_mem' {P} hP := by
    change ℓ • P = 0 at hP
    change ℓ • (-P) = 0
    rw [smul_neg, hP, neg_zero]

/-- `2 × 2` matrix attached to any additive endomorphism of `Fin 2 → ZMod ℓ` in the standard basis
`e₀ = Pi.single 0 1`, `e₁ = Pi.single 1 1`. -/
def addEndToMatrix {ℓ : ℕ} (f : (Fin 2 → ZMod ℓ) →+ (Fin 2 → ZMod ℓ)) :
    Matrix (Fin 2) (Fin 2) (ZMod ℓ) :=
  fun i j ↦ f (Pi.single j 1) i

theorem addEnd_smul_zmod {ℓ : ℕ} [NeZero ℓ]
    (f : (Fin 2 → ZMod ℓ) →+ (Fin 2 → ZMod ℓ)) (c : ZMod ℓ) (v : Fin 2 → ZMod ℓ) :
    f (c • v) = c • f v := by
  have hsmul : ∀ (w : Fin 2 → ZMod ℓ), c • w = c.val • w := fun w ↦ by
    ext i
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [hsmul v, map_nsmul, ← hsmul (f v)]

theorem addEndToMatrix_mulVec {ℓ : ℕ} [NeZero ℓ]
    (f : (Fin 2 → ZMod ℓ) →+ (Fin 2 → ZMod ℓ)) (v : Fin 2 → ZMod ℓ) :
    (addEndToMatrix f).mulVec v = f v := by
  have hv : v = (v 0) • Pi.single 0 (1 : ZMod ℓ) + (v 1) • Pi.single 1 (1 : ZMod ℓ) := by
    ext i; fin_cases i <;> simp
  conv_rhs => rw [hv]
  rw [map_add, addEnd_smul_zmod, addEnd_smul_zmod]
  ext i
  fin_cases i <;>
    simp [addEndToMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

theorem addEndToMatrix_comp {ℓ : ℕ} [NeZero ℓ]
    (f g : (Fin 2 → ZMod ℓ) →+ (Fin 2 → ZMod ℓ)) :
    addEndToMatrix (f.comp g) = addEndToMatrix f * addEndToMatrix g := by
  ext i j
  have hm := congrFun (addEndToMatrix_mulVec f (g (Pi.single j 1))) i
  dsimp only [addEndToMatrix, AddMonoidHom.comp_apply] at hm ⊢
  rw [← hm]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rfl

theorem addEndToMatrix_id {ℓ : ℕ} [NeZero ℓ] :
    addEndToMatrix (AddMonoidHom.id (Fin 2 → ZMod ℓ)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [addEndToMatrix]

/-- `GL(2, ZMod ℓ)` element attached to any additive automorphism of `Fin 2 → ZMod ℓ`. -/
def addEquivToGL {ℓ : ℕ} [NeZero ℓ] (e : (Fin 2 → ZMod ℓ) ≃+ (Fin 2 → ZMod ℓ)) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) where
  val := addEndToMatrix e.toAddMonoidHom
  inv := addEndToMatrix e.symm.toAddMonoidHom
  val_inv := by
    rw [← addEndToMatrix_comp]
    have hc : e.toAddMonoidHom.comp e.symm.toAddMonoidHom = AddMonoidHom.id _ :=
      AddMonoidHom.ext fun v ↦ e.apply_symm_apply v
    rw [hc, addEndToMatrix_id]
  inv_val := by
    rw [← addEndToMatrix_comp]
    have hc : e.symm.toAddMonoidHom.comp e.toAddMonoidHom = AddMonoidHom.id _ :=
      AddMonoidHom.ext fun v ↦ e.symm_apply_apply v
    rw [hc, addEndToMatrix_id]

/-- Covariant action of `σ ∈ GQ` on the `ℓ`-torsion subgroup `W(qbar)[ℓ]`. -/
def galTorsionAut (W : WeierstrassCurve ℚ) (ℓ : ℕ) (σ : GQ) :
    torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ ≃+
      torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ where
  toFun P := ⟨Affine.Point.map σ.toAlgHom P.1, by
    change ℓ • Affine.Point.map σ.toAlgHom P.1 = 0
    rw [← map_nsmul, P.2, map_zero]⟩
  invFun P := ⟨Affine.Point.map σ.symm.toAlgHom P.1, by
    change ℓ • Affine.Point.map σ.symm.toAlgHom P.1 = 0
    rw [← map_nsmul, P.2, map_zero]⟩
  left_inv := by
    rintro ⟨P, _⟩
    apply Subtype.ext
    cases P with
    | zero =>
      change Affine.Point.map σ.symm.toAlgHom (Affine.Point.map σ.toAlgHom 0) = 0
      simp
    | some x y hns => simp [Affine.Point.map_some]
  right_inv := by
    rintro ⟨P, _⟩
    apply Subtype.ext
    cases P with
    | zero =>
      change Affine.Point.map σ.toAlgHom (Affine.Point.map σ.symm.toAlgHom 0) = 0
      simp
    | some x y hns => simp [Affine.Point.map_some]
  map_add' P Q := by
    apply Subtype.ext
    exact map_add (Affine.Point.map σ.toAlgHom) P.1 Q.1

/-- Canonical `GL(2, ZMod ℓ)` Galois representation attached to any basis isomorphism
`Ψ : (Fin 2 → ZMod ℓ) ≃+ W(qbar)[ℓ]`. -/
def galoisTorsionRep {W : WeierstrassCurve ℚ} {ℓ : ℕ} [NeZero ℓ]
    (Ψ : (Fin 2 → ZMod ℓ) ≃+ torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ) :
    GQ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) where
  toFun σ := addEquivToGL (Ψ.trans ((galTorsionAut W ℓ σ).trans Ψ.symm))
  map_one' := by
    ext i j
    have h1 : (Ψ.trans ((galTorsionAut W ℓ 1).trans Ψ.symm)).toAddMonoidHom =
        AddMonoidHom.id _ := by
      apply AddMonoidHom.ext
      intro v
      have hid : galTorsionAut W ℓ 1 (Ψ v) = Ψ v := by
        rcases hΨv : Ψ v with ⟨P_pt, hP_t⟩
        apply Subtype.ext
        cases P_pt with
        | zero =>
          change Affine.Point.map (1 : GQ).toAlgHom 0 = 0
          exact Affine.Point.map_zero _
        | some x y hns =>
          change Affine.Point.map (1 : GQ).toAlgHom (Affine.Point.some x y hns) =
            Affine.Point.some x y hns
          rw [Affine.Point.map_some]
          rfl
      change Ψ.symm (galTorsionAut W ℓ 1 (Ψ v)) = v
      rw [hid, Ψ.symm_apply_apply]
    change addEndToMatrix (Ψ.trans ((galTorsionAut W ℓ 1).trans Ψ.symm)).toAddMonoidHom i j =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) i j
    rw [h1]
    exact congrFun (congrFun addEndToMatrix_id i) j
  map_mul' σ τ := by
    ext i j
    change addEndToMatrix (Ψ.trans ((galTorsionAut W ℓ (σ * τ)).trans Ψ.symm)).toAddMonoidHom i j =
      (addEndToMatrix (Ψ.trans ((galTorsionAut W ℓ σ).trans Ψ.symm)).toAddMonoidHom *
        addEndToMatrix (Ψ.trans ((galTorsionAut W ℓ τ).trans Ψ.symm)).toAddMonoidHom) i j
    rw [← addEndToMatrix_comp]
    congr 2
    apply AddMonoidHom.ext
    intro v
    have hmul_pt : galTorsionAut W ℓ (σ * τ) (Ψ v) =
        galTorsionAut W ℓ σ (galTorsionAut W ℓ τ (Ψ v)) := by
      rcases hΨv : Ψ v with ⟨P_pt, hP_t⟩
      apply Subtype.ext
      cases P_pt with
      | zero =>
        change Affine.Point.map (σ * τ).toAlgHom 0 =
          Affine.Point.map σ.toAlgHom (Affine.Point.map τ.toAlgHom 0)
        simp
      | some x y hns =>
        change Affine.Point.map (σ * τ).toAlgHom (Affine.Point.some x y hns) =
          Affine.Point.map σ.toAlgHom
            (Affine.Point.map τ.toAlgHom (Affine.Point.some x y hns))
        rw [Affine.Point.map_some, Affine.Point.map_some, Affine.Point.map_some]
        rfl
    change Ψ.symm (galTorsionAut W ℓ (σ * τ) (Ψ v)) =
      Ψ.symm (galTorsionAut W ℓ σ (Ψ (Ψ.symm (galTorsionAut W ℓ τ (Ψ v)))))
    rw [Ψ.apply_symm_apply, hmul_pt]

theorem galoisTorsionRep_mulVec_iff {W : WeierstrassCurve ℚ} {ℓ : ℕ} [NeZero ℓ]
    (Ψ : (Fin 2 → ZMod ℓ) ≃+ torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ)
    (σ : GQ) (v v' : Fin 2 → ZMod ℓ) :
    (galoisTorsionRep Ψ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).mulVec v = v' ↔
      Affine.Point.map σ.toAlgHom (Ψ v).1 = (Ψ v').1 := by
  change (addEndToMatrix (Ψ.trans ((galTorsionAut W ℓ σ).trans Ψ.symm)).toAddMonoidHom).mulVec v = v' ↔ _
  rw [addEndToMatrix_mulVec]
  change Ψ.symm (galTorsionAut W ℓ σ (Ψ v)) = v' ↔ _
  rw [AddEquiv.symm_apply_eq, Subtype.ext_iff]
  rfl

theorem weierstrass_j_congr {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve F}
    [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂) : W₁.j = W₂.j := by
  subst h; rfl

theorem mem_range_qbar_algHom_of_isAlgebraic {p : ℕ} [Fact p.Prime]
    (j : qbar →ₐ[ℚ] ℂ_[p]) {w : ℂ_[p]} (hw : IsAlgebraic ℚ w) :
    ∃ z : qbar, j z = w := by
  obtain ⟨P, hP_ne0, hP_aeval⟩ := hw
  let P_qb : qbar[X] := P.map (algebraMap ℚ qbar)
  have hPqb_ne0 : P_qb ≠ 0 := Polynomial.map_ne_zero hP_ne0
  have hsplit := (IsAlgClosed.splits P_qb).eq_prod_roots
  have hmap_eq : P.map (algebraMap ℚ ℂ_[p]) = P_qb.map j.toRingHom := by
    rw [Polynomial.map_map]
    congr 1
    ext r
    exact (j.commutes r).symm
  have hev0 : (P_qb.map j.toRingHom).eval w = 0 := by
    rw [← hmap_eq, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
    exact hP_aeval
  rw [hsplit, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C] at hev0
  have hlc_ne0 : j P_qb.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff j.toRingHom j.toRingHom.injective).mpr
      (Polynomial.leadingCoeff_ne_zero.mpr hPqb_ne0)
  have hprod0 : ((Multiset.map (fun x : qbar ↦ X - C x) P_qb.roots).prod.map j.toRingHom).eval w = 0 :=
    (mul_eq_zero.mp hev0).resolve_left hlc_ne0
  rw [Polynomial.map_multiset_prod, Multiset.map_map, Polynomial.eval_multiset_prod,
    Multiset.map_map] at hprod0
  have h0_mem := Multiset.prod_eq_zero_iff.mp hprod0
  obtain ⟨z, _, hzero⟩ := Multiset.mem_map.mp h0_mem
  simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    eval_sub, eval_X, eval_C] at hzero
  exact ⟨z, (sub_eq_zero.mp hzero).symm⟩

@[simp] private theorem affineCurveEqPointEquiv_some {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) (x y : F) (hns : W₁.Nonsingular x y) :
    affineCurveEqPointEquiv h (Affine.Point.some x y hns) =
      Affine.Point.some x y (h ▸ hns) := rfl

@[simp] private theorem affineCurveEqPointEquiv_symm_some {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) (x y : F) (hns : W₂.Nonsingular x y) :
    (affineCurveEqPointEquiv h).symm (Affine.Point.some x y hns) =
      Affine.Point.some x y (h.symm ▸ hns) := rfl

private theorem shortInt_nonsingular_map {L : Type*} [Field L] (f : qbar →+* L)
    {A_Z B_Z : ℤ} {x y : qbar}
    (hns : (shortWeierstrassCurve (A_Z : qbar) (B_Z : qbar)).toAffine.Nonsingular x y) :
    (shortWeierstrassCurve (A_Z : L) (B_Z : L)).toAffine.Nonsingular (f x) (f y) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff] at hns ⊢
  dsimp only [shortWeierstrassCurve] at hns ⊢
  refine ⟨?_, ?_⟩
  · have he := congrArg f hns.1
    simpa only [map_sub, map_add, map_mul, map_pow, map_intCast, map_zero] using he
  · rcases hns.2 with hdx | hdy
    · left; intro h0; apply hdx; apply f.injective
      simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_intCast, map_zero] using h0
    · right; intro h0; apply hdy; apply f.injective
      simpa only [map_add, map_mul, map_ofNat, map_zero] using h0

private noncomputable def mapShortPointAlgHom {L : Type*} [Field L] [DecidableEq L] [Algebra ℚ L]
    (A_Z B_Z : ℤ) (j : qbar →ₐ[ℚ] L) :
    (shortWeierstrassCurve (A_Z : qbar) (B_Z : qbar)).toAffine.Point →+
      (shortWeierstrassCurve (A_Z : L) (B_Z : L)).toAffine.Point :=
  (affineCurveEqPointEquiv (by
    ext <;> simp [Affine.baseChange, shortWeierstrassCurve] :
      Affine.baseChange (shortWeierstrassCurve (A_Z : ℚ) (B_Z : ℚ)).toAffine L =
        (shortWeierstrassCurve (A_Z : L) (B_Z : L)).toAffine)).toAddMonoidHom.comp
    ((Affine.Point.map (W' := (shortWeierstrassCurve (A_Z : ℚ) (B_Z : ℚ)).toAffine) j).comp
      (affineCurveEqPointEquiv (by
        ext <;> simp [Affine.baseChange, shortWeierstrassCurve] :
          Affine.baseChange (shortWeierstrassCurve (A_Z : ℚ) (B_Z : ℚ)).toAffine qbar =
            (shortWeierstrassCurve (A_Z : qbar) (B_Z : qbar)).toAffine)).symm.toAddMonoidHom)

private theorem mapShortPointAlgHom_some {L : Type*} [Field L] [DecidableEq L] [Algebra ℚ L]
    (A_Z B_Z : ℤ) (j : qbar →ₐ[ℚ] L) (x y : qbar)
    (hns : (shortWeierstrassCurve (A_Z : qbar) (B_Z : qbar)).toAffine.Nonsingular x y) :
    mapShortPointAlgHom A_Z B_Z j (Affine.Point.some x y hns) =
      Affine.Point.some (j x) (j y) (shortInt_nonsingular_map j.toRingHom hns) := by
  dsimp only [mapShortPointAlgHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [affineCurveEqPointEquiv_symm_some, Affine.Point.map_some, affineCurveEqPointEquiv_some]

private theorem mapShortPointAlgHom_injective {L : Type*} [Field L] [DecidableEq L] [Algebra ℚ L]
    (A_Z B_Z : ℤ) (j : qbar →ₐ[ℚ] L) :
    Function.Injective (mapShortPointAlgHom A_Z B_Z j) := by
  intro P Q hPQ
  dsimp only [mapShortPointAlgHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hPQ
  exact (affineCurveEqPointEquiv _).symm.injective
    (Affine.Point.map_injective j ((affineCurveEqPointEquiv _).injective hPQ))

private theorem shortPointX_mapShortPointAlgHom {L : Type*} [Field L] [DecidableEq L] [Algebra ℚ L]
    (A_Z B_Z : ℤ) (j : qbar →ₐ[ℚ] L)
    (P : (shortWeierstrassCurve (A_Z : qbar) (B_Z : qbar)).toAffine.Point) :
    shortPointX (mapShortPointAlgHom A_Z B_Z j P) = j (shortPointX P) := by
  cases P with
  | zero =>
    change shortPointX (mapShortPointAlgHom A_Z B_Z j 0) = j 0
    rw [map_zero, map_zero]
    rfl
  | some x y hns =>
    rw [mapShortPointAlgHom_some]
    rfl

private noncomputable def shortIntegralPointEquiv (W : WeierstrassCurve ℚ) :
    (shortWeierstrassCurve (shortIntegralA W : qbar) (shortIntegralB W : qbar)).toAffine.Point ≃+
      (Affine.baseChange W.toAffine qbar).Point :=
  (affineCurveEqPointEquiv (by
    ext <;> simp [Affine.baseChange, shortWeierstrassCurve] :
      Affine.baseChange
        (shortWeierstrassCurve (shortIntegralA W : ℚ) (shortIntegralB W : ℚ)).toAffine qbar =
        (shortWeierstrassCurve
          (shortIntegralA W : qbar) (shortIntegralB W : qbar)).toAffine)).symm.trans
    ((affineCurveEqPointEquiv (F := qbar)
      (congrArg (fun C : WeierstrassCurve ℚ ↦ Affine.baseChange C.toAffine qbar)
        (shortIntegralChange_smul_eq W).symm)).trans
      (baseChangeVariableChangePointEquiv (shortIntegralChange W) W))

private theorem map_shortIntegralPointEquiv (W : WeierstrassCurve ℚ) (σ : GQ)
    (Q : (shortWeierstrassCurve
      (shortIntegralA W : qbar) (shortIntegralB W : qbar)).toAffine.Point) :
    Affine.Point.map σ.toAlgHom (shortIntegralPointEquiv W Q) =
      shortIntegralPointEquiv W
        (mapShortPointAlgHom (shortIntegralA W) (shortIntegralB W) σ.toAlgHom Q) := by
  cases Q with
  | zero =>
    change Affine.Point.map σ.toAlgHom (shortIntegralPointEquiv W 0) =
      shortIntegralPointEquiv W
        (mapShortPointAlgHom (shortIntegralA W) (shortIntegralB W) σ.toAlgHom 0)
    rw [map_zero, map_zero, map_zero, map_zero]
  | some x y hns =>
    rw [mapShortPointAlgHom_some]
    dsimp only [shortIntegralPointEquiv, AddEquiv.trans_apply]
    rw [map_baseChangeVariableChangePointEquiv]
    congr 1

private theorem adelic_velu_integer_contradiction
    {p ℓ n_p L_exp : ℕ} [hp : Fact p.Prime] (hℓ : Nat.Prime ℓ)
    (hℓ_ne_p : ℓ ≠ p) (hℓ_ge_exp : L_exp ≤ ℓ)
    {A_Z B_Z : ℤ} {lam_norm : ℝ} (hlam_pos : 0 < lam_norm)
    (hL_exp : ∀ m ≥ L_exp,
      (16000000 * (80000 * (max (1 : ℝ) (max ‖(A_Z : ℂ)‖ ‖(B_Z : ℂ)‖)) ^ 2) ^ 6 *
        lam_norm ^ 6) * (m : ℝ) ^ 33 < (p : ℝ) ^ (n_p * m))
    {S_μ_qb : Finset qbar} (hSμ_card : S_μ_qb.card ≤ ℓ)
    (hSμ_tors_pts : ∀ a ∈ S_μ_qb, ∃ (x y : qbar)
      (hns : (shortWeierstrassCurve (A_Z : qbar) (B_Z : qbar)).toAffine.Nonsingular x y),
      a = x ∧ ℓ • Affine.Point.some x y hns = 0)
    {Δ_rat : ℚ} (hΔ_rat : algebraMap ℚ qbar Δ_rat = veluDelta S_μ_qb (A_Z : qbar) (B_Z : qbar))
    (hΔ_pnorm : ‖(Δ_rat : ℂ_[p])‖ = lam_norm ^ 6 * ((p : ℝ) ^ (n_p * ℓ))⁻¹) :
    False := by
  have hℓ_pnorm1 : ‖(ℓ : ℂ_[p])‖ = 1 :=
    padicComplex_norm_prime_eq_one_of_ne hℓ hℓ_ne_p.symm
  set N_rat : ℚ := (ℓ : ℚ) ^ 6 * Δ_rat
  have hN_adelic : ∀ (q_pr : ℕ) [hq_fact : Fact q_pr.Prime],
      ‖(N_rat : ℂ_[q_pr])‖ ≤ 1 := by
    intro q_pr hq_fact
    let : DecidableEq ℂ_[q_pr] := Classical.decEq _
    obtain ⟨ι_q⟩ := (inferInstance : Nonempty (qbar →+* Qpbar q_pr))
    let j_q : qbar →+* ℂ_[q_pr] := (algebraMap (Qpbar q_pr) ℂ_[q_pr]).comp ι_q
    have hN_eq : (N_rat : ℂ_[q_pr]) =
        (ℓ : ℂ_[q_pr]) ^ 6 * veluDelta (S_μ_qb.image j_q) (A_Z : ℂ_[q_pr]) (B_Z : ℂ_[q_pr]) := by
      dsimp only [N_rat]
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
      have hm : (Δ_rat : ℂ_[q_pr]) = j_q (veluDelta S_μ_qb (A_Z : qbar) (B_Z : qbar)) := by
        calc (Δ_rat : ℂ_[q_pr]) = j_q (Δ_rat : qbar) := (map_ratCast j_q Δ_rat).symm
          _ = j_q (algebraMap ℚ qbar Δ_rat) := by congr 1
          _ = j_q (veluDelta S_μ_qb (A_Z : qbar) (B_Z : qbar)) := congrArg j_q hΔ_rat
      rw [hm, ← map_veluDelta, map_intCast, map_intCast]
    rw [hN_eq]
    have hAq1 : ‖(A_Z : ℂ_[q_pr])‖ ≤ 1 := norm_intCast_le_one A_Z
    have hBq1 : ‖(B_Z : ℂ_[q_pr])‖ ≤ 1 := norm_intCast_le_one B_Z
    refine ultrametric_norm_pow_six_mul_veluDelta_le_one _
      (Nat.cast_ne_zero.mpr hℓ.ne_zero)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[q_pr] ℓ) hAq1 hBq1 ?_
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨x, y, hns, hax, htors⟩ := hSμ_tors_pts a ha
    rw [hax]
    have hns_q := shortInt_nonsingular_map j_q hns
    have htors_q : ℓ • Affine.Point.some (j_q x) (j_q y) hns_q = 0 := by
      have hpt : mapShortPointAlgHom A_Z B_Z j_q.toRatAlgHom (Affine.Point.some x y hns) =
          Affine.Point.some (j_q x) (j_q y) hns_q :=
        mapShortPointAlgHom_some A_Z B_Z j_q.toRatAlgHom x y hns
      rw [← hpt, ← map_nsmul, htors, map_zero]
    by_cases hq_eq_ℓ : q_pr = ℓ
    · subst hq_eq_ℓ
      obtain ⟨hx2, _⟩ := ultrametric_torsion_norm_bound_of_norm_natCast_inv
        hAq1 hBq1 hns_q hℓ.one_lt.le (padicComplex_norm_self q_pr) htors_q
      have hsq_le : ‖(q_pr : ℂ_[q_pr]) * j_q x‖ ^ 2 ≤ 1 := by
        rw [norm_mul, mul_pow, padicComplex_norm_self q_pr]
        have hq_pos : (0 : ℝ) < (q_pr : ℝ) := by exact_mod_cast hℓ.pos
        have hq_ge1 : (1 : ℝ) ≤ (q_pr : ℝ) := by exact_mod_cast hℓ.one_lt.le
        calc ((q_pr : ℝ))⁻¹ ^ 2 * ‖j_q x‖ ^ 2
            ≤ ((q_pr : ℝ))⁻¹ ^ 2 * (q_pr : ℝ) :=
              mul_le_mul_of_nonneg_left hx2 (by positivity)
          _ = ((q_pr : ℝ))⁻¹ := by field_simp [hq_pos.ne']
          _ ≤ 1 := inv_le_one_of_one_le₀ hq_ge1
      nlinarith [norm_nonneg ((q_pr : ℂ_[q_pr]) * j_q x)]
    · have hℓ_q1 : ‖(ℓ : ℂ_[q_pr])‖ = 1 :=
        padicComplex_norm_prime_eq_one_of_ne hℓ hq_eq_ℓ
      obtain ⟨hx1, _⟩ := ultrametric_torsion_norm_le_one_of_norm_natCast_eq_one
        hAq1 hBq1 hns_q hℓ_q1 htors_q
      rw [norm_mul, hℓ_q1, one_mul]
      exact hx1
  have hN_den1 : N_rat.den = 1 :=
    rat_den_eq_one_of_forall_padicComplex_norm_le_one hN_adelic
  set N_Z : ℤ := N_rat.num
  have hN_rat_eq : (N_Z : ℚ) = N_rat := by
    have hnd := Rat.num_div_den N_rat
    rwa [hN_den1, Nat.cast_one, div_one] at hnd
  have hN_pnorm : ‖(N_Z : ℂ_[p])‖ = lam_norm ^ 6 * ((p : ℝ) ^ (n_p * ℓ))⁻¹ := by
    have hcast : (N_Z : ℂ_[p]) = (N_rat : ℂ_[p]) := by exact_mod_cast hN_rat_eq
    rw [hcast]
    dsimp only [N_rat]
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow,
      hℓ_pnorm1, one_pow, one_mul, hΔ_pnorm]
  have hNZ_ne0 : N_Z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, norm_zero] at hN_pnorm
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    have hrhs_pos : 0 < lam_norm ^ 6 * ((p : ℝ) ^ (n_p * ℓ))⁻¹ :=
      mul_pos (pow_pos hlam_pos 6) (inv_pos.mpr (pow_pos hp_pos _))
    exact hrhs_pos.ne' hN_pnorm.symm
  have hprod_ineq := one_le_abs_mul_padicComplex_norm_of_ne_zero p hNZ_ne0
  rw [hN_pnorm] at hprod_ineq
  have hp_pow_pos : (0 : ℝ) < (p : ℝ) ^ (n_p * ℓ) :=
    pow_pos (by exact_mod_cast hp.out.pos) _
  have hlower_exp : (p : ℝ) ^ (n_p * ℓ) ≤ |(N_Z : ℝ)| * lam_norm ^ 6 := by
    have hm := mul_le_mul_of_nonneg_right hprod_ineq hp_pow_pos.le
    rw [one_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hp_pow_pos.ne', mul_one] at hm
    exact hm
  have hNZ_arch : |(N_Z : ℝ)| = (ℓ : ℝ) ^ 6 *
      ‖veluDelta (S_μ_qb.image qbar.val.toRingHom) (A_Z : ℂ) (B_Z : ℂ)‖ := by
    have hc : (N_Z : ℂ) = (ℓ : ℂ) ^ 6 *
        veluDelta (S_μ_qb.image qbar.val.toRingHom) (A_Z : ℂ) (B_Z : ℂ) := by
      have h1 : (N_Z : ℂ) = (N_rat : ℂ) := by exact_mod_cast hN_rat_eq
      rw [h1]
      dsimp only [N_rat]
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
      have hm : (Δ_rat : ℂ) = qbar.val.toRingHom (veluDelta S_μ_qb (A_Z : qbar) (B_Z : qbar)) := by
        calc (Δ_rat : ℂ) = qbar.val.toRingHom (Δ_rat : qbar) :=
              (map_ratCast qbar.val.toRingHom Δ_rat).symm
          _ = qbar.val.toRingHom (algebraMap ℚ qbar Δ_rat) := by congr 1
          _ = qbar.val.toRingHom (veluDelta S_μ_qb (A_Z : qbar) (B_Z : qbar)) :=
              congrArg qbar.val.toRingHom hΔ_rat
      rw [hm, ← map_veluDelta, map_intCast, map_intCast]
    have hn := congrArg norm hc
    rw [Complex.norm_intCast, norm_mul, norm_pow, Complex.norm_natCast] at hn
    exact hn
  have hSμ_C_card : (S_μ_qb.image qbar.val.toRingHom).card ≤ ℓ :=
    Finset.card_image_le.trans hSμ_card
  have hSμ_C_bound : ∀ a_c ∈ S_μ_qb.image qbar.val.toRingHom,
      ‖a_c‖ ≤ 80000 * (max (1 : ℝ) (max ‖(A_Z : ℂ)‖ ‖(B_Z : ℂ)‖)) ^ 2 * (ℓ : ℝ) ^ 4 := by
    intro a_c hac
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hac
    obtain ⟨x, y, hns, hax, htors⟩ := hSμ_tors_pts a ha
    rw [hax]
    change ‖qbar.val x‖ ≤ _
    have hns_C := shortInt_nonsingular_map qbar.val.toRingHom hns
    have htors_C : ℓ • Affine.Point.some (qbar.val x) (qbar.val y) hns_C = 0 := by
      have hpt : mapShortPointAlgHom A_Z B_Z qbar.val (Affine.Point.some x y hns) =
          Affine.Point.some (qbar.val x) (qbar.val y) hns_C :=
        mapShortPointAlgHom_some A_Z B_Z qbar.val x y hns
      rw [← hpt, ← map_nsmul, htors, map_zero]
    exact (archimedean_torsion_norm_le Complex.norm_natCast hns_C hℓ.one_lt.le htors_C).1
  have hΔ_C_le := archimedean_norm_veluDelta_le
    (S_μ_qb.image qbar.val.toRingHom) hℓ.one_lt.le hSμ_C_card hSμ_C_bound
  set M_arch : ℝ := max (1 : ℝ) (max ‖(A_Z : ℂ)‖ ‖(B_Z : ℂ)‖)
  set R₀_arch : ℝ := 80000 * M_arch ^ 2
  set C_velu : ℝ := 16000000 * R₀_arch ^ 6 * lam_norm ^ 6
  have hupper_exp : |(N_Z : ℝ)| * lam_norm ^ 6 ≤ C_velu * (ℓ : ℝ) ^ 33 := by
    rw [hNZ_arch]
    calc ((ℓ : ℝ) ^ 6 * ‖veluDelta (S_μ_qb.image qbar.val.toRingHom) (A_Z : ℂ) (B_Z : ℂ)‖) *
          lam_norm ^ 6
        ≤ ((ℓ : ℝ) ^ 6 * (16000000 * R₀_arch ^ 6 * (ℓ : ℝ) ^ 27)) * lam_norm ^ 6 := by
          gcongr
      _ = C_velu * (ℓ : ℝ) ^ 33 := by dsimp only [C_velu]; ring
  exact not_lt_of_ge (hlower_exp.trans hupper_exp) (hL_exp ℓ hℓ_ge_exp)

private theorem sl2_of_transvection_and_move
    {W : WeierstrassCurve ℚ} {ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hℓ_ge5 : 5 ≤ ℓ)
    (Ψ : (Fin 2 → ZMod ℓ) ≃+ torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ)
    {σ_trans σ_move : GQ}
    (hσ_trans_rep : galoisTorsionRep Ψ σ_trans = sl2ToGL (upperTransvection (1 : ZMod ℓ)))
    (hσ_move : (galoisTorsionRep Ψ σ_move : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 1 0 ≠ 0) :
    ∀ (k : ℕ) (H : Subgroup GQ), derivedSeries GQ k ≤ H →
      ∀ s : SL(2, ZMod ℓ), ∃ σ ∈ H, galoisTorsionRep Ψ σ = sl2ToGL s := by
  let G_ℓ := (galoisTorsionRep Ψ).range
  let H_sl2 : Subgroup SL(2, ZMod ℓ) := G_ℓ.comap sl2ToGL
  have hT_mem : upperTransvection (1 : ZMod ℓ) ∈ H_sl2 :=
    ⟨σ_trans, hσ_trans_rep⟩
  have hU_mem : ∀ b : ZMod ℓ, upperTransvection b ∈ H_sl2 :=
    upperTransvection_mem_of_one_mem_zmod H_sl2 hT_mem
  have hmove_sl2 : ∃ s ∈ H_sl2, (s : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 1 0 ≠ 0 := by
    let g_gl := galoisTorsionRep Ψ σ_move
    let M_conj : Matrix (Fin 2) (Fin 2) (ZMod ℓ) :=
      (g_gl : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
        (upperTransvection (1 : ZMod ℓ) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
        ((g_gl⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) :
          Matrix (Fin 2) (Fin 2) (ZMod ℓ))
    have hM_det : M_conj.det = 1 := by
      dsimp only [M_conj]
      rw [Matrix.det_mul, Matrix.det_mul, (upperTransvection (1 : ZMod ℓ)).2, mul_one]
      have hgg : (g_gl : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
          ((g_gl⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) :
            Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = 1 := by
        change ((g_gl * g_gl⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) :
          Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = 1
        rw [mul_inv_cancel]
        rfl
      rw [← Matrix.det_mul, hgg, Matrix.det_one]
    let s_conj : SL(2, ZMod ℓ) := ⟨M_conj, hM_det⟩
    have hs_mem : s_conj ∈ H_sl2 := by
      change sl2ToGL s_conj ∈ G_ℓ
      have heq : sl2ToGL s_conj =
          g_gl * sl2ToGL (upperTransvection (1 : ZMod ℓ)) * g_gl⁻¹ := by
        ext i j; rfl
      rw [heq]
      exact mul_mem (mul_mem ⟨σ_move, rfl⟩ ⟨σ_trans, hσ_trans_rep⟩) (inv_mem ⟨σ_move, rfl⟩)
    refine ⟨s_conj, hs_mem, ?_⟩
    set a := (g_gl : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 0
    set b := (g_gl : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 1
    set c := (g_gl : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 1 0
    set d := (g_gl : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 1 1
    set Δ_g := (Matrix.GeneralLinearGroup.det g_gl : ZMod ℓ)
    have hΔg_ne0 : Δ_g ≠ 0 := (Matrix.GeneralLinearGroup.det g_gl).ne_zero
    have hΔg_eq : Δ_g = a * d - b * c := by
      change (g_gl : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).det = _
      rw [Matrix.det_fin_two]
    have hginv : ((g_gl⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) :
        Matrix (Fin 2) (Fin 2) (ZMod ℓ)) =
        !![Δ_g⁻¹ * d, -(Δ_g⁻¹ * b); -(Δ_g⁻¹ * c), Δ_g⁻¹ * a] := by
      have hmul1 : (g_gl : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
          !![Δ_g⁻¹ * d, -(Δ_g⁻¹ * b); -(Δ_g⁻¹ * c), Δ_g⁻¹ * a] = 1 := by
        have hM_eta : (g_gl : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = !![a, b; c, d] := by
          ext i j; fin_cases i <;> fin_cases j <;> rfl
        rw [hM_eta]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue]
        · calc a * (Δ_g⁻¹ * d) + b * -(Δ_g⁻¹ * c) = Δ_g⁻¹ * (a * d - b * c) := by ring
            _ = Δ_g⁻¹ * Δ_g := by rw [← hΔg_eq]
            _ = 1 := inv_mul_cancel₀ hΔg_ne0
        · simp; ring
        · simp; ring
        · calc c * -(Δ_g⁻¹ * b) + d * (Δ_g⁻¹ * a) = Δ_g⁻¹ * (a * d - b * c) := by ring
            _ = Δ_g⁻¹ * Δ_g := by rw [← hΔg_eq]
            _ = 1 := inv_mul_cancel₀ hΔg_ne0
      have hgg_inv : ((g_gl⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) :
          Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
          (g_gl : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = 1 := by
        change ((g_gl⁻¹ * g_gl : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) :
          Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = 1
        rw [inv_mul_cancel]
        rfl
      calc ((g_gl⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) :
            Matrix (Fin 2) (Fin 2) (ZMod ℓ))
          = ((g_gl⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) :
              Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
            ((g_gl : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
              !![Δ_g⁻¹ * d, -(Δ_g⁻¹ * b); -(Δ_g⁻¹ * c), Δ_g⁻¹ * a]) := by
              rw [hmul1, Matrix.mul_one]
        _ = !![Δ_g⁻¹ * d, -(Δ_g⁻¹ * b); -(Δ_g⁻¹ * c), Δ_g⁻¹ * a] := by
              rw [← Matrix.mul_assoc, hgg_inv, Matrix.one_mul]
    have hM_eta : (g_gl : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = !![a, b; c, d] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    change M_conj 1 0 ≠ 0
    dsimp only [M_conj]
    rw [hM_eta, hginv]
    simp only [upperTransvection, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    have hentry : (c * 1 + d * 0) * (Δ_g⁻¹ * d) + (c * 1 + d * 1) * -(Δ_g⁻¹ * c) =
        -(Δ_g⁻¹ * c ^ 2) := by ring
    rw [hentry]
    exact neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hΔg_ne0) (pow_ne_zero 2 hσ_move))
  have hH_top : H_sl2 = ⊤ :=
    sl2_eq_top_of_upperTransvections_and_not_fixing_e0 H_sl2 hU_mem hmove_sl2
  have hsl2_range : ∀ s : SL(2, ZMod ℓ), sl2ToGL s ∈ (galoisTorsionRep Ψ).range := by
    intro s
    have hm : s ∈ H_sl2 := by rw [hH_top]; trivial
    exact hm
  have hsl2_derived : ∀ k : ℕ,
      sl2ToGL.range ≤ (derivedSeries GQ k).map (galoisTorsionRep Ψ) := by
    intro k
    induction k with
    | zero =>
      rw [derivedSeries_zero]
      rintro _ ⟨s, rfl⟩
      obtain ⟨σ, hσ⟩ := hsl2_range s
      exact ⟨σ, trivial, hσ⟩
    | succ k ih =>
      rw [derivedSeries_succ, Subgroup.map_commutator]
      have hcomm_sl2 :
          ⁅(⊤ : Subgroup SL(2, ZMod ℓ)), (⊤ : Subgroup SL(2, ZMod ℓ))⁆ = ⊤ :=
        sl2_zmod_commutator_eq_top hℓ_ge5
      rintro _ ⟨s, rfl⟩
      have hs_comm :
          s ∈ ⁅(⊤ : Subgroup SL(2, ZMod ℓ)), (⊤ : Subgroup SL(2, ZMod ℓ))⁆ := by
        rw [hcomm_sl2]; trivial
      have himg_comm : sl2ToGL s ∈
          (⁅(⊤ : Subgroup SL(2, ZMod ℓ)), (⊤ : Subgroup SL(2, ZMod ℓ))⁆).map sl2ToGL :=
        ⟨s, hs_comm, rfl⟩
      have htop_map : (⊤ : Subgroup SL(2, ZMod ℓ)).map sl2ToGL = sl2ToGL.range := by
        ext x; simp
      rw [Subgroup.map_commutator, htop_map] at himg_comm
      exact Subgroup.commutator_mono ih ih himg_comm
  intro k H hH_le s
  have hmem : sl2ToGL s ∈ H.map (galoisTorsionRep Ψ) :=
    Subgroup.map_mono hH_le (hsl2_derived k ⟨s, rfl⟩)
  obtain ⟨σ, hσH, hσ_eq⟩ := hmem
  exact ⟨σ, hσH, hσ_eq⟩

private theorem shortMulPoly_rat_ne_zero
    {p ℓ : ℕ} [Fact p.Prime] [DecidableEq ℂ_[p]] (hℓ : Nat.Prime ℓ)
    {A_Z B_Z : ℤ} {q_cp : ℂ_[p]} (hq_cp0 : 0 < ‖q_cp‖) (hq_cp1 : ‖q_cp‖ < 1)
    (u_cp : (ℂ_[p])ˣ)
    (hAs_hom : tateShortA q_cp = (u_cp : ℂ_[p]) ^ 4 * (A_Z : ℂ_[p]))
    (hBs_hom : tateShortB q_cp = (u_cp : ℂ_[p]) ^ 6 * (B_Z : ℂ_[p])) :
    (shortMulPolys (A_Z : ℚ) (B_Z : ℚ) ℓ).2.1 ≠ 0 := by
  have := hℓ.two_le
  have hlam_W_ne0 : (((u_cp⁻¹ : (ℂ_[p])ˣ) : ℂ_[p]) ^ 2) ≠ 0 := pow_ne_zero 2 (u_cp⁻¹).ne_zero
  set Φ_hom := shortHomothetyEquiv u_cp hAs_hom hBs_hom
  have hfac_ne0 : (((2 * ℓ).factorial : ℕ) : ℂ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow_tend : Tendsto (fun m : ℕ ↦ ‖q_cp‖ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q_cp) hq_cp1
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (Filter.Eventually.and
    (Filter.eventually_ge_atTop 1)
    (Filter.Eventually.and
      (hpow_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
      (hpow_tend.eventually (gt_mem_nhds (norm_pos_iff.mpr hfac_ne0)))))
  obtain ⟨_, hm₀_half, hm₀_fac⟩ := hm₀ m₀ le_rfl
  set t₀ := q_cp ^ m₀
  have ht₀_ne0 : t₀ ≠ 0 := pow_ne_zero m₀ (norm_pos_iff.mp hq_cp0)
  have ht₀_pos : 0 < ‖t₀‖ := norm_pos_iff.mpr ht₀_ne0
  have ht₀_lt1 : ‖t₀‖ < 1 := by rw [norm_pow]; linarith
  have h1pt₀_norm : ‖(1 : ℂ_[p]) + t₀‖ = 1 := ultrametric_norm_one_add_eq_one_of_lt ht₀_lt1
  have h1pt₀_ne0 : (1 : ℂ_[p]) + t₀ ≠ 0 := norm_pos_iff.mp (by rw [h1pt₀_norm]; norm_num)
  have hk_np : ∀ {k : ℕ}, 1 ≤ k → k ≤ 2 * ℓ →
      ∀ r : ℤ, q_cp ^ r * ((1 : ℂ_[p]) + t₀) ^ k ≠ 1 := by
    intro k hk1 hk_le r hr
    have htk_norm : ‖((1 : ℂ_[p]) + t₀) ^ k‖ = 1 := by rw [norm_pow, h1pt₀_norm, one_pow]
    have hqr_norm : ‖q_cp ^ r‖ = 1 := by
      have hn := congrArg norm hr
      rwa [norm_mul, htk_norm, mul_one, norm_one] at hn
    have hr0 : r = 0 := by
      rcases r with j | j
      · cases j with
        | zero => rfl
        | succ j' =>
          rw [Int.ofNat_eq_natCast, zpow_natCast, norm_pow,
            pow_eq_one_iff_of_nonneg (norm_nonneg q_cp) (Nat.succ_ne_zero j')] at hqr_norm
          exact (hq_cp1.ne hqr_norm).elim
      · rw [zpow_negSucc, norm_inv, norm_pow, inv_eq_one,
          pow_eq_one_iff_of_nonneg (norm_nonneg q_cp) (Nat.succ_ne_zero j)] at hqr_norm
        exact (hq_cp1.ne hqr_norm).elim
    rw [hr0, zpow_zero, one_mul] at hr
    obtain ⟨c_f, hc_f⟩ := Nat.dvd_factorial (by omega) hk_le
    have hk_ge : ‖(((2 * ℓ).factorial : ℕ) : ℂ_[p])‖ ≤ ‖(k : ℂ_[p])‖ := by
      rw [hc_f, Nat.cast_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one ℂ_[p] c_f)
    have hlt_k : ‖t₀‖ < ‖(k : ℂ_[p])‖ := by
      rw [norm_pow]; exact hm₀_fac.trans_le hk_ge
    have hn_diff := norm_one_add_pow_sub_one_eq hk1 ht₀_pos ht₀_lt1.le hlt_k
    rw [sub_eq_zero.mpr hr, norm_zero] at hn_diff
    exact (mul_pos (lt_of_lt_of_le (norm_pos_iff.mpr hfac_ne0) hk_ge) ht₀_pos).ne hn_diff
  have h1_np : ∀ r : ℤ, q_cp ^ r * ((1 : ℂ_[p]) + t₀) ≠ 1 := by
    simpa only [pow_one] using hk_np (k := 1) le_rfl (by omega)
  let u₀ : (ℂ_[p])ˣ := Units.mk0 (1 + t₀) h1pt₀_ne0
  have hns₀ := tateShortCurve_nonsingular hq_cp0 hq_cp1 h1pt₀_ne0 h1_np
  set P₀_s := Affine.Point.some (tateShortX (1 + t₀) q_cp) (tateShortY (1 + t₀) q_cp) hns₀
  have hP₀s_eq : tateShortPoint hq_cp0 hq_cp1 u₀ = P₀_s := by
    simpa [u₀, P₀_s] using tateShortPoint_of_not_pow hq_cp0 hq_cp1 (u := u₀)
      (by simpa [u₀] using h1_np)
  have hnsmul_u₀ : ∀ j : ℕ, j • P₀_s = tateShortPoint hq_cp0 hq_cp1 (u₀ ^ j) := by
    intro j; rw [← hP₀s_eq]
    induction j with
    | zero =>
      simp only [zero_nsmul, pow_zero]
      exact ((tateShortPoint_eq_zero_iff hq_cp0 hq_cp1 1).mpr ⟨0, by simp⟩).symm
    | succ j ih => rw [succ_nsmul, ih, pow_succ, tateShortPoint_mul]
  set P₀_int := Φ_hom P₀_s
  cases hP₀_int : P₀_int with
  | zero =>
    have h0 : P₀_s = 0 := Φ_hom.injective (hP₀_int.trans (map_zero Φ_hom).symm)
    nomatch h0
  | some x_i y_i hns_i =>
    have hy_i_ne0 : y_i ≠ 0 := by
      intro hy0
      have h2z : (2 : ℕ) • Affine.Point.some x_i y_i hns_i = 0 := by
        rw [two_nsmul]
        exact Affine.Point.add_of_Y_eq rfl (by simp [Affine.negY, shortWeierstrassCurve, hy0])
      rw [← hP₀_int, ← map_nsmul, hnsmul_u₀ 2] at h2z
      have hs0 : tateShortPoint hq_cp0 hq_cp1 (u₀ ^ 2) = 0 :=
        Φ_hom.injective (h2z.trans (map_zero Φ_hom).symm)
      obtain ⟨r, hr⟩ := (tateShortPoint_eq_zero_iff hq_cp0 hq_cp1 (u₀ ^ 2)).mp hs0
      exact hk_np (k := 2) (by omega) (by omega) r (by simpa [u₀] using hr)
    have hdist_i : ∀ j : ℕ, 2 ≤ j → j < ℓ →
        shortPointX (j • Affine.Point.some x_i y_i hns_i) ≠ x_i := by
      intro j hj2 hjlt hxeq
      have hx_i_eq : x_i = shortPointX P₀_int := by rw [hP₀_int]; rfl
      rw [← hP₀_int, ← map_nsmul, hx_i_eq,
        shortHomothetyEquiv_shortPointX, shortHomothetyEquiv_shortPointX] at hxeq
      have hxs_eq : shortPointX (j • P₀_s) = shortPointX P₀_s :=
        mul_left_cancel₀ hlam_W_ne0 hxeq
      have hns_j := tateShortCurve_nonsingular hq_cp0 hq_cp1 (pow_ne_zero j h1pt₀_ne0)
        (hk_np (by omega) (by omega))
      have hjP : j • P₀_s = Affine.Point.some
          (tateShortX ((1 + t₀) ^ j) q_cp) (tateShortY ((1 + t₀) ^ j) q_cp) hns_j := by
        rw [hnsmul_u₀ j]
        simpa [u₀, Units.val_pow_eq_pow_val] using
          tateShortPoint_of_not_pow hq_cp0 hq_cp1 (u := u₀ ^ j)
            (by simpa [u₀, Units.val_pow_eq_pow_val] using hk_np (k := j) (by omega) (by omega))
      rw [hjP] at hxs_eq
      change tateShortX ((1 + t₀) ^ j) q_cp = tateShortX (1 + t₀) q_cp at hxs_eq
      rcases tateShortX_eq_of_eq hq_cp0 hq_cp1 (pow_ne_zero j h1pt₀_ne0) h1pt₀_ne0
        (hk_np (by omega) (by omega)) h1_np hxs_eq with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hsub_pow : ((1 : ℂ_[p]) + t₀) ^ j * ((1 : ℂ_[p]) + t₀)⁻¹ =
            ((1 : ℂ_[p]) + t₀) ^ (j - 1) := by
          have hj_eq : j = (j - 1) + 1 := by omega
          conv_lhs => rw [hj_eq, pow_succ]
          rw [mul_assoc, mul_inv_cancel₀ h1pt₀_ne0, mul_one]
        rw [hsub_pow] at hr
        exact hk_np (k := j - 1) (by omega) (by omega) r hr
      · rw [← pow_succ] at hr
        exact hk_np (k := j + 1) (by omega) (by omega) r hr
    obtain ⟨hV_eval_ne0, _, _⟩ :=
      shortMulPolys_eval_nsmul hns_i hℓ.one_lt.le (fun _ ↦ hy_i_ne0) hdist_i
    intro hV0
    have hmap := (congrArg (fun T ↦ T.2.1)
      (shortMulPolys_map (algebraMap ℚ ℂ_[p]) (A_Z : ℚ) (B_Z : ℚ) ℓ))
    dsimp only at hmap
    rw [map_intCast, map_intCast, hV0, Polynomial.map_zero] at hmap
    rw [hmap, eval_zero] at hV_eval_ne0
    exact hV_eval_ne0 rfl

private theorem exists_shortIntegral_torsion_basis
    (W : WeierstrassCurve ℚ)
    {p ℓ : ℕ} [Fact p.Prime] [DecidableEq ℂ_[p]] [Fact (Nat.Prime ℓ)]
    (hℓ : Nat.Prime ℓ) (hℓ_odd : 2 < ℓ)
    {q_cp : ℂ_[p]} (hq_cp0 : 0 < ‖q_cp‖) (hq_cp1 : ‖q_cp‖ < 1)
    (u_cp ζ_cp q_rt_cp : (ℂ_[p])ˣ)
    (hζ_cp_pow : (ζ_cp : ℂ_[p]) ^ ℓ = 1) (hζ_cp_ne1 : (ζ_cp : ℂ_[p]) ≠ 1)
    (hqrt_cp_pow : (q_rt_cp : ℂ_[p]) ^ ℓ = q_cp)
    (hAs_hom : tateShortA q_cp =
      (u_cp : ℂ_[p]) ^ 4 * (shortIntegralA W : ℂ_[p]))
    (hBs_hom : tateShortB q_cp =
      (u_cp : ℂ_[p]) ^ 6 * (shortIntegralB W : ℂ_[p]))
    (ι_cp : qbar →ₐ[ℚ] ℂ_[p]) :
    ∃ (Ψ_int_short : (Fin 2 → ZMod ℓ) ≃+
        torsionAddSubgroup (shortWeierstrassCurve
          (shortIntegralA W : qbar) (shortIntegralB W : qbar)).toAffine ℓ)
      (Ψ : (Fin 2 → ZMod ℓ) ≃+ torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ),
      (∀ v : Fin 2 → ZMod ℓ, (Ψ v).1 = shortIntegralPointEquiv W (Ψ_int_short v).1) ∧
      (∀ v : Fin 2 → ZMod ℓ,
        mapShortPointAlgHom (shortIntegralA W) (shortIntegralB W) ι_cp (Ψ_int_short v).1 =
          shortHomothetyEquiv u_cp hAs_hom hBs_hom
            (tateShortTorsionGridHom hq_cp0 hq_cp1
              (ζ := ζ_cp) (q_rt := q_rt_cp) hζ_cp_pow hqrt_cp_pow v)) ∧
      Function.Injective (tateShortTorsionGridHom hq_cp0 hq_cp1
        (ζ := ζ_cp) (q_rt := q_rt_cp) hζ_cp_pow hqrt_cp_pow) := by
  let A_Z := shortIntegralA W
  let B_Z := shortIntegralB W
  let Φ_hom := shortHomothetyEquiv u_cp hAs_hom hBs_hom
  obtain ⟨_, hgrid_tors, hgrid_inj, hgrid_surj⟩ :=
    tateShort_torsion_eq_grid_of_isAlgClosed hq_cp0 hq_cp1 hℓ_odd
      (ζ := ζ_cp) (q_rt := q_rt_cp) hζ_cp_pow hζ_cp_ne1 hqrt_cp_pow
  let Φ_grid := tateShortTorsionGridHom hq_cp0 hq_cp1
    (ζ := ζ_cp) (q_rt := q_rt_cp) hζ_cp_pow hqrt_cp_pow
  have hV_rat_ne0 := shortMulPoly_rat_ne_zero hℓ hq_cp0 hq_cp1 u_cp hAs_hom hBs_hom
  have hmap_ι_inj := mapShortPointAlgHom_injective A_Z B_Z ι_cp
  have hmap_ι_surj_tors : ∀ P : (shortWeierstrassCurve (A_Z : ℂ_[p]) (B_Z : ℂ_[p])).toAffine.Point,
      ℓ • P = 0 → ∃ Q : (shortWeierstrassCurve (A_Z : qbar) (B_Z : qbar)).toAffine.Point,
        ℓ • Q = 0 ∧ mapShortPointAlgHom A_Z B_Z ι_cp Q = P := by
    intro P hP_tors
    cases P with
    | zero => exact ⟨0, smul_zero ℓ, map_zero _⟩
    | some x_c y_c hns_c =>
      obtain ⟨hV_xc0, _⟩ := shortMulPolys_eval_prime_torsion hns_c hℓ hℓ_odd hP_tors
      have hmap_V := congrArg (fun T ↦ T.2.1)
        (shortMulPolys_map (algebraMap ℚ ℂ_[p]) (A_Z : ℚ) (B_Z : ℚ) ℓ)
      dsimp only at hmap_V
      rw [map_intCast, map_intCast] at hmap_V
      have hxc_alg : IsAlgebraic ℚ x_c := by
        refine ⟨(shortMulPolys (A_Z : ℚ) (B_Z : ℚ) ℓ).2.1, hV_rat_ne0, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← hmap_V]
        exact hV_xc0
      obtain ⟨x_q, hx_q⟩ := mem_range_qbar_algHom_of_isAlgebraic ι_cp hxc_alg
      obtain ⟨y_q0, hy_q0_root⟩ := IsAlgClosed.exists_root
        (X ^ 2 - C (x_q ^ 3 + (A_Z : qbar) * x_q + (B_Z : qbar)) : qbar[X])
        (by rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
      have hy_q0_sq : y_q0 ^ 2 = x_q ^ 3 + (A_Z : qbar) * x_q + (B_Z : qbar) := by
        rw [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy_q0_root
        exact hy_q0_root
      have hyc_sq : (ι_cp y_q0) ^ 2 = y_c ^ 2 := by
        have hm := congrArg ι_cp hy_q0_sq
        simp only [map_pow, map_add, map_mul, map_intCast, hx_q] at hm
        exact hm.trans (shortCurve_eq_of_affine hns_c.1).symm
      have hex_yq : ∃ y_q : qbar, y_q ^ 2 = x_q ^ 3 + (A_Z : qbar) * x_q + (B_Z : qbar) ∧
          ι_cp y_q = y_c := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hyc_sq with hpos | hneg
        · exact ⟨y_q0, hy_q0_sq, hpos⟩
        · refine ⟨-y_q0, by rw [neg_sq, hy_q0_sq], ?_⟩
          rw [map_neg, hneg, neg_neg]
      obtain ⟨y_q, hy_q_sq, hy_q⟩ := hex_yq
      have hns_q : (shortWeierstrassCurve (A_Z : qbar) (B_Z : qbar)).toAffine.Nonsingular x_q y_q := by
        rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
        have hns_c' := hns_c
        rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff] at hns_c'
        dsimp only [shortWeierstrassCurve] at hns_c' ⊢
        refine ⟨by linear_combination hy_q_sq, ?_⟩
        rcases hns_c'.2 with hdx | hdy
        · left; intro h0; apply hdx; rw [← hx_q, ← hy_q]
          have hm := congrArg ι_cp h0
          simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_intCast, map_zero] using hm
        · right; intro h0; apply hdy; rw [← hx_q, ← hy_q]
          have hm := congrArg ι_cp h0
          simpa only [map_add, map_mul, map_ofNat, map_zero] using hm
      let Q := Affine.Point.some x_q y_q hns_q
      have hmap_Q : mapShortPointAlgHom A_Z B_Z ι_cp Q = Affine.Point.some x_c y_c hns_c := by
        rw [mapShortPointAlgHom_some, Affine.Point.some.injEq]
        exact ⟨hx_q, hy_q⟩
      refine ⟨Q, hmap_ι_inj ?_, hmap_Q⟩
      rw [map_nsmul, hmap_Q, hP_tors, map_zero]
  let Φ_cp_tors : (Fin 2 → ZMod ℓ) →+
      torsionAddSubgroup (shortWeierstrassCurve (A_Z : ℂ_[p]) (B_Z : ℂ_[p])).toAffine ℓ :=
    { toFun := fun v ↦ ⟨Φ_hom (Φ_grid v), by
        change ℓ • Φ_hom (Φ_grid v) = 0
        rw [← map_nsmul, hgrid_tors v, map_zero]⟩
      map_zero' := Subtype.ext (by
        change Φ_hom (Φ_grid 0) = 0
        rw [map_zero, map_zero])
      map_add' := fun v w ↦ Subtype.ext (by
        change Φ_hom (Φ_grid (v + w)) = Φ_hom (Φ_grid v) + Φ_hom (Φ_grid w)
        rw [map_add, map_add]) }
  have hΦ_cp_bij : Function.Bijective Φ_cp_tors := by
    refine ⟨fun v w hvw ↦ hgrid_inj (Φ_hom.injective (congrArg Subtype.val hvw)), ?_⟩
    rintro ⟨P, hP⟩
    have hs_tors : ℓ • (Φ_hom.symm P) = 0 := by
      rw [← map_nsmul]; change Φ_hom.symm (ℓ • P) = 0; rw [hP, map_zero]
    obtain ⟨v, hv⟩ := hgrid_surj (Φ_hom.symm P) hs_tors
    refine ⟨v, Subtype.ext ?_⟩
    change Φ_hom (Φ_grid v) = P
    rw [hv, Φ_hom.apply_symm_apply]
  let map_ι_tors :
      torsionAddSubgroup (shortWeierstrassCurve (A_Z : qbar) (B_Z : qbar)).toAffine ℓ →+
      torsionAddSubgroup (shortWeierstrassCurve (A_Z : ℂ_[p]) (B_Z : ℂ_[p])).toAffine ℓ :=
    { toFun := fun Q ↦ ⟨mapShortPointAlgHom A_Z B_Z ι_cp Q.1, by
        change ℓ • mapShortPointAlgHom A_Z B_Z ι_cp Q.1 = 0
        rw [← map_nsmul, Q.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun Q₁ Q₂ ↦ Subtype.ext (map_add _ Q₁.1 Q₂.1) }
  have hmap_ι_bij : Function.Bijective map_ι_tors := by
    refine ⟨fun Q₁ Q₂ h12 ↦ Subtype.ext (hmap_ι_inj (congrArg Subtype.val h12)), ?_⟩
    rintro ⟨P, hP⟩
    obtain ⟨Q, hQ_tors, hQP⟩ := hmap_ι_surj_tors P hP
    exact ⟨⟨Q, hQ_tors⟩, Subtype.ext hQP⟩
  let Ψ_int_short : (Fin 2 → ZMod ℓ) ≃+
      torsionAddSubgroup (shortWeierstrassCurve (A_Z : qbar) (B_Z : qbar)).toAffine ℓ :=
    (AddEquiv.ofBijective Φ_cp_tors hΦ_cp_bij).trans
      (AddEquiv.ofBijective map_ι_tors hmap_ι_bij).symm
  let bc_tors :
      torsionAddSubgroup (shortWeierstrassCurve (A_Z : qbar) (B_Z : qbar)).toAffine ℓ ≃+
      torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ :=
    { toFun := fun Q ↦ ⟨shortIntegralPointEquiv W Q.1, by
        change ℓ • shortIntegralPointEquiv W Q.1 = 0; rw [← map_nsmul, Q.2, map_zero]⟩
      invFun := fun P ↦ ⟨(shortIntegralPointEquiv W).symm P.1, by
        change ℓ • (shortIntegralPointEquiv W).symm P.1 = 0; rw [← map_nsmul, P.2, map_zero]⟩
      left_inv := fun Q ↦ Subtype.ext ((shortIntegralPointEquiv W).symm_apply_apply Q.1)
      right_inv := fun P ↦ Subtype.ext ((shortIntegralPointEquiv W).apply_symm_apply P.1)
      map_add' := fun Q₁ Q₂ ↦ Subtype.ext (map_add (shortIntegralPointEquiv W) Q₁.1 Q₂.1) }
  refine ⟨Ψ_int_short, Ψ_int_short.trans bc_tors, fun _ ↦ rfl, ?_, hgrid_inj⟩
  intro v
  have h1 : map_ι_tors ((AddEquiv.ofBijective map_ι_tors hmap_ι_bij).symm (Φ_cp_tors v)) =
      Φ_cp_tors v :=
    (AddEquiv.ofBijective map_ι_tors hmap_ι_bij).apply_symm_apply (Φ_cp_tors v)
  exact congrArg Subtype.val h1

private theorem exists_local_kummer_transvection_on_basis
    (W : WeierstrassCurve ℚ)
    {p ℓ : ℕ} [hp : Fact p.Prime] [DecidableEq ℂ_[p]] [Fact (Nat.Prime ℓ)]
    (hℓ : Nat.Prime ℓ) (hℓ_odd : 2 < ℓ) (hℓ_ne_p : ℓ ≠ p)
    (ι : qbar →+* Qpbar p)
    {q_W s_W : ℚ_[p]} (hq_W_ne0 : q_W ≠ 0) (hℓ_not_dvd_val : ¬ (ℓ : ℤ) ∣ q_W.valuation)
    {u_qpbar ζ_qp y_q : Qpbar p}
    (hu_qpbar_sq : u_qpbar ^ 2 = algebraMap ℚ_[p] (Qpbar p) s_W)
    (hζ_qp_pow : ζ_qp ^ ℓ = 1) (hζ_qp_ne1 : ζ_qp ≠ 1)
    (hy_q_pow : y_q ^ ℓ = algebraMap ℚ_[p] (Qpbar p) q_W)
    {q_cp : ℂ_[p]} (hq_cp0 : 0 < ‖q_cp‖) (hq_cp1 : ‖q_cp‖ < 1)
    (hq_cp_def : q_cp = algebraMap ℚ_[p] ℂ_[p] q_W)
    (u_cp ζ_cp q_rt_cp : (ℂ_[p])ˣ)
    (hu_cp_def : (u_cp : ℂ_[p]) = algebraMap (Qpbar p) ℂ_[p] u_qpbar)
    (hζ_cp_def : (ζ_cp : ℂ_[p]) = algebraMap (Qpbar p) ℂ_[p] ζ_qp)
    (hqrt_cp_def : (q_rt_cp : ℂ_[p]) = algebraMap (Qpbar p) ℂ_[p] y_q)
    (hζ_cp_pow : (ζ_cp : ℂ_[p]) ^ ℓ = 1) (hqrt_cp_pow : (q_rt_cp : ℂ_[p]) ^ ℓ = q_cp)
    (hAs_hom : tateShortA q_cp = (u_cp : ℂ_[p]) ^ 4 * (shortIntegralA W : ℂ_[p]))
    (hBs_hom : tateShortB q_cp = (u_cp : ℂ_[p]) ^ 6 * (shortIntegralB W : ℂ_[p]))
    (Ψ_int_short : (Fin 2 → ZMod ℓ) ≃+
      torsionAddSubgroup (shortWeierstrassCurve
        (shortIntegralA W : qbar) (shortIntegralB W : qbar)).toAffine ℓ)
    (Ψ : (Fin 2 → ZMod ℓ) ≃+ torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ)
    (hΨ_def : ∀ v : Fin 2 → ZMod ℓ, (Ψ v).1 = shortIntegralPointEquiv W (Ψ_int_short v).1)
    (hΨ_map_ι : ∀ v : Fin 2 → ZMod ℓ,
      mapShortPointAlgHom (shortIntegralA W) (shortIntegralB W)
          (((algebraMap (Qpbar p) ℂ_[p]).comp ι).toRatAlgHom) (Ψ_int_short v).1 =
        shortHomothetyEquiv u_cp hAs_hom hBs_hom
          (tateShortTorsionGridHom hq_cp0 hq_cp1
            (ζ := ζ_cp) (q_rt := q_rt_cp) hζ_cp_pow hqrt_cp_pow v)) :
    ∃ σ_trans : GQ,
      galoisTorsionRep Ψ σ_trans = sl2ToGL (upperTransvection (1 : ZMod ℓ)) := by
  have : Fact (1 < ℓ) := ⟨hℓ.one_lt⟩
  let ι_cp : qbar →ₐ[ℚ] ℂ_[p] := ((algebraMap (Qpbar p) ℂ_[p]).comp ι).toRatAlgHom
  have hnot_p_dvd_ℓ : ¬ p ∣ ℓ := fun hdvd ↦
    hℓ_ne_p ((Nat.prime_dvd_prime_iff_eq hp.out hℓ).mp hdvd).symm
  have hζ_mem_unram : ζ_qp ∈ unram p := root_mem_unram hnot_p_dvd_ℓ hζ_qp_pow
  let E_loc : IntermediateField (unram p) (Qpbar p) :=
    IntermediateField.adjoin (unram p) ({u_qpbar} : Set (Qpbar p))
  have : Normal E_loc (Qpbar p) := Normal.tower_top_of_normal (unram p) E_loc (Qpbar p)
  have hno_root_Eloc :=
    no_prime_root_of_period_in_quadratic_unram hq_W_ne0 hu_qpbar_sq hℓ hℓ_odd hℓ_not_dvd_val
  let ζ_Eloc : E_loc := algebraMap (unram p) E_loc ⟨ζ_qp, hζ_mem_unram⟩
  let q_Eloc : E_loc := algebraMap (unram p) E_loc (algebraMap ℚ_[p] (unram p) q_W)
  have hζ_Eloc_pow : ζ_Eloc ^ ℓ = 1 :=
    (algebraMap E_loc (Qpbar p)).injective (by rw [map_pow, map_one]; exact hζ_qp_pow)
  have hζ_Eloc_ne1 : ζ_Eloc ≠ 1 := fun h1 ↦
    hζ_qp_ne1 (by simpa [ζ_Eloc] using congrArg (algebraMap E_loc (Qpbar p)) h1)
  have hy_q_Eloc : y_q ^ ℓ = algebraMap E_loc (Qpbar p) q_Eloc := by rw [hy_q_pow]; rfl
  obtain ⟨g_Eloc, hg_Eloc_yq⟩ :=
    exists_kummer_algEquiv_of_no_root hℓ hζ_Eloc_pow hζ_Eloc_ne1 hy_q_Eloc hno_root_Eloc
  let g_loc : GQp p := (g_Eloc.restrictScalars (unram p)).restrictScalars ℚ_[p]
  let σ_trans : GQ := resQ ι g_loc
  refine ⟨σ_trans, ?_⟩
  have hg_loc_ζ : g_loc ζ_qp = ζ_qp := g_Eloc.commutes ζ_Eloc
  have hg_loc_u : g_loc u_qpbar = u_qpbar :=
    g_Eloc.commutes ⟨u_qpbar, IntermediateField.mem_adjoin_simple_self (unram p) u_qpbar⟩
  let aut_g : ℂ_[p] ≃+* ℂ_[p] := MulSemiringAction.toRingAut (GQp p) ℂ_[p] g_loc
  have haut_g_iso : Isometry aut_g.toRingHom := isometry_smul ℂ_[p] g_loc
  have haut_g_ι : ∀ z : qbar, aut_g (ι_cp z) = ι_cp (σ_trans z) := fun z ↦ by
    change g_loc • algebraMap (Qpbar p) ℂ_[p] (ι z) =
      algebraMap (Qpbar p) ℂ_[p] (ι (resQ ι g_loc z))
    rw [resQ_apply, algebraMap_gqp_apply]
  have haut_g_qcp : aut_g q_cp = q_cp := by
    rw [hq_cp_def, IsScalarTower.algebraMap_apply ℚ_[p] (Qpbar p) ℂ_[p] q_W]
    change g_loc • algebraMap (Qpbar p) ℂ_[p] (algebraMap ℚ_[p] (Qpbar p) q_W) = _
    rw [← algebraMap_gqp_apply, g_loc.commutes]
  have haut_g_ucp : aut_g (u_cp : ℂ_[p]) = (u_cp : ℂ_[p]) := by
    rw [hu_cp_def]
    change g_loc • algebraMap (Qpbar p) ℂ_[p] u_qpbar = algebraMap (Qpbar p) ℂ_[p] u_qpbar
    rw [← algebraMap_gqp_apply, hg_loc_u]
  have haut_g_ζcp : aut_g (ζ_cp : ℂ_[p]) = (ζ_cp : ℂ_[p]) := by
    rw [hζ_cp_def]
    change g_loc • algebraMap (Qpbar p) ℂ_[p] ζ_qp = algebraMap (Qpbar p) ℂ_[p] ζ_qp
    rw [← algebraMap_gqp_apply, hg_loc_ζ]
  have haut_g_qrt : aut_g (q_rt_cp : ℂ_[p]) = (ζ_cp : ℂ_[p]) * (q_rt_cp : ℂ_[p]) := by
    rw [hqrt_cp_def, hζ_cp_def]
    change g_loc • algebraMap (Qpbar p) ℂ_[p] y_q =
      algebraMap (Qpbar p) ℂ_[p] ζ_qp * algebraMap (Qpbar p) ℂ_[p] y_q
    rw [← map_mul, ← algebraMap_gqp_apply]
    exact congrArg (algebraMap (Qpbar p) ℂ_[p]) hg_Eloc_yq
  have haut_g_AZ : aut_g (shortIntegralA W : ℂ_[p]) = (shortIntegralA W : ℂ_[p]) :=
    map_intCast aut_g _
  have haut_g_BZ : aut_g (shortIntegralB W : ℂ_[p]) = (shortIntegralB W : ℂ_[p]) :=
    map_intCast aut_g _
  have haut_g_As : aut_g (tateShortA q_cp) = tateShortA q_cp :=
    (map_tateShortA aut_g.toRingHom haut_g_iso hq_cp1).trans (congrArg tateShortA haut_g_qcp)
  have haut_g_Bs : aut_g (tateShortB q_cp) = tateShortB q_cp :=
    (map_tateShortB aut_g.toRingHom haut_g_iso hq_cp1).trans (congrArg tateShortB haut_g_qcp)
  have hmap_ι_gal_trans : ∀ Q : (shortWeierstrassCurve
        (shortIntegralA W : qbar) (shortIntegralB W : qbar)).toAffine.Point,
      mapShortPointAlgHom (shortIntegralA W) (shortIntegralB W) ι_cp
        (mapShortPointAlgHom (shortIntegralA W) (shortIntegralB W) σ_trans.toAlgHom Q) =
        shortPointAutMap aut_g haut_g_AZ haut_g_BZ
          (mapShortPointAlgHom (shortIntegralA W) (shortIntegralB W) ι_cp Q) := by
    intro Q
    cases Q with
    | zero =>
      change mapShortPointAlgHom _ _ ι_cp (mapShortPointAlgHom _ _ σ_trans.toAlgHom 0) =
        shortPointAutMap aut_g haut_g_AZ haut_g_BZ (mapShortPointAlgHom _ _ ι_cp 0)
      rw [map_zero, map_zero]
      rfl
    | some x y hns =>
      rw [mapShortPointAlgHom_some, mapShortPointAlgHom_some, mapShortPointAlgHom_some]
      dsimp only [shortPointAutMap]
      rw [Affine.Point.some.injEq]
      exact ⟨(haut_g_ι x).symm, (haut_g_ι y).symm⟩
  have hact_on : ∀ v v' : Fin 2 → ZMod ℓ,
      Units.map aut_g.toMonoidHom (ζ_cp ^ (v 0).val * q_rt_cp ^ (v 1).val) =
        ζ_cp ^ (v' 0).val * q_rt_cp ^ (v' 1).val →
      (galoisTorsionRep Ψ σ_trans : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).mulVec v = v' := by
    intro v v' huv
    rw [galoisTorsionRep_mulVec_iff, hΨ_def, hΨ_def, map_shortIntegralPointEquiv]
    congr 1
    apply mapShortPointAlgHom_injective (shortIntegralA W) (shortIntegralB W) ι_cp
    rw [hmap_ι_gal_trans, hΨ_map_ι, hΨ_map_ι,
      shortHomothetyEquiv_aut u_cp hAs_hom hBs_hom aut_g haut_g_AZ haut_g_BZ
        haut_g_As haut_g_Bs haut_g_ucp]
    congr 1
    dsimp only [tateShortTorsionGridHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [shortPointAutMap_tateShortPoint hq_cp0 hq_cp1 aut_g haut_g_iso haut_g_qcp, huv]
  have hv1 : (1 : ZMod ℓ).val = 1 := ZMod.val_one ℓ
  have he0 : (galoisTorsionRep Ψ σ_trans : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).mulVec ![1, 0] =
      ![1, 0] := by
    apply hact_on; apply Units.ext
    change aut_g ((ζ_cp ^ (![1, 0] 0 : ZMod ℓ).val * q_rt_cp ^ (![1, 0] 1 : ZMod ℓ).val : (ℂ_[p])ˣ) : ℂ_[p]) = _
    simp [hv1, haut_g_ζcp]
  have he1 : (galoisTorsionRep Ψ σ_trans : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).mulVec ![0, 1] =
      ![1, 1] := by
    apply hact_on; apply Units.ext
    change aut_g ((ζ_cp ^ (![0, 1] 0 : ZMod ℓ).val * q_rt_cp ^ (![0, 1] 1 : ZMod ℓ).val : (ℂ_[p])ˣ) : ℂ_[p]) = _
    simp [hv1, haut_g_qrt]
  have hsl2_coe : ((sl2ToGL (upperTransvection (1 : ZMod ℓ)) :
      Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) =
      (upperTransvection (1 : ZMod ℓ) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) := rfl
  ext i j
  rw [hsl2_coe]
  fin_cases j
  · have h0 := congrFun he0 i
    fin_cases i <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, upperTransvection] using h0
  · have h1 := congrFun he1 i
    fin_cases i <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, upperTransvection] using h1

private theorem exists_global_velu_non_borel_on_basis
    (W : WeierstrassCurve ℚ)
    {p ℓ n_p L_exp : ℕ} [hp : Fact p.Prime] [DecidableEq ℂ_[p]] [Fact (Nat.Prime ℓ)]
    (hℓ : Nat.Prime ℓ) (hℓ_odd : 2 < ℓ) (hℓ_ne_p : ℓ ≠ p) (hℓ_ge_exp : L_exp ≤ ℓ)
    {q_W : ℚ_[p]} (hq_W_ne0 : q_W ≠ 0) (hnp_cast : (n_p : ℤ) = q_W.valuation)
    {q_cp : ℂ_[p]} (hq_cp0 : 0 < ‖q_cp‖) (hq_cp1 : ‖q_cp‖ < 1)
    (hq_cp_def : q_cp = algebraMap ℚ_[p] ℂ_[p] q_W)
    (u_cp ζ_cp q_rt_cp : (ℂ_[p])ˣ)
    (hζ_cp_pow : (ζ_cp : ℂ_[p]) ^ ℓ = 1) (hζ_cp_ne1 : (ζ_cp : ℂ_[p]) ≠ 1)
    (hqrt_cp_pow : (q_rt_cp : ℂ_[p]) ^ ℓ = q_cp)
    (hAs_hom : tateShortA q_cp = (u_cp : ℂ_[p]) ^ 4 * (shortIntegralA W : ℂ_[p]))
    (hBs_hom : tateShortB q_cp = (u_cp : ℂ_[p]) ^ 6 * (shortIntegralB W : ℂ_[p]))
    (hL_exp : ∀ m ≥ L_exp,
      (16000000 * (80000 * (max (1 : ℝ)
        (max ‖(shortIntegralA W : ℂ)‖ ‖(shortIntegralB W : ℂ)‖)) ^ 2) ^ 6 *
        ‖(((u_cp⁻¹ : (ℂ_[p])ˣ) : ℂ_[p]) ^ 2)‖ ^ 6) * (m : ℝ) ^ 33 < (p : ℝ) ^ (n_p * m))
    (ι_cp : qbar →ₐ[ℚ] ℂ_[p])
    (Ψ_int_short : (Fin 2 → ZMod ℓ) ≃+
      torsionAddSubgroup (shortWeierstrassCurve
        (shortIntegralA W : qbar) (shortIntegralB W : qbar)).toAffine ℓ)
    (Ψ : (Fin 2 → ZMod ℓ) ≃+ torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ)
    (hΨ_def : ∀ v : Fin 2 → ZMod ℓ, (Ψ v).1 = shortIntegralPointEquiv W (Ψ_int_short v).1)
    (hΨ_map_ι : ∀ v : Fin 2 → ZMod ℓ,
      mapShortPointAlgHom (shortIntegralA W) (shortIntegralB W) ι_cp (Ψ_int_short v).1 =
        shortHomothetyEquiv u_cp hAs_hom hBs_hom
          (tateShortTorsionGridHom hq_cp0 hq_cp1
            (ζ := ζ_cp) (q_rt := q_rt_cp) hζ_cp_pow hqrt_cp_pow v))
    (hgrid_inj : Function.Injective (tateShortTorsionGridHom hq_cp0 hq_cp1
      (ζ := ζ_cp) (q_rt := q_rt_cp) hζ_cp_pow hqrt_cp_pow)) :
    ∃ σ_move : GQ,
      (galoisTorsionRep Ψ σ_move : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 1 0 ≠ 0 := by
  have : Fact (1 < ℓ) := ⟨hℓ.one_lt⟩
  have hv1 : (1 : ZMod ℓ).val = 1 := ZMod.val_one ℓ
  let A_Z := shortIntegralA W
  let B_Z := shortIntegralB W
  let lam_W : ℂ_[p] := ((u_cp⁻¹ : (ℂ_[p])ˣ) : ℂ_[p]) ^ 2
  have hlam_W_ne0 : lam_W ≠ 0 := pow_ne_zero 2 (u_cp⁻¹).ne_zero
  by_contra hno_move
  simp only [not_exists, ne_eq, not_not] at hno_move
  let P₀_qb := (Ψ_int_short ![1, 0]).1
  have hP₀_tors : ℓ • P₀_qb = 0 := (Ψ_int_short ![1, 0]).2
  have hP₀_map_ι : mapShortPointAlgHom A_Z B_Z ι_cp P₀_qb =
      shortHomothetyEquiv u_cp hAs_hom hBs_hom (tateShortPoint hq_cp0 hq_cp1 ζ_cp) := by
    have hm := hΨ_map_ι ![1, 0]
    dsimp only [A_Z, B_Z, P₀_qb, tateShortTorsionGridHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      at hm ⊢
    simpa [hv1] using hm
  let S_μ_qb : Finset qbar :=
    ((Finset.range ℓ).erase 0).image (fun k : ℕ ↦ shortPointX (k • P₀_qb))
  have hgal_P₀ : ∀ σ : GQ,
      mapShortPointAlgHom A_Z B_Z σ.toAlgHom P₀_qb =
        ((galoisTorsionRep Ψ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 0).val • P₀_qb := by
    intro σ
    set a_σ := (galoisTorsionRep Ψ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 0
    have hc0 : (galoisTorsionRep Ψ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 1 0 = 0 := hno_move σ
    have hvec : (galoisTorsionRep Ψ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).mulVec ![1, 0] =
        a_σ.val • (![1, 0] : Fin 2 → ZMod ℓ) := by
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a_σ, nsmul_eq_mul]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc0]
    have hrep := (galoisTorsionRep_mulVec_iff Ψ σ ![1, 0] (a_σ.val • ![1, 0])).mp hvec
    rw [hΨ_def ![1, 0], show (Ψ_int_short ![1, 0]).1 = P₀_qb from rfl,
      map_shortIntegralPointEquiv W σ P₀_qb, map_nsmul Ψ a_σ.val ![1, 0]] at hrep
    have hrhs : ((a_σ.val • Ψ ![1, 0]).1) = shortIntegralPointEquiv W (a_σ.val • P₀_qb) := by
      change a_σ.val • (Ψ ![1, 0]).1 = _
      rw [hΨ_def ![1, 0], ← map_nsmul]
    rw [hrhs] at hrep
    exact (shortIntegralPointEquiv W).injective hrep
  have hSμ_gal_inv : ∀ σ : GQ, S_μ_qb.image σ.toAlgHom.toRingHom = S_μ_qb := by
    intro σ
    set a_σ := (galoisTorsionRep Ψ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 0
    have ha_σ_ne0 : a_σ ≠ 0 := by
      intro ha0
      have hdet_ne0 : ((galoisTorsionRep Ψ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ))).det ≠ 0 :=
        (Matrix.GeneralLinearGroup.det (galoisTorsionRep Ψ σ)).ne_zero
      rw [Matrix.det_fin_two,
        show (galoisTorsionRep Ψ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 0 = a_σ from rfl,
        ha0, hno_move σ, zero_mul, mul_zero, sub_self] at hdet_ne0
      exact hdet_ne0 rfl
    have hval_ne0 : a_σ.val ≠ 0 := fun h0 ↦ ha_σ_ne0 ((ZMod.val_eq_zero a_σ).mp h0)
    have hval_lt : a_σ.val < ℓ := ZMod.val_lt a_σ
    have hmap_k : ∀ k : ℕ,
        σ.toAlgHom.toRingHom (shortPointX (k • P₀_qb)) =
          shortPointX (((a_σ.val * k) % ℓ) • P₀_qb) := by
      intro k
      change σ.toAlgHom (shortPointX (k • P₀_qb)) = _
      rw [← shortPointX_mapShortPointAlgHom (shortIntegralA W) (shortIntegralB W)
          σ.toAlgHom (k • P₀_qb),
        map_nsmul, hgal_P₀ σ, ← mul_nsmul]
      congr 1
      conv_lhs => rw [← Nat.mod_add_div (a_σ.val * k) ℓ]
      rw [add_nsmul, mul_nsmul, hP₀_tors, smul_zero, add_zero]
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk_ne0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hk_lt : k < ℓ := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
      rw [hmap_k k]
      refine Finset.mem_image_of_mem (fun m : ℕ ↦ shortPointX (m • P₀_qb))
        (Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (Nat.mod_lt _ hℓ.pos)⟩)
      intro hmod0
      have hdvd : ℓ ∣ a_σ.val * k := Nat.dvd_of_mod_eq_zero hmod0
      rcases hℓ.dvd_mul.mp hdvd with hda | hdk
      · exact Nat.not_dvd_of_pos_of_lt (by omega) hval_lt hda
      · exact Nat.not_dvd_of_pos_of_lt (by omega) hk_lt hdk
    · exact (Finset.card_image_of_injective S_μ_qb σ.toAlgHom.toRingHom.injective).ge
  let Δ_velu_qb : qbar := veluDelta S_μ_qb (A_Z : qbar) (B_Z : qbar)
  have hΔ_fixed : ∀ σ : GQ, σ Δ_velu_qb = Δ_velu_qb := by
    intro σ
    change σ.toAlgHom.toRingHom (veluDelta S_μ_qb (A_Z : qbar) (B_Z : qbar)) = _
    rw [← map_veluDelta, hSμ_gal_inv σ, map_intCast, map_intCast]
  obtain ⟨Δ_rat, hΔ_rat⟩ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed Δ_velu_qb).mpr hΔ_fixed
  have hpow_tate : ∀ k : ℕ,
      k • tateShortPoint hq_cp0 hq_cp1 ζ_cp = tateShortPoint hq_cp0 hq_cp1 (ζ_cp ^ k) := by
    intro k
    induction k with
    | zero =>
      simp only [zero_nsmul, pow_zero]
      exact ((tateShortPoint_eq_zero_iff hq_cp0 hq_cp1 1).mpr ⟨0, by simp⟩).symm
    | succ j ih => rw [succ_nsmul, ih, pow_succ, tateShortPoint_mul]
  have hk_tate : ∀ k : ℕ,
      mapShortPointAlgHom A_Z B_Z ι_cp (k • P₀_qb) =
        shortHomothetyEquiv u_cp hAs_hom hBs_hom
          (tateShortPoint hq_cp0 hq_cp1 (ζ_cp ^ k)) := fun k ↦ by
    rw [map_nsmul, hP₀_map_ι, ← map_nsmul, hpow_tate]
  have hk_ne_zero_of_lt : ∀ {k : ℕ}, k ≠ 0 → k < ℓ →
      tateShortPoint hq_cp0 hq_cp1 (ζ_cp ^ k) ≠ 0 := by
    intro k hk0 hk_lt h0
    let hv : Fin 2 → ZMod ℓ := ![((k : ℕ) : ZMod ℓ), 0]
    have hval : (((k : ℕ) : ZMod ℓ)).val = k := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
    have hΦ0 : tateShortTorsionGridHom hq_cp0 hq_cp1
        (ζ := ζ_cp) (q_rt := q_rt_cp) hζ_cp_pow hqrt_cp_pow hv = 0 := by
      dsimp only [tateShortTorsionGridHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hv]
      rwa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hval, ZMod.val_zero, pow_zero, mul_one]
    have hv0 := hgrid_inj (hΦ0.trans (map_zero _).symm)
    have hk_z0 := congrArg ZMod.val (congrFun hv0 0)
    dsimp only [hv] at hk_z0
    rw [Matrix.cons_val_zero, Pi.zero_apply, hval, ZMod.val_zero] at hk_z0
    exact hk0 hk_z0
  have hSμ_map_ι : S_μ_qb.image ι_cp.toRingHom =
      (veluXCoordSet (cyclicTateSubgroup hq_cp0 hq_cp1 ℓ ζ_cp)).image
        (fun a ↦ lam_W * a) := by
    ext z
    simp only [S_μ_qb, veluXCoordSet, cyclicTateSubgroup, Finset.mem_image,
      Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨k, ⟨hk0, hk_lt⟩, rfl⟩, rfl⟩
      refine ⟨shortPointX (tateShortPoint hq_cp0 hq_cp1 (ζ_cp ^ k)),
        ⟨tateShortPoint hq_cp0 hq_cp1 (ζ_cp ^ k),
          ⟨hk_ne_zero_of_lt hk0 hk_lt, ⟨k, hk_lt, rfl⟩⟩, rfl⟩, ?_⟩
      change _ = ι_cp (shortPointX (k • P₀_qb))
      rw [← shortPointX_mapShortPointAlgHom A_Z B_Z ι_cp (k • P₀_qb),
        hk_tate k, shortHomothetyEquiv_shortPointX]
    · rintro ⟨a, ⟨P_s, ⟨hPs_ne0, ⟨k, hk_lt, rfl⟩⟩, rfl⟩, rfl⟩
      have hk0 : k ≠ 0 := by
        rintro rfl; rw [pow_zero] at hPs_ne0
        exact hPs_ne0 ((tateShortPoint_eq_zero_iff hq_cp0 hq_cp1 1).mpr ⟨0, by simp⟩)
      refine ⟨shortPointX (k • P₀_qb), ⟨k, ⟨hk0, hk_lt⟩, rfl⟩, ?_⟩
      change ι_cp (shortPointX (k • P₀_qb)) = _
      rw [← shortPointX_mapShortPointAlgHom A_Z B_Z ι_cp (k • P₀_qb),
        hk_tate k, shortHomothetyEquiv_shortPointX]
  have hΔ_cp_eq : (Δ_rat : ℂ_[p]) =
      lam_W ^ 6 * ((ℓ : ℂ_[p]) ^ 12 * (tateWeierstrassCurve (q_cp ^ ℓ)).Δ) := by
    have hm := congrArg ι_cp.toRingHom hΔ_rat
    have hlhs : ι_cp.toRingHom (algebraMap ℚ qbar Δ_rat) = (Δ_rat : ℂ_[p]) :=
      ι_cp.commutes Δ_rat
    rw [hlhs] at hm
    dsimp only [Δ_velu_qb] at hm
    rw [← map_veluDelta, hSμ_map_ι, map_intCast, map_intCast] at hm
    have hA_lam : (A_Z : ℂ_[p]) = lam_W ^ 2 * tateShortA q_cp := by
      rw [hAs_hom]; dsimp only [A_Z, lam_W]; rw [Units.val_inv_eq_inv_val]
      field_simp [u_cp.ne_zero]
    have hB_lam : (B_Z : ℂ_[p]) = lam_W ^ 3 * tateShortB q_cp := by
      rw [hBs_hom]; dsimp only [B_Z, lam_W]; rw [Units.val_inv_eq_inv_val]
      field_simp [u_cp.ne_zero]
    conv_rhs at hm => rw [hA_lam, hB_lam]
    rw [veluDelta_homothety _ _ _ hlam_W_ne0] at hm
    obtain ⟨_, _, hvelu_mu⟩ :=
      veluA_B_Delta_muSubgroup hq_cp0 hq_cp1 hℓ hℓ_odd hζ_cp_pow hζ_cp_ne1
    rw [hm, hvelu_mu, shortTateCurve_Δ]
  have hℓ_pnorm1 : ‖(ℓ : ℂ_[p])‖ = 1 :=
    padicComplex_norm_prime_eq_one_of_ne hℓ hℓ_ne_p.symm
  have hq_cp_norm_pow : ‖q_cp ^ ℓ‖ = ((p : ℝ) ^ (n_p * ℓ))⁻¹ := by
    rw [norm_pow, hq_cp_def, norm_algebraMap' ℂ_[p] q_W,
      Padic.norm_eq_zpow_neg_valuation hq_W_ne0, ← hnp_cast, zpow_neg, zpow_natCast,
      inv_pow, ← pow_mul]
  have hqℓ_cp0 : 0 < ‖q_cp ^ ℓ‖ := by rw [norm_pow]; exact pow_pos hq_cp0 ℓ
  have hqℓ_cp1 : ‖q_cp ^ ℓ‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q_cp) hq_cp1 hℓ.ne_zero
  have hΔ_pnorm : ‖(Δ_rat : ℂ_[p])‖ = ‖lam_W‖ ^ 6 * ((p : ℝ) ^ (n_p * ℓ))⁻¹ := by
    have hℓ12_norm : ‖(ℓ : ℂ_[p]) ^ 12‖ = 1 := by rw [norm_pow, hℓ_pnorm1, one_pow]
    rw [hΔ_cp_eq, norm_mul, norm_mul, hℓ12_norm, one_mul, norm_pow,
      norm_tateWeierstrassCurve_Δ hqℓ_cp0 hqℓ_cp1, hq_cp_norm_pow]
  have hSμ_card : S_μ_qb.card ≤ ℓ := by
    dsimp only [S_μ_qb]
    exact Finset.card_image_le.trans
      ((Finset.card_le_card (Finset.erase_subset 0 (Finset.range ℓ))).trans (by simp))
  have hSμ_tors_pts : ∀ a ∈ S_μ_qb, ∃ (x y : qbar)
      (hns : (shortWeierstrassCurve (A_Z : qbar) (B_Z : qbar)).toAffine.Nonsingular x y),
      a = x ∧ ℓ • Affine.Point.some x y hns = 0 := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hk_lt : k < ℓ := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    have hkP_ne0 : k • P₀_qb ≠ 0 := by
      intro h0
      have hk_cp0 : mapShortPointAlgHom A_Z B_Z ι_cp (k • P₀_qb) = 0 := by rw [h0, map_zero]
      rw [hk_tate k] at hk_cp0
      exact hk_ne_zero_of_lt hk0 hk_lt
        ((shortHomothetyEquiv u_cp hAs_hom hBs_hom).injective (hk_cp0.trans (map_zero _).symm))
    cases hkQ : k • P₀_qb with
    | zero => exact (hkP_ne0 hkQ).elim
    | some x y hns =>
      refine ⟨x, y, hns, rfl, ?_⟩
      rw [← hkQ, ← mul_nsmul, mul_comm, mul_nsmul, hP₀_tors, smul_zero]
  exact adelic_velu_integer_contradiction hℓ hℓ_ne_p hℓ_ge_exp
    (norm_pos_iff.mpr hlam_W_ne0) hL_exp hSμ_card hSμ_tors_pts hΔ_rat hΔ_pnorm

/-- **Unconditional Multiplicative `SL₂(𝔽_ℓ)` Open-Image Theorem Over `ℚ` and Solvable Extensions
(Hasse/Faltings/Mazur/Raynaud/Serre/Weil-Reciprocity-Free)**:

Let `W / ℚ` be any elliptic curve (`[W.IsElliptic]`) and `p` a rational prime at which `W` has
multiplicative or potentially multiplicative reduction (`1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖`),
and fix any `p`-adic place embedding `ι : qbar →+* Qpbar p`. Then there exists a finite prime
cutoff `L₀ : ℕ` (depending only on `(W, p)`) such that for **every** prime `ℓ ≥ L₀`
(`[Fact (Nat.Prime ℓ)]`), `W(qbar)[ℓ]` admits a Tate `ℓ`-torsion basis isomorphism
`Ψ : (Fin 2 → ZMod ℓ) ≃+ torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ` for which full
`SL₂(𝔽_ℓ)` is realized inside every subgroup `H ≤ GQ` containing `derivedSeries GQ k` (`k : ℕ`,
including `GQ` itself at `k = 0`, `cycHat.ker = Gal(qbar / ℚ^ab)`, and `GK K` for every abelian or
solvable extension `K / ℚ`):
`∀ s : SL(2, ZMod ℓ), ∃ σ ∈ H, galoisTorsionRep Ψ σ = sl2ToGL s`. -/
theorem multiplicative_sl2_open_image (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime]
    (hW_mult : 1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖)
    (ι : qbar →+* Qpbar p) :
    ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [Fact (Nat.Prime ℓ)], L₀ ≤ ℓ →
      ∃ Ψ : (Fin 2 → ZMod ℓ) ≃+
          torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ,
        ∀ (k : ℕ) (H : Subgroup GQ), derivedSeries GQ k ≤ H →
          ∀ s : SL(2, ZMod ℓ), ∃ σ ∈ H, galoisTorsionRep Ψ σ = sl2ToGL s := by
  let : DecidableEq ℂ_[p] := Classical.decEq _
  set A_Z : ℤ := shortIntegralA W
  set B_Z : ℤ := shortIntegralB W
  set E_int : WeierstrassCurve ℚ := shortWeierstrassCurve (A_Z : ℚ) (B_Z : ℚ)
  have : E_int.IsElliptic := shortIntegralModel_isElliptic W
  have hE_int_j : E_int.j = W.j := shortIntegralModel_j W
  set E_int_p : WeierstrassCurve ℚ_[p] := E_int.map (algebraMap ℚ ℚ_[p])
  have hJ_p : 1 < ‖E_int_p.j‖ := by
    have hj_eq : E_int_p.j = (W.map (algebraMap ℚ ℚ_[p])).j := by
      simp only [E_int_p, WeierstrassCurve.map_j, hE_int_j]
    rwa [hj_eq]
  set q_W : ℚ_[p] := tatePeriodOf hJ_p
  have hq_W0 : 0 < ‖q_W‖ := tatePeriodOf_norm_pos hJ_p
  have hq_W1 : ‖q_W‖ < 1 := tatePeriodOf_norm_lt_one hJ_p
  have hq_W_ne0 : q_W ≠ 0 := tatePeriodOf_ne_zero hJ_p
  have hv_qW_pos : 0 < q_W.valuation := padic_valuation_pos_of_norm_lt_one hq_W_ne0 hq_W1
  set n_p : ℕ := q_W.valuation.natAbs
  have hnp_ge1 : 1 ≤ n_p := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hv_qW_pos.ne')
  have hnp_cast : (n_p : ℤ) = q_W.valuation := Int.natAbs_of_nonneg hv_qW_pos.le
  set s_W : ℚ_[p] := tateScalingSq E_int_p hJ_p
  have hs_W_ne0 : s_W ≠ 0 := tateScalingSq_ne_zero E_int_p hJ_p
  obtain ⟨u_qpbar, hu_qpbar_root⟩ := IsAlgClosed.exists_root
    (X ^ 2 - C (algebraMap ℚ_[p] (Qpbar p) s_W) : (Qpbar p)[X])
    (by rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
  have hu_qpbar_sq : u_qpbar ^ 2 = algebraMap ℚ_[p] (Qpbar p) s_W := by
    rw [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hu_qpbar_root
    exact hu_qpbar_root
  set u_cp_val : ℂ_[p] := algebraMap (Qpbar p) ℂ_[p] u_qpbar
  have hu_cp_sq : u_cp_val ^ 2 = algebraMap ℚ_[p] ℂ_[p] s_W := by
    rw [← map_pow, hu_qpbar_sq, ← IsScalarTower.algebraMap_apply ℚ_[p] (Qpbar p) ℂ_[p]]
  have hu_cp_ne0 : u_cp_val ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hu_cp_sq
    exact hs_W_ne0 ((map_eq_zero_iff (algebraMap ℚ_[p] ℂ_[p])
      (algebraMap ℚ_[p] ℂ_[p]).injective).mp hu_cp_sq.symm)
  let u_cp : (ℂ_[p])ˣ := Units.mk0 u_cp_val hu_cp_ne0
  obtain ⟨L_exp, hL_exp⟩ := Filter.eventually_atTop.mp
    (eventually_const_mul_pow_lt_exp_mul (d := 33) hp.out.two_le hnp_ge1
      (16000000 * (80000 * (max (1 : ℝ) (max ‖(A_Z : ℂ)‖ ‖(B_Z : ℂ)‖)) ^ 2) ^ 6 *
        ‖(((u_cp⁻¹ : (ℂ_[p])ˣ) : ℂ_[p]) ^ 2)‖ ^ 6))
  refine ⟨max (max L_exp 5) (max (p + 1) (n_p + 1)), ?_⟩
  intro ℓ hℓ_fact hL₀_le
  have hℓ : Nat.Prime ℓ := hℓ_fact.out
  have hℓ_ge_exp : L_exp ≤ ℓ :=
    ((le_max_left L_exp 5).trans (le_max_left _ _)).trans hL₀_le
  have hℓ_ge5 : 5 ≤ ℓ :=
    ((le_max_right L_exp 5).trans (le_max_left _ _)).trans hL₀_le
  have hℓ_odd : 2 < ℓ := by omega
  have hℓ_gt_p : p < ℓ :=
    lt_of_lt_of_le (Nat.lt_succ_self p)
      (((le_max_left (p + 1) (n_p + 1)).trans (le_max_right _ _)).trans hL₀_le)
  have hℓ_ne_p : ℓ ≠ p := hℓ_gt_p.ne'
  have hℓ_gt_np : n_p < ℓ :=
    lt_of_lt_of_le (Nat.lt_succ_self n_p)
      (((le_max_right (p + 1) (n_p + 1)).trans (le_max_right _ _)).trans hL₀_le)
  have hℓ_not_dvd_val : ¬ (ℓ : ℤ) ∣ q_W.valuation := by
    rw [← hnp_cast, Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hℓ_gt_np
  set ζ_qb : qbar := tateRoot ℓ
  set ζ_qp : Qpbar p := ι ζ_qb
  have hζ_prim_qb : IsPrimitiveRoot ζ_qb ℓ := isPrimitiveRoot_tateRoot ℓ
  have hζ_qp_pow : ζ_qp ^ ℓ = 1 := by simp [ζ_qp, ← map_pow, hζ_prim_qb.pow_eq_one]
  have hζ_qp_ne1 : ζ_qp ≠ 1 := fun h1 ↦
    hζ_prim_qb.ne_one hℓ.one_lt (ι.injective (by simpa [ζ_qp] using h1))
  set ζ_cp_val : ℂ_[p] := algebraMap (Qpbar p) ℂ_[p] ζ_qp
  have hζ_cp_pow : ζ_cp_val ^ ℓ = 1 := by simp [ζ_cp_val, ← map_pow, hζ_qp_pow]
  have hζ_cp_ne1 : ζ_cp_val ≠ 1 := fun h1 ↦
    hζ_qp_ne1 ((algebraMap (Qpbar p) ℂ_[p]).injective (by simpa [ζ_cp_val] using h1))
  have hζ_cp_ne0 : ζ_cp_val ≠ 0 := by
    intro h0; rw [h0, zero_pow hℓ.ne_zero] at hζ_cp_pow; exact zero_ne_one hζ_cp_pow
  let ζ_cp : (ℂ_[p])ˣ := Units.mk0 ζ_cp_val hζ_cp_ne0
  obtain ⟨y_q, hy_q_root⟩ := IsAlgClosed.exists_root
    (X ^ ℓ - C (algebraMap ℚ_[p] (Qpbar p) q_W) : (Qpbar p)[X])
    (by rw [Polynomial.degree_X_pow_sub_C hℓ.pos, Nat.cast_ne_zero]; exact hℓ.ne_zero)
  have hy_q_pow : y_q ^ ℓ = algebraMap ℚ_[p] (Qpbar p) q_W := by
    rw [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy_q_root
    exact hy_q_root
  set q_cp : ℂ_[p] := algebraMap ℚ_[p] ℂ_[p] q_W
  have hq_cp0 : 0 < ‖q_cp‖ := by simpa only [q_cp, norm_algebraMap'] using hq_W0
  have hq_cp1 : ‖q_cp‖ < 1 := by simpa only [q_cp, norm_algebraMap'] using hq_W1
  set qrt_cp_val : ℂ_[p] := algebraMap (Qpbar p) ℂ_[p] y_q
  have hqrt_cp_pow : qrt_cp_val ^ ℓ = q_cp := by
    rw [← map_pow, hy_q_pow, ← IsScalarTower.algebraMap_apply ℚ_[p] (Qpbar p) ℂ_[p]]
  have hqrt_cp_ne0 : qrt_cp_val ≠ 0 := by
    intro h0; rw [h0, zero_pow hℓ.ne_zero] at hqrt_cp_pow
    exact (norm_pos_iff.mp hq_cp0) hqrt_cp_pow.symm
  let q_rt_cp : (ℂ_[p])ˣ := Units.mk0 qrt_cp_val hqrt_cp_ne0
  have hE_int_cp_eq : E_int_p.map (algebraMap ℚ_[p] ℂ_[p]) =
      shortWeierstrassCurve (A_Z : ℂ_[p]) (B_Z : ℂ_[p]) := by
    ext <;> simp [E_int_p, E_int, shortWeierstrassCurve]
  have hEll_cp : (shortWeierstrassCurve (A_Z : ℂ_[p]) (B_Z : ℂ_[p])).IsElliptic := by
    rw [← hE_int_cp_eq]; infer_instance
  have hj_cp_eq : (shortWeierstrassCurve (A_Z : ℂ_[p]) (B_Z : ℂ_[p])).j =
      algebraMap ℚ_[p] ℂ_[p] E_int_p.j :=
    (weierstrass_j_congr hE_int_cp_eq.symm).trans (WeierstrassCurve.map_j _ _)
  have hJ_cp : 1 < ‖(shortWeierstrassCurve (A_Z : ℂ_[p]) (B_Z : ℂ_[p])).j‖ := by
    rw [hj_cp_eq, norm_algebraMap']; exact hJ_p
  have hJ_map : 1 < ‖(E_int_p.map (algebraMap ℚ_[p] ℂ_[p])).j‖ := by
    rw [WeierstrassCurve.map_j, norm_algebraMap']; exact hJ_p
  have hJi_alg : 1 < ‖algebraMap ℚ_[p] ℂ_[p] E_int_p.j‖ := by rwa [norm_algebraMap']
  have hq_alg : tatePeriodOf hJi_alg = q_cp :=
    (map_tatePeriodOf (algebraMap ℚ_[p] ℂ_[p]) (algebraMap_isometry ℚ_[p] ℂ_[p]) hJ_p).symm
  have hq_map_eq : tatePeriodOf hJ_map = q_cp := by
    rw [← hq_alg]
    exact ((tatePeriodOf_eq_iff hJ_map (tatePeriodOf_norm_pos hJi_alg)
      (tatePeriodOf_norm_lt_one hJi_alg)).mpr
      ((tateWeierstrassCurve_tatePeriodOf_j hJi_alg).trans
        (WeierstrassCurve.map_j _ _).symm)).symm
  have hq_period_cp : tatePeriodOf hJ_cp = q_cp := by
    rw [← hq_alg]
    exact ((tatePeriodOf_eq_iff hJ_cp (tatePeriodOf_norm_pos hJi_alg)
      (tatePeriodOf_norm_lt_one hJi_alg)).mpr
      ((tateWeierstrassCurve_tatePeriodOf_j hJi_alg).trans hj_cp_eq.symm)).symm
  have hu_scale_cp : (u_cp : ℂ_[p]) ^ 2 =
      tateScalingSq (shortWeierstrassCurve (A_Z : ℂ_[p]) (B_Z : ℂ_[p])) hJ_cp := by
    have hm := map_tateScalingSq (algebraMap ℚ_[p] ℂ_[p]) (algebraMap_isometry ℚ_[p] ℂ_[p])
      E_int_p hJ_p
    dsimp only at hm; dsimp only [u_cp, Units.val_mk0]; rw [hu_cp_sq]; dsimp only [s_W]
    rw [hm]; unfold tateScalingSq
    have hc4_eq : (E_int_p.map (algebraMap ℚ_[p] ℂ_[p])).c₄ =
        (shortWeierstrassCurve (A_Z : ℂ_[p]) (B_Z : ℂ_[p])).c₄ := by rw [hE_int_cp_eq]
    have hc6_eq : (E_int_p.map (algebraMap ℚ_[p] ℂ_[p])).c₆ =
        (shortWeierstrassCurve (A_Z : ℂ_[p]) (B_Z : ℂ_[p])).c₆ := by rw [hE_int_cp_eq]
    rw [hq_period_cp, hq_map_eq, hc4_eq, hc6_eq]
  obtain ⟨hAs_hom, hBs_hom⟩ := tateShortA_B_eq_homothety hJ_cp u_cp hu_scale_cp
  rw [hq_period_cp] at hAs_hom hBs_hom
  let ι_cp : qbar →ₐ[ℚ] ℂ_[p] := ((algebraMap (Qpbar p) ℂ_[p]).comp ι).toRatAlgHom
  obtain ⟨Ψ_int_short, Ψ, hΨ_def, hΨ_map_ι, hgrid_inj⟩ :=
    exists_shortIntegral_torsion_basis W hℓ hℓ_odd hq_cp0 hq_cp1
      u_cp ζ_cp q_rt_cp hζ_cp_pow hζ_cp_ne1 hqrt_cp_pow hAs_hom hBs_hom ι_cp
  obtain ⟨σ_trans, hσ_trans_rep⟩ :=
    exists_local_kummer_transvection_on_basis W hℓ hℓ_odd hℓ_ne_p ι hq_W_ne0 hℓ_not_dvd_val
      hu_qpbar_sq hζ_qp_pow hζ_qp_ne1 hy_q_pow hq_cp0 hq_cp1 rfl
      u_cp ζ_cp q_rt_cp rfl rfl rfl hζ_cp_pow hqrt_cp_pow hAs_hom hBs_hom
      Ψ_int_short Ψ hΨ_def hΨ_map_ι
  obtain ⟨σ_move, hσ_move⟩ :=
    exists_global_velu_non_borel_on_basis W hℓ hℓ_odd hℓ_ne_p hℓ_ge_exp hq_W_ne0 hnp_cast
      hq_cp0 hq_cp1 rfl u_cp ζ_cp q_rt_cp hζ_cp_pow hζ_cp_ne1 hqrt_cp_pow
      hAs_hom hBs_hom hL_exp ι_cp Ψ_int_short Ψ hΨ_def hΨ_map_ι hgrid_inj
  exact ⟨Ψ, sl2_of_transvection_and_move hℓ_ge5 Ψ hσ_trans_rep hσ_move⟩

end GlobalTorsionAndOpenImage

end GlobalMultiplicativeOpenImage

end TruthMines.MultiplicativeBsdRegulator

end
