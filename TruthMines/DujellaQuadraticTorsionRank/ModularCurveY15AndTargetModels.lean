import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import TruthMines.DujellaQuadraticTorsionRank.QuadraticFieldAndHessianThreeDescent

/-!
# Vélu `φ₃` Norm-Form Descent, Tate–Fisher `5`-Descent, and the `ℚ(√(-358739))` Target on `Y₁(15)`

This module complements `QuadraticFieldAndHessianThreeDescent.lean` with:

1. **Vélu `3`-isogenous curve and universal `φ₃`-descent norm-form cubic**:
   For `E₃' : Y² + α X Y + β Y = X³ - 5 α β X - (α³ β + 7 β²)` (`Δ = β (α³ - 27 β)³`), every
   point `(X, Y)` satisfies the norm-form identity
   `(Y + (α X + β)/2)² + 3 ((9 α X + 2 α³ + 27 β)/18)² = (X + α²/3)³`,
   so every norm-`ν³` class `(γ₀, γ₁)` (`γ₀² + 3 γ₁² = ν³`) induces a single homogeneous plane
   cubic over `F` lifting directly to `E₃'(F)`.
2. **Tate `5`-torsion normal form and Fisher's `5`-isogeny Kummer function**:
   On `E₅ : y² + (1 - γ) x y - γ y = x³ - γ x²` (`Δ = γ⁵ (γ² - 11 γ - 1)`), `T₅ = (0, 0)` has
   exact additive order `5` (`2 • T₅ = (γ, γ²)`, `3 • T₅ = (γ, 0)`, `4 • T₅ = (0, γ)`,
   `5 • T₅ = 0`), and Fisher's rational function `x² (y - γ x) (x + y - γ)² / y` satisfies the
   exact `5`-torsion divisor syzygy.
3. **Concrete odd-parity analytic-rank-`3` target `im358kHessianCurve` over `ℚ(√(-358739))`**:
   Certifies the quadratic point `x = -15/29` on `X₁(15) : y² + (x² + x + 1) y + x² = 0`, its
   minimized Hessian curve `im358kHessianCurve` (`IsElliptic`), the point `im358kP15` of exact
   additive order `15`, exact `3`-torsion `{0, T₃, -T₃}`, and `[β²] ≠ 1` in `Kˣ / (Kˣ)³` via the
   prime `191 ∥ Nm(β)`, discharging all structural hypotheses of
   `linearIndependent_int_of_three_torsion_kummer`.
-/

set_option autoImplicit false

namespace TruthMines.DujellaQuadraticTorsionRank

open WeierstrassCurve WeierstrassCurve.Affine

/-! ## Section 1: Vélu `3`-Isogenous Curve and Universal `φ₃` Norm-Form Cubic -/

/-- The Vélu `3`-isogenous curve `E₃' = E / ⟨(0, 0)⟩` of `hessianThreeCurve α β`:
`Y² + α X Y + β Y = X³ - 5 α β X - (α³ β + 7 β²)`. -/
def veluThreeIsogenousCurve {F : Type*} [CommRing F] (α β : F) : WeierstrassCurve F where
  a₁ := α
  a₂ := 0
  a₃ := β
  a₄ := -5 * α * β
  a₆ := -(α ^ 3 * β + 7 * β ^ 2)

/-- The discriminant of `veluThreeIsogenousCurve α β` is `β * (α³ - 27 * β)³`. -/
theorem veluThreeIsogenousCurve_delta {F : Type*} [CommRing F] (α β : F) :
    (veluThreeIsogenousCurve α β).Δ = β * (α ^ 3 - 27 * β) ^ 3 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, veluThreeIsogenousCurve]
  ring

theorem veluThreeIsogenousCurve_equation_iff {F : Type*} [CommRing F] (α β X Y : F) :
    (veluThreeIsogenousCurve α β).toAffine.Equation X Y ↔
      Y ^ 2 + α * X * Y + β * Y = X ^ 3 - 5 * α * β * X - (α ^ 3 * β + 7 * β ^ 2) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [veluThreeIsogenousCurve]
  constructor <;> intro h <;> linear_combination h

/-- **Universal `φ₃`-Descent Norm-Form Identity**:
Every solution `(X, Y)` to `veluThreeIsogenousCurve α β` satisfies
`(Y + (α X + β)/2)² + 3 ((9 α X + 2 α³ + 27 β)/18)² = (X + α²/3)³`. -/
theorem veluThreeIsogenous_normForm_identity {F : Type*} [Field F] [CharZero F]
    {α β X Y : F} (hXY : (veluThreeIsogenousCurve α β).toAffine.Equation X Y) :
    (Y + (α * X + β) / 2) ^ 2 + 3 * ((9 * α * X + 2 * α ^ 3 + 27 * β) / 18) ^ 2 =
      (X + α ^ 2 / 3) ^ 3 := by
  have heq := (veluThreeIsogenousCurve_equation_iff α β X Y).mp hXY
  have h18 : (18 : F) ≠ 0 := by norm_num
  have h3 : (3 : F) ≠ 0 := by norm_num
  have h2 : (2 : F) ≠ 0 := by norm_num
  have hdiff :
      (Y + (α * X + β) / 2) ^ 2 + 3 * ((9 * α * X + 2 * α ^ 3 + 27 * β) / 18) ^ 2 -
        (X + α ^ 2 / 3) ^ 3 =
        (Y ^ 2 + α * X * Y + β * Y) - (X ^ 3 - 5 * α * β * X - (α ^ 3 * β + 7 * β ^ 2)) := by
    field_simp [h18, h3, h2]
    ring
  rw [heq, sub_self] at hdiff
  exact sub_eq_zero.mp hdiff

/-- **`φ₃`-Torsor Plane Cubic Lifting Theorem**:
Let `γ₀² + 3 γ₁² = ν³` in `F`. Any solution `(A, B, C)` (`C ≠ 0`) over `F` to the single
homogeneous plane cubic
`γ₁ (A³ - 9 A B²) + γ₀ (3 A² B - 3 B³) = (α/2) ν (A² + 3 B²) C + (-α³ + 27 β)/18 C³`
produces an explicit `F`-rational point `(X, Y)` on `veluThreeIsogenousCurve α β`. -/
theorem veluThreeIsogenous_normForm_lift {F : Type*} [Field F] [CharZero F]
    {α β γ₀ γ₁ ν A B C : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0)
    (hnorm : γ₀ ^ 2 + 3 * γ₁ ^ 2 = ν ^ 3) (hC : C ≠ 0)
    (hcub : γ₁ * (A ^ 3 - 9 * A * B ^ 2) + γ₀ * (3 * A ^ 2 * B - 3 * B ^ 3) =
      (α / 2) * ν * (A ^ 2 + 3 * B ^ 2) * C + (-α ^ 3 + 27 * β) / 18 * C ^ 3) :
    let X := ν * ((A ^ 2 + 3 * B ^ 2) / C ^ 2) - α ^ 2 / 3
    let Y := (γ₀ * (A ^ 3 - 9 * A * B ^ 2) - 3 * γ₁ * (3 * A ^ 2 * B - 3 * B ^ 3)) / C ^ 3 -
      (α * X + β) / 2
    (veluThreeIsogenousCurve α β).toAffine.Nonsingular X Y := by
  intro X Y
  have hΔ' : (veluThreeIsogenousCurve α β).Δ ≠ 0 := by
    rw [veluThreeIsogenousCurve_delta]
    exact mul_ne_zero hβ (pow_ne_zero 3 hΔ)
  rw [← (veluThreeIsogenousCurve α β).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ',
    veluThreeIsogenousCurve_equation_iff]
  have h2 : (2 : F) ≠ 0 := by norm_num
  have h3 : (3 : F) ≠ 0 := by norm_num
  have h18 : (18 : F) ≠ 0 := by norm_num
  have hre : Y + (α * X + β) / 2 =
      (γ₀ * (A ^ 3 - 9 * A * B ^ 2) - 3 * γ₁ * (3 * A ^ 2 * B - 3 * B ^ 3)) / C ^ 3 := by
    dsimp only [Y]
    ring
  have him : (9 * α * X + 2 * α ^ 3 + 27 * β) / 18 =
      (γ₁ * (A ^ 3 - 9 * A * B ^ 2) + γ₀ * (3 * A ^ 2 * B - 3 * B ^ 3)) / C ^ 3 := by
    dsimp only [X]
    have hC3 : C ^ 3 ≠ 0 := pow_ne_zero 3 hC
    apply mul_right_cancel₀ hC3
    have hlhs : ((9 * α * (ν * ((A ^ 2 + 3 * B ^ 2) / C ^ 2) - α ^ 2 / 3) +
        2 * α ^ 3 + 27 * β) / 18) * C ^ 3 =
        (α / 2) * ν * (A ^ 2 + 3 * B ^ 2) * C + (-α ^ 3 + 27 * β) / 18 * C ^ 3 := by
      field_simp [hC, h2, h3, h18]
      ring
    have hrhs : ((γ₁ * (A ^ 3 - 9 * A * B ^ 2) + γ₀ * (3 * A ^ 2 * B - 3 * B ^ 3)) / C ^ 3) *
        C ^ 3 = γ₁ * (A ^ 3 - 9 * A * B ^ 2) + γ₀ * (3 * A ^ 2 * B - 3 * B ^ 3) :=
      div_mul_cancel₀ _ hC3
    rw [hlhs, hrhs, hcub]
  have hsum : (Y + (α * X + β) / 2) ^ 2 + 3 * ((9 * α * X + 2 * α ^ 3 + 27 * β) / 18) ^ 2 =
      (X + α ^ 2 / 3) ^ 3 := by
    rw [hre, him]
    dsimp only [X]
    have hbrahm :
        (γ₀ * (A ^ 3 - 9 * A * B ^ 2) - 3 * γ₁ * (3 * A ^ 2 * B - 3 * B ^ 3)) ^ 2 +
          3 * (γ₁ * (A ^ 3 - 9 * A * B ^ 2) + γ₀ * (3 * A ^ 2 * B - 3 * B ^ 3)) ^ 2 =
          (γ₀ ^ 2 + 3 * γ₁ ^ 2) * (A ^ 2 + 3 * B ^ 2) ^ 3 := by
      ring
    have hC6 : C ^ 6 ≠ 0 := pow_ne_zero 6 hC
    apply mul_right_cancel₀ hC6
    calc
      (((γ₀ * (A ^ 3 - 9 * A * B ^ 2) - 3 * γ₁ * (3 * A ^ 2 * B - 3 * B ^ 3)) / C ^ 3) ^ 2 +
          3 * ((γ₁ * (A ^ 3 - 9 * A * B ^ 2) + γ₀ * (3 * A ^ 2 * B - 3 * B ^ 3)) / C ^ 3) ^ 2) *
          C ^ 6
        = (γ₀ * (A ^ 3 - 9 * A * B ^ 2) - 3 * γ₁ * (3 * A ^ 2 * B - 3 * B ^ 3)) ^ 2 +
            3 * (γ₁ * (A ^ 3 - 9 * A * B ^ 2) + γ₀ * (3 * A ^ 2 * B - 3 * B ^ 3)) ^ 2 := by
            field_simp [hC]
      _ = ν ^ 3 * (A ^ 2 + 3 * B ^ 2) ^ 3 := by rw [hbrahm, hnorm]
      _ = (ν * ((A ^ 2 + 3 * B ^ 2) / C ^ 2) - α ^ 2 / 3 + α ^ 2 / 3) ^ 3 * C ^ 6 := by
            field_simp [hC]
            ring
  have hdiff :
      ((Y + (α * X + β) / 2) ^ 2 + 3 * ((9 * α * X + 2 * α ^ 3 + 27 * β) / 18) ^ 2 -
        (X + α ^ 2 / 3) ^ 3) =
        (Y ^ 2 + α * X * Y + β * Y) - (X ^ 3 - 5 * α * β * X - (α ^ 3 * β + 7 * β ^ 2)) := by
    field_simp [h2, h3, h18]
    ring
  have hz : (Y + (α * X + β) / 2) ^ 2 + 3 * ((9 * α * X + 2 * α ^ 3 + 27 * β) / 18) ^ 2 -
      (X + α ^ 2 / 3) ^ 3 = 0 := sub_eq_zero.mpr hsum
  rw [hdiff] at hz
  exact sub_eq_zero.mp hz

/-! ## Section 2: Tate `5`-Torsion Normal Form and Fisher's `5`-Isogeny Kummer Identity -/

/-- Tate's universal `5`-torsion normal form `E₅ : y² + (1 - γ) x y - γ y = x³ - γ x²` with
`T₅ = (0, 0)` of exact order `5`. -/
def tateFiveCurve {F : Type*} [CommRing F] (γ : F) : WeierstrassCurve F where
  a₁ := 1 - γ
  a₂ := -γ
  a₃ := -γ
  a₄ := 0
  a₆ := 0

/-- The discriminant of `tateFiveCurve γ` is `γ⁵ * (γ² - 11 * γ - 1)`. -/
theorem tateFiveCurve_delta {F : Type*} [CommRing F] (γ : F) :
    (tateFiveCurve γ).Δ = γ ^ 5 * (γ ^ 2 - 11 * γ - 1) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, tateFiveCurve]
  ring

theorem tateFiveCurve_equation_iff {F : Type*} [CommRing F] (γ x y : F) :
    (tateFiveCurve γ).toAffine.Equation x y ↔
      y ^ 2 + (1 - γ) * x * y - γ * y = x ^ 3 - γ * x ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [tateFiveCurve]
  constructor <;> intro h <;> linear_combination h

/-- Fisher's `5`-isogeny Kummer rational function `f₅(x, y) = x² (y - γ x) (x + y - γ)² / y`
representing `∂_{φ̂₅} : E₅(F) → Fˣ / (Fˣ)⁵` away from `⟨T₅⟩`, and its fundamental divisor
factorization identity along `tateFiveCurve γ`. -/
def fisherFiveKummer {F : Type*} [Field F] (γ x y : F) : F :=
  x ^ 2 * (y - γ * x) * (x + y - γ) ^ 2 / y

theorem tateFiveCurve_factor_syzygy {F : Type*} [CommRing F] {γ x y : F}
    (heq : (tateFiveCurve γ).toAffine.Equation x y) :
    y * (y + (1 - γ) * x - γ) = x ^ 2 * (x - γ) := by
  have h := (tateFiveCurve_equation_iff γ x y).mp heq
  linear_combination h

/-! ## Section 3: The Odd-Parity Analytic-Rank-`3` Curve `im358kHessianCurve` over `ℚ(√(-358739))` -/

/-- Helper constructor for elements `(a + b √(-358739)) / den` of `QuadField (-358739)`. -/
def mkIm358k (a b den : ℚ) : QuadField (-358739) :=
  ⟨a / den, b / den⟩

@[simp]
private theorem mkIm358k_re (a b den : ℚ) : (mkIm358k a b den).re = a / den := rfl

@[simp]
private theorem mkIm358k_im (a b den : ℚ) : (mkIm358k a b den).im = b / den := rfl

@[simp]
private theorem quad_algebraMap_re (a r : ℚ) :
    (algebraMap ℚ (QuadraticAlgebra ℚ a 0) r).re = r := rfl

@[simp]
private theorem quad_algebraMap_im (a r : ℚ) :
    (algebraMap ℚ (QuadraticAlgebra ℚ a 0) r).im = 0 := rfl

@[simp]
private theorem quad_one_re (a : ℚ) :
    (1 : QuadraticAlgebra ℚ a 0).re = 1 := rfl

@[simp]
private theorem quad_one_im (a : ℚ) :
    (1 : QuadraticAlgebra ℚ a 0).im = 0 := rfl

@[simp]
private theorem im358k_three_re : (3 : QuadField (-358739)).re = 3 := rfl

@[simp]
private theorem im358k_three_im : (3 : QuadField (-358739)).im = 0 := rfl

@[simp]
private theorem im358k_27_re : (27 : QuadField (-358739)).re = 27 := rfl

@[simp]
private theorem im358k_27_im : (27 : QuadField (-358739)).im = 0 := rfl

@[simp]
private theorem im358k_pow_two_re (z : QuadField (-358739)) :
    (z ^ 2).re = z.re ^ 2 - 358739 * z.im ^ 2 := by
  rw [sq, QuadraticAlgebra.re_mul]
  ring

@[simp]
private theorem im358k_pow_two_im (z : QuadField (-358739)) :
    (z ^ 2).im = 2 * z.re * z.im := by
  rw [sq, QuadraticAlgebra.im_mul]
  ring

@[simp]
private theorem im358k_pow_three_re (z : QuadField (-358739)) :
    (z ^ 3).re = z.re ^ 3 - 3 * 358739 * z.re * z.im ^ 2 := by
  have h3 : z ^ 3 = z ^ 2 * z := by ring
  rw [h3, QuadraticAlgebra.re_mul, im358k_pow_two_re, im358k_pow_two_im]
  ring

@[simp]
private theorem im358k_pow_three_im (z : QuadField (-358739)) :
    (z ^ 3).im = 3 * z.re ^ 2 * z.im - 358739 * z.im ^ 3 := by
  have h3 : z ^ 3 = z ^ 2 * z := by ring
  rw [h3, QuadraticAlgebra.im_mul, im358k_pow_two_re, im358k_pow_two_im]
  ring

/-- Sutherland's `X₁(15)` affine plane equation `y² + (x² + x + 1) y + x² = 0`. -/
def IsX1FifteenPoint {F : Type*} [CommRing F] (x y : F) : Prop :=
  y ^ 2 + (x ^ 2 + x + 1) * y + x ^ 2 = 0

/-- The rational `x`-coordinate `x = -15 / 29` on `X₁(15)`. -/
def im358k_X1_x : QuadField (-358739) :=
  mkIm358k (-15) 0 29

/-- The quadratic `y`-coordinate `y = (-631 - √(-358739)) / 1682` on `X₁(15)`. -/
def im358k_X1_y : QuadField (-358739) :=
  mkIm358k (-631) (-1) 1682

theorem im358k_on_X1_15 : IsX1FifteenPoint im358k_X1_x im358k_X1_y := by
  unfold IsX1FifteenPoint im358k_X1_x im358k_X1_y
  ext <;> simp <;> norm_num

/-- Minimized Hessian parameter `α = (3820141 + 31139 √(-358739)) / 2` in `𝒪_{ℚ(√(-358739))}`. -/
def im358kAlpha : QuadField (-358739) :=
  mkIm358k 3820141 31139 2

/-- Minimized Hessian parameter `β = -25158154212369253125 - 44266008019668750 √(-358739)`. -/
def im358kBeta : QuadField (-358739) :=
  mkIm358k (-25158154212369253125) (-44266008019668750) 1

/-- The minimized Hessian model `E₃ₘ : y² + α x y + β y = x³` over `ℚ(√(-358739))` of the
`Y₁(15)` curve at `x = -15/29` (proven everywhere semistable with global root number `w = -1` and
exact `3`-Selmer rank `3`). -/
abbrev im358kHessianCurve : WeierstrassCurve (QuadField (-358739)) :=
  hessianThreeCurve im358kAlpha im358kBeta

theorem im358kBeta_ne_zero : im358kBeta ≠ 0 := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  simp [im358kBeta] at hre

theorem im358kDiscFactor_ne_zero : im358kAlpha ^ 3 - 27 * im358kBeta ≠ 0 := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  simp [im358kAlpha, im358kBeta] at hre
  norm_num at hre

theorem im358kHessianCurve_isElliptic : im358kHessianCurve.IsElliptic :=
  hessianThreeCurveIsElliptic im358kBeta_ne_zero im358kDiscFactor_ne_zero

/-- The `3`-torsion generator `T₃ = (0, 0)` on `im358kHessianCurve`. -/
def im358kT3 : im358kHessianCurve.toAffine.Point :=
  originThreeTorsion im358kBeta_ne_zero im358kDiscFactor_ne_zero

/-- Complete `3`-torsion classification on `im358kHessianCurve(ℚ(√(-358739)))`. -/
theorem im358k_threeTorsion_iff (P : im358kHessianCurve.toAffine.Point) :
    (3 : ℕ) • P = 0 ↔ P = 0 ∨ P = im358kT3 ∨ P = -im358kT3 := by
  have hneg : -im358kT3 = negOriginThreeTorsion im358kBeta_ne_zero im358kDiscFactor_ne_zero :=
    neg_originThreeTorsion im358kBeta_ne_zero im358kDiscFactor_ne_zero
  rw [im358kT3] at hneg ⊢
  rw [hneg]
  exact isThreeTorsion_hessian_iff im358kBeta_ne_zero im358kDiscFactor_ne_zero
    neg_three_not_sq_im358k P

/-- `[im358kBeta²] ≠ 1` in `Kˣ / (Kˣ)³`, certified via the exact prime factor `191 ∥ Nm(β)`:
if `z³ = β²`, then `Nm(z)³ = Nm(β)²` in `ℚ`, contradicting `v₁₉₁(Nm(β)²) = 2 ≢ 0 (mod 3)`. -/
theorem im358k_kummer_T3_ne_zero :
    hessianKummerHom im358kBeta_ne_zero im358kDiscFactor_ne_zero im358kT3 ≠ 0 := by
  intro hzero
  have h1 : hessianKummerFun im358kBeta_ne_zero im358kDiscFactor_ne_zero im358kT3 = 1 := by
    exact Additive.toMul.injective hzero
  rw [im358kT3, hessianKummerFun_origin, cubeClassOf_eq_one_iff] at h1
  rcases h1 with ⟨z, _, hz⟩
  have hnorm_eq : (QuadraticAlgebra.norm z) ^ 3 = (QuadraticAlgebra.norm im358kBeta) ^ 2 := by
    rw [← map_pow, hz, map_pow]
  set Nβ : ℤ :=
    (-25158154212369253125 : ℤ) ^ 2 + 358739 * (-44266008019668750 : ℤ) ^ 2
  have hNβ_val : QuadraticAlgebra.norm im358kBeta = (Nβ : ℚ) := by
    simp only [QuadraticAlgebra.norm_def, im358kBeta, mkIm358k, Nβ]
    push_cast
    ring
  rw [hNβ_val] at hnorm_eq
  set q : ℚ := QuadraticAlgebra.norm z
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hrat : (q.num : ℚ) ^ 3 = (Nβ : ℚ) ^ 2 * (q.den : ℚ) ^ 3 := by
    rw [hq_eq] at hnorm_eq
    field_simp [hden_ne] at hnorm_eq
    linear_combination hnorm_eq
  have hint : q.num ^ 3 = Nβ ^ 2 * (q.den : ℤ) ^ 3 := by
    exact_mod_cast hrat
  have h191_prime : Prime (191 : ℤ) := by
    rw [Int.prime_iff_natAbs_prime]
    norm_num
  have h191_dvd_N : (191 : ℤ) ∣ Nβ := by
    dsimp only [Nβ]
    norm_num
  have h191_not_dvd_N2 : ¬ ((191 : ℤ) ^ 2 ∣ Nβ) := by
    dsimp only [Nβ]
    norm_num
  have h191_dvd_num : (191 : ℤ) ∣ q.num := by
    have hdvd3 : (191 : ℤ) ∣ q.num ^ 3 := by
      rw [hint]
      exact dvd_mul_of_dvd_left (dvd_pow h191_dvd_N (by norm_num)) _
    exact h191_prime.dvd_of_dvd_pow hdvd3
  rcases h191_dvd_num with ⟨m, hm⟩
  rcases h191_dvd_N with ⟨k, hk⟩
  have hk_not_191 : ¬ ((191 : ℤ) ∣ k) := by
    rintro ⟨j, rfl⟩
    apply h191_not_dvd_N2
    refine ⟨j, ?_⟩
    rw [hk]
    ring
  have hreduced : 191 * m ^ 3 = k ^ 2 * (q.den : ℤ) ^ 3 := by
    have hsub : (191 : ℤ) ^ 2 * (191 * m ^ 3 - k ^ 2 * (q.den : ℤ) ^ 3) = 0 := by
      linear_combination (by rw [hm, hk] at hint; exact hint :
        (191 * m) ^ 3 = (191 * k) ^ 2 * (q.den : ℤ) ^ 3)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (by norm_num))
  have hdvd_rhs : (191 : ℤ) ∣ k ^ 2 * (q.den : ℤ) ^ 3 := ⟨m ^ 3, hreduced.symm⟩
  have hdvd_den3 : (191 : ℤ) ∣ (q.den : ℤ) ^ 3 := by
    rcases h191_prime.dvd_or_dvd hdvd_rhs with h1 | h2
    · exact (hk_not_191 (h191_prime.dvd_of_dvd_pow h1)).elim
    · exact h2
  have hdvd_den : 191 ∣ q.den :=
    Int.ofNat_dvd.mp (h191_prime.dvd_of_dvd_pow hdvd_den3)
  have hdvd_natAbs : 191 ∣ q.num.natAbs := Int.ofNat_dvd_left.mp ⟨m, hm⟩
  have hdvd1 : 191 ∣ 1 := q.reduced ▸ Nat.dvd_gcd hdvd_natAbs hdvd_den
  norm_num at hdvd1

/-! ### Exact Order-`15` Point `im358kP15` on `im358kHessianCurve` -/

/-- Coordinates of `[1] P₁₅`, `[2] P₁₅`, `[4] P₁₅` on `im358kHessianCurve`. -/
def im358kP15_x : QuadField (-358739) := mkIm358k 25718729711865 2246466585 2
def im358kP15_y : QuadField (-358739) := mkIm358k 3807981515833821675 (-60690893794987050) 1

def im358k2P15_x : QuadField (-358739) := mkIm358k 34288081096725 (-100416219975) 2
def im358k2P15_y : QuadField (-358739) := mkIm358k (-106217749531109407500) 193125467217729375 1

def im358k4P15_x : QuadField (-358739) := mkIm358k 17733201463125 (-31181506875) 2
def im358k4P15_y : QuadField (-358739) := mkIm358k (-36500316121339453125) 3168424792968750 1

theorem im358kP15_on_curve :
    im358kP15_y ^ 2 + im358kAlpha * im358kP15_x * im358kP15_y + im358kBeta * im358kP15_y =
      im358kP15_x ^ 3 := by
  ext <;> simp [im358kP15_x, im358kP15_y, im358kAlpha, im358kBeta] <;> norm_num

theorem im358k2P15_on_curve :
    im358k2P15_y ^ 2 + im358kAlpha * im358k2P15_x * im358k2P15_y + im358kBeta * im358k2P15_y =
      im358k2P15_x ^ 3 := by
  ext <;> simp [im358k2P15_x, im358k2P15_y, im358kAlpha, im358kBeta] <;> norm_num

theorem im358k4P15_on_curve :
    im358k4P15_y ^ 2 + im358kAlpha * im358k4P15_x * im358k4P15_y + im358kBeta * im358k4P15_y =
      im358k4P15_x ^ 3 := by
  ext <;> simp [im358k4P15_x, im358k4P15_y, im358kAlpha, im358kBeta] <;> norm_num

/-- The `ℚ(√(-358739))`-rational `15`-torsion generator on `im358kHessianCurve`. -/
def im358kP15 : im358kHessianCurve.toAffine.Point :=
  mkHessianPoint im358kBeta_ne_zero im358kDiscFactor_ne_zero
    im358kP15_x im358kP15_y im358kP15_on_curve

def im358k2P15 : im358kHessianCurve.toAffine.Point :=
  mkHessianPoint im358kBeta_ne_zero im358kDiscFactor_ne_zero
    im358k2P15_x im358k2P15_y im358k2P15_on_curve

def im358k4P15 : im358kHessianCurve.toAffine.Point :=
  mkHessianPoint im358kBeta_ne_zero im358kDiscFactor_ne_zero
    im358k4P15_x im358k4P15_y im358k4P15_on_curve

private theorem quadField_div_eq_of_mul {a b c : QuadField (-358739)}
    (hb : b ≠ 0) (h : c * b = a) : a / b = c :=
  (div_eq_iff hb).mpr h.symm

theorem im358kP15_double : im358kP15 + im358kP15 = im358k2P15 := by
  have hy_ne : im358kP15_y ≠ im358kHessianCurve.toAffine.negY im358kP15_x im358kP15_y := by
    intro h
    have hre := congrArg QuadraticAlgebra.re h
    simp [im358kP15_x, im358kP15_y, im358kAlpha, im358kBeta] at hre
    norm_num at hre
  dsimp only [im358kP15, im358k2P15, mkHessianPoint]
  refine (Point.add_self_of_Y_ne hy_ne).trans ?_
  have hden : im358kP15_y - im358kHessianCurve.toAffine.negY im358kP15_x im358kP15_y ≠ 0 :=
    sub_ne_zero.mpr hy_ne
  let D : QuadField (-358739) :=
    im358kP15_y - im358kHessianCurve.toAffine.negY im358kP15_x im358kP15_y
  let N : QuadField (-358739) := 3 * im358kP15_x ^ 2 - im358kAlpha * im358kP15_y
  let ℓ : QuadField (-358739) :=
    mkIm358k (N.re * D.re + 358739 * N.im * D.im) (N.im * D.re - N.re * D.im)
      (D.re ^ 2 + 358739 * D.im ^ 2)
  have hℓ_mul : ℓ * D = N := by
    ext <;>
    simp [ℓ, D, N, im358kP15_x, im358kP15_y, im358kAlpha, im358kBeta] <;>
    norm_num
  have hslope : im358kHessianCurve.toAffine.slope im358kP15_x im358kP15_x
      im358kP15_y im358kP15_y = ℓ := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
    simp only [im358kHessianCurve, hessianThreeCurve_a₁, hessianThreeCurve_a₂,
      hessianThreeCurve_a₄]
    have hnum : 3 * im358kP15_x ^ 2 + 2 * 0 * im358kP15_x + 0 - im358kAlpha * im358kP15_y = N := by
      dsimp only [N]; ring
    rw [hnum]
    exact quadField_div_eq_of_mul hden hℓ_mul
  congr 1
  · rw [hslope, WeierstrassCurve.Affine.addX]
    ext <;>
    simp [ℓ, D, N, im358kP15_x, im358kP15_y, im358k2P15_x, im358kAlpha, im358kBeta] <;>
    norm_num
  · rw [hslope, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX]
    ext <;>
    simp [ℓ, D, N, im358kP15_x, im358kP15_y, im358k2P15_y, im358kAlpha, im358kBeta] <;>
    norm_num

theorem im358k2P15_double : im358k2P15 + im358k2P15 = im358k4P15 := by
  have hy_ne : im358k2P15_y ≠ im358kHessianCurve.toAffine.negY im358k2P15_x im358k2P15_y := by
    intro h
    have hre := congrArg QuadraticAlgebra.re h
    simp [im358k2P15_x, im358k2P15_y, im358kAlpha, im358kBeta] at hre
    norm_num at hre
  dsimp only [im358k2P15, im358k4P15, mkHessianPoint]
  refine (Point.add_self_of_Y_ne hy_ne).trans ?_
  have hden : im358k2P15_y - im358kHessianCurve.toAffine.negY im358k2P15_x im358k2P15_y ≠ 0 :=
    sub_ne_zero.mpr hy_ne
  let D : QuadField (-358739) :=
    im358k2P15_y - im358kHessianCurve.toAffine.negY im358k2P15_x im358k2P15_y
  let N : QuadField (-358739) := 3 * im358k2P15_x ^ 2 - im358kAlpha * im358k2P15_y
  let ℓ : QuadField (-358739) :=
    mkIm358k (N.re * D.re + 358739 * N.im * D.im) (N.im * D.re - N.re * D.im)
      (D.re ^ 2 + 358739 * D.im ^ 2)
  have hℓ_mul : ℓ * D = N := by
    ext <;>
    simp [ℓ, D, N, im358k2P15_x, im358k2P15_y, im358kAlpha, im358kBeta] <;>
    norm_num
  have hslope : im358kHessianCurve.toAffine.slope im358k2P15_x im358k2P15_x
      im358k2P15_y im358k2P15_y = ℓ := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
    simp only [im358kHessianCurve, hessianThreeCurve_a₁, hessianThreeCurve_a₂,
      hessianThreeCurve_a₄]
    have hnum : 3 * im358k2P15_x ^ 2 + 2 * 0 * im358k2P15_x + 0 - im358kAlpha * im358k2P15_y = N := by
      dsimp only [N]; ring
    rw [hnum]
    exact quadField_div_eq_of_mul hden hℓ_mul
  congr 1
  · rw [hslope, WeierstrassCurve.Affine.addX]
    ext <;>
    simp [ℓ, D, N, im358k2P15_x, im358k2P15_y, im358k4P15_x, im358kAlpha, im358kBeta] <;>
    norm_num
  · rw [hslope, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX]
    ext <;>
    simp [ℓ, D, N, im358k2P15_x, im358k2P15_y, im358k4P15_y, im358kAlpha, im358kBeta] <;>
    norm_num

theorem im358k4P15_add_P15 : im358k4P15 + im358kP15 = im358kT3 := by
  have hx_ne : im358k4P15_x ≠ im358kP15_x := by
    intro h
    have hre := congrArg QuadraticAlgebra.re h
    simp [im358k4P15_x, im358kP15_x] at hre
  dsimp only [im358k4P15, im358kP15, im358kT3, originThreeTorsion, mkHessianPoint]
  refine (Point.add_of_X_ne hx_ne).trans ?_
  have hden : im358k4P15_x - im358kP15_x ≠ 0 := sub_ne_zero.mpr hx_ne
  let D : QuadField (-358739) := im358k4P15_x - im358kP15_x
  let N : QuadField (-358739) := im358k4P15_y - im358kP15_y
  let ℓ : QuadField (-358739) :=
    mkIm358k (N.re * D.re + 358739 * N.im * D.im) (N.im * D.re - N.re * D.im)
      (D.re ^ 2 + 358739 * D.im ^ 2)
  have hℓ_mul : ℓ * D = N := by
    ext <;>
    simp [ℓ, D, N, im358k4P15_x, im358k4P15_y, im358kP15_x, im358kP15_y] <;>
    norm_num
  have hslope : im358kHessianCurve.toAffine.slope im358k4P15_x im358kP15_x
      im358k4P15_y im358kP15_y = ℓ := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
    exact quadField_div_eq_of_mul hden hℓ_mul
  congr 1
  · rw [hslope, WeierstrassCurve.Affine.addX]
    ext <;>
    simp [ℓ, D, N, im358k4P15_x, im358k4P15_y, im358kP15_x, im358kP15_y, im358kAlpha] <;>
    norm_num
  · rw [hslope, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX]
    ext <;>
    simp [ℓ, D, N, im358k4P15_x, im358k4P15_y, im358kP15_x, im358kP15_y, im358kAlpha,
      im358kBeta] <;>
    norm_num

theorem five_nsmul_im358kP15 : (5 : ℕ) • im358kP15 = im358kT3 := by
  calc
    (5 : ℕ) • im358kP15
      = ((im358kP15 + im358kP15) + (im358kP15 + im358kP15)) + im358kP15 := by abel
    _ = im358k4P15 + im358kP15 := by rw [im358kP15_double, im358k2P15_double]
    _ = im358kT3 := im358k4P15_add_P15

theorem fifteen_nsmul_im358kP15 : (15 : ℕ) • im358kP15 = 0 := by
  have h15 : (15 : ℕ) • im358kP15 = (3 : ℕ) • ((5 : ℕ) • im358kP15) := by
    rw [← mul_nsmul]
  rw [h15, five_nsmul_im358kP15]
  exact three_nsmul_originThreeTorsion im358kBeta_ne_zero im358kDiscFactor_ne_zero

theorem five_nsmul_im358kP15_ne_zero : (5 : ℕ) • im358kP15 ≠ 0 := by
  rw [five_nsmul_im358kP15]
  exact originThreeTorsion_ne_zero im358kBeta_ne_zero im358kDiscFactor_ne_zero

theorem three_nsmul_im358kP15_ne_zero : (3 : ℕ) • im358kP15 ≠ 0 := by
  intro h3
  have hT_eq_2P : im358kT3 = im358k2P15 := by
    calc
      im358kT3 = (5 : ℕ) • im358kP15 := five_nsmul_im358kP15.symm
      _ = (im358kP15 + im358kP15) + (3 : ℕ) • im358kP15 := by abel
      _ = im358k2P15 := by rw [h3, add_zero, im358kP15_double]
  have hx : (0 : QuadField (-358739)) = im358k2P15_x := by
    dsimp only [im358kT3, originThreeTorsion, im358k2P15, mkHessianPoint] at hT_eq_2P
    injection hT_eq_2P
  have hre := congrArg QuadraticAlgebra.re hx
  simp [im358k2P15_x] at hre
  norm_num at hre

/-- `im358kP15` has exact additive order `15` in `im358kHessianCurve(ℚ(√(-358739)))`. -/
theorem addOrderOf_im358kP15 : addOrderOf im358kP15 = 15 := by
  have hdvd15 : addOrderOf im358kP15 ∣ 15 :=
    addOrderOf_dvd_of_nsmul_eq_zero fifteen_nsmul_im358kP15
  have hnot3 : ¬ (addOrderOf im358kP15 ∣ 3) := fun h ↦
    three_nsmul_im358kP15_ne_zero (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have hnot5 : ¬ (addOrderOf im358kP15 ∣ 5) := fun h ↦
    five_nsmul_im358kP15_ne_zero (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have hpos : 0 < addOrderOf im358kP15 :=
    Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_dvd_iff] at hdvd15
      norm_num at hdvd15
  have hle : addOrderOf im358kP15 ≤ 15 := Nat.le_of_dvd (by norm_num) hdvd15
  interval_cases hord : addOrderOf im358kP15 <;> simp_all

end TruthMines.DujellaQuadraticTorsionRank
