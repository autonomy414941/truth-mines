import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic Fields, Hessian Three-Descent Kummer Homomorphism, and Algebraic Rank Certification

This module develops the pure-kernel algebraic engine on Mathlib's `WeierstrassCurve F` and
`WeierstrassCurve.Affine.Point` for Deuring–Hessian `3`-isogeny descent and height-free
Mordell–Weil rank certification over quadratic number fields `ℚ(√d)`:

1. **Quadratic fields `QuadField d`**:
   `QuadField d := QuadraticAlgebra ℚ (d : ℚ) 0` carries Mathlib's `Field` structure whenever
   `d` is not a rational square, specialized unconditionally to `d = -358739` alongside a proof
   that `-3` is not a square in `QuadField (-358739)`.
2. **Hessian `3`-torsion Weierstrass curves `hessianThreeCurve α β`**:
   For `E : y² + α x y + β y = x³` with `Δ = β³ (α³ - 27 β) ≠ 0`, `T₃ = (0, 0)` and
   `-T₃ = (0, -β)` have exact order `3`, and whenever `-3` is not a square in `F`, the entire
   `3`-torsion subgroup `E(F)[3]` equals `{0, T₃, -T₃}`.
3. **Complete `φ̂₃`-Kummer group homomorphism `hessianKummerHom`**:
   Mapping `0 ↦ 1`, `(0, 0) ↦ [β²]`, `(0, -β) ↦ [β]`, and `(x, y) ↦ [y]` (`x ≠ 0`) into
   `Additive (Fˣ / (Fˣ)³)` defines a genuine `AddMonoidHom` on `(hessianThreeCurve α β).toAffine.Point`.
4. **Cubic torsor lifting and height-free `ℤ`-linear independence**:
   Rational points on the homogeneous cubic `δ V³ - α U V W - U³ - (β / δ) W³ = 0` lift to
   `E(F)` in Kummer class `[δ]`, and `𝔽₃`-linearly independent Kummer classes modulo `⟨[β]⟩`
   certify `ℤ`-linear independence in `E(F)` without canonical heights.
-/

set_option autoImplicit false

namespace TruthMines.DujellaQuadraticTorsionRank

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

/-! ## Section 1: Quadratic Fields `ℚ(√d)` and Non-Squareness of `-3` -/

/-- The quadratic extension `ℚ(√d)` realized as `QuadraticAlgebra ℚ (d : ℚ) 0`. -/
abbrev QuadField (d : ℤ) : Type :=
  QuadraticAlgebra ℚ (d : ℚ) 0

/-- Every negative integer `d < 0` is non-square in `ℚ`, making `QuadField d` a field. -/
theorem neg_int_not_rat_sq {d : ℤ} (hd : d < 0) :
    ∀ x : ℚ, x ^ 2 ≠ (d : ℚ) + 0 * x := by
  have hdq : (d : ℚ) < 0 := by exact_mod_cast hd
  intro x
  nlinarith [sq_nonneg x]

instance instFactIm358kNotSq : Fact (∀ x : ℚ, x ^ 2 ≠ ((-358739 : ℤ) : ℚ) + 0 * x) :=
  ⟨neg_int_not_rat_sq (by norm_num)⟩

/-- `-3` is not a square in `QuadField (-358739) = ℚ(√(-358739))`. -/
theorem neg_three_not_sq_im358k (z : QuadField (-358739)) :
    z ^ 2 ≠ (-3 : QuadField (-358739)) := by
  intro h
  have hre : (z ^ 2).re = (-3 : QuadField (-358739)).re := congrArg QuadraticAlgebra.re h
  have him : (z ^ 2).im = (-3 : QuadField (-358739)).im := congrArg QuadraticAlgebra.im h
  have hre_calc : (z ^ 2).re = z.re ^ 2 - 358739 * z.im ^ 2 := by
    rw [sq]
    simp [QuadraticAlgebra.re_mul]
    ring
  have him_calc : (z ^ 2).im = 2 * z.re * z.im := by
    rw [sq]
    simp [QuadraticAlgebra.im_mul]
    ring
  have hre_rhs : (-3 : QuadField (-358739)).re = -3 := rfl
  have him_rhs : (-3 : QuadField (-358739)).im = 0 := rfl
  rw [hre_calc, hre_rhs] at hre
  rw [him_calc, him_rhs] at him
  have hprod : z.re * z.im = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hzr | hzi
  · rw [hzr] at hre
    have hsq : z.im ^ 2 = (3 : ℚ) / 358739 := by linarith
    have hnum_den : (z.im.num : ℚ) ^ 2 * 358739 = 3 * (z.im.den : ℚ) ^ 2 := by
      have hz_eq : z.im = (z.im.num : ℚ) / (z.im.den : ℚ) := (Rat.num_div_den z.im).symm
      rw [hz_eq] at hsq
      have hden_ne : (z.im.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.im.den_nz
      field_simp [hden_ne] at hsq
      linarith
    have hint : z.im.num ^ 2 * 358739 = 3 * (z.im.den : ℤ) ^ 2 := by
      exact_mod_cast hnum_den
    have hdvd3_lhs : (3 : ℤ) ∣ z.im.num ^ 2 * 358739 := ⟨(z.im.den : ℤ) ^ 2, hint⟩
    have hprime3 : Prime (3 : ℤ) := Int.prime_three
    have hdvd_num : (3 : ℤ) ∣ z.im.num := by
      rcases hprime3.dvd_or_dvd hdvd3_lhs with h1 | h2
      · exact hprime3.dvd_of_dvd_pow h1
      · norm_num at h2
    rcases hdvd_num with ⟨m, hm⟩
    rw [hm] at hint
    have hden_sq : (z.im.den : ℤ) ^ 2 = 3 * (m ^ 2 * 358739) := by linarith
    have hdvd_den_z : (3 : ℤ) ∣ (z.im.den : ℤ) :=
      hprime3.dvd_of_dvd_pow ⟨m ^ 2 * 358739, hden_sq⟩
    have hdvd_den : 3 ∣ z.im.den := Int.ofNat_dvd.mp hdvd_den_z
    have hdvd_natAbs : 3 ∣ z.im.num.natAbs := Int.ofNat_dvd_left.mp ⟨m, hm⟩
    have hcop : Nat.Coprime z.im.num.natAbs z.im.den := z.im.reduced
    have hdvd1 : 3 ∣ 1 := hcop ▸ Nat.dvd_gcd hdvd_natAbs hdvd_den
    norm_num at hdvd1
  · rw [hzi] at hre
    nlinarith [sq_nonneg z.re]

/-! ## Section 2: Multiplicative Cube Classes `Fˣ / (Fˣ)³` -/

/-- The subgroup of third powers `{u : Fˣ | ∃ v : Fˣ, v ^ 3 = u}` inside `Fˣ`. -/
def cubeSubgroup (F : Type*) [CommMonoid F] : Subgroup Fˣ where
  carrier := {u : Fˣ | ∃ v : Fˣ, v ^ 3 = u}
  mul_mem' := by
    rintro a b ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u * v, mul_pow u v 3⟩
  one_mem' := ⟨1, one_pow 3⟩
  inv_mem' := by
    rintro a ⟨u, rfl⟩
    exact ⟨u⁻¹, inv_pow u 3⟩

/-- The multiplicative group `Fˣ / (Fˣ)³` of nonzero field elements modulo cubes. -/
abbrev CubeClass (F : Type*) [CommMonoid F] : Type _ :=
  Fˣ ⧸ cubeSubgroup F

/-- Project a nonzero field element `a ≠ 0` to its cube class in `Fˣ / (Fˣ)³`. -/
def cubeClassOf {F : Type*} [Field F] (a : F) (ha : a ≠ 0) : CubeClass F :=
  QuotientGroup.mk (Units.mk0 a ha)

theorem cubeClass_pow_three {F : Type*} [Field F] (c : CubeClass F) : c ^ 3 = 1 := by
  refine Quotient.inductionOn c fun u ↦ ?_
  change QuotientGroup.mk (u ^ 3) = 1
  rw [QuotientGroup.eq_one_iff]
  exact ⟨u, rfl⟩

theorem cubeClass_inv_eq_sq {F : Type*} [Field F] (c : CubeClass F) : c⁻¹ = c ^ 2 := by
  calc
    c⁻¹ = c⁻¹ * c ^ 3 := by rw [cubeClass_pow_three, mul_one]
    _ = c⁻¹ * (c * c ^ 2) := by congr 1; simp [pow_succ, mul_assoc]
    _ = (c⁻¹ * c) * c ^ 2 := by rw [mul_assoc]
    _ = c ^ 2 := by rw [inv_mul_cancel, one_mul]

theorem cubeClassOf_mul {F : Type*} [Field F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    cubeClassOf (a * b) (mul_ne_zero ha hb) = cubeClassOf a ha * cubeClassOf b hb := by
  unfold cubeClassOf
  rw [← QuotientGroup.mk_mul]
  congr 1
  ext
  simp

theorem cubeClassOf_cube {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    cubeClassOf (a ^ 3) (pow_ne_zero 3 ha) = 1 := by
  unfold cubeClassOf
  rw [QuotientGroup.eq_one_iff]
  refine ⟨Units.mk0 a ha, ?_⟩
  ext
  simp

theorem cubeClassOf_neg {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    cubeClassOf (-a) (neg_ne_zero.mpr ha) = cubeClassOf a ha := by
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hcube : (-1 : F) ^ 3 = -1 := by ring
  have h1 : cubeClassOf (-1 : F) hm1 = 1 := by
    have heq : cubeClassOf (-1 : F) hm1 = cubeClassOf ((-1 : F) ^ 3) (pow_ne_zero 3 hm1) := by
      congr 1
      exact hcube.symm
    rw [heq, cubeClassOf_cube hm1]
  have hmul : -a = (-1 : F) * a := by ring
  have hcc : cubeClassOf (-a) (neg_ne_zero.mpr ha) =
      cubeClassOf ((-1 : F) * a) (mul_ne_zero hm1 ha) := by
    congr 1
  rw [hcc, cubeClassOf_mul hm1 ha, h1, one_mul]

theorem cubeClassOf_eq_one_iff {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    cubeClassOf a ha = 1 ↔ ∃ r : F, r ≠ 0 ∧ r ^ 3 = a := by
  unfold cubeClassOf
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨(v : F), Units.ne_zero v, ?_⟩
    exact congrArg Units.val hv
  · rintro ⟨r, hr, rfl⟩
    refine ⟨Units.mk0 r hr, ?_⟩
    ext
    simp

/-- If `a * b * c ^ 3 = m ^ 3 * d` with `a, b, c, m, d ≠ 0`, then `[d] = [a] * [b]` in
`Fˣ / (Fˣ)³`. -/
theorem cubeClassOf_eq_mul_of_cube_rel {F : Type*} [Field F] {a b c m d : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hm : m ≠ 0) (hd : d ≠ 0)
    (hrel : a * b * c ^ 3 = m ^ 3 * d) :
    cubeClassOf d hd = cubeClassOf a ha * cubeClassOf b hb := by
  have hlhs_ne : a * b * c ^ 3 ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero 3 hc)
  have hrhs_ne : m ^ 3 * d ≠ 0 := mul_ne_zero (pow_ne_zero 3 hm) hd
  have hcc : cubeClassOf (a * b * c ^ 3) hlhs_ne = cubeClassOf (m ^ 3 * d) hrhs_ne := by
    unfold cubeClassOf
    congr 1
    ext
    exact hrel
  rw [cubeClassOf_mul (mul_ne_zero ha hb) (pow_ne_zero 3 hc), cubeClassOf_mul ha hb,
    cubeClassOf_cube hc, mul_one, cubeClassOf_mul (pow_ne_zero 3 hm) hd,
    cubeClassOf_cube hm, one_mul] at hcc
  exact hcc.symm

/-! ## Section 3: Hessian Three-Torsion Weierstrass Curve and Exact `3`-Torsion Subgroup -/

/-- The Hessian `3`-torsion Weierstrass curve `E : y² + α x y + β y = x³` with `T₃ = (0, 0)` of
order `3` and tangent line `y = 0` at `(0, 0)`. -/
def hessianThreeCurve {F : Type*} [CommRing F] (α β : F) : WeierstrassCurve F where
  a₁ := α
  a₂ := 0
  a₃ := β
  a₄ := 0
  a₆ := 0

@[simp] theorem hessianThreeCurve_a₁ {F : Type*} [CommRing F] (α β : F) :
    (hessianThreeCurve α β).a₁ = α := rfl
@[simp] theorem hessianThreeCurve_a₂ {F : Type*} [CommRing F] (α β : F) :
    (hessianThreeCurve α β).a₂ = 0 := rfl
@[simp] theorem hessianThreeCurve_a₃ {F : Type*} [CommRing F] (α β : F) :
    (hessianThreeCurve α β).a₃ = β := rfl
@[simp] theorem hessianThreeCurve_a₄ {F : Type*} [CommRing F] (α β : F) :
    (hessianThreeCurve α β).a₄ = 0 := rfl
@[simp] theorem hessianThreeCurve_a₆ {F : Type*} [CommRing F] (α β : F) :
    (hessianThreeCurve α β).a₆ = 0 := rfl

/-- The discriminant of `hessianThreeCurve α β` is `β³ * (α³ - 27 * β)`. -/
theorem hessianThreeCurve_delta {F : Type*} [CommRing F] (α β : F) :
    (hessianThreeCurve α β).Δ = β ^ 3 * (α ^ 3 - 27 * β) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, hessianThreeCurve]
  ring

theorem hessianThreeCurve_delta_ne_zero {F : Type*} [Field F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) :
    (hessianThreeCurve α β).Δ ≠ 0 := by
  rw [hessianThreeCurve_delta]
  exact mul_ne_zero (pow_ne_zero 3 hβ) hΔ

theorem hessianThreeCurveIsElliptic {F : Type*} [Field F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) :
    (hessianThreeCurve α β).IsElliptic :=
  ⟨Units.mk0 (hessianThreeCurve α β).Δ (hessianThreeCurve_delta_ne_zero hβ hΔ), rfl⟩

theorem hessianThreeCurve_equation_iff {F : Type*} [CommRing F] (α β x y : F) :
    (hessianThreeCurve α β).toAffine.Equation x y ↔
      y ^ 2 + α * x * y + β * y = x ^ 3 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [hessianThreeCurve_a₁, hessianThreeCurve_a₂, hessianThreeCurve_a₃,
    hessianThreeCurve_a₄, hessianThreeCurve_a₆]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

theorem hessianThreeCurve_nonsingular_iff {F : Type*} [Field F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) (x y : F) :
    (hessianThreeCurve α β).toAffine.Nonsingular x y ↔
      y ^ 2 + α * x * y + β * y = x ^ 3 := by
  rw [← (hessianThreeCurve α β).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    (hessianThreeCurve_delta_ne_zero hβ hΔ), hessianThreeCurve_equation_iff]

@[simp]
theorem hessianThreeCurve_negY {F : Type*} [CommRing F] (α β x y : F) :
    (hessianThreeCurve α β).toAffine.negY x y = -(y + α * x + β) := by
  simp only [WeierstrassCurve.Affine.negY, hessianThreeCurve_a₁, hessianThreeCurve_a₃]
  ring

/-- Construct an affine point on `hessianThreeCurve α β` from coordinates satisfying
`y² + α x y + β y = x³`. -/
def mkHessianPoint {F : Type*} [Field F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) (x y : F)
    (heq : y ^ 2 + α * x * y + β * y = x ^ 3) :
    (hessianThreeCurve α β).toAffine.Point :=
  .some x y ((hessianThreeCurve_nonsingular_iff hβ hΔ x y).mpr heq)

/-- The `3`-torsion point `T₃ = (0, 0)` on `hessianThreeCurve α β`. -/
def originThreeTorsion {F : Type*} [Field F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) :
    (hessianThreeCurve α β).toAffine.Point :=
  mkHessianPoint hβ hΔ 0 0 (by ring)

/-- The inverse `3`-torsion point `-T₃ = (0, -β)` on `hessianThreeCurve α β`. -/
def negOriginThreeTorsion {F : Type*} [Field F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) :
    (hessianThreeCurve α β).toAffine.Point :=
  mkHessianPoint hβ hΔ 0 (-β) (by ring)

theorem originThreeTorsion_ne_zero {F : Type*} [Field F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) :
    originThreeTorsion hβ hΔ ≠ 0 :=
  Point.some_ne_zero _

theorem negOriginThreeTorsion_ne_zero {F : Type*} [Field F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) :
    negOriginThreeTorsion hβ hΔ ≠ 0 :=
  Point.some_ne_zero _

theorem neg_originThreeTorsion {F : Type*} [Field F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) :
    -(originThreeTorsion hβ hΔ) = negOriginThreeTorsion hβ hΔ := by
  dsimp only [originThreeTorsion, negOriginThreeTorsion, mkHessianPoint]
  rw [Point.neg_some]
  congr 1
  simp

theorem originThreeTorsion_add_self {F : Type*} [Field F] [DecidableEq F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) :
    originThreeTorsion hβ hΔ + originThreeTorsion hβ hΔ = negOriginThreeTorsion hβ hΔ := by
  have hns : (hessianThreeCurve α β).toAffine.Nonsingular 0 0 :=
    (hessianThreeCurve_nonsingular_iff hβ hΔ 0 0).mpr (by ring)
  have hy_ne : (0 : F) ≠ (hessianThreeCurve α β).toAffine.negY 0 0 := by
    rw [hessianThreeCurve_negY]
    simpa using hβ
  change Point.some 0 0 hns + Point.some 0 0 hns = negOriginThreeTorsion hβ hΔ
  rw [Point.add_self_of_Y_ne hy_ne]
  dsimp only [negOriginThreeTorsion, mkHessianPoint]
  have hℓ : (hessianThreeCurve α β).toAffine.slope 0 0 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
    simp
  congr 1
  · simp [WeierstrassCurve.Affine.addX, hℓ]
  · simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, hℓ]

theorem three_nsmul_originThreeTorsion {F : Type*} [Field F] [DecidableEq F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) :
    (3 : ℕ) • originThreeTorsion hβ hΔ = 0 := by
  have h2 := originThreeTorsion_add_self hβ hΔ
  have hneg := neg_originThreeTorsion hβ hΔ
  calc
    (3 : ℕ) • originThreeTorsion hβ hΔ
      = (originThreeTorsion hβ hΔ + originThreeTorsion hβ hΔ) + originThreeTorsion hβ hΔ := by
          abel
    _ = -(originThreeTorsion hβ hΔ) + originThreeTorsion hβ hΔ := by rw [h2, ← hneg]
    _ = 0 := neg_add_cancel _

theorem point_of_x_eq_zero {F : Type*} [Field F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) {x y : F}
    (hns : (hessianThreeCurve α β).toAffine.Nonsingular x y) (hx : x = 0) :
    (Point.some x y hns : (hessianThreeCurve α β).toAffine.Point) = originThreeTorsion hβ hΔ ∨
      (Point.some x y hns : (hessianThreeCurve α β).toAffine.Point) =
        negOriginThreeTorsion hβ hΔ := by
  have heq := (hessianThreeCurve_nonsingular_iff hβ hΔ x y).mp hns
  subst hx
  have hfac : y * (y + β) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hfac with rfl | hyb
  · exact Or.inl rfl
  · have hy : y = -β := eq_neg_of_add_eq_zero_left hyb
    subst hy
    exact Or.inr rfl

theorem y_ne_zero_of_x_ne_zero {F : Type*} [Field F] {α β x y : F}
    (heq : y ^ 2 + α * x * y + β * y = x ^ 3) (hx : x ≠ 0) :
    y ≠ 0 := by
  intro hy
  rw [hy] at heq
  have hx3 : x ^ 3 = 0 := by linear_combination -heq
  exact hx (eq_zero_of_pow_eq_zero hx3)

/-- Complete `3`-torsion classification on `hessianThreeCurve α β`: whenever `-3` is not a square
in `F`, `E(F)[3] = {0, T₃, -T₃}`. -/
theorem isThreeTorsion_hessian_iff {F : Type*} [Field F] [DecidableEq F] [CharZero F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) (hno3 : ∀ z : F, z ^ 2 ≠ -3)
    (P : (hessianThreeCurve α β).toAffine.Point) :
    (3 : ℕ) • P = 0 ↔
      P = 0 ∨ P = originThreeTorsion hβ hΔ ∨ P = negOriginThreeTorsion hβ hΔ := by
  constructor
  · intro h3
    have h2 : P + P = -P := by
      have hsum : (P + P) + P = 0 := by simpa [ ← add_assoc ] using (by
        calc (P + P) + P = (3 : ℕ) • P := by abel
        _ = 0 := h3)
      exact eq_neg_of_add_eq_zero_left hsum
    rcases P with _ | ⟨x, y, hns⟩
    · exact Or.inl rfl
    · by_cases hx : x = 0
      · exact Or.inr (point_of_x_eq_zero hβ hΔ hns hx)
      · exfalso
        have hy_ne : y ≠ (hessianThreeCurve α β).toAffine.negY x y := by
          intro hyeq
          rw [Point.add_self_of_Y_eq hyeq] at h2
          exact Point.some_ne_zero _ (neg_eq_zero.mp h2.symm)
        have hden : 2 * y + α * x + β ≠ 0 := by
          intro hd
          apply hy_ne
          rw [hessianThreeCurve_negY]
          linear_combination hd
        have hadd := Point.add_self_of_Y_ne (W := (hessianThreeCurve α β).toAffine) (h₁ := hns) hy_ne
        rw [hadd, Point.neg_some] at h2
        have hx_eq :
            (hessianThreeCurve α β).toAffine.addX x x
              ((hessianThreeCurve α β).toAffine.slope x x y y) = x := by
          injection h2
        have hℓ :
            (hessianThreeCurve α β).toAffine.slope x x y y =
              (3 * x ^ 2 - α * y) / (2 * y + α * x + β) := by
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne, hessianThreeCurve_negY]
          simp only [hessianThreeCurve_a₁, hessianThreeCurve_a₂, hessianThreeCurve_a₄]
          congr 1 <;> ring
        have haddX :
            (hessianThreeCurve α β).toAffine.addX x x
              ((hessianThreeCurve α β).toAffine.slope x x y y) =
              ((3 * x ^ 2 - α * y) / (2 * y + α * x + β)) ^ 2 +
                α * ((3 * x ^ 2 - α * y) / (2 * y + α * x + β)) - 2 * x := by
          simp [WeierstrassCurve.Affine.addX, hℓ]
          ring
        rw [haddX] at hx_eq
        have hS :
            (3 * x ^ 2 - α * y) ^ 2 + α * (3 * x ^ 2 - α * y) * (2 * y + α * x + β) -
              3 * x * (2 * y + α * x + β) ^ 2 = 0 := by
          set D : F := 2 * y + α * x + β
          have hD : D ≠ 0 := hden
          set N : F := 3 * x ^ 2 - α * y
          have hcalc : N ^ 2 + α * N * D - 3 * x * D ^ 2 =
              (((N / D) ^ 2 + α * (N / D) - 2 * x) - x) * D ^ 2 := by
            field_simp [hD]
            ring
          rw [hcalc, sub_eq_zero.mpr hx_eq, zero_mul]
        have heq := (hessianThreeCurve_nonsingular_iff hβ hΔ x y).mp hns
        have hmiracle :
            x * (3 * (2 * y + α * x + β) ^ 2 + (α * x + 3 * β) ^ 2) = 0 := by
          linear_combination -4 * hS + (-4 * α ^ 2 - 36 * x) * heq
        have hsum_sq : 3 * (2 * y + α * x + β) ^ 2 + (α * x + 3 * β) ^ 2 = 0 :=
          (mul_eq_zero.mp hmiracle).resolve_left hx
        have hsq3 : ((α * x + 3 * β) / (2 * y + α * x + β)) ^ 2 = -3 := by
          field_simp [hden]
          linear_combination hsum_sq
        exact hno3 ((α * x + 3 * β) / (2 * y + α * x + β)) hsq3
  · rintro (rfl | rfl | rfl)
    · simp
    · exact three_nsmul_originThreeTorsion hβ hΔ
    · rw [← neg_originThreeTorsion hβ hΔ, smul_neg, three_nsmul_originThreeTorsion hβ hΔ, neg_zero]

/-! ## Section 4: Complete `φ̂₃`-Kummer Group Homomorphism `hessianKummerHom` -/

/-- The underlying map of the `φ̂₃`-Kummer homomorphism `E(F) → Fˣ / (Fˣ)³` on
`hessianThreeCurve α β`: `0 ↦ 1`, `(0, 0) ↦ [β²]`, `(0, -β) ↦ [β]`, and `(x, y) ↦ [y]` (`x ≠ 0`). -/
noncomputable def hessianKummerFun {F : Type*} [Field F] [DecidableEq F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) :
    (hessianThreeCurve α β).toAffine.Point → CubeClass F
  | .zero => 1
  | .some x y hns =>
      if hx : x = 0 then
        if y = 0 then cubeClassOf (β ^ 2) (pow_ne_zero 2 hβ)
        else cubeClassOf β hβ
      else
        cubeClassOf y
          (y_ne_zero_of_x_ne_zero ((hessianThreeCurve_nonsingular_iff hβ hΔ x y).mp hns) hx)

@[simp]
theorem hessianKummerFun_zero {F : Type*} [Field F] [DecidableEq F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) :
    hessianKummerFun hβ hΔ 0 = 1 := rfl

theorem hessianKummerFun_origin {F : Type*} [Field F] [DecidableEq F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) :
    hessianKummerFun hβ hΔ (originThreeTorsion hβ hΔ) =
      cubeClassOf (β ^ 2) (pow_ne_zero 2 hβ) := by
  simp [originThreeTorsion, mkHessianPoint, hessianKummerFun]

theorem hessianKummerFun_negOrigin {F : Type*} [Field F] [DecidableEq F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) :
    hessianKummerFun hβ hΔ (negOriginThreeTorsion hβ hΔ) = cubeClassOf β hβ := by
  have hnb : -β ≠ 0 := neg_ne_zero.mpr hβ
  simp [negOriginThreeTorsion, mkHessianPoint, hessianKummerFun, hnb]

theorem hessianKummerFun_some_of_x_ne_zero {F : Type*} [Field F] [DecidableEq F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) {x y : F}
    (hns : (hessianThreeCurve α β).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    hessianKummerFun hβ hΔ (Point.some x y hns) =
      cubeClassOf y
        (y_ne_zero_of_x_ne_zero ((hessianThreeCurve_nonsingular_iff hβ hΔ x y).mp hns) hx) := by
  simp [hessianKummerFun, hx]

theorem hessianKummerFun_neg {F : Type*} [Field F] [DecidableEq F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0)
    (P : (hessianThreeCurve α β).toAffine.Point) :
    hessianKummerFun hβ hΔ (-P) = (hessianKummerFun hβ hΔ P)⁻¹ := by
  rcases P with _ | ⟨x, y, hns⟩
  · simp [← Point.zero_def]
  · by_cases hx : x = 0
    · rcases point_of_x_eq_zero hβ hΔ hns hx with hP | hP
      · rw [hP, neg_originThreeTorsion, hessianKummerFun_negOrigin, hessianKummerFun_origin]
        rw [cubeClass_inv_eq_sq]
        have h4 : β ^ 2 ^ 2 = β * β ^ 3 := by ring
        calc
          cubeClassOf β hβ
            = cubeClassOf β hβ * cubeClassOf (β ^ 3) (pow_ne_zero 3 hβ) := by
                rw [cubeClassOf_cube hβ, mul_one]
          _ = cubeClassOf (β * β ^ 3) (mul_ne_zero hβ (pow_ne_zero 3 hβ)) :=
                (cubeClassOf_mul hβ (pow_ne_zero 3 hβ)).symm
          _ = (cubeClassOf (β ^ 2) (pow_ne_zero 2 hβ)) ^ 2 := by
                rw [sq, ← cubeClassOf_mul (pow_ne_zero 2 hβ) (pow_ne_zero 2 hβ)]
                congr 1
                ring
      · rw [hP]
        have hneg2 : -(negOriginThreeTorsion hβ hΔ) = originThreeTorsion hβ hΔ := by
          rw [← neg_originThreeTorsion hβ hΔ, neg_neg]
        rw [hneg2, hessianKummerFun_origin, hessianKummerFun_negOrigin, cubeClass_inv_eq_sq,
          pow_two (cubeClassOf β hβ), ← cubeClassOf_mul hβ hβ]
        unfold cubeClassOf
        congr 1
        ext
        simp [sq]
    · rw [Point.neg_some, hessianKummerFun_some_of_x_ne_zero hβ hΔ _ hx,
        hessianKummerFun_some_of_x_ne_zero hβ hΔ hns hx]
      have heq := (hessianThreeCurve_nonsingular_iff hβ hΔ x y).mp hns
      have hy : y ≠ 0 := y_ne_zero_of_x_ne_zero heq hx
      have hy' : (hessianThreeCurve α β).toAffine.negY x y ≠ 0 :=
        y_ne_zero_of_x_ne_zero
          ((hessianThreeCurve_nonsingular_iff hβ hΔ x _).mp
            (((hessianThreeCurve α β).toAffine.nonsingular_neg x y).mpr hns)) hx
      have hprod : y * (hessianThreeCurve α β).toAffine.negY x y = (-x) ^ 3 := by
        rw [hessianThreeCurve_negY]
        linear_combination -heq
      have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
      have hmul1 : cubeClassOf y hy * cubeClassOf _ hy' = 1 := by
        rw [← cubeClassOf_mul hy hy']
        have hc : cubeClassOf (y * (hessianThreeCurve α β).toAffine.negY x y) (mul_ne_zero hy hy') =
            cubeClassOf ((-x) ^ 3) (pow_ne_zero 3 hnx) := by
          unfold cubeClassOf
          congr 1
          ext
          exact hprod
        rw [hc, cubeClassOf_cube hnx]
      exact eq_inv_of_mul_eq_one_right hmul1

private theorem hessianKummerFun_add_origin {F : Type*} [Field F] [DecidableEq F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0)
    (Q : (hessianThreeCurve α β).toAffine.Point) :
    hessianKummerFun hβ hΔ (originThreeTorsion hβ hΔ + Q) =
      hessianKummerFun hβ hΔ (originThreeTorsion hβ hΔ) * hessianKummerFun hβ hΔ Q := by
  rcases Q with _ | ⟨x, y, hns⟩
  · rw [← Point.zero_def, add_zero, hessianKummerFun_zero, mul_one]
  · by_cases hx : x = 0
    · rcases point_of_x_eq_zero hβ hΔ hns hx with hQ | hQ
      · rw [hQ, originThreeTorsion_add_self, hessianKummerFun_negOrigin, hessianKummerFun_origin,
          ← cubeClassOf_mul (pow_ne_zero 2 hβ) (pow_ne_zero 2 hβ)]
        calc
          cubeClassOf β hβ
            = cubeClassOf β hβ * cubeClassOf (β ^ 3) (pow_ne_zero 3 hβ) := by
                rw [cubeClassOf_cube hβ, mul_one]
          _ = cubeClassOf (β * β ^ 3) (mul_ne_zero hβ (pow_ne_zero 3 hβ)) :=
                (cubeClassOf_mul hβ (pow_ne_zero 3 hβ)).symm
          _ = cubeClassOf (β ^ 2 * β ^ 2) _ := by congr 1; ring
      · rw [hQ, ← neg_originThreeTorsion hβ hΔ, add_neg_cancel, hessianKummerFun_zero,
          hessianKummerFun_neg, mul_inv_cancel]
    · have hne0 : (0 : F) ≠ x := Ne.symm hx
      have hns₀ : (hessianThreeCurve α β).toAffine.Nonsingular 0 0 :=
        (hessianThreeCurve_nonsingular_iff hβ hΔ 0 0).mpr (by ring)
      have horig : originThreeTorsion hβ hΔ = Point.some 0 0 hns₀ := rfl
      have hadd := Point.add_of_X_ne (W := (hessianThreeCurve α β).toAffine)
        (h₁ := hns₀) (h₂ := hns) hne0
      have heq := (hessianThreeCurve_nonsingular_iff hβ hΔ x y).mp hns
      have hy : y ≠ 0 := y_ne_zero_of_x_ne_zero heq hx
      let ℓ := (hessianThreeCurve α β).toAffine.slope 0 x 0 y
      have hℓ : ℓ = y / x := by
        dsimp only [ℓ]
        rw [WeierstrassCurve.Affine.slope_of_X_ne hne0]
        ring
      let x₃ := (hessianThreeCurve α β).toAffine.addX 0 x ℓ
      have hx₃ : x₃ = -(β * y) / x ^ 2 := by
        have hc : x₃ = ℓ ^ 2 + α * ℓ - x := by simp [x₃, WeierstrassCurve.Affine.addX]
        rw [hc, hℓ]
        field_simp [hx]
        linear_combination heq
      have hx₃_ne : x₃ ≠ 0 := by
        rw [hx₃]
        exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hβ hy)) (pow_ne_zero 2 hx)
      let y₃ := (hessianThreeCurve α β).toAffine.addY 0 x 0 ℓ
      have hy₃ : y₃ = -(β ^ 2 * y) / x ^ 3 := by
        have hc : y₃ = -(ℓ * x₃ + α * x₃ + β) := by
          simp [y₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, x₃]
          ring
        have hmul : y₃ * x ^ 3 = -(β ^ 2 * y) := by
          rw [hc, hℓ, hx₃]
          have hcalc :
              -(y / x * (-(β * y) / x ^ 2) + α * (-(β * y) / x ^ 2) + β) * x ^ 3 + β ^ 2 * y =
                β * (y ^ 2 + α * x * y + β * y - x ^ 3) := by
            field_simp [hx]
            ring
          have hz : y ^ 2 + α * x * y + β * y - x ^ 3 = 0 := sub_eq_zero.mpr heq
          rw [hz, mul_zero] at hcalc
          linear_combination hcalc
        exact eq_div_of_mul_eq (pow_ne_zero 3 hx) hmul
      rw [hessianKummerFun_origin, horig, hadd,
        hessianKummerFun_some_of_x_ne_zero hβ hΔ _ hx₃_ne,
        hessianKummerFun_some_of_x_ne_zero hβ hΔ hns hx]
      have hy₃_ne : y₃ ≠ 0 :=
        y_ne_zero_of_x_ne_zero
          ((hessianThreeCurve_nonsingular_iff hβ hΔ x₃ y₃).mp
            ((hessianThreeCurve α β).toAffine.nonsingular_add hns₀ hns
              (fun h ↦ hne0 h.1))) hx₃_ne
      have hrel : β ^ 2 * y * (-1 : F) ^ 3 = x ^ 3 * y₃ := by
        rw [hy₃]
        have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
        field_simp [hx, hx3]
      exact cubeClassOf_eq_mul_of_cube_rel (pow_ne_zero 2 hβ) hy
        (neg_ne_zero.mpr one_ne_zero) hx hy₃_ne hrel

private theorem hessianKummerFun_add_negOrigin {F : Type*} [Field F] [DecidableEq F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0)
    (Q : (hessianThreeCurve α β).toAffine.Point) :
    hessianKummerFun hβ hΔ (negOriginThreeTorsion hβ hΔ + Q) =
      hessianKummerFun hβ hΔ (negOriginThreeTorsion hβ hΔ) * hessianKummerFun hβ hΔ Q := by
  rw [← originThreeTorsion_add_self hβ hΔ, add_assoc,
    hessianKummerFun_add_origin hβ hΔ, hessianKummerFun_add_origin hβ hΔ, ← mul_assoc,
    ← hessianKummerFun_add_origin hβ hΔ]

theorem hessianKummerFun_add {F : Type*} [Field F] [DecidableEq F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0)
    (P Q : (hessianThreeCurve α β).toAffine.Point) :
    hessianKummerFun hβ hΔ (P + Q) =
      hessianKummerFun hβ hΔ P * hessianKummerFun hβ hΔ Q := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  by_cases hQ0 : Q = 0
  · subst hQ0; simp
  by_cases hPT : P = originThreeTorsion hβ hΔ
  · subst hPT; exact hessianKummerFun_add_origin hβ hΔ Q
  by_cases hPnT : P = negOriginThreeTorsion hβ hΔ
  · subst hPnT; exact hessianKummerFun_add_negOrigin hβ hΔ Q
  by_cases hQT : Q = originThreeTorsion hβ hΔ
  · subst hQT; rw [add_comm, hessianKummerFun_add_origin hβ hΔ P, mul_comm]
  by_cases hQnT : Q = negOriginThreeTorsion hβ hΔ
  · subst hQnT; rw [add_comm, hessianKummerFun_add_negOrigin hβ hΔ P, mul_comm]
  by_cases hPQ0 : P + Q = 0
  · have hQ : Q = -P := eq_neg_of_add_eq_zero_right hPQ0
    rw [hPQ0, hQ, hessianKummerFun_zero, hessianKummerFun_neg, mul_inv_cancel]
  by_cases hPQT : P + Q = originThreeTorsion hβ hΔ
  · have hQ : Q = originThreeTorsion hβ hΔ + (-P) := by rw [← hPQT]; abel
    rw [hPQT, hQ, hessianKummerFun_add_origin hβ hΔ (-P), hessianKummerFun_neg,
      mul_comm (hessianKummerFun hβ hΔ P), mul_assoc, inv_mul_cancel, mul_one]
  by_cases hPQnT : P + Q = negOriginThreeTorsion hβ hΔ
  · have hQ : Q = negOriginThreeTorsion hβ hΔ + (-P) := by rw [← hPQnT]; abel
    rw [hPQnT, hQ, hessianKummerFun_add_negOrigin hβ hΔ (-P), hessianKummerFun_neg,
      mul_comm (hessianKummerFun hβ hΔ P), mul_assoc, inv_mul_cancel, mul_one]
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact (hP0 rfl).elim
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (hQ0 rfl).elim
  have hx₁ : x₁ ≠ 0 := fun hx ↦ by
    rcases point_of_x_eq_zero hβ hΔ h₁ hx with h | h
    · exact hPT h
    · exact hPnT h
  have hx₂ : x₂ ≠ 0 := fun hx ↦ by
    rcases point_of_x_eq_zero hβ hΔ h₂ hx with h | h
    · exact hQT h
    · exact hQnT h
  let W := (hessianThreeCurve α β).toAffine
  have hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := by
    rintro ⟨rfl, hy⟩
    exact hPQ0 (Point.add_of_Y_eq rfl hy)
  let ℓ := W.slope x₁ x₂ y₁ y₂
  let x₃ := W.addX x₁ x₂ ℓ
  let y₃' := W.negAddY x₁ x₂ y₁ ℓ
  let y₃ := W.addY x₁ x₂ y₁ ℓ
  have hns₃ : W.Nonsingular x₃ y₃ := W.nonsingular_add h₁ h₂ hxy
  have hadd_eq : (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ : W.Point) = Point.some x₃ y₃ hns₃ := by
    by_cases hx12 : x₁ = x₂
    · subst hx12
      have hy_ne : y₁ ≠ W.negY x₁ y₂ := fun hy ↦ hxy ⟨rfl, hy⟩
      have heq₁ := (hessianThreeCurve_nonsingular_iff hβ hΔ x₁ y₁).mp h₁
      have heq₂ := (hessianThreeCurve_nonsingular_iff hβ hΔ x₁ y₂).mp h₂
      have hquad : (y₁ - y₂) * (y₁ - W.negY x₁ y₂) = 0 := by
        rw [hessianThreeCurve_negY]
        linear_combination heq₁ - heq₂
      have hy12 : y₁ = y₂ := sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_right (sub_ne_zero.mpr hy_ne))
      subst hy12
      exact Point.add_self_of_Y_ne hy_ne
    · exact Point.add_of_X_ne hx12
  have hx₃ : x₃ ≠ 0 := fun hx ↦ by
    rw [hadd_eq] at hPQT hPQnT
    rcases point_of_x_eq_zero hβ hΔ hns₃ hx with h | h
    · exact hPQT h
    · exact hPQnT h
  have heq₁ := (hessianThreeCurve_nonsingular_iff hβ hΔ x₁ y₁).mp h₁
  have heq₂ := (hessianThreeCurve_nonsingular_iff hβ hΔ x₂ y₂).mp h₂
  have heq₃ := (hessianThreeCurve_nonsingular_iff hβ hΔ x₃ y₃).mp hns₃
  have hy₁ : y₁ ≠ 0 := y_ne_zero_of_x_ne_zero heq₁ hx₁
  have hy₂ : y₂ ≠ 0 := y_ne_zero_of_x_ne_zero heq₂ hx₂
  have hy₃ : y₃ ≠ 0 := y_ne_zero_of_x_ne_zero heq₃ hx₃
  let m := y₁ - ℓ * x₁
  have hy₂_line : y₂ = ℓ * x₂ + m := by
    by_cases hx12 : x₁ = x₂
    · subst hx12
      have hy_ne : y₁ ≠ W.negY x₁ y₂ := fun hy ↦ hxy ⟨rfl, hy⟩
      have hquad : (y₁ - y₂) * (y₁ - W.negY x₁ y₂) = 0 := by
        rw [hessianThreeCurve_negY]
        linear_combination heq₁ - heq₂
      have hy12 : y₁ = y₂ := sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_right (sub_ne_zero.mpr hy_ne))
      subst hy12
      dsimp only [m]
      ring
    · have hℓ_val : ℓ = (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hx12
      dsimp only [m]
      rw [hℓ_val]
      have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
      field_simp [hsub]
      ring
  have hy₃'_line : y₃' = ℓ * x₃ + m := by
    dsimp only [y₃', WeierstrassCurve.Affine.negAddY, m]
    ring
  have hy₃'_mul : y₃' * y₃ = (-x₃) ^ 3 := by
    have hneg₃ : y₃ = W.negY x₃ y₃' := rfl
    have hns₃' : W.Nonsingular x₃ y₃' := by
      have hneg_ns : W.Nonsingular x₃ (W.negY x₃ y₃) := (W.nonsingular_neg x₃ y₃).mpr hns₃
      have hinv : W.negY x₃ y₃ = y₃' := by
        change W.negY x₃ (W.negY x₃ y₃') = y₃'
        simp [W]; ring
      rwa [hinv] at hneg_ns
    have heq₃' := (hessianThreeCurve_nonsingular_iff hβ hΔ x₃ y₃').mp hns₃'
    rw [hneg₃, hessianThreeCurve_negY]
    linear_combination -heq₃'
  have hy₁₂₃' : y₁ * y₂ * y₃' = m ^ 3 := by
    by_cases hℓ0 : ℓ = 0
    · have h1 : y₁ = m := by dsimp only [m]; rw [hℓ0]; ring
      have h2 : y₂ = m := by rw [hy₂_line, hℓ0]; ring
      have h3 : y₃' = m := by rw [hy₃'_line, hℓ0]; ring
      rw [h1, h2, h3]
      ring
    · have h₁_aff : W.Equation x₁ y₁ := (hessianThreeCurve_equation_iff α β x₁ y₁).mpr heq₁
      have h₂_aff : W.Equation x₂ y₂ := (hessianThreeCurve_equation_iff α β x₂ y₂).mpr heq₂
      have hpoly :
          Polynomial.eval (-m / ℓ) (W.addPolynomial x₁ y₁ ℓ) =
            Polynomial.eval (-m / ℓ) (-((X - C x₁) * (X - C x₂) * (X - C x₃))) :=
        congrArg (Polynomial.eval (-m / ℓ)) (W.addPolynomial_slope h₁_aff h₂_aff hxy)
      have hlhs : Polynomial.eval (-m / ℓ) (W.addPolynomial x₁ y₁ ℓ) = -((-m / ℓ) ^ 3) := by
        rw [WeierstrassCurve.Affine.addPolynomial_eq]
        simp only [Cubic.toPoly, W, hessianThreeCurve_a₁, hessianThreeCurve_a₂,
          hessianThreeCurve_a₃, hessianThreeCurve_a₄, hessianThreeCurve_a₆,
          eval_neg, eval_add, eval_mul, eval_pow, eval_C, eval_X]
        dsimp only [m]
        field_simp [hℓ0]
        ring
      rw [hlhs] at hpoly
      simp only [eval_neg, eval_mul, eval_sub, eval_X, eval_C] at hpoly
      have hmul3 :
          -(-m / ℓ) ^ 3 * ℓ ^ 3 =
            -((-m / ℓ - x₁) * (-m / ℓ - x₂) * (-m / ℓ - x₃)) * ℓ ^ 3 :=
        congrArg (fun t ↦ t * ℓ ^ 3) hpoly
      field_simp [hℓ0] at hmul3
      have hy₁_line : y₁ = ℓ * x₁ + m := by dsimp only [m]; ring
      rw [hy₁_line, hy₂_line, hy₃'_line]
      linear_combination -hmul3
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, zero_pow (by norm_num)] at hy₁₂₃'
    have hy₃'_ne : y₃' ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hy₃'_mul
      exact neg_ne_zero.mpr hx₃ (eq_zero_of_pow_eq_zero hy₃'_mul.symm)
    exact mul_ne_zero (mul_ne_zero hy₁ hy₂) hy₃'_ne hy₁₂₃'
  have hrel : y₁ * y₂ * (-x₃) ^ 3 = m ^ 3 * y₃ := by
    calc
      y₁ * y₂ * (-x₃) ^ 3 = y₁ * y₂ * (y₃' * y₃) := by rw [hy₃'_mul]
      _ = (y₁ * y₂ * y₃') * y₃ := by ring
      _ = m ^ 3 * y₃ := by rw [hy₁₂₃']
  rw [hadd_eq, hessianKummerFun_some_of_x_ne_zero hβ hΔ hns₃ hx₃,
    hessianKummerFun_some_of_x_ne_zero hβ hΔ h₁ hx₁,
    hessianKummerFun_some_of_x_ne_zero hβ hΔ h₂ hx₂]
  exact cubeClassOf_eq_mul_of_cube_rel hy₁ hy₂ (neg_ne_zero.mpr hx₃) hm_ne hy₃ hrel

/-- The complete `φ̂₃`-Kummer group homomorphism
`(hessianThreeCurve α β).toAffine.Point →+ Additive (Fˣ / (Fˣ)³)`. -/
noncomputable def hessianKummerHom {F : Type*} [Field F] [DecidableEq F] {α β : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) :
    (hessianThreeCurve α β).toAffine.Point →+ Additive (CubeClass F) where
  toFun P := Additive.ofMul (hessianKummerFun hβ hΔ P)
  map_zero' := by
    change Additive.ofMul (hessianKummerFun hβ hΔ 0) = 0
    rw [hessianKummerFun_zero, ofMul_one]
  map_add' P Q := by
    change Additive.ofMul (hessianKummerFun hβ hΔ (P + Q)) =
      Additive.ofMul (hessianKummerFun hβ hΔ P) + Additive.ofMul (hessianKummerFun hβ hΔ Q)
    rw [hessianKummerFun_add, ofMul_mul]

/-! ## Section 5: Cubic Torsor Lifting and Height-Free `ℤ`-Linear Independence -/

/-- Any non-degenerate solution `(U, V, W)` (`U ≠ 0`, `W ≠ 0`) to the `φ̂₃`-Selmer cubic
`δ * V ^ 3 - α * U * V * W - U ^ 3 - (β / δ) * W ^ 3 = 0` lifts via
`((δ * U * V) / W ^ 2, (δ * U ^ 3) / W ^ 3)` to an affine point on `hessianThreeCurve α β` whose
`hessianKummerFun` image is `[δ] ∈ Fˣ / (Fˣ)³`. -/
theorem hessianCubicTorsorLift {F : Type*} [Field F] [DecidableEq F] {α β δ U V W : F}
    (hβ : β ≠ 0) (hΔ : α ^ 3 - 27 * β ≠ 0) (hδ : δ ≠ 0) (hU : U ≠ 0) (hW : W ≠ 0)
    (hcub : δ * V ^ 3 - α * U * V * W - U ^ 3 - (β / δ) * W ^ 3 = 0) :
    let x := (δ * U * V) / W ^ 2
    let y := (δ * U ^ 3) / W ^ 3
    ∃ hns : (hessianThreeCurve α β).toAffine.Nonsingular x y,
      hessianKummerFun hβ hΔ (Point.some x y hns) = cubeClassOf δ hδ := by
  intro x y
  have h1 : δ ^ 2 * V ^ 3 - α * δ * U * V * W - δ * U ^ 3 - β * W ^ 3 = 0 := by
    have hmul : δ * (δ * V ^ 3 - α * U * V * W - U ^ 3 - β / δ * W ^ 3) = 0 := by rw [hcub, mul_zero]
    field_simp [hδ] at hmul
    linear_combination hmul
  have hnum_eq :
      (δ * U ^ 3) ^ 2 + α * (δ * U * V) * (δ * U ^ 3) * W + β * (δ * U ^ 3) * W ^ 3 =
        (δ * U * V) ^ 3 := by
    linear_combination -δ * U ^ 3 * h1
  have heq : y ^ 2 + α * x * y + β * y = x ^ 3 := by
    dsimp only [x, y]
    have hW6 : W ^ 6 ≠ 0 := pow_ne_zero 6 hW
    apply mul_right_cancel₀ hW6
    calc
      ((δ * U ^ 3 / W ^ 3) ^ 2 + α * (δ * U * V / W ^ 2) * (δ * U ^ 3 / W ^ 3) +
          β * (δ * U ^ 3 / W ^ 3)) * W ^ 6
        = (δ * U ^ 3) ^ 2 + α * (δ * U * V) * (δ * U ^ 3) * W + β * (δ * U ^ 3) * W ^ 3 := by
            field_simp [hW]
      _ = (δ * U * V) ^ 3 := hnum_eq
      _ = (δ * U * V / W ^ 2) ^ 3 * W ^ 6 := by
            field_simp [hW]
  have hns : (hessianThreeCurve α β).toAffine.Nonsingular x y :=
    (hessianThreeCurve_nonsingular_iff hβ hΔ x y).mpr heq
  refine ⟨hns, ?_⟩
  have hy_ne : y ≠ 0 :=
    div_ne_zero (mul_ne_zero hδ (pow_ne_zero 3 hU)) (pow_ne_zero 3 hW)
  have hy_class : cubeClassOf y hy_ne = cubeClassOf δ hδ := by
    have hrel : y = δ * (U / W) ^ 3 := by
      dsimp only [y]
      field_simp [hW]
    have huw : U / W ≠ 0 := div_ne_zero hU hW
    have hcc : cubeClassOf y hy_ne =
        cubeClassOf (δ * (U / W) ^ 3) (mul_ne_zero hδ (pow_ne_zero 3 huw)) := by
      unfold cubeClassOf
      congr 1
      ext
      exact hrel
    rw [hcc, cubeClassOf_mul hδ (pow_ne_zero 3 huw), cubeClassOf_cube huw, mul_one]
  by_cases hx : x = 0
  · rcases point_of_x_eq_zero hβ hΔ hns hx with horig | hneg
    · injection horig with _ hy0
      exact (hy_ne hy0).elim
    · rw [hneg, hessianKummerFun_negOrigin]
      injection hneg with _ hynb
      have hcc2 : cubeClassOf y hy_ne = cubeClassOf (-β) (neg_ne_zero.mpr hβ) := by
        unfold cubeClassOf
        congr 1
        ext
        exact hynb
      rw [← hy_class, hcc2, cubeClassOf_neg hβ]
  · rw [hessianKummerFun_some_of_x_ne_zero hβ hΔ hns hx]
    exact hy_class

/-- **Height-Free Algebraic Rank-Lower-Bound Theorem**:
Let `A` be an additive commutative group whose `3`-torsion is `A[3] ⊆ {0, T₃, -T₃}`. Suppose
`Ψ : A →+ B` maps into a `3`-torsion group (`∀ b : B, (3 : ℕ) • b = 0`) with `Ψ T₃ ≠ 0`, and
`π : B →+ (Fin r → ZMod 3)` satisfies `π (Ψ T₃) = 0` and maps `Ψ (P i)` (`i : Fin r`) to the
standard `𝔽₃`-basis of `Fin r → ZMod 3`. Then `P : Fin r → A` is `ℤ`-linearly independent. -/
theorem linearIndependent_int_of_three_torsion_kummer
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] {r : ℕ}
    (T₃ : A) (hA3 : ∀ X : A, (3 : ℕ) • X = 0 → X = 0 ∨ X = T₃ ∨ X = -T₃)
    (Ψ : A →+ B) (hB3 : ∀ b : B, (3 : ℕ) • b = 0) (hΨT : Ψ T₃ ≠ 0)
    (π : B →+ (Fin r → ZMod 3)) (hπT : π (Ψ T₃) = 0)
    (P : Fin r → A) (hbasis : ∀ i j : Fin r, π (Ψ (P i)) j = if i = j then 1 else 0) :
    LinearIndependent ℤ P := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- Helper: any `c : Fin r → ℤ` with `π (Ψ (∑ c_i • P_i)) = 0` has `3 ∣ c_i` for all `i`.
  have hdvd3_of_proj_zero :
      ∀ c : Fin r → ℤ, π (Ψ (∑ i : Fin r, c i • P i)) = 0 → ∀ j : Fin r, (3 : ℤ) ∣ c j := by
    intro c hc j
    have hj := congrFun hc j
    simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hj
    have hsum : (∑ i : Fin r, c i • π (Ψ (P i)) j) = (c j : ZMod 3) := by
      simp_rw [hbasis]
      have h1 : ∀ i : Fin r, c i • (if i = j then (1 : ZMod 3) else 0) =
          if i = j then (c j : ZMod 3) else 0 := by
        intro i
        split_ifs with hij
        · subst hij; simp [zsmul_eq_mul]
        · simp
      simp_rw [h1]
      simp
    rw [hsum] at hj
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c j) 3).mp hj
  -- Prove `g = 0` by strong induction on `N = ∑ i, (g i).natAbs`.
  suffices hstrong : ∀ N : ℕ, ∀ c : Fin r → ℤ,
      (∑ i : Fin r, (c i).natAbs) = N → (∑ i : Fin r, c i • P i) = 0 → ∀ i : Fin r, c i = 0 by
    exact hstrong (∑ i : Fin r, (g i).natAbs) g rfl hg
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro c hN hc0
  by_cases hN0 : N = 0
  · subst hN0
    intro i
    have hle : (c i).natAbs ≤ ∑ j : Fin r, (c j).natAbs :=
      Finset.single_le_sum (f := fun j ↦ (c j).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [hN] at hle
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
  · exfalso
    have hproj_c : π (Ψ (∑ i : Fin r, c i • P i)) = 0 := by rw [hc0, map_zero, map_zero]
    have hdvd_c : ∀ i : Fin r, (3 : ℤ) ∣ c i := hdvd3_of_proj_zero c hproj_c
    choose d hd using hdvd_c
    let R : A := ∑ i : Fin r, d i • P i
    have h3R : (3 : ℕ) • R = 0 := by
      calc
        (3 : ℕ) • R = ((3 : ℕ) : ℤ) • R := (natCast_zsmul R 3).symm
        _ = (3 : ℤ) • ∑ i : Fin r, d i • P i := rfl
        _ = ∑ i : Fin r, ((3 : ℤ) * d i) • P i := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_smul]
        _ = ∑ i : Fin r, c i • P i := by
              refine Finset.sum_congr rfl fun i _ ↦ by rw [← hd i]
        _ = 0 := hc0
    have hsum_d_lt : (∑ i : Fin r, (d i).natAbs) < N := by
      have h3sum : 3 * (∑ i : Fin r, (d i).natAbs) = N := by
        rw [← hN, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hd i, Int.natAbs_mul]
        rfl
      omega
    rcases hA3 R h3R with hR0 | hRT | hRnT
    · have hd0 : ∀ i : Fin r, d i = 0 := ih _ hsum_d_lt d rfl hR0
      have hc_all0 : N = 0 := by
        rw [← hN]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hd i, hd0 i, mul_zero]
        rfl
      exact hN0 hc_all0
    · have hproj_R : π (Ψ R) = 0 := by rw [hRT, hπT]
      have hdvd_d : ∀ i : Fin r, (3 : ℤ) ∣ d i := hdvd3_of_proj_zero d hproj_R
      choose e he using hdvd_d
      let S : A := ∑ i : Fin r, e i • P i
      have hR_eq : R = (3 : ℕ) • S := by
        calc
          R = ∑ i : Fin r, ((3 : ℤ) * e i) • P i :=
                Finset.sum_congr rfl fun i _ ↦ by rw [← he i]
          _ = (3 : ℤ) • S := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ mul_smul (3 : ℤ) (e i) (P i)
          _ = ((3 : ℕ) : ℤ) • S := rfl
          _ = (3 : ℕ) • S := natCast_zsmul S 3
      have hΨR : Ψ R = 0 := by
        rw [hR_eq, map_nsmul]
        exact hB3 (Ψ S)
      rw [hRT] at hΨR
      exact hΨT hΨR
    · have hproj_R : π (Ψ R) = 0 := by rw [hRnT, map_neg, map_neg, hπT, neg_zero]
      have hdvd_d : ∀ i : Fin r, (3 : ℤ) ∣ d i := hdvd3_of_proj_zero d hproj_R
      choose e he using hdvd_d
      let S : A := ∑ i : Fin r, e i • P i
      have hR_eq : R = (3 : ℕ) • S := by
        calc
          R = ∑ i : Fin r, ((3 : ℤ) * e i) • P i :=
                Finset.sum_congr rfl fun i _ ↦ by rw [← he i]
          _ = (3 : ℤ) • S := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ mul_smul (3 : ℤ) (e i) (P i)
          _ = ((3 : ℕ) : ℤ) • S := rfl
          _ = (3 : ℕ) • S := natCast_zsmul S 3
      have hΨR : Ψ R = 0 := by
        rw [hR_eq, map_nsmul]
        exact hB3 (Ψ S)
      rw [hRnT, map_neg, neg_eq_zero] at hΨR
      exact hΨT hΨR

end TruthMines.DujellaQuadraticTorsionRank
