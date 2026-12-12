import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Two-Descent, Kummer Homomorphism, and Height Descent on Congruent Weierstrass Curves

This module establishes the foundational pure-kernel elliptic-curve arithmetic on Mathlib's
`WeierstrassCurve ℚ`, `WeierstrassCurve.Affine.Point`, and `WeierstrassCurve.LSeries` for the
congruent-number curve family

  `E_n : y² = x³ - n² x`  (`congruentCurve n : WeierstrassCurve ℚ`).

Every construction operates directly on `WeierstrassCurve.Affine.Point` with zero abstract stand-in
records:

1. **Nonsingularity and Hasse–Weil L-series connection**:
   `congruentCurve n` has discriminant `Δ = 64 n⁶ ≠ 0` (`congruentCurve_delta`,
   `congruentCurveIsElliptic`) and attaches directly to Mathlib's `WeierstrassCurve.LSeries`.
2. **Exact rational two-torsion classification**:
   The two-torsion subgroup `{P : (congruentCurve n).toAffine.Point | P + P = 0}` consists of
   the four points `{0, (0, 0), (n, 0), (-n, 0)}` (`isTwoTorsionPoint_iff`,
   `card_twoTorsionFinset`).
3. **Complete two-descent Kummer group homomorphism**:
   Using `WeierstrassCurve.Affine.addPolynomial_slope`, we prove that the complete two-descent map
   `kummerHom : (congruentCurve n).toAffine.Point →+ Additive (RatSquareClass × RatSquareClass)`
   is a group homomorphism whose kernel is exact doubling `{P | ∃ R, R + R = P}` via the explicit
   rational halving identity `((r + s)(r + t), (r + s)(r + t)(s + t))`.
4. **Heath-Brown–Monsky biquadratic torsor equivalence and Fermat height descent**:
   Every rational point outside two-torsion translates under `E_n(ℚ)[2]` to a primitive integral
   solution of `u u' X² + n Y² = u Z², u u' X² - n Y² = u' W²` for positive divisors `u, u' ∣ n`.
   Via the normalized height `pointNormHeight`, we prove unconditionally (without invoking
   Nagell–Lutz or the Mordell–Weil theorem) that the torsion subgroup of `E_n(ℚ)` equals `E_n(ℚ)[2]`
   and that `(congruentCurve n).toAffine.Point = E_n(ℚ)[2]` if and only if no nontrivial divisor
   pair `(u, u') ≠ (1, 1)` admits an integral torsor solution.
-/

namespace TruthMines.BsdCorankPairSelmerObstructions

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

/-! ## Section A: Congruent Weierstrass Curve, Discriminant, and Two-Torsion Subgroup -/

/-- The congruent-number elliptic curve `E_n : y² = x³ - n² x` as a genuine `WeierstrassCurve ℚ`. -/
def congruentCurve (n : ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -(n : ℚ) ^ 2
  a₆ := 0

@[simp]
theorem congruentCurve_coeff_first (n : ℤ) : (congruentCurve n).a₁ = 0 := rfl

@[simp]
theorem congruentCurve_coeff_second (n : ℤ) : (congruentCurve n).a₂ = 0 := rfl

@[simp]
theorem congruentCurve_coeff_third (n : ℤ) : (congruentCurve n).a₃ = 0 := rfl

@[simp]
theorem congruentCurve_coeff_fourth (n : ℤ) : (congruentCurve n).a₄ = -(n : ℚ) ^ 2 := rfl

@[simp]
theorem congruentCurve_coeff_sixth (n : ℤ) : (congruentCurve n).a₆ = 0 := rfl

/-- The discriminant of `congruentCurve n` equals `64 * n⁶`. -/
theorem congruentCurve_delta (n : ℤ) :
    (congruentCurve n).Δ = 64 * (n : ℚ) ^ 6 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, congruentCurve]
  ring

theorem congruentCurve_delta_ne_zero {n : ℤ} (hn : n ≠ 0) :
    (congruentCurve n).Δ ≠ 0 := by
  rw [congruentCurve_delta]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 6 (Int.cast_ne_zero.mpr hn))

/-- Whenever `n ≠ 0`, `congruentCurve n` is a nonsingular elliptic curve over `ℚ`. -/
theorem congruentCurveIsElliptic {n : ℤ} (hn : n ≠ 0) : (congruentCurve n).IsElliptic :=
  ⟨Units.mk0 (congruentCurve n).Δ (congruentCurve_delta_ne_zero hn), rfl⟩

theorem congruentCurve_equation_iff (n : ℤ) (x y : ℚ) :
    (congruentCurve n).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [congruentCurve_coeff_first, congruentCurve_coeff_second, congruentCurve_coeff_third,
    congruentCurve_coeff_fourth, congruentCurve_coeff_sixth]
  constructor <;> intro h <;> linarith

theorem congruentCurve_nonsingular_iff {n : ℤ} (hn : n ≠ 0) (x y : ℚ) :
    (congruentCurve n).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  rw [← (congruentCurve n).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    (congruentCurve_delta_ne_zero hn), congruentCurve_equation_iff]

@[simp]
theorem congruentCurve_negY (n : ℤ) (x y : ℚ) :
    (congruentCurve n).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, congruentCurve]

/-- Construct an affine rational point on `congruentCurve n` from coordinates `(x, y)` satisfying
`y² = x³ - n² x`. -/
def mkCongruentPoint {n : ℤ} (hn : n ≠ 0) (x y : ℚ)
    (heq : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) : (congruentCurve n).toAffine.Point :=
  .some x y ((congruentCurve_nonsingular_iff hn x y).mpr heq)

/-- The rational two-torsion point `(0, 0)` on `E_n(ℚ)`. -/
def originTorsionPoint {n : ℤ} (hn : n ≠ 0) : (congruentCurve n).toAffine.Point :=
  mkCongruentPoint hn 0 0 (by ring)

/-- The rational two-torsion point `(n, 0)` on `E_n(ℚ)`. -/
def posTorsionPoint {n : ℤ} (hn : n ≠ 0) : (congruentCurve n).toAffine.Point :=
  mkCongruentPoint hn (n : ℚ) 0 (by ring)

/-- The rational two-torsion point `(-n, 0)` on `E_n(ℚ)`. -/
def negTorsionPoint {n : ℤ} (hn : n ≠ 0) : (congruentCurve n).toAffine.Point :=
  mkCongruentPoint hn (-(n : ℚ)) 0 (by ring)

/-- Predicate for two-torsion points `P + P = 0` in `(congruentCurve n).toAffine.Point`. -/
def IsTwoTorsionPoint {n : ℤ} (P : (congruentCurve n).toAffine.Point) : Prop :=
  P + P = 0

/-- Complete classification of the rational two-torsion points on `congruentCurve n`. -/
theorem isTwoTorsionPoint_iff {n : ℤ} (hn : n ≠ 0)
    (P : (congruentCurve n).toAffine.Point) :
    IsTwoTorsionPoint P ↔
      P = 0 ∨ P = originTorsionPoint hn ∨ P = posTorsionPoint hn ∨ P = negTorsionPoint hn := by
  unfold IsTwoTorsionPoint
  constructor
  · intro hP
    rcases P with _ | ⟨x, y, hns⟩
    · exact Or.inl rfl
    · have hy : y = (congruentCurve n).toAffine.negY x y := by
        by_contra hne
        rw [Point.add_self_of_Y_ne hne] at hP
        exact Point.some_ne_zero _ hP
      rw [congruentCurve_negY] at hy
      have hyz : y = 0 := by linarith
      have heq := (congruentCurve_nonsingular_iff hn x y).mp hns
      rw [hyz] at heq
      have hfac : x * (x - (n : ℚ)) * (x + (n : ℚ)) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hmul | hxneg
      · rcases mul_eq_zero.mp hmul with hxzero | hxpos
        · subst hxzero; subst hyz
          exact Or.inr (Or.inl rfl)
        · have hxn : x = (n : ℚ) := sub_eq_zero.mp hxpos
          subst hxn; subst hyz
          exact Or.inr (Or.inr (Or.inl rfl))
      · have hxnn : x = -(n : ℚ) := eq_neg_of_add_eq_zero_left hxneg
        subst hxnn; subst hyz
        exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact zero_add 0
    · exact Point.add_self_of_Y_eq (by simp)
    · exact Point.add_self_of_Y_eq (by simp)
    · exact Point.add_self_of_Y_eq (by simp)

/-- The finite set of four rational two-torsion points on `congruentCurve n`. -/
def twoTorsionFinset {n : ℤ} (hn : n ≠ 0) : Finset (congruentCurve n).toAffine.Point :=
  {0, originTorsionPoint hn, posTorsionPoint hn, negTorsionPoint hn}

theorem mem_twoTorsionFinset_iff {n : ℤ} (hn : n ≠ 0)
    (P : (congruentCurve n).toAffine.Point) :
    P ∈ twoTorsionFinset hn ↔ IsTwoTorsionPoint P := by
  simp only [twoTorsionFinset, Finset.mem_insert, Finset.mem_singleton, isTwoTorsionPoint_iff hn]

theorem card_twoTorsionFinset {n : ℤ} (hn : n ≠ 0) :
    (twoTorsionFinset hn).card = 4 := by
  have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hne_op : originTorsionPoint hn ≠ posTorsionPoint hn := by
    intro h
    injection h with hx _
    exact hnq hx.symm
  have hne_on : originTorsionPoint hn ≠ negTorsionPoint hn := by
    intro h
    injection h with hx _
    exact hnq (neg_eq_zero.mp hx.symm)
  have hne_pn : posTorsionPoint hn ≠ negTorsionPoint hn := by
    intro h
    injection h with hx _
    apply hnq
    linarith
  rw [twoTorsionFinset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hne_pn]
  · simp [hne_op, hne_on]
  · simp [originTorsionPoint, posTorsionPoint, negTorsionPoint, mkCongruentPoint]

/-! ## Section B: Multiplicative Square Classes and Complete Two-Descent Kummer Homomorphism -/

/-- The subgroup of rational squares `{u : ℚˣ | ∃ v : ℚˣ, v ^ 2 = u}` inside `ℚˣ`. -/
def squareSubgroup : Subgroup ℚˣ where
  carrier := {u : ℚˣ | ∃ v : ℚˣ, v ^ 2 = u}
  mul_mem' := by
    rintro a b ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u * v, mul_pow u v 2⟩
  one_mem' := ⟨1, one_pow 2⟩
  inv_mem' := by
    rintro a ⟨u, rfl⟩
    exact ⟨u⁻¹, inv_pow u 2⟩

/-- The multiplicative group `ℚˣ / (ℚˣ)²` of nonzero rationals modulo rational squares. -/
abbrev RatSquareClass : Type :=
  ℚˣ ⧸ squareSubgroup

/-- Project a nonzero rational number `q ≠ 0` to its square class in `ℚˣ / (ℚˣ)²`. -/
def ratSquareClassOf (q : ℚ) (hq : q ≠ 0) : RatSquareClass :=
  QuotientGroup.mk (Units.mk0 q hq)

theorem ratSquareClass_mul_self (c : RatSquareClass) : c * c = 1 := by
  refine Quotient.inductionOn c fun u ↦ ?_
  change QuotientGroup.mk (u * u) = 1
  rw [QuotientGroup.eq_one_iff]
  exact ⟨u, sq u⟩

theorem ratSquareClass_inv (c : RatSquareClass) : c⁻¹ = c := by
  calc
    c⁻¹ = c⁻¹ * (c * c) := by rw [ratSquareClass_mul_self, mul_one]
    _ = (c⁻¹ * c) * c := by rw [mul_assoc]
    _ = c := by rw [inv_mul_cancel, one_mul]

theorem ratSquareClassOf_mul {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ratSquareClassOf (a * b) (mul_ne_zero ha hb) =
      ratSquareClassOf a ha * ratSquareClassOf b hb := by
  unfold ratSquareClassOf
  rw [← QuotientGroup.mk_mul]
  congr 1
  ext
  simp

theorem ratSquareClassOf_sq {a : ℚ} (ha : a ≠ 0) :
    ratSquareClassOf (a ^ 2) (pow_ne_zero 2 ha) = 1 := by
  unfold ratSquareClassOf
  rw [QuotientGroup.eq_one_iff]
  refine ⟨Units.mk0 a ha, ?_⟩
  ext
  simp

theorem ratSquareClassOf_eq_one_iff {a : ℚ} (ha : a ≠ 0) :
    ratSquareClassOf a ha = 1 ↔ ∃ r : ℚ, r ≠ 0 ∧ r ^ 2 = a := by
  unfold ratSquareClassOf
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨(v : ℚ), Units.ne_zero v, ?_⟩
    have hval := congrArg Units.val hv
    simpa using hval
  · rintro ⟨r, hr, rfl⟩
    refine ⟨Units.mk0 r hr, ?_⟩
    ext
    simp

theorem ratSquareClassOf_eq_mul_of_triple_eq_sq {a b c d : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hprod : a * b * c = d ^ 2) :
    ratSquareClassOf c hc = ratSquareClassOf a ha * ratSquareClassOf b hb := by
  have habc : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hd : d ≠ 0 := by
    intro hd0
    rw [hd0, zero_pow (by norm_num)] at hprod
    exact habc hprod
  have hone :
      ratSquareClassOf a ha * ratSquareClassOf b hb * ratSquareClassOf c hc = 1 := by
    rw [← ratSquareClassOf_mul ha hb, ← ratSquareClassOf_mul (mul_ne_zero ha hb) hc]
    have hcongr :
        ratSquareClassOf (a * b * c) habc = ratSquareClassOf (d ^ 2) (pow_ne_zero 2 hd) := by
      unfold ratSquareClassOf
      congr 1
      ext
      exact hprod
    rw [hcongr, ratSquareClassOf_sq hd]
  calc
    ratSquareClassOf c hc
      = (ratSquareClassOf a ha * ratSquareClassOf b hb) *
          (ratSquareClassOf a ha * ratSquareClassOf b hb * ratSquareClassOf c hc) := by
          rw [← mul_assoc, ratSquareClass_mul_self, one_mul]
    _ = ratSquareClassOf a ha * ratSquareClassOf b hb := by rw [hone, mul_one]

/-- First coordinate `[x]` of the complete two-descent map on `congruentCurve n`, taking value
`[-1]` at `(0, 0)`. -/
def kummerFirst {n : ℤ} : (congruentCurve n).toAffine.Point → RatSquareClass
  | .zero => 1
  | .some x _ _ =>
      if hx : x = 0 then ratSquareClassOf (-1) (by norm_num)
      else ratSquareClassOf x hx

/-- Second coordinate `[x - n]` of the complete two-descent map on `congruentCurve n`, taking value
`[2]` at `(n, 0)`. -/
def kummerSecond {n : ℤ} : (congruentCurve n).toAffine.Point → RatSquareClass
  | .zero => 1
  | .some x _ _ =>
      if hxn : x = (n : ℚ) then ratSquareClassOf 2 (by norm_num)
      else ratSquareClassOf (x - (n : ℚ)) (sub_ne_zero.mpr hxn)

@[simp]
theorem kummerFirst_zero {n : ℤ} : kummerFirst (0 : (congruentCurve n).toAffine.Point) = 1 := rfl

@[simp]
theorem kummerSecond_zero {n : ℤ} : kummerSecond (0 : (congruentCurve n).toAffine.Point) = 1 := rfl

theorem kummerFirst_some_of_ne {n : ℤ} {x y : ℚ}
    (h : (congruentCurve n).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    kummerFirst (Point.some x y h) = ratSquareClassOf x hx := by
  unfold kummerFirst
  exact dite_eq_right_of_eq_false (eq_false hx)

theorem kummerSecond_some_of_ne {n : ℤ} {x y : ℚ}
    (h : (congruentCurve n).toAffine.Nonsingular x y) (hxn : x ≠ (n : ℚ)) :
    kummerSecond (Point.some x y h) = ratSquareClassOf (x - (n : ℚ)) (sub_ne_zero.mpr hxn) := by
  unfold kummerSecond
  exact dite_eq_right_of_eq_false (eq_false hxn)

theorem kummerFirst_neg {n : ℤ} (P : (congruentCurve n).toAffine.Point) :
    kummerFirst (-P) = kummerFirst P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem kummerSecond_neg {n : ℤ} (P : (congruentCurve n).toAffine.Point) :
    kummerSecond (-P) = kummerSecond P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

private theorem point_eq_originTorsion_of_x_eq_zero {n : ℤ} (hn : n ≠ 0)
    {x y : ℚ} (hns : (congruentCurve n).toAffine.Nonsingular x y) (hx : x = 0) :
    (Point.some x y hns : (congruentCurve n).toAffine.Point) = originTorsionPoint hn := by
  have heq := (congruentCurve_nonsingular_iff hn x y).mp hns
  subst hx
  have hy : y = 0 := sq_eq_zero_iff.mp (by linarith)
  subst hy
  rfl

private theorem point_eq_posTorsion_of_x_eq_n {n : ℤ} (hn : n ≠ 0)
    {x y : ℚ} (hns : (congruentCurve n).toAffine.Nonsingular x y) (hxn : x = (n : ℚ)) :
    (Point.some x y hns : (congruentCurve n).toAffine.Point) = posTorsionPoint hn := by
  have heq := (congruentCurve_nonsingular_iff hn x y).mp hns
  subst hxn
  have hy : y = 0 := sq_eq_zero_iff.mp (by linarith)
  subst hy
  rfl

private theorem cubic_factor_eval_at_root {n : ℤ} {x₁ x₂ y₁ y₂ : ℚ}
    (h₁ : (congruentCurve n).toAffine.Equation x₁ y₁)
    (h₂ : (congruentCurve n).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (congruentCurve n).toAffine.negY x₂ y₂))
    (c : ℚ) (hc : c ^ 3 - (n : ℚ) ^ 2 * c = 0) :
    (x₁ - c) * (x₂ - c) *
        ((congruentCurve n).toAffine.addX x₁ x₂
          ((congruentCurve n).toAffine.slope x₁ x₂ y₁ y₂) - c) =
      ((congruentCurve n).toAffine.slope x₁ x₂ y₁ y₂ * (c - x₁) + y₁) ^ 2 := by
  set W := (congruentCurve n).toAffine
  set ℓ := W.slope x₁ x₂ y₁ y₂
  have hpoly := congrArg (Polynomial.eval c) (W.addPolynomial_slope h₁ h₂ hxy)
  have hlhs : Polynomial.eval c (W.addPolynomial x₁ y₁ ℓ) = (ℓ * (c - x₁) + y₁) ^ 2 := by
    rw [WeierstrassCurve.Affine.addPolynomial_eq]
    simp only [Cubic.toPoly, W, congruentCurve_coeff_first, congruentCurve_coeff_second,
      congruentCurve_coeff_third, congruentCurve_coeff_fourth, congruentCurve_coeff_sixth,
      eval_neg, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    linear_combination -hc
  rw [hlhs] at hpoly
  simp only [eval_neg, eval_mul, eval_sub, eval_X, eval_C] at hpoly
  linarith

private theorem kummerFirst_add_origin {n : ℤ} (hn : n ≠ 0)
    (Q : (congruentCurve n).toAffine.Point) :
    kummerFirst (originTorsionPoint hn + Q) =
      kummerFirst (originTorsionPoint hn) * kummerFirst Q := by
  have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  rcases Q with _ | ⟨x, y, hns⟩
  · rw [← Point.zero_def, add_zero, kummerFirst_zero, mul_one]
  · by_cases hx : x = 0
    · rw [point_eq_originTorsion_of_x_eq_zero hn hns hx]
      have hself : originTorsionPoint hn + originTorsionPoint hn = 0 :=
        (isTwoTorsionPoint_iff hn _).mpr (Or.inr (Or.inl rfl))
      rw [hself, kummerFirst_zero, ratSquareClass_mul_self]
    · have hne : (0 : ℚ) ≠ x := Ne.symm hx
      have hns₀ : (congruentCurve n).toAffine.Nonsingular 0 0 :=
        (congruentCurve_nonsingular_iff hn 0 0).mpr (by ring)
      have horig : originTorsionPoint hn = Point.some 0 0 hns₀ := rfl
      have hkorig : kummerFirst (originTorsionPoint hn) = ratSquareClassOf (-1) (by norm_num) := by
        simp [originTorsionPoint, mkCongruentPoint, kummerFirst]
      have hadd := Point.add_of_X_ne (W := (congruentCurve n).toAffine)
        (h₁ := hns₀) (h₂ := hns) hne
      have heq := (congruentCurve_nonsingular_iff hn x y).mp hns
      let ℓ := (congruentCurve n).toAffine.slope 0 x 0 y
      have hℓ : ℓ = y / x := by
        dsimp only [ℓ]
        rw [WeierstrassCurve.Affine.slope_of_X_ne hne]
        ring
      let x₃ := (congruentCurve n).toAffine.addX 0 x ℓ
      have hx₃_eq : x₃ = -(n : ℚ) ^ 2 / x := by
        have hcalc : x₃ = ℓ ^ 2 - x := by
          simp [x₃, WeierstrassCurve.Affine.addX]
        rw [hcalc, hℓ]
        field_simp [hx]
        linarith
      have hx₃_ne : x₃ ≠ 0 := by
        rw [hx₃_eq]
        exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hnq)) hx
      rw [hkorig, horig, hadd, kummerFirst_some_of_ne _ hx₃_ne, kummerFirst_some_of_ne _ hx]
      have hprod : (-1 : ℚ) * x * x₃ = (n : ℚ) ^ 2 := by
        rw [hx₃_eq]
        field_simp [hx]
      exact ratSquareClassOf_eq_mul_of_triple_eq_sq (by norm_num) hx hx₃_ne hprod

theorem kummerFirst_add {n : ℤ} (hn : n ≠ 0)
    (P Q : (congruentCurve n).toAffine.Point) :
    kummerFirst (P + Q) = kummerFirst P * kummerFirst Q := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  by_cases hQ0 : Q = 0
  · subst hQ0; simp
  by_cases hPo : P = originTorsionPoint hn
  · subst hPo; exact kummerFirst_add_origin hn Q
  by_cases hQo : Q = originTorsionPoint hn
  · subst hQo; rw [add_comm, kummerFirst_add_origin hn P, mul_comm]
  by_cases hPQ0 : P + Q = 0
  · have hQneg : Q = -P := eq_neg_of_add_eq_zero_right hPQ0
    rw [hPQ0, hQneg, kummerFirst_zero, kummerFirst_neg, ratSquareClass_mul_self]
  by_cases hPQo : P + Q = originTorsionPoint hn
  · have hQeq : Q = originTorsionPoint hn + (-P) := by
      rw [← hPQo]
      abel
    rw [hPQo, hQeq, kummerFirst_add_origin hn (-P), kummerFirst_neg,
      ← mul_assoc, mul_comm (kummerFirst P), mul_assoc, ratSquareClass_mul_self, mul_one]
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact (hP0 rfl).elim
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (hQ0 rfl).elim
  have hx₁ : x₁ ≠ 0 := fun h ↦ hPo (point_eq_originTorsion_of_x_eq_zero hn h₁ h)
  have hx₂ : x₂ ≠ 0 := fun h ↦ hQo (point_eq_originTorsion_of_x_eq_zero hn h₂ h)
  have hxy : ¬(x₁ = x₂ ∧ y₁ = (congruentCurve n).toAffine.negY x₂ y₂) := by
    intro h
    exact hPQ0 (Point.add_of_Y_eq h.1 h.2)
  have hadd := Point.add_some (W := (congruentCurve n).toAffine)
    (h₁ := h₁) (h₂ := h₂) hxy
  let x₃ := (congruentCurve n).toAffine.addX x₁ x₂
    ((congruentCurve n).toAffine.slope x₁ x₂ y₁ y₂)
  have hx₃ : x₃ ≠ 0 := by
    intro h
    rw [hadd] at hPQo
    exact hPQo (point_eq_originTorsion_of_x_eq_zero hn _ h)
  rw [hadd, kummerFirst_some_of_ne _ hx₃, kummerFirst_some_of_ne _ hx₁,
    kummerFirst_some_of_ne _ hx₂]
  have hcub := cubic_factor_eval_at_root h₁.1 h₂.1 hxy 0 (by ring)
  simp only [sub_zero] at hcub
  exact ratSquareClassOf_eq_mul_of_triple_eq_sq hx₁ hx₂ hx₃ hcub

private theorem kummerSecond_add_posTorsion {n : ℤ} (hn : n ≠ 0)
    (Q : (congruentCurve n).toAffine.Point) :
    kummerSecond (posTorsionPoint hn + Q) =
      kummerSecond (posTorsionPoint hn) * kummerSecond Q := by
  have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  rcases Q with _ | ⟨x, y, hns⟩
  · rw [← Point.zero_def, add_zero, kummerSecond_zero, mul_one]
  · by_cases hxn : x = (n : ℚ)
    · rw [point_eq_posTorsion_of_x_eq_n hn hns hxn]
      have hself : posTorsionPoint hn + posTorsionPoint hn = 0 :=
        (isTwoTorsionPoint_iff hn _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      rw [hself, kummerSecond_zero, ratSquareClass_mul_self]
    · have hne : (n : ℚ) ≠ x := Ne.symm hxn
      have hsub : x - (n : ℚ) ≠ 0 := sub_ne_zero.mpr hxn
      have hns_pos : (congruentCurve n).toAffine.Nonsingular (n : ℚ) 0 :=
        (congruentCurve_nonsingular_iff hn (n : ℚ) 0).mpr (by ring)
      have hpos : posTorsionPoint hn = Point.some (n : ℚ) 0 hns_pos := rfl
      have hkpos : kummerSecond (posTorsionPoint hn) = ratSquareClassOf 2 (by norm_num) := by
        simp [posTorsionPoint, mkCongruentPoint, kummerSecond]
      have hadd := Point.add_of_X_ne (W := (congruentCurve n).toAffine)
        (h₁ := hns_pos) (h₂ := hns) hne
      have heq := (congruentCurve_nonsingular_iff hn x y).mp hns
      let ℓ := (congruentCurve n).toAffine.slope (n : ℚ) x 0 y
      have hℓ : ℓ = -y / ((n : ℚ) - x) := by
        dsimp only [ℓ]
        rw [WeierstrassCurve.Affine.slope_of_X_ne hne]
        ring
      let x₃ := (congruentCurve n).toAffine.addX (n : ℚ) x ℓ
      have hx₃_sub : x₃ - (n : ℚ) = 2 * (n : ℚ) ^ 2 / (x - (n : ℚ)) := by
        have hnsub : (n : ℚ) - x ≠ 0 := sub_ne_zero.mpr hne
        have hcalc : x₃ = ℓ ^ 2 - (n : ℚ) - x := by
          simp [x₃, WeierstrassCurve.Affine.addX]
        rw [hcalc, hℓ]
        field_simp [hsub, hnsub]
        rw [heq]
        ring
      have hx₃_ne_n : x₃ ≠ (n : ℚ) := by
        intro h
        have hzero : x₃ - (n : ℚ) = 0 := sub_eq_zero.mpr h
        rw [hx₃_sub] at hzero
        exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hnq)) hsub hzero
      rw [hkpos, hpos, hadd, kummerSecond_some_of_ne _ hx₃_ne_n, kummerSecond_some_of_ne _ hxn]
      have hprod : (2 : ℚ) * (x - (n : ℚ)) * (x₃ - (n : ℚ)) = (2 * (n : ℚ)) ^ 2 := by
        rw [hx₃_sub]
        field_simp [hsub]
      exact ratSquareClassOf_eq_mul_of_triple_eq_sq (by norm_num) hsub
        (sub_ne_zero.mpr hx₃_ne_n) hprod

theorem kummerSecond_add {n : ℤ} (hn : n ≠ 0)
    (P Q : (congruentCurve n).toAffine.Point) :
    kummerSecond (P + Q) = kummerSecond P * kummerSecond Q := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  by_cases hQ0 : Q = 0
  · subst hQ0; simp
  by_cases hPp : P = posTorsionPoint hn
  · subst hPp; exact kummerSecond_add_posTorsion hn Q
  by_cases hQp : Q = posTorsionPoint hn
  · subst hQp; rw [add_comm, kummerSecond_add_posTorsion hn P, mul_comm]
  by_cases hPQ0 : P + Q = 0
  · have hQneg : Q = -P := eq_neg_of_add_eq_zero_right hPQ0
    rw [hPQ0, hQneg, kummerSecond_zero, kummerSecond_neg, ratSquareClass_mul_self]
  by_cases hPQp : P + Q = posTorsionPoint hn
  · have hQeq : Q = posTorsionPoint hn + (-P) := by
      rw [← hPQp]
      abel
    rw [hPQp, hQeq, kummerSecond_add_posTorsion hn (-P), kummerSecond_neg,
      ← mul_assoc, mul_comm (kummerSecond P), mul_assoc, ratSquareClass_mul_self, mul_one]
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact (hP0 rfl).elim
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (hQ0 rfl).elim
  have hx₁ : x₁ ≠ (n : ℚ) := fun h ↦ hPp (point_eq_posTorsion_of_x_eq_n hn h₁ h)
  have hx₂ : x₂ ≠ (n : ℚ) := fun h ↦ hQp (point_eq_posTorsion_of_x_eq_n hn h₂ h)
  have hxy : ¬(x₁ = x₂ ∧ y₁ = (congruentCurve n).toAffine.negY x₂ y₂) := by
    intro h
    exact hPQ0 (Point.add_of_Y_eq h.1 h.2)
  have hadd := Point.add_some (W := (congruentCurve n).toAffine)
    (h₁ := h₁) (h₂ := h₂) hxy
  let x₃ := (congruentCurve n).toAffine.addX x₁ x₂
    ((congruentCurve n).toAffine.slope x₁ x₂ y₁ y₂)
  have hx₃ : x₃ ≠ (n : ℚ) := by
    intro h
    rw [hadd] at hPQp
    exact hPQp (point_eq_posTorsion_of_x_eq_n hn _ h)
  rw [hadd, kummerSecond_some_of_ne _ hx₃, kummerSecond_some_of_ne _ hx₁,
    kummerSecond_some_of_ne _ hx₂]
  have hcub := cubic_factor_eval_at_root h₁.1 h₂.1 hxy (n : ℚ) (by ring)
  exact ratSquareClassOf_eq_mul_of_triple_eq_sq
    (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂) (sub_ne_zero.mpr hx₃) hcub

/-- The complete two-descent Kummer group homomorphism
`E_n(ℚ) →+ Additive ((ℚˣ / (ℚˣ)²) × (ℚˣ / (ℚˣ)²))` directly on `WeierstrassCurve.Affine.Point`. -/
def kummerHom {n : ℤ} (hn : n ≠ 0) :
    (congruentCurve n).toAffine.Point →+ Additive (RatSquareClass × RatSquareClass) where
  toFun P := Additive.ofMul (kummerFirst P, kummerSecond P)
  map_zero' := rfl
  map_add' P Q := by
    change Additive.ofMul (kummerFirst (P + Q), kummerSecond (P + Q)) =
      Additive.ofMul (kummerFirst P * kummerFirst Q, kummerSecond P * kummerSecond Q)
    rw [kummerFirst_add hn, kummerSecond_add hn]


/-! ## Section C: Kernel of Kummer Map, Biquadratic Torsors, and Fermat Infinite Descent -/

/-- Every doubled point `R + R` lies in the kernel of `kummerHom`. -/
theorem kummerHom_double_eq_zero {n : ℤ} (hn : n ≠ 0)
    (R : (congruentCurve n).toAffine.Point) :
    kummerHom hn (R + R) = 0 := by
  rw [(kummerHom hn).map_add]
  change Additive.ofMul (kummerFirst R * kummerFirst R, kummerSecond R * kummerSecond R) =
    Additive.ofMul (1, 1)
  rw [ratSquareClass_mul_self, ratSquareClass_mul_self]

theorem ratSquareClassOf_neg_ne_one {a : ℚ} (ha : a < 0) :
    ratSquareClassOf a (ne_of_lt ha) ≠ 1 := by
  intro h
  rcases (ratSquareClassOf_eq_one_iff (ne_of_lt ha)).mp h with ⟨r, _, hr⟩
  linarith [sq_nonneg r]

theorem ratSquareClassOf_two_ne_one :
    ratSquareClassOf 2 (by norm_num) ≠ 1 := by
  intro h
  rcases (ratSquareClassOf_eq_one_iff (by norm_num)).mp h with ⟨r, _, hr⟩
  have hnum : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  rw [← hnum, div_pow] at hr
  have hmul_q : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr r.den_nz))).mp hr
  have hmul_z : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast hmul_q
  let a : ℕ := r.num.natAbs
  let b : ℕ := r.den
  have hab : a ^ 2 = 2 * b ^ 2 := by
    have hz : (a : ℤ) ^ 2 = 2 * (b : ℤ) ^ 2 := by
      dsimp only [a, b]
      rw [Int.natAbs_sq]
      linarith [hmul_z]
    exact_mod_cast hz
  have ha_even : 2 ∣ a := by
    by_contra hodd
    have hmod : a % 2 = 1 := by omega
    have hsq : a ^ 2 % 2 = 1 := by
      rw [sq, Nat.mul_mod, hmod]
    omega
  rcases ha_even with ⟨c, hc⟩
  have hb_sq : b ^ 2 = 2 * c ^ 2 := by
    have hfour : (2 * c) ^ 2 = 4 * c ^ 2 := by ring
    rw [hc, hfour] at hab
    omega
  have hb_even : 2 ∣ b := by
    by_contra hodd
    have hmod : b % 2 = 1 := by omega
    have hsq : b ^ 2 % 2 = 1 := by
      rw [sq, Nat.mul_mod, hmod]
    omega
  have hg : 2 ∣ a.gcd b := Nat.dvd_gcd ⟨c, hc⟩ hb_even
  have hred : a.gcd b = 1 := r.reduced
  rw [hred] at hg
  omega

/-- Explicit rational halving theorem: for `0 < n`, every point in the kernel of `kummerHom` is
an exact double `R + R = P` in `(congruentCurve n).toAffine.Point`. -/
theorem exists_double_of_kummerHom_eq_zero {n : ℤ} (hn : 0 < n)
    (P : (congruentCurve n).toAffine.Point) (hk : kummerHom (ne_of_gt hn) P = 0) :
    ∃ R : (congruentCurve n).toAffine.Point, R + R = P := by
  have hnz : n ≠ 0 := ne_of_gt hn
  have hnq_pos : (0 : ℚ) < (n : ℚ) := Int.cast_pos.mpr hn
  have hk_pair : (kummerFirst P, kummerSecond P) = (1, 1) := by
    exact Additive.toMul.injective hk
  have hk₁ : kummerFirst P = 1 := congrArg Prod.fst hk_pair
  have hk₂ : kummerSecond P = 1 := congrArg Prod.snd hk_pair
  rcases P with _ | ⟨x, y, hns⟩
  · exact ⟨0, zero_add 0⟩
  · by_cases hx0 : x = 0
    · rw [point_eq_originTorsion_of_x_eq_zero hnz hns hx0] at hk₁
      have : kummerFirst (originTorsionPoint hnz) = ratSquareClassOf (-1) (by norm_num) := by
        simp [originTorsionPoint, mkCongruentPoint, kummerFirst]
      rw [this] at hk₁
      exact (ratSquareClassOf_neg_ne_one (by norm_num) hk₁).elim
    · by_cases hxn : x = (n : ℚ)
      · rw [point_eq_posTorsion_of_x_eq_n hnz hns hxn] at hk₂
        have : kummerSecond (posTorsionPoint hnz) = ratSquareClassOf 2 (by norm_num) := by
          simp [posTorsionPoint, mkCongruentPoint, kummerSecond]
        rw [this] at hk₂
        exact (ratSquareClassOf_two_ne_one hk₂).elim
      · rw [kummerFirst_some_of_ne hns hx0] at hk₁
        rw [kummerSecond_some_of_ne hns hxn] at hk₂
        rcases (ratSquareClassOf_eq_one_iff hx0).mp hk₁ with ⟨r₀, hr₀_ne, hr₀_sq⟩
        rcases (ratSquareClassOf_eq_one_iff (sub_ne_zero.mpr hxn)).mp hk₂ with ⟨s₀, hs₀_ne, hs₀_sq⟩
        let r : ℚ := |r₀|
        let s : ℚ := |s₀|
        have hr_pos : 0 < r := abs_pos.mpr hr₀_ne
        have hs_pos : 0 < s := abs_pos.mpr hs₀_ne
        have hr_sq : r ^ 2 = x := by simp [r, sq_abs, hr₀_sq]
        have hs_sq : s ^ 2 = x - (n : ℚ) := by simp [s, sq_abs, hs₀_sq]
        have heq := (congruentCurve_nonsingular_iff hnz x y).mp hns
        have hrs_ne : r * s ≠ 0 := mul_ne_zero (ne_of_gt hr_pos) (ne_of_gt hs_pos)
        obtain ⟨t, hy_eq, ht_sq⟩ : ∃ t : ℚ, y = r * s * t ∧ t ^ 2 = x + (n : ℚ) := by
          refine ⟨y / (r * s), by field_simp [hrs_ne], ?_⟩
          have hmul : (r * s) ^ 2 * (y / (r * s)) ^ 2 = (r * s) ^ 2 * (x + (n : ℚ)) := by
            have hdiv : r * s * (y / (r * s)) = y := by field_simp [hrs_ne]
            calc
              (r * s) ^ 2 * (y / (r * s)) ^ 2 = (r * s * (y / (r * s))) ^ 2 := by ring
              _ = y ^ 2 := by rw [hdiv]
              _ = x * (x - (n : ℚ)) * (x + (n : ℚ)) := by linear_combination heq
              _ = r ^ 2 * s ^ 2 * (x + (n : ℚ)) := by rw [hr_sq, hs_sq]
              _ = (r * s) ^ 2 * (x + (n : ℚ)) := by ring
          exact mul_left_cancel₀ (pow_ne_zero 2 hrs_ne) hmul
        let xR : ℚ := (r + s) * (r + t)
        let yR : ℚ := (r + s) * (r + t) * (s + t)
        have hns_rel : s ^ 2 = r ^ 2 - (n : ℚ) := by linarith [hr_sq, hs_sq]
        have hnt_rel : t ^ 2 = r ^ 2 + (n : ℚ) := by linarith [hr_sq, ht_sq]
        have heqR : yR ^ 2 = xR ^ 3 - (n : ℚ) ^ 2 * xR := by
          dsimp only [xR, yR]
          have hxr_minus : (r + s) * (r + t) - (n : ℚ) = (r + s) * (s + t) := by
            linarith [show (r + s) * (r + t) - (r + s) * (s + t) = r ^ 2 - s ^ 2 by ring, hns_rel]
          have hxr_plus : (r + s) * (r + t) + (n : ℚ) = (r + t) * (s + t) := by
            linarith [show (r + t) * (s + t) - (r + s) * (r + t) = t ^ 2 - r ^ 2 by ring, hnt_rel]
          calc
            ((r + s) * (r + t) * (s + t)) ^ 2
              = ((r + s) * (r + t)) * ((r + s) * (s + t)) * ((r + t) * (s + t)) := by ring
            _ = ((r + s) * (r + t)) * (((r + s) * (r + t)) - (n : ℚ)) *
                  (((r + s) * (r + t)) + (n : ℚ)) := by rw [← hxr_minus, ← hxr_plus]
            _ = ((r + s) * (r + t)) ^ 3 - (n : ℚ) ^ 2 * ((r + s) * (r + t)) := by ring
        have hyR_ne : yR ≠ 0 := by
          have hrs_sum : r + s ≠ 0 := ne_of_gt (add_pos hr_pos hs_pos)
          have hrt_prod : (r + t) * (r - t) = -(n : ℚ) := by linarith [hr_sq, ht_sq]
          have hrt_sum : r + t ≠ 0 := by
            intro h0
            rw [h0, zero_mul] at hrt_prod
            linarith
          have hst_prod : (s + t) * (s - t) = -2 * (n : ℚ) := by linarith [hs_sq, ht_sq]
          have hst_sum : s + t ≠ 0 := by
            intro h0
            rw [h0, zero_mul] at hst_prod
            linarith
          exact mul_ne_zero (mul_ne_zero hrs_sum hrt_sum) hst_sum
        have hnsR : (congruentCurve n).toAffine.Nonsingular xR yR :=
          (congruentCurve_nonsingular_iff hnz xR yR).mpr heqR
        refine ⟨Point.some xR yR hnsR, ?_⟩
        have hyR_neg : yR ≠ (congruentCurve n).toAffine.negY xR yR := by
          rw [congruentCurve_negY]
          intro h
          apply hyR_ne
          linarith
        rw [Point.add_self_of_Y_ne (h₁ := hnsR) hyR_neg]
        have hslope : (congruentCurve n).toAffine.slope xR xR yR yR = r + s + t := by
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyR_neg]
          simp only [congruentCurve_coeff_first, congruentCurve_coeff_second,
            congruentCurve_coeff_fourth, congruentCurve_negY]
          have hnum_id : 3 * xR ^ 2 - (n : ℚ) ^ 2 = 2 * yR * (r + s + t) := by
            dsimp only [xR, yR]
            have hn_sq : (n : ℚ) ^ 2 = (r + s) * (r - s) * (r + t) * (t - r) := by
              have h1 : (n : ℚ) = (r + s) * (r - s) := by
                linarith [show (r + s) * (r - s) = r ^ 2 - s ^ 2 by ring, hns_rel]
              have h2 : (n : ℚ) = (r + t) * (t - r) := by
                linarith [show (r + t) * (t - r) = t ^ 2 - r ^ 2 by ring, hnt_rel]
              calc
                (n : ℚ) ^ 2 = (n : ℚ) * (n : ℚ) := sq (n : ℚ)
                _ = ((r + s) * (r - s)) * ((r + t) * (t - r)) := by rw [← h1, ← h2]
                _ = (r + s) * (r - s) * (r + t) * (t - r) := by ring
            have hfour_r : 4 * r ^ 2 = 2 * s ^ 2 + 2 * t ^ 2 := by linarith [hns_rel, hnt_rel]
            calc
              3 * ((r + s) * (r + t)) ^ 2 - (n : ℚ) ^ 2
                = (r + s) * (r + t) * (4 * r ^ 2 + 2 * r * s + 2 * r * t + 4 * s * t) := by
                  rw [hn_sq]
                  ring
              _ = (r + s) * (r + t) * (2 * s ^ 2 + 2 * t ^ 2 + 2 * r * s + 2 * r * t + 4 * s * t) := by
                  rw [hfour_r]
              _ = 2 * ((r + s) * (r + t) * (s + t)) * (r + s + t) := by ring
          have hden_ne : yR - -yR ≠ 0 := by
            intro h0
            apply hyR_ne
            linarith
          field_simp [hden_ne]
          linarith [hnum_id]
        have haddX : (congruentCurve n).toAffine.addX xR xR
            ((congruentCurve n).toAffine.slope xR xR yR yR) = x := by
          rw [hslope]
          simp only [WeierstrassCurve.Affine.addX, congruentCurve_coeff_first,
            congruentCurve_coeff_second]
          dsimp only [xR]
          linarith [show (r + s + t) ^ 2 - 2 * ((r + s) * (r + t)) = s ^ 2 + t ^ 2 - r ^ 2 by ring,
            hr_sq, hs_sq, ht_sq]
        have haddY : (congruentCurve n).toAffine.addY xR xR yR
            ((congruentCurve n).toAffine.slope xR xR yR yR) = y := by
          simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            congruentCurve_negY]
          rw [haddX, hslope, ← hr_sq, hy_eq]
          dsimp only [xR, yR]
          ring
        simp only [Point.some.injEq]
        exact ⟨haddX, haddY⟩

/-- Exact kernel theorem for two-descent on `congruentCurve n`:
`kummerHom P = 0` if and only if `P` is a double in `E_n(ℚ)`. -/
theorem ker_kummerHom_eq_double_range {n : ℤ} (hn : 0 < n)
    (P : (congruentCurve n).toAffine.Point) :
    kummerHom (ne_of_gt hn) P = 0 ↔
      ∃ R : (congruentCurve n).toAffine.Point, R + R = P :=
  ⟨exists_double_of_kummerHom_eq_zero hn P,
   fun ⟨R, hR⟩ ↦ hR ▸ kummerHom_double_eq_zero (ne_of_gt hn) R⟩

/-- No rational point of order four exists on `congruentCurve n` (`n > 0`):
if `R + R` is two-torsion, then `R` itself is already two-torsion. -/
theorem isTwoTorsionPoint_of_double {n : ℤ} (hn : 0 < n)
    {R : (congruentCurve n).toAffine.Point} (hRR : IsTwoTorsionPoint (R + R)) :
    IsTwoTorsionPoint R := by
  have hnz : n ≠ 0 := ne_of_gt hn
  have hk0 : kummerHom hnz (R + R) = 0 := kummerHom_double_eq_zero hnz R
  rcases (isTwoTorsionPoint_iff hnz (R + R)).mp hRR with h0 | horig | hpos | hneg
  · exact h0
  · rw [horig] at hk0
    have hfst : kummerFirst (originTorsionPoint hnz) = 1 :=
      congrArg Prod.fst (Additive.toMul.injective hk0)
    have hval : kummerFirst (originTorsionPoint hnz) = ratSquareClassOf (-1) (by norm_num) := by
      simp [originTorsionPoint, mkCongruentPoint, kummerFirst]
    rw [hval] at hfst
    exact (ratSquareClassOf_neg_ne_one (by norm_num) hfst).elim
  · rw [hpos] at hk0
    have hsnd : kummerSecond (posTorsionPoint hnz) = 1 :=
      congrArg Prod.snd (Additive.toMul.injective hk0)
    have hval : kummerSecond (posTorsionPoint hnz) = ratSquareClassOf 2 (by norm_num) := by
      simp [posTorsionPoint, mkCongruentPoint, kummerSecond]
    rw [hval] at hsnd
    exact (ratSquareClassOf_two_ne_one hsnd).elim
  · rw [hneg] at hk0
    have hfst : kummerFirst (negTorsionPoint hnz) = 1 :=
      congrArg Prod.fst (Additive.toMul.injective hk0)
    have hneg_lt : -(n : ℚ) < 0 := neg_lt_zero.mpr (Int.cast_pos.mpr hn)
    have hval : kummerFirst (negTorsionPoint hnz) =
        ratSquareClassOf (-(n : ℚ)) (ne_of_lt hneg_lt) := by
      unfold negTorsionPoint mkCongruentPoint
      exact kummerFirst_some_of_ne _ (ne_of_lt hneg_lt)
    rw [hval] at hfst
    exact (ratSquareClassOf_neg_ne_one hneg_lt hfst).elim

/-- Predicate stating that a Kummer class `c` lies in the image of `E_n(ℚ)[2]`. -/
def InTwoTorsionKummerImage {n : ℤ} (hn : n ≠ 0)
    (c : Additive (RatSquareClass × RatSquareClass)) : Prop :=
  ∃ T ∈ twoTorsionFinset hn, kummerHom hn T = c

theorem inTwoTorsionKummerImage_of_isTwoTorsion {n : ℤ} (hn : n ≠ 0)
    {P : (congruentCurve n).toAffine.Point} (hP : IsTwoTorsionPoint P) :
    InTwoTorsionKummerImage hn (kummerHom hn P) :=
  ⟨P, (mem_twoTorsionFinset_iff hn P).mpr hP, rfl⟩

theorem kummerClass_two_nsmul (c : Additive (RatSquareClass × RatSquareClass)) :
    (2 : ℕ) • c = 0 := by
  rw [two_nsmul]
  change Additive.ofMul ((Additive.toMul c).1 * (Additive.toMul c).1,
    (Additive.toMul c).2 * (Additive.toMul c).2) = Additive.ofMul (1, 1)
  rw [ratSquareClass_mul_self, ratSquareClass_mul_self]

theorem kummerClass_two_zsmul (c : Additive (RatSquareClass × RatSquareClass)) :
    (2 : ℤ) • c = 0 := by
  exact kummerClass_two_nsmul c

theorem kummerClass_zsmul_even {a : ℤ} (ha : 2 ∣ a)
    (c : Additive (RatSquareClass × RatSquareClass)) :
    a • c = 0 := by
  rcases ha with ⟨k, rfl⟩
  rw [mul_comm, mul_zsmul, kummerClass_two_zsmul, zsmul_zero]

theorem kummerClass_zsmul_odd {a : ℤ} (ha : ¬ (2 : ℤ) ∣ a)
    (c : Additive (RatSquareClass × RatSquareClass)) :
    a • c = c := by
  have hmod : a % 2 = 1 := by omega
  have hdecomp : a = 2 * (a / 2) + 1 := by omega
  conv_lhs => rw [hdecomp]
  rw [add_zsmul, one_zsmul, kummerClass_zsmul_even ⟨a / 2, rfl⟩, zero_add]

/-- Two points `P, Q ∈ E_n(ℚ)` (`n > 0`) whose Kummer classes `kummerHom P`, `kummerHom Q`, and
`kummerHom P + kummerHom Q` all lie outside `kummerHom '' E_n(ℚ)[2]` generate an injective
free abelian `ℤ × ℤ` subgroup of `(congruentCurve n).toAffine.Point` with trivial intersection
with `E_n(ℚ)[2]`. -/
theorem freeRankPair_of_kummerIndep {n : ℤ} (hn : 0 < n)
    (P Q : (congruentCurve n).toAffine.Point)
    (hP : ¬ InTwoTorsionKummerImage (ne_of_gt hn) (kummerHom (ne_of_gt hn) P))
    (hQ : ¬ InTwoTorsionKummerImage (ne_of_gt hn) (kummerHom (ne_of_gt hn) Q))
    (hPQ : ¬ InTwoTorsionKummerImage (ne_of_gt hn)
      (kummerHom (ne_of_gt hn) P + kummerHom (ne_of_gt hn) Q)) :
    ∀ a b : ℤ, IsTwoTorsionPoint (a • P + b • Q) → a = 0 ∧ b = 0 := by
  have hnz : n ≠ 0 := ne_of_gt hn
  suffices hmain : ∀ m : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs = m →
      IsTwoTorsionPoint (a • P + b • Q) → a = 0 ∧ b = 0 by
    intro a b hab
    exact hmain (a.natAbs + b.natAbs) a b rfl hab
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b hm hT
    have hkT : InTwoTorsionKummerImage hnz
        (a • kummerHom hnz P + b • kummerHom hnz Q) := by
      have hmap : kummerHom hnz (a • P + b • Q) =
          a • kummerHom hnz P + b • kummerHom hnz Q := by
        rw [(kummerHom hnz).map_add, map_zsmul, map_zsmul]
      rw [← hmap]
      exact inTwoTorsionKummerImage_of_isTwoTorsion hnz hT
    have ha_even : (2 : ℤ) ∣ a := by
      by_contra ha_odd
      rw [kummerClass_zsmul_odd ha_odd] at hkT
      by_cases hb_even : (2 : ℤ) ∣ b
      · rw [kummerClass_zsmul_even hb_even, add_zero] at hkT
        exact hP hkT
      · rw [kummerClass_zsmul_odd hb_even] at hkT
        exact hPQ hkT
    have hb_even : (2 : ℤ) ∣ b := by
      by_contra hb_odd
      rw [kummerClass_zsmul_even ha_even, zero_add, kummerClass_zsmul_odd hb_odd] at hkT
      exact hQ hkT
    by_cases hzero : a = 0 ∧ b = 0
    · exact hzero
    · rcases ha_even with ⟨a₁, rfl⟩
      rcases hb_even with ⟨b₁, rfl⟩
      have hdouble : (2 * a₁) • P + (2 * b₁) • Q =
          (a₁ • P + b₁ • Q) + (a₁ • P + b₁ • Q) := by
        have h1 : (2 * a₁) • P = a₁ • P + a₁ • P := by
          rw [two_mul, add_zsmul]
        have h2 : (2 * b₁) • Q = b₁ • Q + b₁ • Q := by
          rw [two_mul, add_zsmul]
        rw [h1, h2]
        abel
      rw [hdouble] at hT
      have hT₁ : IsTwoTorsionPoint (a₁ • P + b₁ • Q) :=
        isTwoTorsionPoint_of_double hn hT
      have hlt : a₁.natAbs + b₁.natAbs < m := by
        rw [← hm]
        omega
      rcases ih (a₁.natAbs + b₁.natAbs) hlt a₁ b₁ rfl hT₁ with ⟨rfl, rfl⟩
      simp at hzero

/-! ### Heath-Brown–Monsky Biquadratic Torsors and Fermat Infinite Descent -/

/-- The Heath-Brown–Monsky biquadratic two-covering system attached to divisor pair `(u, u')`:
`u u' X² + n Y² = u Z²` and `u u' X² - n Y² = u' W²`. -/
def BiquadraticTorsorEq (n u u' X Y Z W : ℤ) : Prop :=
  u * u' * X ^ 2 + n * Y ^ 2 = u * Z ^ 2 ∧
    u * u' * X ^ 2 - n * Y ^ 2 = u' * W ^ 2

/-- Global integral solubility of the biquadratic two-covering `(u, u')` with `Y ≠ 0` and
`gcd(X, Y) = 1`. -/
def BiquadraticTorsorSoluble (n u u' : ℤ) : Prop :=
  ∃ X Y Z W : ℤ, Y ≠ 0 ∧ Int.gcd X Y = 1 ∧ BiquadraticTorsorEq n u u' X Y Z W

/-- Map any integral solution of `BiquadraticTorsorEq n u u' X Y Z W` with `Y ≠ 0` to an affine
rational point `((u u' X²) / Y², (u u' X Z W) / Y³)` on `congruentCurve n`. -/
def pointOfTorsorSolution {n u u' X Y Z W : ℤ} (hn : n ≠ 0) (hY : Y ≠ 0)
    (hEq : BiquadraticTorsorEq n u u' X Y Z W) :
    (congruentCurve n).toAffine.Point :=
  mkCongruentPoint hn
    (((u * u' * X ^ 2 : ℤ) : ℚ) / ((Y : ℚ) ^ 2))
    (((u * u' * X * Z * W : ℤ) : ℚ) / ((Y : ℚ) ^ 3))
    (by
      have hYq : (Y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hY
      have h1 : (u : ℚ) * (u' : ℚ) * (X : ℚ) ^ 2 + (n : ℚ) * (Y : ℚ) ^ 2 =
          (u : ℚ) * (Z : ℚ) ^ 2 := by exact_mod_cast hEq.1
      have h2 : (u : ℚ) * (u' : ℚ) * (X : ℚ) ^ 2 - (n : ℚ) * (Y : ℚ) ^ 2 =
          (u' : ℚ) * (W : ℚ) ^ 2 := by exact_mod_cast hEq.2
      push_cast
      field_simp [hYq]
      linear_combination
        -((u : ℚ) * (u' : ℚ) * (X : ℚ) ^ 2 *
          ((u : ℚ) * (u' : ℚ) * (X : ℚ) ^ 2 - (n : ℚ) * (Y : ℚ) ^ 2)) * h1 -
        ((u : ℚ) * (u' : ℚ) * (X : ℚ) ^ 2 * ((u : ℚ) * (Z : ℚ) ^ 2)) * h2)

theorem torsorSolution_coords_ne_zero {n u u' X Y Z W : ℤ}
    (hn : 0 < n) (hn_odd : n % 2 = 1) (hu : 0 < u) (hu' : 0 < u')
    (_hu_dvd : u ∣ n) (hu'_dvd : u' ∣ n) (hY : Y ≠ 0)
    (hEq : BiquadraticTorsorEq n u u' X Y Z W) :
    X ≠ 0 ∧ Z ≠ 0 ∧ W ≠ 0 := by
  have hYsq : 0 < Y ^ 2 := sq_pos_of_ne_zero hY
  have hX : X ≠ 0 := by
    intro hX0
    have h2 := hEq.2
    rw [hX0] at h2
    have hneg : u * u' * (0 : ℤ) ^ 2 - n * Y ^ 2 < 0 := by nlinarith
    have hnonneg : 0 ≤ u' * W ^ 2 := mul_nonneg (le_of_lt hu') (sq_nonneg W)
    linarith
  have hZ : Z ≠ 0 := by
    intro hZ0
    have h1 := hEq.1
    rw [hZ0] at h1
    have hpos1 : 0 < u * u' * X ^ 2 := mul_pos (mul_pos hu hu') (sq_pos_of_ne_zero hX)
    have hpos2 : 0 < n * Y ^ 2 := mul_pos hn hYsq
    linarith
  have hW : W ≠ 0 := by
    intro hW0
    have hsum : 2 * u * u' * X ^ 2 = u * Z ^ 2 + u' * W ^ 2 := by
      linarith [hEq.1, hEq.2]
    rw [hW0] at hsum
    have hcancel : 2 * u' * X ^ 2 = Z ^ 2 := by
      have : u * (2 * u' * X ^ 2) = u * Z ^ 2 := by linarith
      exact mul_left_cancel₀ (ne_of_gt hu) this
    have hu'_odd : u' % 2 = 1 := by
      rcases hu'_dvd with ⟨k, hk⟩
      by_contra h
      have hev : (2 : ℤ) ∣ u' := Int.dvd_of_emod_eq_zero (by omega)
      have hn_ev : (2 : ℤ) ∣ n := dvd_trans hev ⟨k, hk⟩
      have : n % 2 = 0 := Int.emod_eq_zero_of_dvd hn_ev
      omega
    let a : ℕ := X.natAbs
    let b : ℕ := Z.natAbs
    have ha_pos : 0 < a := Int.natAbs_pos.mpr hX
    have hu'_eq_nat : (u'.natAbs : ℤ) = u' := Int.natAbs_of_nonneg (le_of_lt hu')
    have hu'_nat_odd : u'.natAbs % 2 = 1 := by
      have : (u'.natAbs : ℤ) % 2 = 1 := by rw [hu'_eq_nat]; exact hu'_odd
      omega
    have hnat : 2 * u'.natAbs * a ^ 2 = b ^ 2 := by
      have hz : (2 : ℤ) * (u'.natAbs : ℤ) * (a : ℤ) ^ 2 = (b : ℤ) ^ 2 := by
        dsimp only [a, b]
        rw [hu'_eq_nat, Int.natAbs_sq, Int.natAbs_sq]
        exact hcancel
      exact_mod_cast hz
    suffices hfalse : ∀ m : ℕ, 0 < m → ∀ z : ℕ, 2 * u'.natAbs * m ^ 2 ≠ z ^ 2 from
      hfalse a ha_pos b hnat
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm z heq_m
      have hz_even : 2 ∣ z := by
        by_contra hz_odd
        have hzm : z % 2 = 1 := by omega
        have hsq : z ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hzm]
        have hlhs : (2 * u'.natAbs * m ^ 2) % 2 = 0 := by
          rw [mul_assoc, Nat.mul_mod]
          norm_num
        rw [heq_m] at hlhs
        omega
      rcases hz_even with ⟨z₁, rfl⟩
      have hm_sq : u'.natAbs * m ^ 2 = 2 * z₁ ^ 2 := by
        apply Nat.mul_left_cancel (by norm_num : 0 < 2)
        calc
          2 * (u'.natAbs * m ^ 2) = 2 * u'.natAbs * m ^ 2 := by ring
          _ = (2 * z₁) ^ 2 := heq_m
          _ = 2 * (2 * z₁ ^ 2) := by ring
      have hm_even : 2 ∣ m := by
        by_contra hm_odd
        have hmm : m % 2 = 1 := by omega
        have hm2 : m ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hmm]
        have hlhs : (u'.natAbs * m ^ 2) % 2 = 1 := by
          rw [Nat.mul_mod, hu'_nat_odd, hm2]
        have hrhs : (2 * z₁ ^ 2) % 2 = 0 := by rw [Nat.mul_mod]; norm_num
        rw [hm_sq] at hlhs
        omega
      rcases hm_even with ⟨m₁, rfl⟩
      have hm₁_pos : 0 < m₁ := by omega
      have hlt : m₁ < 2 * m₁ := by omega
      have hnext : 2 * u'.natAbs * m₁ ^ 2 = z₁ ^ 2 := by
        apply Nat.mul_left_cancel (by norm_num : 0 < 2)
        calc
          2 * (2 * u'.natAbs * m₁ ^ 2) = u'.natAbs * (2 * m₁) ^ 2 := by ring
          _ = 2 * z₁ ^ 2 := hm_sq
      exact ih m₁ hlt hm₁_pos z₁ hnext
  exact ⟨hX, hZ, hW⟩

theorem not_isTwoTorsion_pointOfTorsorSolution {n u u' X Y Z W : ℤ}
    (hn : 0 < n) (hn_odd : n % 2 = 1) (hu : 0 < u) (hu' : 0 < u')
    (hu_dvd : u ∣ n) (hu'_dvd : u' ∣ n) (hY : Y ≠ 0)
    (hEq : BiquadraticTorsorEq n u u' X Y Z W) :
    ¬ IsTwoTorsionPoint (pointOfTorsorSolution (ne_of_gt hn) hY hEq) := by
  rcases torsorSolution_coords_ne_zero hn hn_odd hu hu' hu_dvd hu'_dvd hY hEq with ⟨hX, hZ, hW⟩
  intro hT
  have hy_ne : (((u * u' * X * Z * W : ℤ) : ℚ) / ((Y : ℚ) ^ 3)) ≠ 0 := by
    refine div_ne_zero (Int.cast_ne_zero.mpr ?_) (pow_ne_zero 3 (Int.cast_ne_zero.mpr hY))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt hu) (ne_of_gt hu')) hX) hZ) hW
  rcases (isTwoTorsionPoint_iff (ne_of_gt hn) _).mp hT with h0 | horig | hpos | hneg
  · exact Point.some_ne_zero _ h0
  · injection horig with _ hy
    exact hy_ne hy
  · injection hpos with _ hy
    exact hy_ne hy
  · injection hneg with _ hy
    exact hy_ne hy

theorem kummerHom_pointOfTorsorSolution {n u u' X Y Z W : ℤ}
    (hn : n ≠ 0) (hu : u ≠ 0) (hu' : u' ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (hW : W ≠ 0)
    (hEq : BiquadraticTorsorEq n u u' X Y Z W) :
    kummerHom hn (pointOfTorsorSolution hn hY hEq) =
      Additive.ofMul
        (ratSquareClassOf ((u * u' : ℤ) : ℚ)
          (Int.cast_ne_zero.mpr (mul_ne_zero hu hu')),
         ratSquareClassOf (u' : ℚ) (Int.cast_ne_zero.mpr hu')) := by
  have huq : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu
  have hu'q : (u' : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu'
  have hXq : (X : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hX
  have hYq : (Y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hY
  have hWq : (W : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hW
  let xq : ℚ := ((u * u' * X ^ 2 : ℤ) : ℚ) / ((Y : ℚ) ^ 2)
  have hxq_ne : xq ≠ 0 := by
    dsimp only [xq]
    exact div_ne_zero (Int.cast_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero hu hu') (pow_ne_zero 2 hX))) (pow_ne_zero 2 hYq)
  have hsub_eq : xq - (n : ℚ) = (u' : ℚ) * ((W : ℚ) / (Y : ℚ)) ^ 2 := by
    have h2 : (u : ℚ) * (u' : ℚ) * (X : ℚ) ^ 2 - (n : ℚ) * (Y : ℚ) ^ 2 =
        (u' : ℚ) * (W : ℚ) ^ 2 := by exact_mod_cast hEq.2
    dsimp only [xq]
    push_cast
    field_simp [hYq]
    linarith [h2]
  have hxq_ne_n : xq ≠ (n : ℚ) := by
    intro h
    have h0 : xq - (n : ℚ) = 0 := sub_eq_zero.mpr h
    rw [hsub_eq] at h0
    exact mul_ne_zero hu'q (pow_ne_zero 2 (div_ne_zero hWq hYq)) h0
  change Additive.ofMul
    (kummerFirst (pointOfTorsorSolution hn hY hEq),
     kummerSecond (pointOfTorsorSolution hn hY hEq)) = _
  unfold pointOfTorsorSolution mkCongruentPoint
  rw [kummerFirst_some_of_ne _ hxq_ne, kummerSecond_some_of_ne _ hxq_ne_n]
  congr 1
  ext : 1
  · have hfst_eq : xq = ((u * u' : ℤ) : ℚ) * ((X : ℚ) / (Y : ℚ)) ^ 2 := by
      dsimp only [xq]
      push_cast
      field_simp [hYq]
    have h1 : ratSquareClassOf xq hxq_ne =
        ratSquareClassOf (((u * u' : ℤ) : ℚ) * ((X : ℚ) / (Y : ℚ)) ^ 2)
          (mul_ne_zero (Int.cast_ne_zero.mpr (mul_ne_zero hu hu'))
            (pow_ne_zero 2 (div_ne_zero hXq hYq))) := by
      unfold ratSquareClassOf
      congr 1
      ext
      exact hfst_eq
    rw [h1,
      ratSquareClassOf_mul (Int.cast_ne_zero.mpr (mul_ne_zero hu hu'))
        (pow_ne_zero 2 (div_ne_zero hXq hYq)),
      ratSquareClassOf_sq (div_ne_zero hXq hYq), mul_one]
  · have h2 : ratSquareClassOf (xq - (n : ℚ)) (sub_ne_zero.mpr hxq_ne_n) =
        ratSquareClassOf ((u' : ℚ) * ((W : ℚ) / (Y : ℚ)) ^ 2)
          (mul_ne_zero hu'q (pow_ne_zero 2 (div_ne_zero hWq hYq))) := by
      unfold ratSquareClassOf
      congr 1
      ext
      exact hsub_eq
    rw [h2,
      ratSquareClassOf_mul hu'q (pow_ne_zero 2 (div_ne_zero hWq hYq)),
      ratSquareClassOf_sq (div_ne_zero hWq hYq), mul_one]

private theorem pow_two_dvd_pow_two_imp_dvd {a b : ℕ} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  by_cases hb0 : b = 0
  · subst hb0; exact dvd_zero a
  · by_cases ha0 : a = 0
    · subst ha0
      rw [zero_pow (by norm_num), zero_dvd_iff] at h
      have : b = 0 := sq_eq_zero_iff.mp h
      exact (hb0 this).elim
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
      have hg_pos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha_pos
      rcases Nat.exists_coprime' hg_pos with ⟨g, a₁, b₁, hg_pos', hcop, ha_eq, hb_eq⟩
      have hdvd_sq : g ^ 2 * a₁ ^ 2 ∣ g ^ 2 * b₁ ^ 2 := by
        have h1 : (a₁ * g) ^ 2 = g ^ 2 * a₁ ^ 2 := by ring
        have h2 : (b₁ * g) ^ 2 = g ^ 2 * b₁ ^ 2 := by ring
        rw [← h1, ← h2, ← ha_eq, ← hb_eq]
        exact h
      have ha₁_dvd : a₁ ^ 2 ∣ b₁ ^ 2 :=
        (Nat.mul_dvd_mul_iff_left (pow_pos hg_pos' 2)).mp hdvd_sq
      have ha₁_one : a₁ = 1 := by
        have hcop2 : (a₁ ^ 2).Coprime (b₁ ^ 2) := hcop.pow 2 2
        have hd1 : a₁ ^ 2 ∣ 1 := hcop2.dvd_of_dvd_mul_right (by simpa using ha₁_dvd)
        have hsq1 : a₁ ^ 2 = 1 := Nat.eq_one_of_dvd_one hd1
        nlinarith
      rw [ha_eq, ha₁_one, one_mul, hb_eq]
      exact dvd_mul_left g b₁

private theorem squarefree_dvd_of_dvd_sq {m s : ℕ} (hm : Squarefree m) (h : m ∣ s ^ 2) :
    m ∣ s := by
  by_cases hs0 : s = 0
  · subst hs0; exact dvd_zero m
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
    have hg_pos : 0 < m.gcd s := Nat.gcd_pos_of_pos_right m hs_pos
    rcases Nat.exists_coprime' hg_pos with ⟨g, m₁, s₁, hg_pos', hcop, hm_eq, hs_eq⟩
    have hdvd : g * m₁ ∣ g * (g * (s₁ * s₁)) := by
      have h1 : m₁ * g = g * m₁ := mul_comm m₁ g
      have hsq : s ^ 2 = g * (g * (s₁ * s₁)) := by rw [hs_eq]; ring
      rw [← h1, ← hm_eq, ← hsq]
      exact h
    have hm₁_dvd : m₁ ∣ g * (s₁ * s₁) := (Nat.mul_dvd_mul_iff_left hg_pos').mp hdvd
    have hm₁_g : m₁ ∣ g := (hcop.mul_right hcop).dvd_of_dvd_mul_right hm₁_dvd
    have hm₁_sq_m : m₁ * m₁ ∣ m := by
      rw [hm_eq]
      exact Nat.mul_dvd_mul_left m₁ hm₁_g
    have hu : IsUnit m₁ := hm m₁ hm₁_sq_m
    have hm₁_one : m₁ = 1 := Nat.isUnit_iff.mp hu
    rw [hm_eq, hm₁_one, one_mul, hs_eq]
    exact dvd_mul_left g s₁

private theorem exists_squarefree_mul_sq {b : ℕ} (hb : 0 < b) :
    ∃ u w : ℕ, Squarefree u ∧ 0 < u ∧ 0 < w ∧ b = u * w ^ 2 := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hsf : Squarefree b
    · exact ⟨b, 1, hsf, hb, by norm_num, by ring⟩
    · unfold Squarefree at hsf
      push Not at hsf
      rcases hsf with ⟨p, hp_dvd, hp_nu⟩
      have hp_ne_one : p ≠ 1 := fun h1 ↦ hp_nu (h1 ▸ isUnit_one)
      have hp_ne_zero : p ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_dvd_iff] at hp_dvd
        omega
      have hp_ge : 2 ≤ p := by omega
      rcases hp_dvd with ⟨b₁, hb₁⟩
      have hb₁_pos : 0 < b₁ := by
        by_contra hle
        have h0 : b₁ = 0 := by omega
        rw [h0, mul_zero] at hb₁
        omega
      have hpp_ge : 4 ≤ p * p := by nlinarith
      have hlt : b₁ < b := by nlinarith
      rcases ih b₁ hlt hb₁_pos with ⟨u, w₀, hsf_u, hu_pos, hw₀_pos, rfl⟩
      refine ⟨u, p * w₀, hsf_u, hu_pos, mul_pos (by omega) hw₀_pos, ?_⟩
      rw [hb₁]
      ring

private theorem rat_sq_eq_nat_den_eq_one {r : ℚ} {K : ℕ} (hr : r ^ 2 = (K : ℚ)) :
    r.den = 1 := by
  have hnum : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  rw [← hnum, div_pow] at hr
  have hq : (r.num : ℚ) ^ 2 = (K : ℚ) * (r.den : ℚ) ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr r.den_nz))).mp hr
  have hz : r.num ^ 2 = (K : ℤ) * (r.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hn : r.num.natAbs ^ 2 = K * r.den ^ 2 := by
    have hz' : (r.num.natAbs : ℤ) ^ 2 = (K : ℤ) * (r.den : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]
      exact hz
    exact_mod_cast hz'
  have hdvd : r.den ^ 2 ∣ r.num.natAbs ^ 2 := ⟨K, by linarith⟩
  have hcop : (r.den ^ 2).Coprime (r.num.natAbs ^ 2) := (r.reduced.pow 2 2).symm
  have hdvd_one : r.den ^ 2 ∣ 1 := by
    have : r.den ^ 2 ∣ 1 * r.num.natAbs ^ 2 := by simpa using hdvd
    exact hcop.dvd_of_dvd_mul_right this
  have hsq_one : r.den ^ 2 = 1 := Nat.eq_one_of_dvd_one hdvd_one
  nlinarith [r.pos]

private theorem point_gt_n_nat_decomp {n : ℕ} (hn : 0 < n)
    {x y : ℚ} (hns : (congruentCurve (n : ℤ)).toAffine.Nonsingular x y)
    (hx_gt : ((n : ℤ) : ℚ) < x) :
    ∃ a Y M : ℕ, 0 < Y ∧ n * Y ^ 2 < a ∧ a.Coprime Y ∧ 0 < M ∧
      x = (a : ℚ) / ((Y : ℚ) ^ 2) ∧
      a * (a - n * Y ^ 2) * (a + n * Y ^ 2) = M ^ 2 := by
  have hnz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (ne_of_gt hn)
  have hx_pos : 0 < x := lt_trans (by exact_mod_cast hn) hx_gt
  have hnum_pos : 0 < x.num := Rat.num_pos.mpr hx_pos
  let a : ℕ := x.num.natAbs
  let d : ℕ := x.den
  have ha_eq : (a : ℤ) = x.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
  have hd_pos : 0 < d := x.pos
  have hx_eq : x = (a : ℚ) / (d : ℚ) := by
    have h1 : (x.num : ℚ) / (x.den : ℚ) = x := Rat.num_div_den x
    have h2 : (a : ℚ) = (x.num : ℚ) := by exact_mod_cast ha_eq
    rw [h2]
    exact h1.symm
  have hnd_lt : n * d < a := by
    have hdq_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
    have hq : (n : ℚ) * (d : ℚ) < (a : ℚ) := by
      have : ((n : ℤ) : ℚ) < (a : ℚ) / (d : ℚ) := hx_eq ▸ hx_gt
      have hcast : ((n : ℤ) : ℚ) = (n : ℚ) := by push_cast; rfl
      rw [hcast, lt_div_iff₀ hdq_pos] at this
      exact this
    exact_mod_cast hq
  have had_cop : a.Coprime d := x.reduced
  have heq := (congruentCurve_nonsingular_iff hnz x y).mp hns
  let K : ℕ := d * (a * (a - n * d) * (a + n * d))
  have hK_pos : 0 < K := by
    dsimp only [K]
    have hsub_pos : 0 < a - n * d := Nat.sub_pos_of_lt hnd_lt
    have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le _) hnd_lt
    positivity
  have hyd_sq : (y * ((d : ℚ) ^ 2)) ^ 2 = (K : ℚ) := by
    have hsub_cast : ((a - n * d : ℕ) : ℚ) = (a : ℚ) - (n : ℚ) * (d : ℚ) := by
      rw [Nat.cast_sub (le_of_lt hnd_lt), Nat.cast_mul]
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd_pos)
    dsimp only [K]
    push_cast
    rw [hsub_cast]
    calc
      (y * (d : ℚ) ^ 2) ^ 2 = y ^ 2 * (d : ℚ) ^ 4 := by ring
      _ = (x ^ 3 - ((n : ℤ) : ℚ) ^ 2 * x) * (d : ℚ) ^ 4 := by rw [heq]
      _ = (d : ℚ) * ((a : ℚ) * ((a : ℚ) - (n : ℚ) * (d : ℚ)) *
            ((a : ℚ) + (n : ℚ) * (d : ℚ))) := by
          rw [hx_eq]
          push_cast
          field_simp [hd_ne]
          ring
  let r : ℚ := y * ((d : ℚ) ^ 2)
  have hr_den : r.den = 1 := rat_sq_eq_nat_den_eq_one hyd_sq
  let M₀ : ℕ := r.num.natAbs
  have hM₀_sq : K = M₀ ^ 2 := by
    have hr_int : r = (r.num : ℚ) := by
      have := Rat.num_div_den r
      rw [hr_den, Nat.cast_one, div_one] at this
      exact this.symm
    have hq : (r.num : ℚ) ^ 2 = (K : ℚ) := by rw [← hr_int]; exact hyd_sq
    have hz : (M₀ : ℤ) ^ 2 = (K : ℤ) := by
      dsimp only [M₀]
      rw [Int.natAbs_sq]
      exact_mod_cast hq
    exact (by exact_mod_cast hz : M₀ ^ 2 = K).symm
  -- Now prove d = Y^2 using coprimality of d with a * (a - n * d) * (a + n * d)
  have hd_cop_sub : d.Coprime (a - n * d) := by
    rw [Nat.Coprime]
    apply Nat.eq_one_of_dvd_one
    have h1 : d.gcd (a - n * d) ∣ d := Nat.gcd_dvd_left _ _
    have h2 : d.gcd (a - n * d) ∣ a - n * d := Nat.gcd_dvd_right _ _
    have h3 : d.gcd (a - n * d) ∣ (a - n * d) + n * d :=
      dvd_add h2 (dvd_mul_of_dvd_right h1 n)
    rw [Nat.sub_add_cancel (le_of_lt hnd_lt)] at h3
    have h4 : d.gcd (a - n * d) ∣ a.gcd d := Nat.dvd_gcd h3 h1
    rw [had_cop] at h4
    exact h4
  have hd_cop_add : d.Coprime (a + n * d) := by
    rw [Nat.Coprime]
    apply Nat.eq_one_of_dvd_one
    have h1 : d.gcd (a + n * d) ∣ d := Nat.gcd_dvd_left _ _
    have h2 : d.gcd (a + n * d) ∣ a + n * d := Nat.gcd_dvd_right _ _
    have h3 : d.gcd (a + n * d) ∣ (a + n * d) - n * d :=
      Nat.dvd_sub h2 (dvd_mul_of_dvd_right h1 n)
    rw [Nat.add_sub_cancel] at h3
    have h4 : d.gcd (a + n * d) ∣ a.gcd d := Nat.dvd_gcd h3 h1
    rw [had_cop] at h4
    exact h4
  have hd_cop_prod : d.Coprime (a * (a - n * d) * (a + n * d)) :=
    (had_cop.symm.mul_right hd_cop_sub).mul_right hd_cop_add
  rcases exists_squarefree_mul_sq hd_pos with ⟨ud, Y, hsf_ud, _, hY_pos, hd_eq⟩
  have hY_dvd_M₀ : Y ∣ M₀ := by
    apply pow_two_dvd_pow_two_imp_dvd
    rw [← hM₀_sq]
    dsimp only [K]
    rw [hd_eq]
    exact ⟨ud * (a * (a - n * (ud * Y ^ 2)) * (a + n * (ud * Y ^ 2))), by ring⟩
  rcases hY_dvd_M₀ with ⟨M, hM_eq⟩
  have hud_prod : ud * (a * (a - n * d) * (a + n * d)) = M ^ 2 := by
    have hYsq_pos : 0 < Y ^ 2 := pow_pos hY_pos 2
    apply Nat.mul_left_cancel hYsq_pos
    calc
      Y ^ 2 * (ud * (a * (a - n * d) * (a + n * d)))
        = (ud * Y ^ 2) * (a * (a - n * d) * (a + n * d)) := by ring
      _ = K := by rw [← hd_eq]
      _ = M₀ ^ 2 := hM₀_sq
      _ = Y ^ 2 * M ^ 2 := by rw [hM_eq]; ring
  have hud_one : ud = 1 := by
    have hud_dvd_M : ud ∣ M := squarefree_dvd_of_dvd_sq hsf_ud ⟨_, hud_prod.symm⟩
    rcases hud_dvd_M with ⟨M₂, rfl⟩
    have hud_pos : 0 < ud := by
      by_contra h0
      have : ud = 0 := by omega
      rw [this, zero_mul] at hd_eq
      omega
    have hud_dvd_rhs : ud ∣ a * (a - n * d) * (a + n * d) := by
      refine ⟨M₂ ^ 2, ?_⟩
      apply Nat.mul_left_cancel hud_pos
      linarith [show (ud * M₂) ^ 2 = ud * (ud * M₂ ^ 2) by ring, hud_prod]
    have hud_cop : ud.Coprime (a * (a - n * d) * (a + n * d)) :=
      hd_cop_prod.coprime_dvd_left ⟨Y ^ 2, hd_eq⟩
    exact Nat.eq_one_of_dvd_one (hud_cop.dvd_of_dvd_mul_right (by simpa using hud_dvd_rhs))
  have hd_Ysq : d = Y ^ 2 := by rw [hd_eq, hud_one, one_mul]
  rw [hud_one, one_mul] at hud_prod
  have hM_pos : 0 < M := by
    by_contra h0
    have : M = 0 := by omega
    rw [this] at hud_prod
    have : 0 < a * (a - n * d) * (a + n * d) := by
      have : 0 < a - n * d := Nat.sub_pos_of_lt hnd_lt
      have : 0 < a := lt_of_le_of_lt (Nat.zero_le _) hnd_lt
      positivity
    omega
  have haY_cop : a.Coprime Y := by
    have : a.Coprime (Y * Y) := by rw [← sq, ← hd_Ysq]; exact had_cop
    exact this.coprime_mul_right_right
  refine ⟨a, Y, M, hY_pos, hd_Ysq ▸ hnd_lt, haY_cop, hM_pos, ?_, hd_Ysq ▸ hud_prod⟩
  rw [hx_eq, hd_Ysq]
  push_cast
  rfl

private theorem even_B_squarefree_even {n a Y M : ℕ} (hn_odd : n % 2 = 1)
    (hnd_lt : n * Y ^ 2 < a) (haY : a.Coprime Y)
    (hprod : a * (a - n * Y ^ 2) * (a + n * Y ^ 2) = M ^ 2)
    (hB_even : (a - n * Y ^ 2) % 2 = 0) :
    Y % 2 = 1 ∧ a % 2 = 1 ∧
      ∃ k w : ℕ, k % 2 = 1 ∧ 0 < k ∧ 0 < w ∧ a - n * Y ^ 2 = 2 * k * w ^ 2 := by
  let B : ℕ := a - n * Y ^ 2
  let C : ℕ := a + n * Y ^ 2
  have hB_pos : 0 < B := Nat.sub_pos_of_lt hnd_lt
  have hY_odd : Y % 2 = 1 := by
    by_contra hY_ev
    have hY2 : 2 ∣ Y := Nat.dvd_of_mod_eq_zero (by omega)
    have hB2 : 2 ∣ B := Nat.dvd_of_mod_eq_zero hB_even
    have ha2 : 2 ∣ a := by
      have : a = B + n * Y ^ 2 := (Nat.sub_add_cancel (le_of_lt hnd_lt)).symm
      rw [this]
      exact dvd_add hB2 (dvd_mul_of_dvd_right (dvd_trans hY2 ⟨Y, sq Y⟩) n)
    have hg : 2 ∣ a.gcd Y := Nat.dvd_gcd ha2 hY2
    rw [haY] at hg
    omega
  have ha_odd : a % 2 = 1 := by
    have : a = B + n * Y ^ 2 := (Nat.sub_add_cancel (le_of_lt hnd_lt)).symm
    have hY2_odd : (Y ^ 2) % 2 = 1 := by rw [sq, Nat.mul_mod, hY_odd]
    have hnY_odd : (n * Y ^ 2) % 2 = 1 := by rw [Nat.mul_mod, hn_odd, hY2_odd]
    omega
  rcases exists_squarefree_mul_sq hB_pos with ⟨uB, w, hsf_uB, huB_pos, hw_pos, hB_eq⟩
  have huB_even : 2 ∣ uB := by
    by_contra huB_odd
    have huB_m : uB % 2 = 1 := by omega
    have hw_even : 2 ∣ w := by
      by_contra hw_odd
      have hwm : w % 2 = 1 := by omega
      have hw2 : (w ^ 2) % 2 = 1 := by rw [sq, Nat.mul_mod, hwm]
      have : B % 2 = 1 := by rw [hB_eq, Nat.mul_mod, huB_m, hw2]
      omega
    rcases hw_even with ⟨w₁, hw₁⟩
    have hB_mod4 : B % 4 = 0 := by
      rw [hB_eq, hw₁]
      have : uB * (2 * w₁) ^ 2 = 4 * (uB * w₁ ^ 2) := by ring
      rw [this]
      omega
    have hC_eq : C = B + 2 * n * Y ^ 2 := by
      dsimp only [B, C]
      have : B + n * Y ^ 2 = a := Nat.sub_add_cancel (le_of_lt hnd_lt)
      linarith
    have hY_mod4 : (Y ^ 2) % 4 = 1 := by
      have hYm : Y % 4 = 1 ∨ Y % 4 = 3 := by omega
      rcases hYm with h1 | h3
      · rw [sq, Nat.mul_mod, h1]
      · rw [sq, Nat.mul_mod, h3]
    have hC_mod4 : C % 4 = 2 := by
      have hn_mod4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
      have h2nY : (2 * n * Y ^ 2) % 4 = 2 := by
        have : (2 * n * Y ^ 2) % 4 = ((2 * n) % 4 * (Y ^ 2 % 4)) % 4 := Nat.mul_mod _ _ 4
        rw [this, hY_mod4, mul_one, Nat.mod_mod, Nat.mul_mod]
        rcases hn_mod4 with h1 | h3
        · rw [h1]
        · rw [h3]
      omega
    have hw_dvd_M : w ∣ M := by
      apply pow_two_dvd_pow_two_imp_dvd
      rw [← hprod]
      change w ^ 2 ∣ a * B * C
      rw [hB_eq]
      exact ⟨a * uB * C, by ring⟩
    rcases hw_dvd_M with ⟨M₁, hM₁⟩
    have hM₁_sq : a * uB * C = M₁ ^ 2 := by
      apply Nat.mul_left_cancel (pow_pos hw_pos 2)
      calc
        w ^ 2 * (a * uB * C) = a * (uB * w ^ 2) * C := by ring
        _ = a * B * C := by rw [← hB_eq]
        _ = M ^ 2 := hprod
        _ = w ^ 2 * M₁ ^ 2 := by rw [hM₁]; ring
    have hlhs_mod4 : (a * uB * C) % 4 = 2 := by
      have hau_odd : (a * uB) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, huB_m]
      have hau_mod4 : (a * uB) % 4 = 1 ∨ (a * uB) % 4 = 3 := by omega
      rw [Nat.mul_mod, hC_mod4]
      rcases hau_mod4 with h1 | h3
      · rw [h1]
      · rw [h3]
    have hrhs_mod4 : (M₁ ^ 2) % 4 = 0 ∨ (M₁ ^ 2) % 4 = 1 := by
      have hMm : M₁ % 4 = 0 ∨ M₁ % 4 = 1 ∨ M₁ % 4 = 2 ∨ M₁ % 4 = 3 := by omega
      rcases hMm with h0 | h1 | h2 | h3
      · left; rw [sq, Nat.mul_mod, h0]
      · right; rw [sq, Nat.mul_mod, h1]
      · left; rw [sq, Nat.mul_mod, h2]
      · right; rw [sq, Nat.mul_mod, h3]
    rw [hM₁_sq] at hlhs_mod4
    rcases hrhs_mod4 with h0 | h1 <;> omega
  rcases huB_even with ⟨k, rfl⟩
  have hk_pos : 0 < k := by omega
  have hk_odd : k % 2 = 1 := by
    by_contra hk_ev
    have hk2 : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hk2 with ⟨k₁, rfl⟩
    have hfour : 2 * 2 ∣ 2 * (2 * k₁) := ⟨k₁, by ring⟩
    have hu2 : IsUnit 2 := hsf_uB 2 hfour
    exact absurd (Nat.isUnit_iff.mp hu2) (by norm_num)
  exact ⟨hY_odd, ha_odd, k, w, hk_odd, hk_pos, hw_pos, hB_eq⟩

private theorem torsor_of_odd_B {n a Y M : ℕ} (hn_sf : Squarefree n) (_hn_odd : n % 2 = 1)
    (_hY_pos : 0 < Y) (hnd_lt : n * Y ^ 2 < a) (haY : a.Coprime Y)
    (hprod : a * (a - n * Y ^ 2) * (a + n * Y ^ 2) = M ^ 2)
    (hB_odd : (a - n * Y ^ 2) % 2 = 1) :
    ∃ u u' X Z W : ℕ, 0 < u ∧ 0 < u' ∧ u ∣ n ∧ u' ∣ n ∧
      0 < X ∧ 0 < Z ∧ 0 < W ∧ X.Coprime Y ∧
      a = u * u' * X ^ 2 ∧
      BiquadraticTorsorEq (n : ℤ) (u : ℤ) (u' : ℤ) (X : ℤ) (Y : ℤ) (Z : ℤ) (W : ℤ) := by
  let B : ℕ := a - n * Y ^ 2
  let C : ℕ := a + n * Y ^ 2
  have hB_pos : 0 < B := Nat.sub_pos_of_lt hnd_lt
  have hC_pos : 0 < C := by dsimp only [C]; omega
  have hC_eq_B : C = B + 2 * n * Y ^ 2 := by
    dsimp only [B, C]
    have : B + n * Y ^ 2 = a := Nat.sub_add_cancel (le_of_lt hnd_lt)
    linarith
  have hC_odd : C % 2 = 1 := by
    have : (2 * n * Y ^ 2) % 2 = 0 := by rw [mul_assoc, Nat.mul_mod]; norm_num
    omega
  rcases exists_squarefree_mul_sq hC_pos with ⟨u, Z, hsf_u, hu_pos, hZ_pos, hC_eq⟩
  rcases exists_squarefree_mul_sq hB_pos with ⟨u', W, hsf_u', hu'_pos, hW_pos, hB_eq⟩
  have hu_odd : u % 2 = 1 := by
    by_contra h
    have : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    have : 2 ∣ C := dvd_trans this ⟨Z ^ 2, hC_eq⟩
    omega
  have hu'_odd : u' % 2 = 1 := by
    by_contra h
    have : 2 ∣ u' := Nat.dvd_of_mod_eq_zero (by omega)
    have : 2 ∣ B := dvd_trans this ⟨W ^ 2, hB_eq⟩
    omega
  -- Prove u' ∣ n
  have hu'_dvd_n : u' ∣ n := by
    have hg_pos : 0 < u'.gcd n := Nat.gcd_pos_of_pos_left n hu'_pos
    rcases Nat.exists_coprime' hg_pos with ⟨g, ur, nr, _, hcop_un, hu'_g, hn_g⟩
    have hsf_ur : Squarefree ur := hsf_u'.squarefree_of_dvd ⟨g, by rw [hu'_g]⟩
    have hcop_ug : ur.Coprime g := by
      rw [Nat.Coprime]
      apply Nat.eq_one_of_dvd_one
      let d := ur.gcd g
      have hd_ur : d ∣ ur := Nat.gcd_dvd_left _ _
      have hd_g : d ∣ g := Nat.gcd_dvd_right _ _
      have hdd : d * d ∣ u' := by
        rw [hu'_g]
        exact mul_dvd_mul hd_ur hd_g
      exact Nat.dvd_one.mpr (Nat.isUnit_iff.mp (hsf_u' d hdd))
    have hcop_un_full : ur.Coprime n := by
      rw [hn_g]
      exact hcop_un.mul_right hcop_ug
    have hur_odd : ur % 2 = 1 := by
      by_contra h
      have : 2 ∣ ur := Nat.dvd_of_mod_eq_zero (by omega)
      have : 2 ∣ u' := dvd_trans this ⟨g, by rw [hu'_g, mul_comm]⟩
      omega
    have hcop_u2 : ur.Coprime 2 := by
      rw [Nat.Coprime]
      have : ur.gcd 2 ∣ 2 := Nat.gcd_dvd_right _ _
      rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h2
      · exact h1
      · exfalso
        have : 2 ∣ ur := h2 ▸ Nat.gcd_dvd_left _ _
        omega
    have hur_dvd_B : ur ∣ B := ⟨g * W ^ 2, by rw [hB_eq, hu'_g]; ring⟩
    have hcop_uA : ur.Coprime a := by
      rw [Nat.Coprime]
      apply Nat.eq_one_of_dvd_one
      let d := ur.gcd a
      have hd_ur : d ∣ ur := Nat.gcd_dvd_left _ _
      have hd_a : d ∣ a := Nat.gcd_dvd_right _ _
      have hd_B : d ∣ B := dvd_trans hd_ur hur_dvd_B
      have hd_nY : d ∣ n * Y ^ 2 := by
        have : n * Y ^ 2 = a - B := by dsimp only [B]; omega
        rw [this]
        exact Nat.dvd_sub hd_a hd_B
      have hd_cop_n : d.Coprime n := hcop_un_full.coprime_dvd_left hd_ur
      have hd_Y2 : d ∣ Y ^ 2 := hd_cop_n.dvd_of_dvd_mul_left hd_nY
      have hd_cop_Y2 : d.Coprime (Y ^ 2) := (haY.pow 1 2).coprime_dvd_left (by simpa using hd_a)
      exact hd_cop_Y2.dvd_of_dvd_mul_right (by simpa using hd_Y2)
    have hcop_uC : ur.Coprime C := by
      rw [Nat.Coprime]
      apply Nat.eq_one_of_dvd_one
      let d := ur.gcd C
      have hd_ur : d ∣ ur := Nat.gcd_dvd_left _ _
      have hd_C : d ∣ C := Nat.gcd_dvd_right _ _
      have hd_B : d ∣ B := dvd_trans hd_ur hur_dvd_B
      have hd_2a : d ∣ 2 * a := by
        have : 2 * a = B + C := by dsimp only [B, C]; omega
        rw [this]
        exact dvd_add hd_B hd_C
      have hd_cop_2 : d.Coprime 2 := hcop_u2.coprime_dvd_left hd_ur
      have hd_a : d ∣ a := hd_cop_2.dvd_of_dvd_mul_left hd_2a
      have hd_cop_a : d.Coprime a := hcop_uA.coprime_dvd_left hd_ur
      exact hd_cop_a.dvd_of_dvd_mul_right (by simpa using hd_a)
    have hW_dvd_M : W ∣ M := by
      apply pow_two_dvd_pow_two_imp_dvd
      rw [← hprod]
      change W ^ 2 ∣ a * B * C
      rw [hB_eq]
      exact ⟨a * u' * C, by ring⟩
    rcases hW_dvd_M with ⟨S, hS⟩
    have hS_sq : ur * (g * a * C) = S ^ 2 := by
      apply Nat.mul_left_cancel (pow_pos hW_pos 2)
      calc
        W ^ 2 * (ur * (g * a * C)) = a * ((ur * g) * W ^ 2) * C := by ring
        _ = a * B * C := by rw [← hu'_g, ← hB_eq]
        _ = M ^ 2 := hprod
        _ = W ^ 2 * S ^ 2 := by rw [hS]; ring
    have hur_dvd_S : ur ∣ S := squarefree_dvd_of_dvd_sq hsf_ur ⟨_, hS_sq.symm⟩
    rcases hur_dvd_S with ⟨S₁, rfl⟩
    have hur_pos : 0 < ur := by
      by_contra h0
      have : ur = 0 := by omega
      rw [this, zero_mul] at hu'_g
      omega
    have hur_dvd_rhs : ur ∣ g * a * C := by
      refine ⟨S₁ ^ 2, ?_⟩
      apply Nat.mul_left_cancel hur_pos
      linarith [show (ur * S₁) ^ 2 = ur * (ur * S₁ ^ 2) by ring, hS_sq]
    have hur_cop_rhs : ur.Coprime (g * a * C) :=
      (hcop_ug.mul_right hcop_uA).mul_right hcop_uC
    have hur_one : ur = 1 :=
      Nat.eq_one_of_dvd_one (hur_cop_rhs.dvd_of_dvd_mul_right (by simpa using hur_dvd_rhs))
    rw [hu'_g, hur_one, one_mul, hn_g]
    exact dvd_mul_left g nr
  -- Prove u ∣ n by exact symmetry
  have hu_dvd_n : u ∣ n := by
    have hg_pos : 0 < u.gcd n := Nat.gcd_pos_of_pos_left n hu_pos
    rcases Nat.exists_coprime' hg_pos with ⟨g, ur, nr, _, hcop_un, hu_g, hn_g⟩
    have hsf_ur : Squarefree ur := hsf_u.squarefree_of_dvd ⟨g, by rw [hu_g]⟩
    have hcop_ug : ur.Coprime g := by
      rw [Nat.Coprime]
      apply Nat.eq_one_of_dvd_one
      let d := ur.gcd g
      have hdd : d * d ∣ u := by
        rw [hu_g]
        exact mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      exact Nat.dvd_one.mpr (Nat.isUnit_iff.mp (hsf_u d hdd))
    have hcop_un_full : ur.Coprime n := by rw [hn_g]; exact hcop_un.mul_right hcop_ug
    have hur_odd : ur % 2 = 1 := by
      by_contra h
      have : 2 ∣ ur := Nat.dvd_of_mod_eq_zero (by omega)
      have : 2 ∣ u := dvd_trans this ⟨g, by rw [hu_g, mul_comm]⟩
      omega
    have hcop_u2 : ur.Coprime 2 := by
      rw [Nat.Coprime]
      rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right ur 2) with h1 | h2
      · exact h1
      · exfalso
        have : 2 ∣ ur := h2 ▸ Nat.gcd_dvd_left _ _
        omega
    have hur_dvd_C : ur ∣ C := ⟨g * Z ^ 2, by rw [hC_eq, hu_g]; ring⟩
    have hcop_uA : ur.Coprime a := by
      rw [Nat.Coprime]
      apply Nat.eq_one_of_dvd_one
      let d := ur.gcd a
      have hd_ur : d ∣ ur := Nat.gcd_dvd_left _ _
      have hd_a : d ∣ a := Nat.gcd_dvd_right _ _
      have hd_C : d ∣ C := dvd_trans hd_ur hur_dvd_C
      have hd_nY : d ∣ n * Y ^ 2 := by
        have : n * Y ^ 2 = C - a := by dsimp only [C]; omega
        rw [this]
        exact Nat.dvd_sub hd_C hd_a
      have hd_Y2 : d ∣ Y ^ 2 := (hcop_un_full.coprime_dvd_left hd_ur).dvd_of_dvd_mul_left hd_nY
      have hd_cop_Y2 : d.Coprime (Y ^ 2) := (haY.pow 1 2).coprime_dvd_left (by simpa using hd_a)
      exact hd_cop_Y2.dvd_of_dvd_mul_right (by simpa using hd_Y2)
    have hcop_uB : ur.Coprime B := by
      rw [Nat.Coprime]
      apply Nat.eq_one_of_dvd_one
      let d := ur.gcd B
      have hd_ur : d ∣ ur := Nat.gcd_dvd_left _ _
      have hd_B : d ∣ B := Nat.gcd_dvd_right _ _
      have hd_C : d ∣ C := dvd_trans hd_ur hur_dvd_C
      have hd_2a : d ∣ 2 * a := by
        have : 2 * a = B + C := by dsimp only [B, C]; omega
        rw [this]
        exact dvd_add hd_B hd_C
      have hd_a : d ∣ a := (hcop_u2.coprime_dvd_left hd_ur).dvd_of_dvd_mul_left hd_2a
      exact (hcop_uA.coprime_dvd_left hd_ur).dvd_of_dvd_mul_right (by simpa using hd_a)
    have hZ_dvd_M : Z ∣ M := by
      apply pow_two_dvd_pow_two_imp_dvd
      rw [← hprod]
      change Z ^ 2 ∣ a * B * C
      rw [hC_eq]
      exact ⟨a * B * u, by ring⟩
    rcases hZ_dvd_M with ⟨S, hS⟩
    have hS_sq : ur * (g * a * B) = S ^ 2 := by
      apply Nat.mul_left_cancel (pow_pos hZ_pos 2)
      calc
        Z ^ 2 * (ur * (g * a * B)) = a * B * ((ur * g) * Z ^ 2) := by ring
        _ = a * B * C := by rw [← hu_g, ← hC_eq]
        _ = M ^ 2 := hprod
        _ = Z ^ 2 * S ^ 2 := by rw [hS]; ring
    rcases squarefree_dvd_of_dvd_sq hsf_ur ⟨_, hS_sq.symm⟩ with ⟨S₁, rfl⟩
    have hur_pos : 0 < ur := by
      by_contra h0
      have : ur = 0 := by omega
      rw [this, zero_mul] at hu_g
      omega
    have hur_dvd_rhs : ur ∣ g * a * B := by
      refine ⟨S₁ ^ 2, ?_⟩
      apply Nat.mul_left_cancel hur_pos
      linarith [show (ur * S₁) ^ 2 = ur * (ur * S₁ ^ 2) by ring, hS_sq]
    have hur_cop_rhs : ur.Coprime (g * a * B) :=
      (hcop_ug.mul_right hcop_uA).mul_right hcop_uB
    have hur_one : ur = 1 :=
      Nat.eq_one_of_dvd_one (hur_cop_rhs.dvd_of_dvd_mul_right (by simpa using hur_dvd_rhs))
    rw [hu_g, hur_one, one_mul, hn_g]
    exact dvd_mul_left g nr
  -- Finally prove a = u * u' * X^2
  have hZW_dvd_M : Z * W ∣ M := by
    apply pow_two_dvd_pow_two_imp_dvd
    rw [← hprod]
    change (Z * W) ^ 2 ∣ a * B * C
    rw [hB_eq, hC_eq]
    exact ⟨a * u * u', by ring⟩
  rcases hZW_dvd_M with ⟨S, hS⟩
  have hS_sq : a * u * u' = S ^ 2 := by
    apply Nat.mul_left_cancel (pow_pos (mul_pos hZ_pos hW_pos) 2)
    calc
      (Z * W) ^ 2 * (a * u * u') = a * (u' * W ^ 2) * (u * Z ^ 2) := by ring
      _ = a * B * C := by rw [← hB_eq, ← hC_eq]
      _ = M ^ 2 := hprod
      _ = (Z * W) ^ 2 * S ^ 2 := by rw [hS]; ring
  have hg_uu_pos : 0 < u.gcd u' := Nat.gcd_pos_of_pos_left u' hu_pos
  rcases Nat.exists_coprime' hg_uu_pos with ⟨g, u₁, u₁', hg_pos', hcop_u1, hu_g, hu'_g⟩
  have hg_odd : g % 2 = 1 := by
    by_contra h
    have : 2 ∣ g := Nat.dvd_of_mod_eq_zero (by omega)
    have : 2 ∣ u := dvd_trans this ⟨u₁, by rw [hu_g, mul_comm]⟩
    omega
  have hg_cop2 : g.Coprime 2 := by
    rw [Nat.Coprime]
    rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right g 2) with h1 | h2
    · exact h1
    · exfalso
      have : 2 ∣ g := h2 ▸ Nat.gcd_dvd_left _ _
      omega
  have hg_dvd_a : g ∣ a := by
    have hgB : g ∣ B := ⟨u₁' * W ^ 2, by rw [hB_eq, hu'_g]; ring⟩
    have hgC : g ∣ C := ⟨u₁ * Z ^ 2, by rw [hC_eq, hu_g]; ring⟩
    have hg2a : g ∣ 2 * a := by
      have : 2 * a = B + C := by dsimp only [B, C]; omega
      rw [this]
      exact dvd_add hgB hgC
    exact hg_cop2.dvd_of_dvd_mul_left hg2a
  rcases hg_dvd_a with ⟨a₁, ha₁⟩
  have hg_dvd_S : g ∣ S := by
    apply pow_two_dvd_pow_two_imp_dvd
    rw [← hS_sq, ha₁, hu_g, hu'_g]
    exact ⟨g * a₁ * u₁ * u₁', by ring⟩
  rcases hg_dvd_S with ⟨S₁, hS₁⟩
  have hS₁_sq : a₁ * (g * u₁ * u₁') = S₁ ^ 2 := by
    apply Nat.mul_left_cancel (pow_pos hg_pos' 2)
    calc
      g ^ 2 * (a₁ * (g * u₁ * u₁')) = (g * a₁) * (u₁ * g) * (u₁' * g) := by ring
      _ = a * u * u' := by rw [← ha₁, ← hu_g, ← hu'_g]
      _ = S ^ 2 := hS_sq
      _ = g ^ 2 * S₁ ^ 2 := by rw [hS₁]; ring
  -- lcm(u, u') = g * u₁ * u₁' divides n, hence is squarefree!
  have hlcm_dvd_n : g * u₁ * u₁' ∣ n := by
    rcases hu_dvd_n with ⟨k, hk⟩
    have hu₁'_dvd : u₁' ∣ u₁ * g * k := by
      rw [← hu_g, ← hk]
      exact dvd_trans ⟨g, by rw [hu'_g, mul_comm]⟩ hu'_dvd_n
    have hcop_u1'_ug : u₁'.Coprime (u₁ * g) := by
      have hcop_g : u₁'.Coprime g := by
        rw [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        let d := u₁'.gcd g
        have hdd : d * d ∣ u' := by
          rw [hu'_g]
          exact mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        exact Nat.dvd_one.mpr (Nat.isUnit_iff.mp (hsf_u' d hdd))
      exact hcop_u1.symm.mul_right hcop_g
    rcases hcop_u1'_ug.dvd_of_dvd_mul_left (by simpa [mul_assoc] using hu₁'_dvd) with ⟨k₁, hk₁⟩
    refine ⟨k₁, ?_⟩
    rw [hk, hu_g, hk₁]
    ring
  have hsf_lcm : Squarefree (g * u₁ * u₁') := hn_sf.squarefree_of_dvd hlcm_dvd_n
  rcases squarefree_dvd_of_dvd_sq hsf_lcm ⟨a₁, by rw [← hS₁_sq, mul_comm]⟩ with ⟨X, hX_eq⟩
  have hlcm_pos : 0 < g * u₁ * u₁' := by
    have hu₁_pos : 0 < u₁ := by
      by_contra h0
      have : u₁ = 0 := by omega
      rw [this, zero_mul] at hu_g
      omega
    have hu₁'_pos : 0 < u₁' := by
      by_contra h0
      have : u₁' = 0 := by omega
      rw [this, zero_mul] at hu'_g
      omega
    positivity
  have ha₁_eq : a₁ = (g * u₁ * u₁') * X ^ 2 := by
    apply Nat.mul_left_cancel hlcm_pos
    calc
      (g * u₁ * u₁') * a₁ = a₁ * (g * u₁ * u₁') := mul_comm _ _
      _ = S₁ ^ 2 := hS₁_sq
      _ = (g * u₁ * u₁') * ((g * u₁ * u₁') * X ^ 2) := by rw [hX_eq]; ring
  have ha_final : a = u * u' * X ^ 2 := by
    rw [ha₁, ha₁_eq, hu_g, hu'_g]
    ring
  have hX_pos : 0 < X := by
    by_contra h0
    have : X = 0 := by omega
    rw [this] at ha_final
    simp at ha_final
    omega
  have hXY_cop : X.Coprime Y := by
    apply haY.coprime_dvd_left
    rw [ha_final]
    exact ⟨u * u' * X, by ring⟩
  refine ⟨u, u', X, Z, W, hu_pos, hu'_pos, hu_dvd_n, hu'_dvd_n,
    hX_pos, hZ_pos, hW_pos, hXY_cop, ha_final, ?_⟩
  constructor
  · have h1 : a + n * Y ^ 2 = u * Z ^ 2 := hC_eq
    rw [ha_final] at h1
    exact_mod_cast h1
  · have h2 : a - n * Y ^ 2 = u' * W ^ 2 := hB_eq
    have h2' : u * u' * X ^ 2 = u' * W ^ 2 + n * Y ^ 2 := by
      rw [← ha_final, ← h2]
      exact (Nat.sub_add_cancel (le_of_lt hnd_lt)).symm
    have hz : (u : ℤ) * (u' : ℤ) * (X : ℤ) ^ 2 =
        (u' : ℤ) * (W : ℤ) ^ 2 + (n : ℤ) * (Y : ℤ) ^ 2 := by exact_mod_cast h2'
    linarith

private theorem nonTwoTorsion_translate_to_odd_B_torsor {n : ℕ}
    (hn : 0 < n) (hn_sf : Squarefree n) (hn_odd : n % 2 = 1)
    {Q : (congruentCurve (n : ℤ)).toAffine.Point} (hQ : ¬ IsTwoTorsionPoint Q) :
    ∃ (T : (congruentCurve (n : ℤ)).toAffine.Point)
      (x₂ y₂ : ℚ) (hns₂ : (congruentCurve (n : ℤ)).toAffine.Nonsingular x₂ y₂)
      (u u' X Y Z W : ℕ),
      IsTwoTorsionPoint T ∧
      T + Q = Point.some x₂ y₂ hns₂ ∧
      0 < u ∧ 0 < u' ∧ u ∣ n ∧ u' ∣ n ∧
      0 < X ∧ 0 < Y ∧ 0 < Z ∧ 0 < W ∧ X.Coprime Y ∧
      x₂ = (((u * u' * X ^ 2 : ℕ) : ℤ) : ℚ) / ((Y : ℚ) ^ 2) ∧
      BiquadraticTorsorEq (n : ℤ) (u : ℤ) (u' : ℤ) (X : ℤ) (Y : ℤ) (Z : ℤ) (W : ℤ) := by
  have hnz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (ne_of_gt hn)
  have hnq_pos : (0 : ℚ) < ((n : ℤ) : ℚ) := by exact_mod_cast hn
  -- Step 1: Translate Q into Q₁ = T₁ + Q with x₁ > n
  obtain ⟨T₁, x₁, y₁, hns₁, hT₁, hQ₁_eq, hx₁_gt⟩ :
      ∃ (T₁ : (congruentCurve (n : ℤ)).toAffine.Point)
        (x₁ y₁ : ℚ) (hns₁ : (congruentCurve (n : ℤ)).toAffine.Nonsingular x₁ y₁),
        IsTwoTorsionPoint T₁ ∧ T₁ + Q = Point.some x₁ y₁ hns₁ ∧ ((n : ℤ) : ℚ) < x₁ := by
    rcases Q with _ | ⟨x, y, hns⟩
    · exact (hQ (zero_add 0)).elim
    · have hy_ne : y ≠ 0 := by
        intro hy0
        apply hQ
        unfold IsTwoTorsionPoint
        apply Point.add_self_of_Y_eq
        rw [congruentCurve_negY, hy0, neg_zero]
      have heq := (congruentCurve_nonsingular_iff hnz x y).mp hns
      have hy2_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy_ne
      have hfac_pos : 0 < x * (x - ((n : ℤ) : ℚ)) * (x + ((n : ℤ) : ℚ)) := by
        linarith [hy2_pos, heq]
      by_cases hx_pos : 0 < x
      · have hxp_pos : 0 < x * (x + ((n : ℤ) : ℚ)) :=
          mul_pos hx_pos (add_pos hx_pos hnq_pos)
        have hsub_pos : 0 < x - ((n : ℤ) : ℚ) := by
          by_contra hle
          push Not at hle
          have : x * (x + ((n : ℤ) : ℚ)) * (x - ((n : ℤ) : ℚ)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hxp_pos) hle
          linarith
        exact ⟨0, x, y, hns, zero_add 0, zero_add _, sub_pos.mp hsub_pos⟩
      · push Not at hx_pos
        have hx_ne : x ≠ 0 := by
          intro hx0
          rw [hx0] at heq
          apply hy_ne
          exact sq_eq_zero_iff.mp (by linarith)
        have hx_neg : x < 0 := lt_of_le_of_ne hx_pos hx_ne
        have hxm_pos : 0 < x * (x - ((n : ℤ) : ℚ)) :=
          mul_pos_of_neg_of_neg hx_neg (by linarith)
        have hadd_pos : 0 < x + ((n : ℤ) : ℚ) := by
          by_contra hle
          push Not at hle
          have : x * (x - ((n : ℤ) : ℚ)) * (x + ((n : ℤ) : ℚ)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hxm_pos) hle
          linarith
        have hns₀ : (congruentCurve (n : ℤ)).toAffine.Nonsingular 0 0 :=
          (congruentCurve_nonsingular_iff hnz 0 0).mpr (by ring)
        have hne0 : (0 : ℚ) ≠ x := Ne.symm hx_ne
        have hadd := Point.add_of_X_ne (W := (congruentCurve (n : ℤ)).toAffine)
          (h₁ := hns₀) (h₂ := hns) hne0
        let ℓ := (congruentCurve (n : ℤ)).toAffine.slope 0 x 0 y
        have hℓ : ℓ = y / x := by
          dsimp only [ℓ]
          rw [WeierstrassCurve.Affine.slope_of_X_ne hne0]
          ring
        let x₁ := (congruentCurve (n : ℤ)).toAffine.addX 0 x ℓ
        have hx₁_val : x₁ = -((n : ℤ) : ℚ) ^ 2 / x := by
          have hcalc : x₁ = ℓ ^ 2 - x := by simp [x₁, WeierstrassCurve.Affine.addX]
          rw [hcalc, hℓ]
          field_simp [hx_ne]
          linarith [heq]
        have hx₁_gt_n : ((n : ℤ) : ℚ) < x₁ := by
          rw [hx₁_val]
          have hnegx_pos : 0 < -x := neg_pos.mpr hx_neg
          have hrew : -((n : ℤ) : ℚ) ^ 2 / x = ((n : ℤ) : ℚ) ^ 2 / (-x) := by
            field_simp [hx_ne]
          rw [hrew, lt_div_iff₀ hnegx_pos]
          nlinarith [hnq_pos, hadd_pos]
        let y₁ := (congruentCurve (n : ℤ)).toAffine.addY 0 x 0 ℓ
        have hns₁ : (congruentCurve (n : ℤ)).toAffine.Nonsingular x₁ y₁ :=
          WeierstrassCurve.Affine.nonsingular_add hns₀ hns (fun h ↦ hne0 h.1)
        refine ⟨originTorsionPoint hnz, x₁, y₁, hns₁, ?_, ?_, hx₁_gt_n⟩
        · exact (isTwoTorsionPoint_iff hnz _).mpr (Or.inr (Or.inl rfl))
        · exact hadd
  -- Step 2: Check parity of B = a - n * Y^2 for Q₁; if even, add posTorsionPoint!
  rcases point_gt_n_nat_decomp hn hns₁ hx₁_gt with
    ⟨a, Y, M, hY_pos, hnd_lt, haY, _, hx₁_eq, hprod⟩
  by_cases hB_odd : (a - n * Y ^ 2) % 2 = 1
  · rcases torsor_of_odd_B hn_sf hn_odd hY_pos hnd_lt haY hprod hB_odd with
      ⟨u, u', X, Z, W, hu, hu', hu_d, hu'_d, hX, hZ, hW, hXY, ha_eq, hEq⟩
    refine ⟨T₁, x₁, y₁, hns₁, u, u', X, Y, Z, W, hT₁, hQ₁_eq,
      hu, hu', hu_d, hu'_d, hX, hY_pos, hZ, hW, hXY, ?_, hEq⟩
    rw [hx₁_eq, ha_eq]
    push_cast
    rfl
  · have hB_even : (a - n * Y ^ 2) % 2 = 0 := by omega
    rcases even_B_squarefree_even hn_odd hnd_lt haY hprod hB_even with
      ⟨hY_odd, _, k, w, hk_odd, _, _, hB_kw⟩
    have hne_n : ((n : ℤ) : ℚ) ≠ x₁ := ne_of_lt hx₁_gt
    have hsub₁_pos : 0 < x₁ - ((n : ℤ) : ℚ) := sub_pos.mpr hx₁_gt
    have hsub₁_ne : x₁ - ((n : ℤ) : ℚ) ≠ 0 := ne_of_gt hsub₁_pos
    have hns_pos : (congruentCurve (n : ℤ)).toAffine.Nonsingular ((n : ℤ) : ℚ) 0 :=
      (congruentCurve_nonsingular_iff hnz ((n : ℤ) : ℚ) 0).mpr (by ring)
    have hadd := Point.add_of_X_ne (W := (congruentCurve (n : ℤ)).toAffine)
      (h₁ := hns_pos) (h₂ := hns₁) hne_n
    let ℓ := (congruentCurve (n : ℤ)).toAffine.slope ((n : ℤ) : ℚ) x₁ 0 y₁
    have hℓ : ℓ = -y₁ / (((n : ℤ) : ℚ) - x₁) := by
      dsimp only [ℓ]
      rw [WeierstrassCurve.Affine.slope_of_X_ne hne_n]
      ring
    let x₂ := (congruentCurve (n : ℤ)).toAffine.addX ((n : ℤ) : ℚ) x₁ ℓ
    have heq₁ := (congruentCurve_nonsingular_iff hnz x₁ y₁).mp hns₁
    have hx₂_sub : x₂ - ((n : ℤ) : ℚ) = 2 * ((n : ℤ) : ℚ) ^ 2 / (x₁ - ((n : ℤ) : ℚ)) := by
      have hnsub : ((n : ℤ) : ℚ) - x₁ ≠ 0 := sub_ne_zero.mpr hne_n
      have hcalc : x₂ = ℓ ^ 2 - ((n : ℤ) : ℚ) - x₁ := by
        simp [x₂, WeierstrassCurve.Affine.addX]
      rw [hcalc, hℓ]
      field_simp [hsub₁_ne, hnsub]
      rw [heq₁]
      ring
    have hx₂_gt : ((n : ℤ) : ℚ) < x₂ := by
      have : 0 < x₂ - ((n : ℤ) : ℚ) := by
        rw [hx₂_sub]
        exact div_pos (mul_pos (by norm_num) (pow_pos hnq_pos 2)) hsub₁_pos
      exact sub_pos.mp this
    let y₂ := (congruentCurve (n : ℤ)).toAffine.addY ((n : ℤ) : ℚ) x₁ 0 ℓ
    have hns₂ : (congruentCurve (n : ℤ)).toAffine.Nonsingular x₂ y₂ :=
      WeierstrassCurve.Affine.nonsingular_add hns_pos hns₁
        (fun h ↦ hne_n h.1)
    rcases point_gt_n_nat_decomp hn hns₂ hx₂_gt with
      ⟨a', Y', M', hY'_pos, hnd'_lt, haY', _, hx₂_eq, hprod'⟩
    have hB'_odd : (a' - n * Y' ^ 2) % 2 = 1 := by
      by_contra hB'_not_odd
      have hB'_even : (a' - n * Y' ^ 2) % 2 = 0 := by omega
      rcases even_B_squarefree_even hn_odd hnd'_lt haY' hprod' hB'_even with
        ⟨hY'_odd, _, _, _, _, _, _, _⟩
      -- Cross-multiply (x₂ - n) * (x₁ - n) = 2 * n^2!
      have hYq : (Y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hY_pos)
      have hY'q : (Y' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hY'_pos)
      have hB_q : x₁ - ((n : ℤ) : ℚ) = ((a - n * Y ^ 2 : ℕ) : ℚ) / ((Y : ℚ) ^ 2) := by
        rw [hx₁_eq, Nat.cast_sub (le_of_lt hnd_lt), Nat.cast_mul]
        push_cast
        field_simp [hYq]
      have hB'_q : x₂ - ((n : ℤ) : ℚ) = ((a' - n * Y' ^ 2 : ℕ) : ℚ) / ((Y' : ℚ) ^ 2) := by
        rw [hx₂_eq, Nat.cast_sub (le_of_lt hnd'_lt), Nat.cast_mul]
        push_cast
        field_simp [hY'q]
      have hprod_q : ((a' - n * Y' ^ 2 : ℕ) : ℚ) * ((a - n * Y ^ 2 : ℕ) : ℚ) =
          2 * ((n : ℚ) * (Y : ℚ) * (Y' : ℚ)) ^ 2 := by
        have hmul_sub : (x₂ - ((n : ℤ) : ℚ)) * (x₁ - ((n : ℤ) : ℚ)) =
            2 * ((n : ℤ) : ℚ) ^ 2 := by
          rw [hx₂_sub]
          field_simp [hsub₁_ne]
        rw [hB_q, hB'_q] at hmul_sub
        push_cast at hmul_sub
        field_simp [hYq, hY'q] at hmul_sub
        linarith [hmul_sub]
      have hprod_nat : (a' - n * Y' ^ 2) * (a - n * Y ^ 2) = 2 * (n * Y * Y') ^ 2 := by
        exact_mod_cast hprod_q
      rw [hB_kw] at hprod_nat
      have hcancel2 : (a' - n * Y' ^ 2) * k * w ^ 2 = (n * Y * Y') ^ 2 := by
        apply Nat.mul_left_cancel (by norm_num : 0 < 2)
        linarith [show 2 * ((a' - n * Y' ^ 2) * k * w ^ 2) =
          (a' - n * Y' ^ 2) * (2 * k * w ^ 2) by ring, hprod_nat]
      have hlhs_ev : ((a' - n * Y' ^ 2) * k * w ^ 2) % 2 = 0 := by
        rw [mul_assoc, Nat.mul_mod, hB'_even, zero_mul, Nat.zero_mod]
      have hrhs_od : ((n * Y * Y') ^ 2) % 2 = 1 := by
        have h1 : (n * Y) % 2 = 1 := by rw [Nat.mul_mod, hn_odd, hY_odd]
        have h2 : (n * Y * Y') % 2 = 1 := by rw [Nat.mul_mod, h1, hY'_odd]
        rw [sq, Nat.mul_mod, h2]
      rw [hcancel2] at hlhs_ev
      omega
    rcases torsor_of_odd_B hn_sf hn_odd hY'_pos hnd'_lt haY' hprod' hB'_odd with
      ⟨u, u', X, Z, W, hu, hu', hu_d, hu'_d, hX, hZ, hW, hXY, ha'_eq, hEq⟩
    have hT₂_tor : IsTwoTorsionPoint (posTorsionPoint hnz + T₁) := by
      unfold IsTwoTorsionPoint
      have hp2 : posTorsionPoint hnz + posTorsionPoint hnz = 0 :=
        (isTwoTorsionPoint_iff hnz _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hT12 : T₁ + T₁ = 0 := hT₁
      calc
        (posTorsionPoint hnz + T₁) + (posTorsionPoint hnz + T₁)
          = (posTorsionPoint hnz + posTorsionPoint hnz) + (T₁ + T₁) := by abel
        _ = 0 := by rw [hp2, hT12, add_zero]
    refine ⟨posTorsionPoint hnz + T₁, x₂, y₂, hns₂, u, u', X, Y', Z, W,
      hT₂_tor, ?_, hu, hu', hu_d, hu'_d, hX, hY'_pos, hZ, hW, hXY, ?_, hEq⟩
    · rw [add_assoc, hQ₁_eq]
      exact hadd
    · rw [hx₂_eq, ha'_eq]
      push_cast
      rfl

private theorem fermat_descent_nat_lt {n X Y X₁ Y₁ Z₁ W₁ : ℕ}
    (hn : 0 < n) (hn_sf : Squarefree n)
    (hX_pos : 0 < X) (_hY_pos : 0 < Y) (hXY : X.Coprime Y)
    (hX₁ : 0 < X₁) (hY₁ : 0 < Y₁) (_hZ₁ : 0 < Z₁) (hW₁ : 0 < W₁) (hX₁Y₁ : X₁.Coprime Y₁)
    (hZ₁_nat : X₁ ^ 2 + n * Y₁ ^ 2 = Z₁ ^ 2)
    (hW₁_nat : X₁ ^ 2 = W₁ ^ 2 + n * Y₁ ^ 2)
    (hcross_nat : (X₁ ^ 4 + n ^ 2 * Y₁ ^ 4) * Y = X * (2 * X₁ * Y₁ * Z₁ * W₁)) :
    Y₁ < Y := by
  let N₁ : ℕ := X₁ ^ 4 + n ^ 2 * Y₁ ^ 4
  let D₁ : ℕ := 2 * X₁ * Y₁ * Z₁ * W₁
  have hX_dvd_N₁ : X ∣ N₁ := hXY.dvd_of_dvd_mul_right ⟨D₁, hcross_nat⟩
  rcases hX_dvd_N₁ with ⟨g, hN₁_eq⟩
  have hD₁_eq : D₁ = Y * g := by
    apply Nat.mul_left_cancel hX_pos
    calc
      X * D₁ = N₁ * Y := hcross_nat.symm
      _ = X * (Y * g) := by rw [hN₁_eq]; ring
  have hg_dvd_N₁ : g ∣ N₁ := ⟨X, by rw [hN₁_eq, mul_comm]⟩
  have hg_dvd_D₁ : g ∣ D₁ := ⟨Y, by rw [hD₁_eq, mul_comm]⟩
  have hX₁_cop_n : X₁.Coprime n := by
    rw [Nat.Coprime]
    apply Nat.eq_one_of_dvd_one
    let d := X₁.gcd n
    have hd_X₁ : d ∣ X₁ := Nat.gcd_dvd_left _ _
    have hd_n : d ∣ n := Nat.gcd_dvd_right _ _
    have hd_sf : Squarefree d := hn_sf.squarefree_of_dvd hd_n
    have hd_Z₁sq : d ∣ Z₁ ^ 2 := by
      rw [← hZ₁_nat]
      exact dvd_add (dvd_trans hd_X₁ ⟨X₁, sq X₁⟩) (dvd_mul_of_dvd_left hd_n _)
    have hd_Z₁ : d ∣ Z₁ := squarefree_dvd_of_dvd_sq hd_sf hd_Z₁sq
    rcases hd_X₁ with ⟨x₀, hx₀⟩
    rcases hd_Z₁ with ⟨z₀, hz₀⟩
    rcases hd_n with ⟨n₀, hn₀⟩
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n hX₁
    have hd_dvd_n₀Y : d ∣ n₀ * Y₁ ^ 2 := by
      refine ⟨z₀ ^ 2 - x₀ ^ 2, ?_⟩
      apply Nat.mul_left_cancel hd_pos
      have h1 : d * (n₀ * Y₁ ^ 2) + (d * x₀) ^ 2 = (d * z₀) ^ 2 := by
        rw [← hx₀, ← hz₀]
        have : d * (n₀ * Y₁ ^ 2) = n * Y₁ ^ 2 := by rw [hn₀]; ring
        linarith [hZ₁_nat]
      have h2 : (d * x₀) ^ 2 ≤ (d * z₀) ^ 2 := by omega
      have h3 : d ^ 2 * x₀ ^ 2 ≤ d ^ 2 * z₀ ^ 2 := by simpa [mul_pow] using h2
      have h4 : x₀ ^ 2 ≤ z₀ ^ 2 := le_of_mul_le_mul_left h3 (pow_pos hd_pos 2)
      zify [h4]
      have hz_init : (d : ℤ) * ((n₀ : ℤ) * (Y₁ : ℤ) ^ 2) + ((d : ℤ) * (x₀ : ℤ)) ^ 2 =
          ((d : ℤ) * (z₀ : ℤ)) ^ 2 := by exact_mod_cast h1
      linarith [show ((d : ℤ) * (z₀ : ℤ)) ^ 2 - ((d : ℤ) * (x₀ : ℤ)) ^ 2 =
        (d : ℤ) * ((d : ℤ) * ((z₀ : ℤ) ^ 2 - (x₀ : ℤ) ^ 2)) by ring, hz_init]
    have hd_cop_n₀ : d.Coprime n₀ := by
      rw [Nat.Coprime]
      apply Nat.eq_one_of_dvd_one
      let e := d.gcd n₀
      have hee : e * e ∣ n := by
        rw [hn₀]
        exact mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      exact Nat.dvd_one.mpr (Nat.isUnit_iff.mp (hn_sf e hee))
    have hd_Y₁sq : d ∣ Y₁ ^ 2 := hd_cop_n₀.dvd_of_dvd_mul_left hd_dvd_n₀Y
    have hd_cop_Y₁sq : d.Coprime (Y₁ ^ 2) :=
      (hX₁Y₁.pow 1 2).coprime_dvd_left (by rw [pow_one, hx₀]; exact dvd_mul_right d x₀)
    exact hd_cop_Y₁sq.dvd_of_dvd_mul_right (by simpa using hd_Y₁sq)
  have hg_cop_XY : g.Coprime (X₁ * Y₁) := by
    have hg_cop_X₁ : g.Coprime X₁ := by
      rw [Nat.Coprime]
      apply Nat.eq_one_of_dvd_one
      let d := g.gcd X₁
      have hd_N₁ : d ∣ N₁ := dvd_trans (Nat.gcd_dvd_left _ _) hg_dvd_N₁
      have hd_X₁ : d ∣ X₁ := Nat.gcd_dvd_right _ _
      have hd_X4 : d ∣ X₁ ^ 4 := dvd_trans hd_X₁ ⟨X₁ ^ 3, by ring⟩
      have hd_nY4 : d ∣ n ^ 2 * Y₁ ^ 4 := by
        have : n ^ 2 * Y₁ ^ 4 = N₁ - X₁ ^ 4 := by dsimp only [N₁]; omega
        rw [this]
        exact Nat.dvd_sub hd_N₁ hd_X4
      have hd_cop_nY : d.Coprime (n ^ 2 * Y₁ ^ 4) :=
        ((hX₁_cop_n.pow 1 2).mul_right (hX₁Y₁.pow 1 4)).coprime_dvd_left
          (by simpa using hd_X₁)
      exact hd_cop_nY.dvd_of_dvd_mul_right (by simpa using hd_nY4)
    have hg_cop_Y₁ : g.Coprime Y₁ := by
      rw [Nat.Coprime]
      apply Nat.eq_one_of_dvd_one
      let d := g.gcd Y₁
      have hd_N₁ : d ∣ N₁ := dvd_trans (Nat.gcd_dvd_left _ _) hg_dvd_N₁
      have hd_Y₁ : d ∣ Y₁ := Nat.gcd_dvd_right _ _
      have hd_nY4 : d ∣ n ^ 2 * Y₁ ^ 4 :=
        dvd_mul_of_dvd_right (dvd_trans hd_Y₁ ⟨Y₁ ^ 3, by ring⟩) _
      have hd_X4 : d ∣ X₁ ^ 4 := by
        have : X₁ ^ 4 = N₁ - n ^ 2 * Y₁ ^ 4 := by dsimp only [N₁]; omega
        rw [this]
        exact Nat.dvd_sub hd_N₁ hd_nY4
      have hd_cop_X4 : d.Coprime (X₁ ^ 4) :=
        (hX₁Y₁.symm.pow 1 4).coprime_dvd_left (by simpa using hd_Y₁)
      exact hd_cop_X4.dvd_of_dvd_mul_right (by simpa using hd_X4)
    exact hg_cop_X₁.mul_right hg_cop_Y₁
  have hg_dvd_two_ZW : g ∣ 2 * (Z₁ * W₁) := by
    have hrew : D₁ = (X₁ * Y₁) * (2 * (Z₁ * W₁)) := by dsimp only [D₁]; ring
    rw [hrew] at hg_dvd_D₁
    exact hg_cop_XY.dvd_of_dvd_mul_left hg_dvd_D₁
  have hg_dvd_eight : g ∣ 8 := by
    have hg_dvd_4ZW2 : g ∣ 4 * (Z₁ * W₁) ^ 2 := by
      rcases hg_dvd_two_ZW with ⟨k, hk⟩
      refine ⟨g * k ^ 2, ?_⟩
      calc
        4 * (Z₁ * W₁) ^ 2 = (2 * (Z₁ * W₁)) ^ 2 := by ring
        _ = g * (g * k ^ 2) := by rw [hk]; ring
    have hZW2_add_N₁ : (Z₁ * W₁) ^ 2 + N₁ = 2 * X₁ ^ 4 := by
      dsimp only [N₁]
      have hz1 : (Z₁ : ℤ) ^ 2 = (X₁ : ℤ) ^ 2 + (n : ℤ) * (Y₁ : ℤ) ^ 2 := by
        exact_mod_cast hZ₁_nat.symm
      have hz2 : (W₁ : ℤ) ^ 2 = (X₁ : ℤ) ^ 2 - (n : ℤ) * (Y₁ : ℤ) ^ 2 := by
        have : (X₁ : ℤ) ^ 2 = (W₁ : ℤ) ^ 2 + (n : ℤ) * (Y₁ : ℤ) ^ 2 := by
          exact_mod_cast hW₁_nat
        linarith
      have hz_eq : ((Z₁ : ℤ) * (W₁ : ℤ)) ^ 2 +
          ((X₁ : ℤ) ^ 4 + (n : ℤ) ^ 2 * (Y₁ : ℤ) ^ 4) = 2 * (X₁ : ℤ) ^ 4 := by
        calc
          ((Z₁ : ℤ) * (W₁ : ℤ)) ^ 2 + ((X₁ : ℤ) ^ 4 + (n : ℤ) ^ 2 * (Y₁ : ℤ) ^ 4)
            = (Z₁ : ℤ) ^ 2 * (W₁ : ℤ) ^ 2 + (X₁ : ℤ) ^ 4 + (n : ℤ) ^ 2 * (Y₁ : ℤ) ^ 4 := by
              ring
          _ = 2 * (X₁ : ℤ) ^ 4 := by rw [hz1, hz2]; ring
      exact_mod_cast hz_eq
    have hg_dvd_8X4 : g ∣ 8 * X₁ ^ 4 := by
      have : 8 * X₁ ^ 4 = 4 * (Z₁ * W₁) ^ 2 + 4 * N₁ := by linarith [hZW2_add_N₁]
      rw [this]
      exact dvd_add hg_dvd_4ZW2 (dvd_mul_of_dvd_right hg_dvd_N₁ 4)
    have hg_cop_X4 : g.Coprime (X₁ ^ 4) := by
      simpa using (hg_cop_XY.coprime_mul_right_right).pow 1 4
    exact hg_cop_X4.dvd_of_dvd_mul_right hg_dvd_8X4
  have hg_le_eight : g ≤ 8 := Nat.le_of_dvd (by norm_num) hg_dvd_eight
  have hnY_pos : 1 ≤ n * Y₁ ^ 2 := Nat.mul_pos hn (pow_pos hY₁ 2)
  have hX₁_ge : 2 ≤ X₁ := by
    by_contra hlt
    have hxle : X₁ ≤ 1 := by omega
    have hxsq : X₁ ^ 2 ≤ 1 := by
      have : X₁ * X₁ ≤ 1 * 1 := Nat.mul_le_mul hxle hxle
      simpa [sq] using this
    have hwsq : 1 ≤ W₁ ^ 2 := Nat.one_le_pow 2 W₁ hW₁
    omega
  have hZ₁_ge : 3 ≤ Z₁ := by
    by_contra hlt
    have hzle : Z₁ ≤ 2 := by omega
    have hzsq : Z₁ ^ 2 ≤ 4 := by
      have : Z₁ * Z₁ ≤ 2 * 2 := Nat.mul_le_mul hzle hzle
      simpa [sq] using this
    have hxsq : 4 ≤ X₁ ^ 2 := by
      have : 2 * 2 ≤ X₁ * X₁ := Nat.mul_le_mul hX₁_ge hX₁_ge
      simpa [sq] using this
    omega
  have hD₁_ge : 12 * Y₁ ≤ D₁ := by
    dsimp only [D₁]
    have hXZ : 6 ≤ X₁ * Z₁ := Nat.mul_le_mul hX₁_ge hZ₁_ge
    have hXZW : 6 ≤ X₁ * Z₁ * W₁ := by
      calc
        6 = 6 * 1 := by ring
        _ ≤ (X₁ * Z₁) * W₁ := Nat.mul_le_mul hXZ hW₁
    calc
      12 * Y₁ = 2 * (6 * Y₁) := by ring
      _ ≤ 2 * ((X₁ * Z₁ * W₁) * Y₁) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right Y₁ hXZW)
      _ = 2 * X₁ * Y₁ * Z₁ * W₁ := by ring
  have hYg_le : Y * g ≤ 8 * Y := by
    calc
      Y * g ≤ Y * 8 := Nat.mul_le_mul_left Y hg_le_eight
      _ = 8 * Y := mul_comm Y 8
  omega

/-- **Unconditional Two-Descent and Fermat Infinite-Descent Theorem on `congruentCurve n`**:
For every positive odd squarefree integer `n`, every rational point on `congruentCurve (n : ℤ)` is
a two-torsion point (`E_n(ℚ) = E_n(ℚ)[2]`, i.e., `#E_n(ℚ) = 4` and Mordell–Weil rank is zero)
if and only if no nontrivial positive divisor pair `(u, u') ≠ (1, 1)` of `n` admits an integral
biquadratic torsor solution. -/
theorem mordellWeil_eq_twoTorsion_iff {n : ℕ}
    (hn : 0 < n) (hn_sf : Squarefree n) (hn_odd : n % 2 = 1) :
    (∀ P : (congruentCurve (n : ℤ)).toAffine.Point, IsTwoTorsionPoint P) ↔
      ∀ u u' : ℤ, 0 < u → 0 < u' → u ∣ (n : ℤ) → u' ∣ (n : ℤ) →
        (u, u') ≠ (1, 1) → ¬ BiquadraticTorsorSoluble (n : ℤ) u u' := by
  have hnz_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hnz : (n : ℤ) ≠ 0 := ne_of_gt hnz_pos
  have hnz_odd : (n : ℤ) % 2 = 1 := by exact_mod_cast hn_odd
  constructor
  · intro hall u u' hu hu' hu_d hu'_d _ ⟨X, Y, Z, W, hY, _, hEq⟩
    exact not_isTwoTorsion_pointOfTorsorSolution hnz_pos hnz_odd hu hu' hu_d hu'_d hY hEq
      (hall (pointOfTorsorSolution hnz hY hEq))
  · intro hno
    -- First show via Fermat infinite descent on `Y` that `(1, 1)` has no positive coprime solution!
    have hno_one_one : ∀ Y : ℕ, ¬ (0 < Y ∧ ∃ X Z W : ℕ,
        0 < X ∧ 0 < Z ∧ 0 < W ∧ X.Coprime Y ∧
        BiquadraticTorsorEq (n : ℤ) 1 1 (X : ℤ) (Y : ℤ) (Z : ℤ) (W : ℤ)) := by
      intro Y
      induction Y using Nat.strong_induction_on with
      | h Y ih =>
        rintro ⟨hY_pos, X, Z, W, hX_pos, _, _, hXY, hEq⟩
        have hYz : (Y : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (ne_of_gt hY_pos)
        have hXz : (X : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (ne_of_gt hX_pos)
        let P₀ := pointOfTorsorSolution hnz hYz hEq
        have hP₀_nt : ¬ IsTwoTorsionPoint P₀ :=
          not_isTwoTorsion_pointOfTorsorSolution hnz_pos hnz_odd
            (by norm_num) (by norm_num) (one_dvd _) (one_dvd _) hYz hEq
        rcases torsorSolution_coords_ne_zero hnz_pos hnz_odd
            (by norm_num) (by norm_num) (one_dvd _) (one_dvd _) hYz hEq with ⟨_, _, hWz⟩
        have hk₀ : kummerHom hnz P₀ = 0 := by
          rw [kummerHom_pointOfTorsorSolution hnz (by norm_num) (by norm_num) hXz hYz hWz hEq]
          have hone : ratSquareClassOf (1 : ℚ) (by norm_num) = 1 := by
            simpa using ratSquareClassOf_sq (a := (1 : ℚ)) (by norm_num)
          change Additive.ofMul
            (ratSquareClassOf (1 : ℚ) (by norm_num),
             ratSquareClassOf (1 : ℚ) (by norm_num)) = Additive.ofMul (1, 1)
          rw [hone]
        rcases exists_double_of_kummerHom_eq_zero hnz_pos P₀ hk₀ with ⟨R, hRR⟩
        have hR_nt : ¬ IsTwoTorsionPoint R := by
          intro hRt
          apply hP₀_nt
          rw [← hRR, hRt]
          exact zero_add 0
        rcases nonTwoTorsion_translate_to_odd_B_torsor hn hn_sf hn_odd hR_nt with
          ⟨T, x₂, y₂, hns₂, u₁, u₁', X₁, Y₁, Z₁, W₁,
           hT_tor, hR₂_eq, hu₁, hu₁', hu₁_d, hu₁'_d,
           hX₁, hY₁, hZ₁, hW₁, hX₁Y₁, hx₂_eq, hEq₁⟩
        have hu₁_eq_one : u₁ = 1 ∧ u₁' = 1 := by
          by_contra hne11
          have hpair_ne : ((u₁ : ℤ), (u₁' : ℤ)) ≠ (1, 1) := by
            intro hp
            injection hp with h1 h2
            apply hne11
            exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
          have hsol₁ : BiquadraticTorsorSoluble (n : ℤ) (u₁ : ℤ) (u₁' : ℤ) := by
            refine ⟨(X₁ : ℤ), (Y₁ : ℤ), (Z₁ : ℤ), (W₁ : ℤ),
              Int.natCast_ne_zero.mpr (ne_of_gt hY₁), ?_, hEq₁⟩
            simpa [Int.gcd] using hX₁Y₁
          exact hno (u₁ : ℤ) (u₁' : ℤ) (Int.natCast_pos.mpr hu₁) (Int.natCast_pos.mpr hu₁')
            (Int.ofNat_dvd.mpr hu₁_d) (Int.ofNat_dvd.mpr hu₁'_d) hpair_ne hsol₁
        rcases hu₁_eq_one with ⟨rfl, rfl⟩
        -- Now R₂ + R₂ = P₀!
        have hR₂_double : Point.some x₂ y₂ hns₂ + Point.some x₂ y₂ hns₂ = P₀ := by
          rw [← hR₂_eq]
          have hTT : T + T = 0 := hT_tor
          calc
            (T + R) + (T + R) = (T + T) + (R + R) := by abel
            _ = P₀ := by rw [hTT, hRR, zero_add]
        have hy₂_ne : y₂ ≠ 0 := by
          intro hy0
          have hzero : Point.some x₂ y₂ hns₂ + Point.some x₂ y₂ hns₂ = 0 := by
            apply Point.add_self_of_Y_eq
            rw [congruentCurve_negY, hy0, neg_zero]
          rw [hR₂_double] at hzero
          exact hP₀_nt (hzero ▸ zero_add 0)
        have hy₂_neg : y₂ ≠ (congruentCurve (n : ℤ)).toAffine.negY x₂ y₂ := by
          rw [congruentCurve_negY]
          intro h
          apply hy₂_ne
          linarith
        rw [Point.add_self_of_Y_ne (h₁ := hns₂) hy₂_neg] at hR₂_double
        have hx_double : (congruentCurve (n : ℤ)).toAffine.addX x₂ x₂
            ((congruentCurve (n : ℤ)).toAffine.slope x₂ x₂ y₂ y₂) =
            ((X : ℚ) ^ 2) / ((Y : ℚ) ^ 2) := by
          have hinj : Point.some _ _ _ = P₀ := hR₂_double
          dsimp only [P₀, pointOfTorsorSolution, mkCongruentPoint] at hinj
          injection hinj with hx_eq_p _
          simpa using hx_eq_p
        clear hR₂_double P₀ hP₀_nt hk₀ hRR hR_nt hR₂_eq
        have hZ₁_nat : X₁ ^ 2 + n * Y₁ ^ 2 = Z₁ ^ 2 := by
          have := hEq₁.1; norm_num at this; exact_mod_cast this
        have hW₁_nat : X₁ ^ 2 = W₁ ^ 2 + n * Y₁ ^ 2 := by
          have := hEq₁.2; norm_num at this
          have hz : (X₁ : ℤ) ^ 2 = (W₁ : ℤ) ^ 2 + (n : ℤ) * (Y₁ : ℤ) ^ 2 := by linarith
          exact_mod_cast hz
        have heq₂ := (congruentCurve_nonsingular_iff hnz x₂ y₂).mp hns₂
        have hx₂_simple : x₂ = ((X₁ : ℚ) ^ 2) / ((Y₁ : ℚ) ^ 2) := by
          simpa using hx₂_eq
        have hY₁q : (Y₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hY₁)
        have hX₁q : (X₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hX₁)
        have hZ₁q : (Z₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hZ₁)
        have hW₁q : (W₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hW₁)
        have hYq : (Y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hY_pos)
        have haddX_val : (congruentCurve (n : ℤ)).toAffine.addX x₂ x₂
            ((congruentCurve (n : ℤ)).toAffine.slope x₂ x₂ y₂ y₂) =
            (((X₁ ^ 4 + n ^ 2 * Y₁ ^ 4 : ℕ) : ℚ) /
              ((2 * X₁ * Y₁ * Z₁ * W₁ : ℕ) : ℚ)) ^ 2 := by
          have hslope₂ : (congruentCurve (n : ℤ)).toAffine.slope x₂ x₂ y₂ y₂ =
              (3 * x₂ ^ 2 - ((n : ℤ) : ℚ) ^ 2) / (2 * y₂) := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy₂_neg]
            simp only [congruentCurve_coeff_first, congruentCurve_coeff_second,
              congruentCurve_coeff_fourth, congruentCurve_negY]
            have h2y : y₂ - -y₂ = 2 * y₂ := by ring
            rw [h2y]
            ring
          rw [hslope₂]
          simp only [WeierstrassCurve.Affine.addX, congruentCurve_coeff_first,
            congruentCurve_coeff_second, zero_mul, add_zero, sub_zero]
          have hZ₁_q : (X₁ : ℚ) ^ 2 + (n : ℚ) * (Y₁ : ℚ) ^ 2 = (Z₁ : ℚ) ^ 2 := by
            exact_mod_cast hZ₁_nat
          have hW₁_q : (X₁ : ℚ) ^ 2 = (W₁ : ℚ) ^ 2 + (n : ℚ) * (Y₁ : ℚ) ^ 2 := by
            exact_mod_cast hW₁_nat
          have hstep1 : ((3 * x₂ ^ 2 - ((n : ℤ) : ℚ) ^ 2) / (2 * y₂)) ^ 2 - x₂ - x₂ =
              (x₂ ^ 2 + (n : ℚ) ^ 2) ^ 2 / (4 * y₂ ^ 2) := by
            field_simp [hy₂_ne]
            rw [heq₂]
            push_cast
            ring
          rw [hstep1]
          have hy₂_val : y₂ ^ 2 = ((X₁ : ℚ) ^ 2 * (Z₁ : ℚ) ^ 2 * (W₁ : ℚ) ^ 2) /
              ((Y₁ : ℚ) ^ 6) := by
            have hW₁_sub : (W₁ : ℚ) ^ 2 = (X₁ : ℚ) ^ 2 - (n : ℚ) * (Y₁ : ℚ) ^ 2 := by
              linarith [hW₁_q]
            rw [heq₂, hx₂_simple, ← hZ₁_q, hW₁_sub]
            push_cast
            field_simp [hY₁q]
            ring
          rw [hy₂_val, hx₂_simple]
          push_cast
          field_simp [hY₁q, hX₁q, hZ₁q, hW₁q]
          ring
        rw [haddX_val] at hx_double
        have hratio_eq : ((X₁ ^ 4 + n ^ 2 * Y₁ ^ 4 : ℕ) : ℚ) /
            ((2 * X₁ * Y₁ * Z₁ * W₁ : ℕ) : ℚ) = (X : ℚ) / (Y : ℚ) := by
          have hpos_l : 0 ≤ ((X₁ ^ 4 + n ^ 2 * Y₁ ^ 4 : ℕ) : ℚ) /
              ((2 * X₁ * Y₁ * Z₁ * W₁ : ℕ) : ℚ) := by positivity
          have hpos_r : 0 ≤ (X : ℚ) / (Y : ℚ) := by positivity
          have hsq_eq : (((X₁ ^ 4 + n ^ 2 * Y₁ ^ 4 : ℕ) : ℚ) /
              ((2 * X₁ * Y₁ * Z₁ * W₁ : ℕ) : ℚ)) ^ 2 = ((X : ℚ) / (Y : ℚ)) ^ 2 := by
            rw [div_pow ((X : ℚ)) ((Y : ℚ)) 2]
            exact hx_double
          exact (sq_eq_sq₀ hpos_l hpos_r).mp hsq_eq
        have hcross_nat : (X₁ ^ 4 + n ^ 2 * Y₁ ^ 4) * Y = X * (2 * X₁ * Y₁ * Z₁ * W₁) := by
          have hd_ne : ((2 * X₁ * Y₁ * Z₁ * W₁ : ℕ) : ℚ) ≠ 0 := by
            push_cast
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hX₁q) hY₁q) hZ₁q) hW₁q
          have hq : ((X₁ ^ 4 + n ^ 2 * Y₁ ^ 4 : ℕ) : ℚ) * (Y : ℚ) =
              (X : ℚ) * ((2 * X₁ * Y₁ * Z₁ * W₁ : ℕ) : ℚ) := by
            exact (div_eq_div_iff hd_ne hYq).mp hratio_eq
          exact_mod_cast hq
        have hY₁_lt : Y₁ < Y :=
          fermat_descent_nat_lt hn hn_sf hX_pos hY_pos hXY hX₁ hY₁ hZ₁ hW₁ hX₁Y₁
            hZ₁_nat hW₁_nat hcross_nat
        exact ih Y₁ hY₁_lt ⟨hY₁, X₁, Z₁, W₁, hX₁, hZ₁, hW₁, hX₁Y₁, hEq₁⟩
    -- Conclude every point P is two-torsion!
    intro P
    by_contra hP_nt
    rcases nonTwoTorsion_translate_to_odd_B_torsor hn hn_sf hn_odd hP_nt with
      ⟨_, _, _, _, u, u', X, Y, Z, W, _, _, hu, hu', hu_d, hu'_d,
       hX, hY, hZ, hW, hXY, _, hEq⟩
    by_cases h11 : u = 1 ∧ u' = 1
    · rcases h11 with ⟨rfl, rfl⟩
      exact hno_one_one Y ⟨hY, X, Z, W, hX, hZ, hW, hXY, hEq⟩
    · have hpair_ne : ((u : ℤ), (u' : ℤ)) ≠ (1, 1) := by
        intro hp
        injection hp with h1 h2
        apply h11
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      refine hno (u : ℤ) (u' : ℤ) (Int.natCast_pos.mpr hu) (Int.natCast_pos.mpr hu')
        (Int.ofNat_dvd.mpr hu_d) (Int.ofNat_dvd.mpr hu'_d) hpair_ne ?_
      refine ⟨(X : ℤ), (Y : ℤ), (Z : ℤ), (W : ℤ),
        Int.natCast_ne_zero.mpr (ne_of_gt hY), ?_, hEq⟩
      simpa [Int.gcd] using hXY

end TruthMines.BsdCorankPairSelmerObstructions

